//! Deterministic compatibility ladder fixtures shared by the unit suite and `corpus selftest`.

use std::collections::{BTreeMap, BTreeSet};

use super::{
    Args, Kind, Status, Suite, input, json, parse_cli_flags,
    ledger::{
        CompilerLayer, FailKind, LedgerEntry, PassLayer, PromotionOutcome, PromotionStage,
        check_host_env_prefilter, classify_compiler_layer, classify_upstream_env_failure,
        suspected_compiler_crate,
    },
    promotion::{
        PromotionState::{Finished, Running},
        StageVerdict, advance_promotion, build_hermetic_test_args,
    },
    ratchet::RatchetReport,
    scheduler::{
        BlockedEntry, CascadeAttribution, CrateScheduleMeta, DepGraph, DirectFailure, ScheduleOrder,
        ShippedSchedulerPolicy, TopoScheduler, attribute_failure_root_dep, compute_cluster_id,
        rank_clusters, root_cluster_id,
    },
    watchdog::{
        ProgressSample, StallWatchdog, WatchdogAction, parse_ps, parse_ps_time_ms,
    },
};

pub(super) fn run() -> Result<(), String> {
    options()?;
    schedule()?;
    clusters()?;
    layers()?;
    environment()?;
    promotion()?;
    watchdog()?;
    minimized_repros()?;
    rerun_and_ratchet()
}

fn minimized_repros() -> Result<(), String> {
    use super::perses::{
        OracleVerdict, ReproHeaderMeta, ShrinkOracle, ShrinkTarget, shrink_crate,
        shrink_single_file, write_minimized_repro, zir_is_syntactically_valid,
        zir_top_level_item_count,
    };

    struct Reference(bool);
    impl ShrinkOracle for Reference {
        type FailKind = ();

        fn test_crate(
            &mut self,
            files: &BTreeMap<String, String>,
            active_deps: &[String],
        ) -> OracleVerdict<()> {
            OracleVerdict {
                reproduced: files.get("src/lib.rs").is_some_and(|s| s.contains("struct Trigger;")),
                cluster_id: Some("fixture".to_owned()),
                fail_kind: (),
                valid_rust: active_deps.is_empty().then_some(self.0),
                elapsed_ms: 1,
                fuel_used: 0,
                peak_rss_kb: 0,
            }
        }
    }

    let heap = blaze_own::Heap::process();
    let alloc = heap.alloc();
    let target = ShrinkTarget::new("fixture".to_owned(), true);
    let source = "struct Noise;\nstruct Trigger;\n";
    let single = shrink_single_file(source, &target, &mut Reference(true), alloc);
    verify(
        single.reproduced_originally && single.source.contains("struct Trigger;")
            && zir_is_syntactically_valid(&single.source, alloc)
            && zir_top_level_item_count(&single.source, alloc) == 1,
        "standalone shrink keeps only the trigger",
    )?;
    let deps = ["needed".to_owned()];
    let project = shrink_crate(
        &single.files, &single.entry_file, &deps, &target, &mut Reference(false), alloc,
    );
    verify(
        project.reproduced_originally && project.active_deps == deps,
        "reference rejection prevents removing the last dependency",
    )?;
    let tmp = blaze_script::TempDir::new("corpus-repro-").map_err(|e| e.to_string())?;
    let meta = ReproHeaderMeta {
        original_crate: "example".to_owned(),
        cluster_id: target.cluster_id,
        fail_layer: "check".to_owned(),
        fail_kind_tag: "ice".to_owned(),
        blast_radius: 1,
        direct_failures: 1,
        transitive_blocked: 0,
    };
    let publish = |report| write_minimized_repro(tmp.path(), report, &meta, None);
    let file = publish(&single)?;
    let dir = publish(&project)?;
    verify(!file.exists() && dir.join("src/lib.rs").is_file(), "tree replaces file")?;
    let stale = dir.join("src/stale.rs");
    std::fs::write(&stale, "struct Stale;").map_err(|e| e.to_string())?;
    publish(&project)?;
    verify(!stale.exists(), "republishing removes obsolete modules")?;
    publish(&single)?;
    verify(file.is_file() && !dir.exists(), "file replaces tree")
}

fn verify(holds: bool, detail: &str) -> Result<(), String> {
    if holds { Ok(()) } else { Err(format!("ladder selftest: {detail}")) }
}

pub(super) fn options() -> Result<(), String> {
    let parse = |raw: &str| {
        let value = json::parse(raw).map_err(|e| format!("invalid fixture: {e}"))?;
        input::of::<Args>(&value, "").map_err(|e| format!("parse fixture: {e:?}"))
    };
    let defaults = parse_cli_flags(&[])?;
    let h = &defaults.harness;
    verify(
        defaults == parse("{}")? && defaults.shared_store && h.order == ScheduleOrder::Curriculum
            && h.promote && h.hermetic_tests && h.shrink && h.shrink_top == 5
            && !h.rerun && h.ratchet.is_none() && h.stall_secs == 15
            && h.fix_queue_path(&defaults.root) == defaults.root.join("fix-queue.json")
            && h.clusters_tab_path(&defaults.root) == defaults.root.join("clusters.tab"),
        "default configuration",
    )?;
    verify(
        h.uses_dag_pipeline(None, &defaults.root)
            && h.uses_dag_pipeline(Some(Suite::Crater), &defaults.root)
            && !h.uses_dag_pipeline(Some(Suite::Flagship), &defaults.root)
            && !h.uses_dag_pipeline(Some(Suite::RustcSuites), &defaults.root),
        "default suite routing",
    )?;
    let dag = parse_cli_flags(&["--suite", "flagship", "--dag"].map(str::to_owned))?;
    let disabled = parse_cli_flags(
        &["--suite", "flagship", "--promote", "--no-promote"].map(str::to_owned),
    )?;
    verify(
        disabled == parse(r#"{"suite":"flagship","promote":false}"#)?
            && !disabled.harness.uses_dag_pipeline(disabled.suite, &disabled.root)
            && dag == parse(r#"{"suite":"flagship","dag":true}"#)?
            && dag.harness.uses_dag_pipeline(dag.suite, &dag.root)
            && parse_cli_flags(&["--source", "top"].map(str::to_owned))?.effective_limit() == Some(500)
            && parse_cli_flags(&["--order", "unknown"].map(str::to_owned)).is_err()
            && parse(r#"{"order":"unknown"}"#).is_err(),
        "explicit DAG routing, top limit and invalid order",
    )?;
    let flags = [
        "--order", "fastest", "--no-promote", "--no-hermetic-tests", "--no-shrink",
        "--isolated-store", "--rerun", "--ratchet", "r.tab", "--fix-queue", "q.json",
        "--clusters-tab", "c.tab", "--stall-secs", "2",
    ].map(str::to_owned);
    let cli = parse_cli_flags(&flags)?;
    let decoded = parse(r#"{
        "order":"fastest", "promote":false, "hermetic_tests":false, "shrink":false,
        "shared_store":false, "rerun":true, "ratchet":"r.tab", "fix_queue":"q.json",
        "clusters_tab":"c.tab", "stall_secs":2
    }"#)?;
    verify(
        cli == decoded && cli.harness.stall_secs == 2
            && !cli.shared_store && !cli.harness.promote && !cli.harness.hermetic_tests
            && !cli.harness.shrink && cli.harness.rerun && cli.harness.order == ScheduleOrder::Fastest
            && cli.harness.uses_dag_pipeline(Some(Suite::RustcSuites), &cli.root),
        "negative switches and rerun CLI/JSON parity",
    )?;
    let positive = ["--order", "downloads", "--promote", "--hermetic-tests", "--shrink",
        "--shared-store", "--stall-secs", "3600"].map(str::to_owned);
    verify(
        parse_cli_flags(&positive)? == parse(r#"{"order":"downloads", "promote":true,
            "hermetic_tests":true, "shrink":true, "shared_store":true, "stall_secs":3600}"#)?,
        "positive switches CLI/JSON parity",
    )?;
    for bad in ["0", "1", "3601"] {
        verify(
            parse_cli_flags(&["--stall-secs".to_owned(), bad.to_owned()]).is_err()
                && parse(&format!(r#"{{"stall_secs":{bad}}}"#)).is_err(),
            "stall bounds",
        )?;
    }
    Ok(())
}

pub(super) fn schedule() -> Result<(), String> {
    let mut graph = DepGraph::new();
    let mut hints = BTreeMap::new();
    for (id, loc, ms, download_rank, deps) in [
        ("small", 200, 10, 3, vec![]),
        ("popular", 100, 20, 0, vec![]),
        ("large", 8_000, 5, 2, vec![]),
        ("child", 1, 1, 1, vec!["small".to_owned()]),
    ] {
        graph.add_crate(id.to_owned(), loc, deps);
        hints.insert(id.to_owned(), CrateScheduleMeta {
            loc, prior_elapsed_ms: Some(ms), download_rank, weight: loc,
        });
    }
    graph.finalize();
    verify(graph.dep_depth("small") == 0 && graph.dep_depth("child") == 1, "dependency depth")?;
    let ids: Vec<String> = hints.keys().cloned().collect();
    for (order, sequence) in [
        (ScheduleOrder::Curriculum, ["small", "popular", "large", "child"]),
        (ScheduleOrder::Downloads, ["popular", "large", "small", "child"]),
        (ScheduleOrder::Fastest, ["large", "small", "child", "popular"]),
    ] {
        let mut sched = TopoScheduler::<ShippedSchedulerPolicy>::new_with_order(
            graph.clone(), &ids, &BTreeSet::new(), order, hints.clone(),
        );
        for expected in sequence {
            let got = sched.next_ready();
            verify(got.as_deref() == Some(expected), &format!("{order:?}: expected {expected}, got {got:?}"))?;
            sched.mark_passed(expected);
        }
        verify(sched.is_done(), "ready frontier did not drain")?;
    }
    let unknown = CrateScheduleMeta { loc: 0, weight: 1, prior_elapsed_ms: None, download_rank: 0 };
    let measured = hints.get("small").ok_or("missing small crate hint")?;
    verify(
        ScheduleOrder::Curriculum.key(0, measured) < ScheduleOrder::Curriculum.key(0, &unknown),
        "unknown latency cannot outrank measured latency in the same size tier",
    )?;
    let mut priority = TopoScheduler::<ShippedSchedulerPolicy>::new_with_order(
        graph.clone(), &ids, &BTreeSet::new(), ScheduleOrder::Downloads, hints,
    );
    priority.prioritize(&["child".to_owned()]);
    verify(
        priority.next_ready().as_deref() == Some("small") && priority.next_ready().is_none(),
        "representative prerequisite precedes unrelated ready jobs",
    )?;
    priority.mark_passed("small");
    verify(priority.next_ready().as_deref() == Some("child"), "representative takes priority")?;
    let cycle = ["a", "b"].map(str::to_owned);
    graph.add_crate("a".to_owned(), 1, vec!["b".to_owned()]);
    graph.add_crate("b".to_owned(), 1, vec!["a".to_owned()]);
    graph.finalize();
    verify(graph.dep_depth("a") <= cycle.len(), "bounded cyclic dependency depth")?;
    let mut sched = TopoScheduler::<ShippedSchedulerPolicy>::new(graph, &cycle, &BTreeSet::new());
    for _ in &cycle {
        let id = sched.next_ready().ok_or("dependency cycle stranded a crate")?;
        sched.mark_passed(&id);
    }
    verify(sched.is_done(), "cyclic scheduler failed to drain")
}

pub(super) fn clusters() -> Result<(), String> {
    let layer = CompilerLayer::L2TypeckBorrow;
    let fk = FailKind::CompileError {
        code: Some("E0277".to_owned()),
        message_template: "trait bound".to_owned(),
    };
    let first = "error[E0277]: trait bound `One` /tmp/corpus/item-1/src/lib.rs:44:2 0x12345678";
    let second = "error[E0277]: trait bound `Two` /var/folders/item-82/src/lib.rs:7:9 0xabcdef12";
    let cid = root_cluster_id(layer, &fk, first, first, None);
    let uncoded = FailKind::CompileError { code: None, message_template: "trait bound".to_owned() };
    let dep = "dep@1.0.0";
    let client = "client@1.0.0";
    verify(
        cid == root_cluster_id(layer, &fk, second, second, None)
            && cid != root_cluster_id(layer, &fk, second, second, Some(dep))
            && root_cluster_id(layer, &uncoded, first, "", None)
                == root_cluster_id(layer, &uncoded, second, "", None)
            && compute_cluster_id(PassLayer::L2CheckTypeckBorrow, &fk, first)
                == compute_cluster_id(PassLayer::L2CheckTypeckBorrow, &fk, second),
        "cluster identity should ignore per-item noise but retain root dependency",
    )?;
    let jit = |op: &str| root_cluster_id(CompilerLayer::L4JitLower, &uncoded, first, op, None);
    verify(
        jit("Direct(UnsupportedOp Add)") != jit("Direct(UnsupportedOp Sub)")
            && jit("direct fast isel does not support Add") != jit("direct fast isel does not support Sub")
            && jit("Direct(UnsupportedOp(Add))") == jit("direct fast isel does not support Add")
            && jit("crates/blaze-emit/src/mod.rs:1:2") == jit("crates/blaze-emit/src/mod.rs:9:7"),
        "backend op and source site identity",
    )?;
    let mut graph = DepGraph::new();
    graph.add_crate(dep.to_owned(), 1, vec![]);
    graph.add_crate(client.to_owned(), 2, vec![dep.to_owned()]);
    graph.finalize();
    let failure = |id: &str, loc, elapsed_ms| DirectFailure {
        blocked_dependents: true,
        crate_id: id.to_owned(),
        fail_layer: PassLayer::L2CheckTypeckBorrow,
        fail_kind: fk.clone(),
        compiler_layer: layer,
        suspected_compiler_crate: "blaze-typeck".to_owned(),
        cluster_id: cid.clone(),
        signature: "error[E0277]: trait bound".to_owned(),
        root_failing_crate: None,
        loc,
        elapsed_ms,
    };
    let mut failures = BTreeMap::from([(dep.to_owned(), failure(dep, 500, 4))]);
    for diagnostic in [
        " --> /home/x/.cargo/registry/src/index/dep-1.0.0/src/lib.rs:7:9",
        " --> vendor/dep-1.0.0/src/lib.rs:2:1",
        "error compiling dependency `dep`",
        "in dependency `dep`",
    ] {
        verify(
            attribute_failure_root_dep(client, diagnostic, "", &graph, &failures)
                == CascadeAttribution::CascadeVictim {
                    root_dep: dep.to_owned(),
                    root_cluster_id: Some(cid.clone()),
                },
            diagnostic,
        )?;
    }
    verify(
        attribute_failure_root_dep(client, "vendor/client/src/lib.rs:2", "", &graph, &failures)
            == CascadeAttribution::DirectRoot
            && attribute_failure_root_dep(
                client, "registry/src/index/dep-2.0.0/src/lib.rs:7", "", &graph, &failures,
            ) == CascadeAttribution::DirectRoot,
        "client code and unrelated dependency versions must remain direct",
    )?;
    failures.insert("stranger@1.0.0".to_owned(), failure("stranger@1.0.0", 1, 1));
    for diagnostic in [
        "error[E0001]: mismatch\n  --> vendor/stranger-1.0.0/src/lib.rs:2",
        "error: type mismatch\n  --> client/src/lib.rs:2\nnote: dep-1.0.0/src/lib.rs:1",
        "error: type mismatch\nhelp: in dependency `dep`",
    ] {
        verify(
            attribute_failure_root_dep(client, diagnostic, "", &graph, &failures)
                == CascadeAttribution::DirectRoot,
            diagnostic,
        )?;
    }
    failures.remove("stranger@1.0.0");
    let mut cascade = failure(client, 1, 1);
    cascade.root_failing_crate = Some(dep.to_owned());
    cascade.cluster_id = "temporary".to_owned();
    failures.insert(client.to_owned(), cascade);
    let mut indirect = failure("indirect", 1, 1);
    indirect.root_failing_crate = Some(client.to_owned());
    indirect.cluster_id = "provisional".to_owned();
    failures.insert(indirect.crate_id.clone(), indirect);
    failures.insert("small".to_owned(), failure("small", 90, 10));
    failures.insert("unknown".to_owned(), failure("unknown", 0, 2));
    for id in ["x", "y", "z", "w"] {
        let mut unrelated = failure(id, 1, 3);
        unrelated.cluster_id = "aaa".to_owned();
        failures.insert(id.to_owned(), unrelated);
    }
    let blocked = [client, "other"].map(|id| (id.to_owned(), BlockedEntry {
        crate_id: id.to_owned(),
        blocked_by: dep.to_owned(),
        root_cluster_id: cid.clone(),
        root_fail_layer: PassLayer::L2CheckTypeckBorrow,
    }));
    let repros = BTreeMap::from([(cid.clone(), "tiny.rs".to_owned())]);
    let ranked = rank_clusters(&failures, &BTreeMap::from(blocked), &repros);
    let [top, next] = ranked.as_slice() else { return Err("expected two clusters".to_owned()) };
    verify(
        top.cluster_id == cid && top.unique_crates_unblocked == 6 && top.direct_failures.len() == 3
            && top.cascade_crates == [client, "indirect"] && next.unique_crates_unblocked == 4
            && top.smallest_crate == "small" && top.smallest_crate_loc == 90
            && top.fastest_example == "unknown" && top.root_dep.as_deref() == Some(dep)
            && top.root_failing_crate.as_deref() == Some(dep)
            && next.root_failing_crate.as_deref() == Some(next.smallest_crate.as_str())
            && top.repro_path.as_deref() == Some("tiny.rs") && top.verify_cmd.contains("tiny.rs")
            && next.verify_cmd.contains("--only"),
        "unique radius, representative and saved repro",
    )
}

pub(super) fn layers() -> Result<(), String> {
    use super::{CrateResult, driver::{RunMetrics, build_ledger_entry}};
    use CompilerLayer::{
        L0Parse, L1ResolveExpand, L2TypeckBorrow, L3LirOpt, L4JitLower, L5LinkRun, L6TestFail,
        L7StallHang, L8EnvSkip,
    };
    let compile = FailKind::CompileError { code: None, message_template: String::new() };
    for (message, expected) in [
        ("syntax error: unexpected token", L0Parse),
        ("unresolved import", L1ResolveExpand),
        ("error[E0308]: mismatched types", L2TypeckBorrow),
        ("blaze-lir optimization", L3LirOpt),
        ("Direct(UnsupportedOp Add)", L4JitLower),
        ("direct fast isel does not support Add", L4JitLower),
        ("unsupported lir op", L4JitLower),
        ("ld: undefined symbol", L5LinkRun),
        ("failed to load object foo.o", L5LinkRun),
        ("failed to load symbol foo", L5LinkRun),
        ("dlopen failed to load foo.dylib", L5LinkRun),
        ("failed to load manifest: failed to parse Cargo.toml", L0Parse),
        ("failed to load dependency: failed to resolve crate", L1ResolveExpand),
        ("test result: FAILED", L6TestFail),
    ] {
        let got = classify_compiler_layer(
            Some(PromotionStage::L3Test), Kind::Test, Status::CompileErr, &compile, message, "",
        );
        verify(got == expected, &format!("{message}: expected {expected:?}, got {got:?}"))?;
    }
    for message in ["assertion failed", "assertion `left == right` failed"] {
        for stage in [PromotionStage::L1Check, PromotionStage::L2Build, PromotionStage::L3Test] {
            let got = classify_compiler_layer(
                Some(stage), Kind::Test, Status::CompileErr, &compile, message, "",
            );
            verify((got == L6TestFail) == (stage == PromotionStage::L3Test), message)?;
        }
    }
    for (kind, expected) in [
        (FailKind::StallHang { last_phase: "jit".to_owned(), stall_ms: 15_000, wall_ms: 40_000 }, L7StallHang),
        (FailKind::UpstreamEnvFail { reason: "offline".to_owned() }, L8EnvSkip),
        (FailKind::SkippedPlatform, L8EnvSkip),
        (FailKind::TestFail { message_template: "assertion failed".to_owned() }, L6TestFail),
    ] {
        verify(
            classify_compiler_layer(None, Kind::Test, Status::CompileErr, &kind, "", "") == expected
                && FailKind::from_json_value(&kind.to_json_value())? == kind
                && CompilerLayer::parse(expected.as_str()) == Some(expected),
            "typed failure precedence and round trip",
        )?;
    }
    let args = parse_cli_flags(
        &["--no-promote", "--target-layer", "l4", "--mode", "unpack"].map(str::to_owned),
    )?;
    for (message, status, earned_build) in [
        ("stalled for 15000 ms in test", Status::Timeout, false),
        ("command failed", Status::CompileErr, false),
        ("panicked at compiler.rs:3", Status::CrashSignal, false),
        ("ld: undefined symbol", Status::CompileErr, false),
        ("test result: FAILED", Status::CompileErr, true),
        ("assertion failed: x", Status::CrashSignal, true),
    ] {
        let result = CrateResult {
            fail_kind: None,
            stages: None,
            checkpoint: None, name: "single".to_owned(), version: "1".to_owned(),
            status, exit_code: 1, wall_ms: 15_000, warm_ms: None, rss_bytes: 0,
            first_error: message.to_owned(), signature: message.to_owned(),
        };
        let metrics = RunMetrics {
            stage: Some(PromotionStage::L3Test),
            failure: (status == Status::Timeout).then(|| FailKind::StallHang {
                last_phase: "test".to_owned(), stall_ms: 15_000, wall_ms: 15_000,
            }),
            diagnostics: message.to_owned(),
            ..RunMetrics::default()
        };
        let entry = build_ledger_entry(&result, &metrics, &args, "fixture");
        verify(
            entry.check_passed == earned_build && entry.build_passed == earned_build
                && !entry.test_passed
                && matches!(entry.fail_kind, FailKind::TestFail { .. }) == earned_build,
            message,
        )?;
    }
    verify(
        suspected_compiler_crate(L4JitLower, "", "") == "blaze-jit"
            && suspected_compiler_crate(L4JitLower, "crates/blaze-emit/src/isel.rs:1:4", "") == "blaze-emit",
        "specific compiler site overrides canonical crate",
    )
}

pub(super) fn environment() -> Result<(), String> {
    for (name, host) in [
        ("android-activity", "android"), ("android_log-sys", "android"),
        ("fuchsia-zircon", "fuchsia"), ("fuchsia-cprng", "fuchsia"), ("hermit-abi", "hermit"),
    ] {
        verify(
            check_host_env_prefilter(name, "linux", "x86_64").is_some()
                && check_host_env_prefilter(name, host, "x86_64").is_none(),
            name,
        )?;
    }
    for name in ["wasm-bindgen-macro", "wasm-bindgen-backend", "wasm-bindgen-shared"] {
        verify(check_host_env_prefilter(name, "macos", "aarch64").is_none(), name)?;
    }
    for message in [
        "error[E0308]: mismatched types", "panicked at crates/blaze-emit/src/lib.rs:1:1",
        "direct fast isel does not support Add", "ScopeRefusal: unsupported",
    ] {
        let diagnostic = format!("{message}\nnote: compile_error!(\"requires Windows\")");
        verify(
            classify_upstream_env_failure(&diagnostic, message, "macos", false).is_none()
                && classify_upstream_env_failure(&diagnostic, message, "macos", true).is_some(),
            message,
        )?;
    }
    for name in ["windows-sys", "winapi", "redox_syscall", "wasm-bindgen", "io-uring"] {
        verify(check_host_env_prefilter(name, "macos", "aarch64").is_some(), name)?;
    }
    verify(
        check_host_env_prefilter("serde", "macos", "aarch64").is_none()
            && check_host_env_prefilter("io-uring", "linux", "x86_64").is_none()
            && classify_upstream_env_failure("", "", "linux", true).is_some()
            && classify_upstream_env_failure("", "epoll_create", "linux", false).is_none(),
        "host controls and reference rejection",
    )?;
    for reason in ["sys/epoll.h", "connection refused", "pkg-config not found"] {
        verify(
            classify_upstream_env_failure(reason, reason, "macos", false).is_some()
                && classify_upstream_env_failure("", &format!("note: {reason}"), "macos", false).is_none()
                && classify_upstream_env_failure(reason, "error: unknown", "macos", false).is_none(),
            reason,
        )?;
    }
    let passed = LedgerEntry::from_json_line(r#"{
        "crate_name":"serde","crate_version":"1","pass_layer":"l4","fail_kind":{"kind":"none"},
        "compiler_build_id":"old","loc":500,"elapsed_ms":150,"peak_rss_kb":1024,
        "fuel_used":0,"fuel_exhausted":false,"first_error":"","signature":"ok"
    }"#)?;
    verify(
        passed.blaze_binary_digest.is_empty() && passed.execution_profile.is_empty()
            && passed.check_passed && passed.build_passed
            && passed.test_passed && passed.promotion_outcome.is_none() && passed.root_failing_crate.is_none(),
        "legacy pass-layer inference",
    )?;
    let mut current = BTreeMap::from([(passed.id(), passed.clone())]);
    for (name, kind) in [
        ("winapi", FailKind::SkippedPlatform),
        ("online", FailKind::UpstreamEnvFail { reason: "dns error".to_owned() }),
    ] {
        let skipped = LedgerEntry {
            crate_name: name.to_owned(),
            pass_layer: PassLayer::None,
            check_passed: false,
            build_passed: false,
            test_passed: false,
            compiler_layer: CompilerLayer::L8EnvSkip,
            fail_kind: kind,
            ..passed.clone()
        };
        current.insert(skipped.id(), skipped);
    }
    let report = RatchetReport::compare(&BTreeMap::new(), &current);
    verify(
        report.eligible == 1 && report.env_skip == 2 && report.passed == 1,
        "only eligible crates enter the headline denominator",
    )
}

pub(super) fn promotion() -> Result<(), String> {
    use PromotionStage::{L1Check, L2Build, L3Test};

    let mut state = Running(L1Check);
    for (stage, failure) in [
        (L1Check, PromotionOutcome::CheckFail),
        (L2Build, PromotionOutcome::BuildFail),
        (L3Test, PromotionOutcome::TestFail),
    ] {
        verify(state == Running(stage), "stage sequence")?;
        for (verdict, outcome) in [
            (StageVerdict::Failed, failure),
            (StageVerdict::Timeout, PromotionOutcome::Timeout),
            (StageVerdict::StallHang, PromotionOutcome::StallHang),
            (StageVerdict::UpstreamEnvFail, PromotionOutcome::UpstreamEnvFail),
        ] {
            let stopped = advance_promotion(state, verdict);
            verify(
                stopped == Finished(outcome)
                    && advance_promotion(stopped, StageVerdict::Passed) == stopped
                    && PromotionOutcome::parse(outcome.as_str()) == Some(outcome),
                "first failure must be terminal",
            )?;
        }
        state = advance_promotion(state, StageVerdict::Passed);
    }
    verify(state == Finished(PromotionOutcome::PassedAll), "test pass completes promotion")?;
    verify(
        build_hermetic_test_args("blaze", 2, true, true, true) == [
            "blaze", "test", "--workers", "2", "--offline", "--lib", "--fail-fast", "--",
            "--skip", "network", "--skip", "online", "--skip", "internet",
        ] && build_hermetic_test_args("blaze", 1, false, true, false)
            == ["blaze", "test", "--workers", "1"]
            && !build_hermetic_test_args("blaze", 1, false, false, true).iter().any(|s| s == "--lib"),
        "hermetic library-only arguments and passthrough boundary",
    )
}

pub(super) fn watchdog() -> Result<(), String> {
    verify(
        parse_ps("12 12 1000 01:02.34 0.0\n12 13 500 00:01.66 25.0\n3 3 7 00:20 1.0", 12)
            == Some((1500, BTreeMap::from([(12, 62_340), (13, 1_660)]), 250))
            && parse_ps_time_ms("01:02:03") == Some(3_723_000)
            && parse_ps_time_ms("1-01:02:03") == Some(90_123_000)
            && parse_ps_time_ms("1:60").is_none(),
        "process group CPU time, KiB RSS and invalid samples",
    )?;
    let mut watch = StallWatchdog::new(15_000);
    let mut sample = ProgressSample {
        now_ms: 61_000,
        active_phase: Some("typeck".to_owned()),
        ..ProgressSample::default()
    };
    verify(watch.sample(sample.clone()) == WatchdogAction::Continue, "progress past short budget")?;
    for (now_ms, cputime_ms, log_bytes, profile_bytes) in [
        (62_000, 0, 0, 0),
        (77_000, 1, 0, 0),
        (78_000, 1, 0, 0),
        (93_000, 1, 1, 0),
        (94_000, 1, 1, 0),
        (109_000, 1, 1, 1),
        (110_000, 1, 1, 1),
        (124_999, 1, 1, 1),
    ] {
        sample.now_ms = now_ms;
        sample.cpu_ms_by_pid.insert(12, cputime_ms);
        sample.log_out_len = log_bytes;
        sample.profile_len = profile_bytes;
        verify(watch.sample(sample.clone()) == WatchdogAction::Continue, "progress resets stall timer")?;
    }
    sample.now_ms = 125_000;
    verify(
        watch.sample(sample.clone()) == WatchdogAction::KillStall {
            stall_ms: 15_000,
            last_phase: "typeck".to_owned(),
        },
        "stall threshold and last active phase",
    )?;
    sample.now_ms = 180_000;
    sample.cpu_ms_by_pid.insert(12, 1000);
    sample.active_phase = Some("link".to_owned());
    verify(
        watch.sample(sample.clone()) == WatchdogAction::Continue,
        "active CPU continues past the wall-clock budget",
    )?;
    sample.monitoring_error = Some("ps unavailable".to_owned());
    let failed = |confirmed_stall_ms| WatchdogAction::MonitoringFailed {
        cause: "ps unavailable".to_owned(),
        confirmed_stall_ms,
    };
    // Independent group counters and file revisions still establish progress
    // when primary monitoring is unavailable for multiple stall windows.
    for (now_ms, cpu_ms, mtime) in [
        (181_000, 1000, None),
        (196_000, 1001, None),
        (197_000, 1001, None),
        (212_000, 1001, Some(1)),
        (213_000, 1001, Some(1)),
    ] {
        sample.now_ms = now_ms;
        sample.cpu_ms_by_pid.insert(12, cpu_ms);
        sample.log_err_mtime_ns = mtime;
        verify(watch.sample(sample.clone()) == failed(None), "progress during monitoring failure")?;
    }
    sample.now_ms = 228_000;
    verify(
        watch.sample(sample) == failed(Some(15_000)),
        "persistent monitoring failure with independently confirmed stall",
    )
}

pub(super) fn rerun_and_ratchet() -> Result<(), String> {
    use std::path::PathBuf;
    use super::{
        CrateResult,
        driver::{RunMetrics, build_ledger_entry, effective_target_layer},
        ledger::IterationMode,
        ratchet::{parse_blaze_tab, render_clusters_tab, render_fix_queue, render_ratchet_tab},
        rerun::plan_smart_rerun,
        scheduler::ScheduleStats,
    };
    let target = PassLayer::L4TestParity;
    let mut pass = LedgerEntry::from_json_line(r#"{
        "crate_name":"pass","crate_version":"1","pass_layer":"l4","fail_kind":{"kind":"none"},
        "compiler_build_id":"old","blaze_binary_digest":"same","execution_profile":"full","loc":1000,
        "elapsed_ms":400,"peak_rss_kb":20000,"fuel_used":0,"fuel_exhausted":false,
        "first_error":"","signature":"ok"
    }"#)?;
    pass.promotion_outcome = Some(PromotionOutcome::PassedAll);
    verify(LedgerEntry::from_json_line(&pass.to_json_line())? == pass, "ledger round trip")?;
    let fail = LedgerEntry {
        crate_name: "large".to_owned(),
        pass_layer: PassLayer::L3Codegen,
        test_passed: false,
        first_fail_layer: Some(target),
        fail_kind: FailKind::TestFail { message_template: "assertion failed".to_owned() },
        cluster_id: Some("bug".to_owned()),
        compiler_layer: CompilerLayer::L6TestFail,
        promotion_outcome: Some(PromotionOutcome::TestFail),
        ..pass.clone()
    };
    let small = LedgerEntry { crate_name: "small".to_owned(), loc: 25, ..fail.clone() };
    let blocked = LedgerEntry {
        crate_name: "blocked".to_owned(),
        blocked_by: Some(small.id()),
        fail_kind: FailKind::BlockedBy { root_crate: small.id() },
        loc: 1,
        ..fail.clone()
    };
    let previous: BTreeMap<_, _> = [pass.clone(), blocked.clone(), fail.clone(), small.clone()]
        .into_iter().map(|entry| (entry.id(), entry)).collect();
    let ids: Vec<_> = previous.keys().cloned().collect();
    let sizes = BTreeMap::from([(PathBuf::from("a.rs"), 50), (PathBuf::from("b.rs"), 10)]);
    let profiles = |profile: &str| BTreeMap::from([(pass.id(), profile.to_owned())]);
    let same = plan_smart_rerun(&ids, &previous, "same", &profiles("full"), target, &sizes);
    let changed = plan_smart_rerun(&ids, &previous, "changed", &profiles("full"), target, &sizes);
    let partial = plan_smart_rerun(&ids, &previous, "same", &profiles("partial"), target, &sizes);
    let mut frontier = super::ledger::CorpusLedger::new();
    frontier.upsert(pass.clone());
    let tmp = blaze_script::TempDir::new("corpus-history-").map_err(|e| e.to_string())?;
    let old = tmp.path().join("saved.rs");
    std::fs::write(&old, "fn main() {}").map_err(|e| e.to_string())?;
    frontier.upsert(LedgerEntry {
        repro_path: Some(old.to_string_lossy().into_owned()), ..fail.clone()
    });
    let current_dir = tmp.path().join("new");
    for (dir, expected) in [(tmp.path(), vec![old]), (current_dir.as_path(), Vec::new())] {
        let plan = frontier.plan_iteration(
            &ids, &IterationMode::Cluster("bug".to_owned()), "same", &profiles("full"),
            target, &DepGraph::new(), Some(dir),
        );
        verify(plan.repro_files == expected, "cluster replay respects the configured directory")?;
    }
    for (digest, profile, reuse) in [
        ("same", "full", true), ("changed", "full", false), ("same", "partial", false),
    ] {
        let plan = frontier.plan_iteration(
            &[pass.id()], &IterationMode::Frontier, digest, &profiles(profile), target, &DepGraph::new(), None,
        );
        verify(
            plan.skipped_passing.len() == usize::from(reuse) && plan.to_run.len() == usize::from(!reuse),
            "frontier requires matching binary and execution profile",
        )?;
        let cluster = frontier.plan_iteration(
            &[pass.id()], &IterationMode::Cluster("other".to_owned()), digest, &profiles(profile),
            target, &DepGraph::new(), None,
        );
        verify(
            cluster.skipped_passing.len() == usize::from(reuse)
                && cluster.skipped_out_of_cluster.len() == usize::from(!reuse),
            "cluster prerequisites require the same pass evidence as frontier",
        )?;
    }
    verify(
        same.skipped_passing == [pass.id()] && same.to_run.len() == 3
            && same.to_run.contains(&blocked.id()) && same.to_run.first() == Some(&small.id())
            && same.priority_inner_loop_crates == [small.id()]
            && same.repro_files == [PathBuf::from("b.rs"), PathBuf::from("a.rs")]
            && changed.skipped_passing.is_empty() && changed.to_run.len() == ids.len()
            && partial.skipped_passing.is_empty() && partial.to_run.len() == ids.len(),
        "rerun invalidation, saved repro sizes and cluster representatives",
    )?;
    let victim = LedgerEntry {
        crate_name: "victim".to_owned(), root_failing_crate: Some(small.id()), loc: 1, ..fail.clone()
    };
    let candidates = BTreeMap::from([(small.id(), small.clone()), (victim.id(), victim.clone())]);
    let mixed = plan_smart_rerun(&[victim.id(), small.id()], &candidates, "same", &profiles("full"), target, &sizes);
    let alone = plan_smart_rerun(&[victim.id()], &candidates, "same", &profiles("full"), target, &sizes);
    verify(
        mixed.priority_inner_loop_crates == [small.id()] && alone.priority_inner_loop_crates == [victim.id()],
        "prefer direct roots and retain a victim when no root is in scope",
    )?;
    let mut current = previous.clone();
    current.insert(pass.id(), LedgerEntry { crate_name: pass.crate_name.clone(), ..fail.clone() });
    current.insert(small.id(), LedgerEntry { crate_name: small.crate_name.clone(), ..pass.clone() });
    let report = RatchetReport::compare(&previous, &current);
    let md = super::driver::render_blast_radius_markdown(
        "fixture", target, &IterationMode::Frontier, ScheduleStats::default(), &[], 0, &report,
    ).map_err(|e| e.to_string())?;
    let fetch_only = super::driver::render_blast_radius_markdown(
        "fixture", target, &IterationMode::FullSweep,
        ScheduleStats { direct_failed: 1, ..ScheduleStats::default() }, &[], 0,
        &RatchetReport::default(),
    ).map_err(|e| e.to_string())?;
    verify(
        fetch_only.contains("infrastructure failures: 1") && !fetch_only.contains("Zero failures"),
        "unclustered preparation failures are reported",
    )?;
    let summary = report.summary("same", "fixture", &[]);
    let tab = render_ratchet_tab(&summary);
    verify(parse_blaze_tab(&tab)? == summary, "ratchet.tab round trip")?;
    let rendered = super::driver::render_blast_radius_json(
        "fixture", target, ScheduleStats::default(), &[], &current, &report, summary,
    );
    let document = json::parse(&rendered).map_err(|e| e.to_string())?;
    let fields = document.as_map().ok_or("expected DAG report object")?;
    verify(
        report.correctness_regressions.len() == 1 && report.newly_fixed == [small.id()]
            && fields.get("regressions") == Some(&report.regressions_json())
            && fields.get("ratchet") == Some(&report.summary("same", "fixture", &[]))
            && md.starts_with("## Regressions") && report.test_pass == 1 && report.eligible == 4,
        "correctness and ratchet report",
    )?;
    for (elapsed_ms, peak_rss_kb, count) in [(500, 25_000, 0), (501, 25_000, 1), (500, 25_001, 1)] {
        let row = LedgerEntry { elapsed_ms, peak_rss_kb, ..pass.clone() };
        let cur = BTreeMap::from([(row.id(), row)]);
        let perf = RatchetReport::compare(&previous, &cur);
        verify(perf.perf_rss_regressions.len() == count, "strict 25 percent threshold")?;
    }
    // At 30 KLOC, both 40 ms and 51 ms truncate to 1 ms/KLOC.
    let quiet = LedgerEntry { loc: 30_000, elapsed_ms: 40, peak_rss_kb: 4_000, ..pass.clone() };
    for (loc, elapsed_ms, peak_rss_kb, count) in [
        (30_000, 50, 5_000, 0), (30_000, 51, 5_000, 1), (30_000, 50, 5_100, 1),
        (60_000, 100, 10_000, 0), (60_000, 101, 10_000, 1), (60_000, 100, 10_001, 1),
    ] {
        let row = LedgerEntry { loc, elapsed_ms, peak_rss_kb, ..quiet.clone() };
        let perf = RatchetReport::compare(
            &BTreeMap::from([(quiet.id(), quiet.clone())]), &BTreeMap::from([(row.id(), row)]),
        );
        verify(perf.perf_rss_regressions.len() == count, "exact low-magnitude time and RSS ratios")?;
    }
    let compare = |before: &LedgerEntry, after: &LedgerEntry| RatchetReport::compare(
        &BTreeMap::from([(before.id(), before.clone())]),
        &BTreeMap::from([(after.id(), after.clone())]),
    );
    let checked = LedgerEntry {
        pass_layer: PassLayer::L2CheckTypeckBorrow,
        build_passed: false, test_passed: false, promotion_outcome: None,
        elapsed_ms: 10, peak_rss_kb: 500, ..pass.clone()
    };
    let tested = LedgerEntry { crate_name: pass.crate_name.clone(), ..fail.clone() };
    let build_failed = LedgerEntry {
        first_fail_layer: Some(PassLayer::L3Codegen),
        promotion_outcome: Some(PromotionOutcome::BuildFail),
        fail_kind: FailKind::CompileError { code: None, message_template: "link failed".to_owned() },
        ..checked.clone()
    };
    verify(
        !checked.dep_build_ok(target) && checked.dep_build_ok(PassLayer::L2CheckTypeckBorrow)
            && tested.dep_build_ok(target)
            && compare(&checked, &tested).correctness_regressions.is_empty()
            && compare(&tested, &checked).newly_fixed.is_empty()
            && compare(&checked, &pass).perf_rss_regressions.is_empty()
            && compare(&pass, &checked).correctness_regressions.is_empty()
            && compare(&build_failed, &tested).newly_fixed == [pass.id()]
            && compare(&tested, &build_failed).correctness_regressions.len() == 1,
        "only compare attempted stages and count fixes even when the next stage fails",
    )?;
    let result = CrateResult {
        fail_kind: None,
        stages: None,
        checkpoint: None,
        name: pass.crate_name.clone(), version: pass.crate_version.clone(),
        status: Status::Ok, exit_code: 0, wall_ms: 600, warm_ms: None,
        rss_bytes: 20_000 * 1024, first_error: String::new(), signature: "ok".to_owned(),
    };
    let promoted = parse_cli_flags(&[
        "--promote", "--mode", "unpack", "--max-ms-per-kloc", "500", "--min-anomaly-ms", "0",
    ].map(str::to_owned))?;
    let metrics = RunMetrics {
        loc: pass.loc, stage: Some(PromotionStage::L3Test), completed: Some(target),
        outcome: Some(PromotionOutcome::PassedAll), ..RunMetrics::default()
    };
    let slow = build_ledger_entry(&result, &metrics, &promoted, "fixture");
    let mut syntax = CrateResult {
        status: Status::CompileErr,
        exit_code: 1,
        first_error: "error: unexpected closing delimiter".to_owned(),
        ..result.clone()
    };
    let test_failure = build_ledger_entry(
        &syntax,
        &RunMetrics {
            stage: Some(PromotionStage::L3Test),
            completed: Some(PassLayer::L3Codegen),
            diagnostics: syntax.first_error.clone(),
            ..RunMetrics::default()
        },
        &promoted, "fixture",
    );
    syntax.stages = Some(test_failure.stages());
    let restored = CrateResult::from_json_line(&syntax.to_json_line())?;
    let history = super::ratchet::flat_entries(&[restored], Kind::Check);
    verify(
        history.get(&pass.id()).is_some_and(|entry| {
            entry.stages() == test_failure.stages() && entry.first_fail_layer == Some(target)
                && entry.check_passed && entry.build_passed && !entry.test_passed
                && compare(entry, &checked).newly_fixed.is_empty()
                && compare(entry, &pass).newly_fixed == [pass.id()]
        }),
        "a reloaded test-only parse failure requires a passing test to count as fixed",
    )?;
    let exhausted = build_ledger_entry(
        &CrateResult {
            status: Status::CompileErr, exit_code: 1, first_error: "out of fuel".to_owned(),
            signature: "fuel exhausted".to_owned(), ..result.clone()
        },
        &RunMetrics {
            stage: Some(PromotionStage::L3Test), completed: Some(PassLayer::L3Codegen),
            loc: pass.loc, diagnostics: "out of fuel".to_owned(), ..RunMetrics::default()
        },
        &promoted, "fixture",
    );
    verify(
        matches!(exhausted.fail_kind, FailKind::PerfAnomaly { fuel_exhausted: true, .. })
            && exhausted.build_passed && !exhausted.test_passed,
        "exited test-stage fuel exhaustion retains its anomaly classification",
    )?;
    let anomaly = compare(
        &LedgerEntry { execution_profile: slow.execution_profile.clone(), ..pass.clone() },
        &slow,
    );
    verify(
        matches!(slow.fail_kind, FailKind::PerfAnomaly { ms_per_kloc: 600, .. })
            && slow.first_fail_layer.is_none() && slow.cluster_id.is_some()
            && slow.pass_layer == target && slow.check_passed && slow.build_passed && slow.test_passed
            && slow.dep_build_ok(target) && anomaly.passed == 1 && anomaly.test_pass == 1
            && anomaly.correctness_regressions.is_empty() && anomaly.perf_rss_regressions.len() == 1,
        "resource regressions preserve successful test outcomes",
    )?;
    let wrapper = parse_cli_flags(
        &["--mode", "wrapper", "--promote", "--target-layer", "l4"].map(str::to_owned),
    )?;
    let wrapped = build_ledger_entry(
        &result, &RunMetrics { loc: pass.loc, ..RunMetrics::default() }, &wrapper, "fixture",
    );
    verify(
        effective_target_layer(&wrapper) == PassLayer::L3Codegen
            && wrapped.pass_layer == PassLayer::L3Codegen
            && wrapped.check_passed && wrapped.build_passed && !wrapped.test_passed,
        "wrapper promotion stops at build even with an explicit test target",
    )?;
    let example = DirectFailure {
        blocked_dependents: false,
        crate_id: small.id(), fail_layer: target, fail_kind: fail.fail_kind,
        cluster_id: "bug".to_owned(), signature: "assertion\nfailed".to_owned(),
        elapsed_ms: 10, loc: small.loc, compiler_layer: small.compiler_layer,
        suspected_compiler_crate: "blaze-runtime".to_owned(), root_failing_crate: None,
    };
    let clusters = rank_clusters(
        &BTreeMap::from([(small.id(), example)]), &BTreeMap::new(),
        &BTreeMap::from([("bug".to_owned(), "b.rs".to_owned())]),
    );
    let queue = json::parse(&render_fix_queue(&clusters)).map_err(|e| e.to_string())?;
    let [cluster] = clusters.as_slice() else { return Err("expected one cluster".to_owned()) };
    let summary = report.summary("123", "fixture \"quoted\" \\ path", &clusters);
    verify(
        parse_blaze_tab(&render_ratchet_tab(&summary))? == summary,
        "ratchet.tab round trip with top clusters and escaped metadata",
    )?;
    verify(
        parse_blaze_tab("[[a b]; [one]]").is_err() && parse_blaze_tab("{a: [one}").is_err(),
        "reject malformed row and map",
    )?;
    let tab = parse_blaze_tab(&render_clusters_tab(&clusters))?;
    let Some([row]) = tab.as_list() else { return Err("expected one clusters.tab row".to_owned()) };
    let fields = row.as_map().ok_or("expected clusters.tab fields")?;
    let verify_cmd = "blaze test b.rs --lib --fail-fast -- --skip network --skip online --skip internet";
    verify(
        queue.as_list().and_then(|rows| rows.first()).and_then(|v| v.as_map())
            .and_then(|obj| obj.get("verify_cmd")).and_then(|v| v.as_str()) == Some(verify_cmd)
            && fields.len() == 12
            && fields.get("verify_cmd").and_then(|v| v.as_str()) == Some(verify_cmd)
            && fields.get("signature").and_then(|v| v.as_str()) == Some(cluster.signature.as_str())
            && fields.get("smallest_crate").and_then(|v| v.as_str()) == Some(cluster.smallest_crate.as_str())
            && fields.get("rank").and_then(|v| v.as_u64()) == Some(1),
        "JSON fix queue and clusters.tab round trip",
    )
}
