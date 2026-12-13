//! Unit and deterministic simulation tests for `blaze build`.

use core::fmt;
use core::num::NonZeroU32;
use core::sync::atomic::{AtomicUsize, Ordering};
use core::time::Duration;

use blaze_cas::Key as CasKey;
use blaze_cas::plain::{GRACE_NS, LEASE_NS, Liveness, Namespace, Settings as StoreSettings};
use blaze_code::datum::{Datum, DatumView, OWN_DATUM, Place as DatumPlace};
use blaze_code::record::{
    PositionField, PositionPart, PositionRow, Space, Symbol as CodeSymbol, Target,
};
use blaze_core::FileName;
use blaze_core::sim::{Faults, Sim};
use blaze_export::{
    DataPlace, DataWord, Entry, ExportLinkTimes, Panic, Platform, RecordDeclare,
    RecordDeclaredKind, RecordDeclares, RecordFunction, RecordsProgramIn, Tier, TierEmitted,
    TierReloc, TierRelocKind, declare_record, encode_record, read_record, seal_record,
    seal_x86_64_record,
};
use blaze_ids::ContentId;
use blaze_keyed::kind::ReservedTag;
use blaze_ladder::body_ids::{LIR_STUB_MAGIC, RowKind};
use blaze_ladder::code_records::{CodeKey, entry_of};
use blaze_ladder::run::make_one::export_lto::{ExportLtoRunner, ExportLtoTimes};
use blaze_lir::{
    BlockKind, Flags, Op, Ty, View,
    body::{Bodies, BodyId, Target as LirTarget},
    builder::{Builder, Full, Param, Variadic},
    func::{Conv, RefId, RefKind},
    inline::{InlinePolicy, NoWeights},
    lto::{ModuleBody, lto_optimize_module, lto_optimize_module_par},
    verify,
};
use blaze_own::{Alloc, Erased, SharedAlloc, String, Vec};
use blaze_typeck::ItemKey;
use bstd::fs::{Content, Durable};
use bstd::io::Io;
use bstd::mem::Frame;
use bstd::path::Path;

use blaze_cli_store_ops::code_store::HomeCodeStore;
use crate::phases::Phases;
use crate::store::plain_place::{Facts, after_answer, config, open, test_cx};
use crate::{CliError, run_package};

use super::{
    BuildMode, ExportCliError, ExportPhaseTimes, TargetTriple, check_export_flags, check_for_start,
    export_program, format_build_phases_line, format_link_phases_line, format_lto_phases_line,
    select_build_mode,
};
use super::assemble::{
    AssemblePayload, AssembleRowInput, AssembledRecord, code_touches_tls, datum_to_export,
    datum_to_export_shared, emit_tls_specials_if_row_present, lpt_assemble_dispatch_order,
    materialize_positionless, materialize_positionless_shared,
};
use super::jit::{JitRootBudget, JitRootsCommitted, plan_jit_build_pgo_warmup};
use super::link::{
    self, CliExportRunner, DeltaLinkReport, DeltaSkipNote, IncrementalPatchAttempt, OutputTarget,
    SLOTS_SIDECAR_SUFFIX, link_export_program, parse_output_target, read_existing_output_file,
    select_incremental_layout, try_incremental_patch_link, write_executable, write_export_outputs,
    write_export_outputs_slices_send,
};
use super::lto::{
    CliLtoRunner, collect_lto_worker_parts, is_positionless_opt_record, lto_batch_size,
    persist_public_toolchain_opt_record, select_export_tier_policy, steal_next_batch,
    steal_next_lpt_batch,
};
use super::walk::{EXPORT_PUT_FLUSH_BATCH, attribute_parallel_verify_ns, make_unbuilt_stub_record};
use super::walk_cache::{
    DeferredVerifyMaker, ExportPutFlusher, JIT_BUILD_SHAPE, LirKeyCtx, LirOnlyCodeStore,
    WalkEdgeRecorder, build_program_shape, build_program_shape_for_target, export_lto_machine,
    keep_export_roots, lir_stub_ptr_key, walk_edge_cache_ptr_key, walk_edge_cache_rec_key,
};

#[derive(Clone, Copy)]
enum TestIgnore {
    UnexpectedResult,
}

impl bstd::error::Why for TestIgnore {
    fn id(self) -> &'static str {
        "test-panic: unexpected result reported at the assertion site"
    }
}

#[track_caller]
fn must_ok<#[blaze::linear] T, #[blaze::linear] E: fmt::Debug>(
    #[blaze::consumes] result: Result<T, E>,
    context: &str,
) -> T {
    match result {
        Ok(value) => value,
        Err(error) => {
            let message = std::format!("{context}: {error:?}");
            bstd::error::ignored(error, TestIgnore::UnexpectedResult);
            panic!("{message}");
        }
    }
}

#[track_caller]
fn must_err<#[blaze::linear] T: fmt::Debug, #[blaze::linear] E>(
    #[blaze::consumes] result: Result<T, E>,
    context: &str,
) -> E {
    match result {
        Err(error) => error,
        Ok(value) => {
            let message = std::format!("{context}: {value:?}");
            bstd::error::ignored(value, TestIgnore::UnexpectedResult);
            panic!("{message}");
        }
    }
}

#[track_caller]
fn must_some<#[blaze::linear] T>(value: Option<T>, context: &str) -> T {
    match value {
        Some(value) => value,
        None => panic!("{context}"),
    }
}

#[track_caller]
fn usage_message<T>(result: Result<T, CliError>) -> &'static str {
    let error = bstd::test::expect_err(result);
    match error {
        CliError::Usage(message) => message,
        CliError::CpuSlots(_)
        | CliError::UsageText(_)
        | CliError::NoSuchCommand { .. }
        | CliError::Missing(_)
        | CliError::EnvName(_)
        | CliError::EnvNotAllowed(_)
        | CliError::Path(_)
        | CliError::Fs(_)
        | CliError::Out(_)
        | CliError::Changed { .. }
        | CliError::MacroFiles(_)
        | CliError::Leaves(_)
        | CliError::Text { .. }
        | CliError::FetchStalled { .. }
        | CliError::FactShim { .. }
        | CliError::Sdk(_)
        | CliError::Program(_)
        | CliError::Ran { .. }
        | CliError::OwnProcess(_)
        | CliError::RunPackage(_)
        | CliError::HostGrant(_)
        | CliError::GrantSpec(_)
        | CliError::Prebuilt(_)
        | CliError::CapSandbox(_)
        | CliError::PgoProfile(_)
        | CliError::Profile(_)
        | CliError::RemoteCas(_)
        | CliError::RemoteCheckout(_)
        | CliError::Remote(_)
        | CliError::Store(_)
        | CliError::RecordEncode(_)
        | CliError::NotRun(_)
        | CliError::BuildId(_)
        | CliError::Pool(_)
        | CliError::EngineCheck(_)
        | CliError::ProcAnswers(_)
        | CliError::Clean(_)
        | CliError::Gc(_)
        | CliError::JournalHelper(_)
        | CliError::Input { .. }
        | CliError::CrateInput { .. }
        | CliError::Shelf(_)
        | CliError::Toolchain(_)
        | CliError::Panicked { .. }
        | CliError::Draw(_)
        | CliError::Lints(_)
        | CliError::RunNames(_)
        | CliError::Test(_)
        | CliError::TestArgs
        | CliError::TestPool(_)
        | CliError::RunLine(_)
        | CliError::Peer(_)
        | CliError::SelfShelf(_)
        | CliError::Sysroot(_)
        | CliError::Start(_)
        | CliError::Export(_)
        | CliError::PackagePicker(_)
        | CliError::ClangShelf(_)
        | CliError::Interrupted(_)
        | CliError::Signals(_) => panic!("expected Usage error, got {error:?}"),
    }
}

#[test]
fn select_build_mode_defaults_to_jit_accepts_aot_experimental_and_refuses_conflicts() {
    let host = must_some(TargetTriple::host(), "supported host target");
    assert_eq!(must_ok(select_build_mode(host, false, false, false), "default"), BuildMode::JitOnCall);
    assert_eq!(must_ok(select_build_mode(host, true, false, false), "--jit"), BuildMode::JitOnCall);
    assert_eq!(must_ok(select_build_mode(host, false, true, false), "--aot-experimental"), BuildMode::StandaloneAot);
    assert_eq!(must_ok(select_build_mode(host, false, true, true), "--aot-experimental --release"), BuildMode::StandaloneAot);
    let msg = usage_message(select_build_mode(host, true, true, false));
    assert!(msg.contains("not both"), "got {msg:?}");
    let msg = usage_message(select_build_mode(host, false, false, true));
    assert!(msg.contains("--release") && msg.contains("--aot-experimental"), "got {msg:?}");

    // Cross-target builds default to StandaloneAot and loudly refuse `--jit`.
    let cross = if host == TargetTriple::Aarch64AppleDarwin {
        TargetTriple::Aarch64UnknownLinuxGnu
    } else {
        TargetTriple::Aarch64AppleDarwin
    };
    assert!(!cross.is_host());
    assert_eq!(must_ok(select_build_mode(cross, false, false, false), "cross default"), BuildMode::StandaloneAot);
    assert_eq!(must_ok(select_build_mode(cross, false, true, false), "cross --aot-experimental"), BuildMode::StandaloneAot);
    let msg = usage_message(select_build_mode(cross, true, false, false));
    assert!(msg.contains("--jit") && msg.contains("cross-compile"), "got {msg:?}");
}

#[test]
fn windows_arm64_defaults_to_standalone_and_diagnoses_launcher_modes() {
    let target = TargetTriple::Aarch64PcWindowsMsvc;
    assert_eq!(select_build_mode(target, false, false, false).expect("default"), BuildMode::StandaloneAot);
    assert_eq!(select_build_mode(target, false, true, false).expect("standalone"), BuildMode::StandaloneAot);
    match bstd::test::expect_err(select_build_mode(target, true, false, false)) {
        CliError::Usage(msg) => assert!(msg.contains("--jit"), "got {msg:?}"),
        other => panic!("expected Usage error, got {other:?}"),
    }
    let flags = crate::Flags { active_target: Some(target), compile_all: true, ..crate::Flags::empty() };
    match bstd::test::expect_err(check_export_flags(&flags)) {
        CliError::Usage(msg) => assert!(msg.contains("--compile-all"), "got {msg:?}"),
        other => panic!("expected Usage error, got {other:?}"),
    }
}

#[test]
fn executable_suffix_follows_target_and_preserves_explicit_paths() {
    let frame = Frame::with_reserve(1 << 16, bstd::mem::Tag::Other).expect("frame");
    let windows = TargetTriple::Aarch64PcWindowsMsvc;
    let linux = TargetTriple::Aarch64UnknownLinuxGnu;
    let mut flags = crate::Flags::empty();
    assert_eq!(output_path_in(&flags, windows, "app", &frame), Some("app.exe"));
    assert_eq!(output_path_in(&flags, linux, "app", &frame), None);
    flags.output = Some("custom.bin");
    assert_eq!(output_path_in(&flags, windows, "app", &frame), Some("custom.bin"));
    flags.output = None;
    #[cfg(windows)]
    {
        flags.out_dir = Some(r"D:\dist\");
        assert_eq!(output_path_in(&flags, windows, "app", &frame), Some(r"D:\dist/app.exe"));
    }
    flags.out_dir = Some("dist/");
    assert_eq!(output_path_in(&flags, windows, "app", &frame), Some("dist/app.exe"));
    assert_eq!(output_path_in(&flags, windows, "app.EXE", &frame), Some("dist/app.EXE"));
    assert!(flags.targets.push(linux).is_ok());
    assert!(flags.targets.push(windows).is_ok());
    assert_eq!(output_path_in(&flags, windows, "app", &frame), Some("dist/aarch64-pc-windows-msvc/app.exe"));
    assert_eq!(output_path_in(&flags, linux, "app", &frame), Some("dist/aarch64-unknown-linux-gnu/app"));
    flags.compile_all = true;
    match bstd::test::expect_err(check_export_flags(&flags)) {
        CliError::Usage(msg) => assert!(msg.contains("--compile-all") && msg.contains("Windows ARM64"), "got {msg:?}"),
        other => panic!("expected Usage error, got {other:?}"),
    }
}

#[test]
fn select_incremental_layout_keeps_release_compact_and_enables_padded_for_dev_or_opt_in() {
    assert_eq!(
        link::select_incremental_layout(false, false),
        blaze_export::IncrementalLayoutConfig::PADDED,
        "non-release local AOT dev builds must enable padded-slot incremental linking by default"
    );
    assert_eq!(
        link::select_incremental_layout(true, false),
        blaze_export::IncrementalLayoutConfig::COMPACT,
        "shipped --release builds must use compact 0.0% overhead layout by default"
    );
    assert_eq!(
        link::select_incremental_layout(true, true),
        blaze_export::IncrementalLayoutConfig::PADDED,
        "--release --incremental-link must opt into padded-slot incremental linking"
    );
    assert_eq!(
        link::select_incremental_layout(false, true),
        blaze_export::IncrementalLayoutConfig::PADDED,
    );
}

#[test]
fn parse_build_target_and_shape_separate_all_five_targets() {
    for target in TargetTriple::ALL {
        let parsed = must_ok(TargetTriple::resolve(Some(target.as_str())), "parse target");
        assert!(parsed == target);
    }
    let message = usage_message(TargetTriple::resolve(Some("unknown-target-triple")));
    assert!(message.starts_with("unsupported `--target` triple"));

    let picked = run_package::Program {
        package: "demo",
        bin: "app",
        manifest: "Cargo.toml",
        root: "src/main.rs",
        edition: "2024",
    };
    let ws = Some(blaze_ids::ContentId::of("test ws", b"ws"));
    let crate_key = blaze_id::CrateItemKey(blaze_ids::ContentId::of("test crate", b"app"));
    let shapes = TargetTriple::ALL.map(|target| build_program_shape_for_target(&picked, ws, crate_key, target));
    for i in 0..shapes.len() {
        for j in (i + 1)..shapes.len() {
            assert_ne!(
                shapes[i],
                shapes[j],
                "build shapes for {} and {} must not collide",
                TargetTriple::ALL[i].as_str(),
                TargetTriple::ALL[j].as_str(),
            );
        }
    }
    if let Some(host) = TargetTriple::host() {
        assert_eq!(
            build_program_shape_for_target(&picked, ws, crate_key, host),
            build_program_shape(&picked, ws, crate_key),
            "host target shape must match build_program_shape for PGO reuse",
        );
    }
}

#[test]
fn check_export_flags_rejects_opt_all_without_aot_experimental_and_accepts_with_it() {
    let default_opt_all = crate::Flags { opt_all: true, ..crate::Flags::empty() };
    let msg = usage_message(check_export_flags(&default_opt_all));
    assert_eq!(msg, "--opt-all requires --aot-experimental");
    let jit_opt_all = crate::Flags { jit: true, opt_all: true, ..crate::Flags::empty() };
    let msg = usage_message(check_export_flags(&jit_opt_all));
    assert_eq!(msg, "--opt-all requires --aot-experimental");
    let compile_all_opt_all = crate::Flags { compile_all: true, opt_all: true, ..crate::Flags::empty() };
    let msg = usage_message(check_export_flags(&compile_all_opt_all));
    assert_eq!(msg, "--opt-all requires --aot-experimental");
    let aot_opt_all = crate::Flags { aot_experimental: true, opt_all: true, ..crate::Flags::empty() };
    bstd::test::expect_ok(check_export_flags(&aot_opt_all));
}

#[test]
fn select_export_tier_policy_optimizes_all_when_no_pgo_and_gates_when_pgo_present() {
    use blaze_ladder::run::make_one::export_lto::{AotTierPolicy, NoPgoBehavior};

    // Unprofiled `--aot-experimental` (no PGO, no `--opt-all`) defaults to `StaticLoopsOnly`
    // (heavy `Opt` for loop-bearing / `#[inline(always)]` functions, `EmitProfile::Fast` for
    // loop-free cold functions); explicit `--opt-all` always resolves to `OptAll`.
    bstd::test::assert_eq!(
        select_export_tier_policy(false, false, false),
        AotTierPolicy::PgoGated {
            min_pgo_weight: 100,
            promote_unprofiled_loops: true,
            without_pgo: NoPgoBehavior::StaticLoopsOnly,
        }
    );
    bstd::test::assert_eq!(
        select_export_tier_policy(false, true, false),
        AotTierPolicy::PgoGated {
            min_pgo_weight: 100,
            promote_unprofiled_loops: false,
            without_pgo: NoPgoBehavior::FastOnly,
        }
    );
    bstd::test::assert_eq!(select_export_tier_policy(true, false, false), AotTierPolicy::OptAll);
    bstd::test::assert_eq!(select_export_tier_policy(true, false, true), AotTierPolicy::OptAll);

    // When a persisted `BPG1` PGO profile IS loaded without `--opt-all`, PGO-gated tiering stays active.
    bstd::test::assert_eq!(
        select_export_tier_policy(false, false, true),
        AotTierPolicy::PgoGated {
            min_pgo_weight: 100,
            promote_unprofiled_loops: true,
            without_pgo: NoPgoBehavior::StaticLoopsOnly,
        }
    );
}

#[test]
fn check_export_flags_accepts_compile_all_for_jit_and_rejects_with_aot_experimental() {
    let active_target = Some(TargetTriple::Aarch64UnknownLinuxGnu);
    let default_compile_all = crate::Flags { active_target, compile_all: true, ..crate::Flags::empty() };
    bstd::test::expect_ok(check_export_flags(&default_compile_all));
    let jit_compile_all = crate::Flags { active_target, jit: true, compile_all: true, ..crate::Flags::empty() };
    bstd::test::expect_ok(check_export_flags(&jit_compile_all));
    let aot_compile_all = crate::Flags { aot_experimental: true, compile_all: true, ..crate::Flags::empty() };
    let msg = usage_message(check_export_flags(&aot_compile_all));
    assert!(msg.contains("--compile-all") && msg.contains("--aot-experimental"), "got {msg:?}");

    let err = ExportCliError::UnbuiltStubs { count: 3 };
    let frame = must_ok(Frame::with_reserve(1 << 16, bstd::mem::Tag::Other), "frame");
    let rendered = blaze_own::text::format(&frame, core::format_args!("{err}"));
    assert_eq!(rendered.as_str(), "blaze build: refused 3 unbuilt stub(s)");
}

#[test]
fn plan_jit_build_pgo_warmup_selects_hot_symbols_and_refuses_corrupt_bpg1() {
    let alloc = blaze_own::testing::heap().alloc();
    let cold_sym = [0x11; 32];
    let hot_a = [0xAA; 32];
    let hot_b = [0xBB; 32];

    // Cold-only profile (10 calls -> weight 10 < PGO_OPT_PROMOTE_THRESHOLD = 400): empty warmup plan.
    let cold_bpg1 = must_ok(crate::pgo_store::merge_jit_call_counts(None, &[(cold_sym, 10)], &[], alloc), "encode cold BPG1");
    let cold_plan = must_ok(plan_jit_build_pgo_warmup(cold_bpg1.as_slice(), alloc), "plan cold");
    assert!(cold_plan.is_empty(), "cold-only BPG1 should not trigger build pre-warm");

    // Profile with hot symbols (weight 1000 >= 400): deterministic (weight DESC, symbol ASC) plan.
    let hot_bpg1 = must_ok(crate::pgo_store::merge_jit_call_counts(None, &[(cold_sym, 10), (hot_b, 64), (hot_a, 64)], &[hot_b, hot_a], alloc), "encode hot BPG1");
    let hot_plan = must_ok(plan_jit_build_pgo_warmup(hot_bpg1.as_slice(), alloc), "plan hot");
    assert_eq!(hot_plan.len(), 2);
    assert_eq!(hot_plan[0].symbol, hot_a);
    assert!(hot_plan[0].want_opt);
    assert_eq!(hot_plan[1].symbol, hot_b);
    assert!(hot_plan[1].want_opt);

    // Corrupt BPG1 bytes must be refused cleanly (Rule 3).
    let truncated = &hot_bpg1.as_slice()[..hot_bpg1.len().saturating_sub(1)];
    let error = bstd::test::expect_err(plan_jit_build_pgo_warmup(truncated, alloc));
    use crate::pgo_store::PgoStoreError;
    match error {
        PgoStoreError::Decode(_) => {}
        PgoStoreError::Store(_)
        | PgoStoreError::Bpg2(_)
        | PgoStoreError::Portable(_)
        | PgoStoreError::Fs(_) => panic!("expected Decode error, got {error:?}"),
    }
}

#[test]
fn parse_output_target_handles_relative_and_absolute_paths() {
    assert_eq!(parse_output_target("hello"), Ok(OutputTarget::Relative("hello")));
    assert_eq!(parse_output_target("./hello"), Ok(OutputTarget::Relative("hello")));
    assert_eq!(parse_output_target("././out/hello"), Ok(OutputTarget::Relative("out/hello")));
    assert_eq!(
        parse_output_target("/tmp/hello"),
        Ok(OutputTarget::Absolute { parent: "/", dir: "tmp", file: "hello" })
    );
    assert_eq!(
        parse_output_target("/tmp/blaze-out/mybin"),
        Ok(OutputTarget::Absolute { parent: "/tmp", dir: "blaze-out", file: "mybin" })
    );
    assert!(parse_output_target("").is_err());
    assert!(parse_output_target("dir/").is_err());
    assert!(parse_output_target("/").is_err());
    assert!(parse_output_target("/mybin").is_err());
}

fn position_record(alloc: Alloc<'_>, item: u128, site: u32) -> blaze_tier::record::RecordBytes<'_> {
    let mut rec = TierEmitted::new_in(alloc);
    with alloc = alloc {
        rec.code.extend_from_slice(&0xD65F_03C0u32.to_le_bytes()); // ret
        rec.relro.extend_from_slice(&[0u8; 8]);
        for (at, field) in [(0, PositionField::Line), (4, PositionField::Col)] {
            rec.position_slots.push(PositionRow { part: PositionPart::Relro, at, field, item, site });
        }
    }
    encode_record(&must_ok(seal_record(rec), "seal position record"), alloc)
}

#[test]
fn windows_output_paths_keep_the_drive_root_and_reject_invalid_leaves() {
    assert_eq!(
        parse_output_target("D:/dir/name.exe"),
        Ok(OutputTarget::Absolute { parent: "D:/", dir: "dir", file: "name.exe" })
    );
    assert_eq!(
        parse_output_target(r"d:\dir\name.exe"),
        Ok(OutputTarget::Absolute { parent: "d:\\", dir: "dir", file: "name.exe" })
    );
    assert_eq!(
        parse_output_target(r"D:\build\dist/arm64\app.exe.blaze-slots"),
        Ok(OutputTarget::Absolute { parent: r"D:\build\dist", dir: "arm64", file: "app.exe.blaze-slots" })
    );
    for path in [r"D:\", r"D:\app.exe", "D:/app.exe", r"D:\dir\", r"D:\dir\.", r"D:\..\app.exe"] {
        assert!(parse_output_target(path).is_err(), "{path}");
    }
}

#[test]
fn windows_output_uses_the_same_directory_for_both_separators() {
    use bstd::io::{Limits, SimWorld};

    let heap = blaze_own::testing::heap();
    let io = Io::simulated(SimWorld::new(304, Limits::USUAL));
    let fs = io.fs().expect("sim fs");
    io.with_test_workers(core::num::NonZeroU32::new(1).expect("one worker"), |cx| {
        let frame = Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("frame");
        let path = r"D:\dir\name.exe";
        ensure_output_parent_dir(cx, &fs, path, heap).expect("create output directory");
        write_executable(cx, &fs, path, b"PE bytes", heap).expect("publish executable");
        let bytes = read_existing_output_file(cx, &fs, "D:/dir/name.exe", &frame, "exe", heap)
            .expect("read executable").expect("present");
        assert_eq!(bytes.as_slice(), b"PE bytes");
    });
}

#[test]
fn materialize_positionless_patches_line_and_column_slots() {
    let frame = must_ok(Frame::with_reserve(1 << 20, bstd::mem::Tag::Other), "frame");
    let erased = Erased::new(&frame);
    let bump = erased.bump();
    let alloc = bump.alloc();
    let heap = blaze_own::testing::heap();

    let encoded = position_record(alloc, 0x1234, 10);
    let raw_view = must_ok(read_record(encoded.as_slice()), "read");
    assert_eq!(raw_view.position_slots(), 2);

    let mut calls = 0usize;
    let sym = CodeSymbol::of_name("test_pos");
    let materialized = must_ok(materialize_positionless(
        sym,
        encoded.as_slice(),
        "test code record",
        |item, site| -> Result<(u32, u32), &'static str> {
            calls += 1;
            assert_eq!(item, ItemKey(0x1234));
            assert_eq!(site, 10);
            Ok((42, 7))
        },
        &frame,
        bump,
        heap,
    ), "materialize");

    assert_eq!(calls, 1, "adjacent position rows at the same site reuse the lookup");
    assert_eq!(materialized.position_slots(), 0);
    assert_eq!(&materialized.relro()[0..4], &42u32.to_le_bytes());
    assert_eq!(&materialized.relro()[4..8], &7u32.to_le_bytes());

    // Native `bzcode10` record with position slots also patches and strips slots cleanly.
    let enc10 = position_record(alloc, 0x5678, 30);
    let mut calls10 = 0usize;
    let mat10 = must_ok(materialize_positionless(
        sym,
        enc10.as_slice(),
        "test bzcode10 record",
        |item, site| -> Result<(u32, u32), &'static str> {
            calls10 += 1;
            assert_eq!(item, ItemKey(0x5678));
            assert_eq!(site, 30);
            Ok((88, 9))
        },
        &frame,
        bump,
        heap,
    ), "materialize bzcode10");
    assert_eq!(calls10, 1);
    assert_eq!(mat10.position_slots(), 0);
    assert_eq!(&mat10.relro()[0..4], &88u32.to_le_bytes());
    assert_eq!(&mat10.relro()[4..8], &9u32.to_le_bytes());
}

fn writable_datum(alloc: Alloc<'_>, fill: u8, func_target: Target) -> crate::guarded::Scratch<'_, u8> {
    let mut d = Datum::new_in(DatumPlace::Writable, 3, alloc);
    with alloc = alloc {
        d.bytes.extend_from_slice(&[fill; 16]);
        let idx = d.target(func_target);
        d.words.push(blaze_code::record::Word { at: 0, target: OWN_DATUM, addend: 8 });
        d.words.push(blaze_code::record::Word { at: 8, target: idx, addend: 0 });
    }
    let mut bytes = with alloc = alloc { crate::guarded::Scratch::new() };
    must_ok(d.seal(), "seal datum").encode(&mut (&mut *bytes, alloc));
    bytes
}

#[test]
fn datum_to_export_converts_words_and_places() {
    let frame = must_ok(Frame::with_reserve(1 << 20, bstd::mem::Tag::Other), "frame");
    let erased = Erased::new(&frame);
    let bump = erased.bump();
    let alloc = bump.alloc();
    let heap = blaze_own::testing::heap();

    let func_target = Target { space: Space::Func, symbol: CodeSymbol::of_name("f") };
    let bytes = writable_datum(alloc, 0, func_target);
    let view = must_ok(DatumView::read(bytes.as_slice()), "read");

    let target = Target { space: Space::Static, symbol: CodeSymbol::of_name("S") };
    let exported = must_ok(datum_to_export(target, &view, bump, heap), "convert");
    assert_eq!(exported.target, target);
    assert_eq!(exported.align, 8);
    assert_eq!(exported.place, DataPlace::Writable);
    assert_eq!(exported.words.len(), 2);
    assert_eq!(exported.words[0], DataWord { at: 0, target: None, addend: 8 });
    assert_eq!(exported.words[1], DataWord { at: 8, target: Some(func_target), addend: 0 });
}

struct TestBuildDeclares;

impl RecordDeclares for TestBuildDeclares {
    fn declared(&self, t: Target) -> Option<RecordDeclare<'_>> {
        match t.space {
            Space::Func => Some(RecordDeclare { kind: RecordDeclaredKind::Instance, item: 1, name: b"fn" }),
            Space::Static => Some(RecordDeclare { kind: RecordDeclaredKind::Static, item: 1, name: &[] }),
            Space::Vtable => Some(RecordDeclare { kind: RecordDeclaredKind::Vtable, item: 1, name: b"vt" }),
            Space::Tls => Some(RecordDeclare { kind: RecordDeclaredKind::ThreadLocal, item: 1, name: &[] }),
            Space::Outside | Space::WeakOutside => None,
        }
    }
}

#[test]
fn code_touches_tls_detects_space_tls_and_getter() {
    let frame = must_ok(Frame::with_reserve(1 << 20, bstd::mem::Tag::Other), "frame");
    let erased = Erased::new(&frame);
    let alloc = erased.handle();
    let getter = CodeSymbol::of_name("tls_getter");
    let desc = CodeSymbol::of_name("tls_desc");

    let mut plain = TierEmitted::new_in(alloc);
    with alloc = alloc { plain.code.extend_from_slice(&0xD65F_03C0u32.to_le_bytes()); }
    let plain_bytes = encode_record(&must_ok(seal_record(plain), "seal"), alloc);
    let plain_view = must_ok(read_record(plain_bytes.as_slice()), "read");
    assert!(!code_touches_tls(&plain_view, getter, desc));

    let mut with_tls = TierEmitted::new_in(alloc);
    with alloc = alloc {
        with_tls.code.extend_from_slice(&0xD65F_03C0u32.to_le_bytes());
        with_tls.targets.push(Target { space: Space::Tls, symbol: CodeSymbol::of_name("var") });
    }
    must_ok(declare_record(&mut with_tls, &TestBuildDeclares), "declare");
    let tls_bytes = encode_record(&must_ok(seal_record(with_tls), "seal"), alloc);
    let tls_view = must_ok(read_record(tls_bytes.as_slice()), "read");
    assert!(code_touches_tls(&tls_view, getter, desc));
}

#[test]
fn build_program_shape_is_disjoint_from_run_and_across_workspaces() {
    let app_a = run_package::Program {
        package: "app",
        bin: "app",
        manifest: "Cargo.toml",
        root: "src/main.rs",
        edition: "2024",
    };
    let app_b = run_package::Program {
        package: "app-b",
        bin: "app-b",
        manifest: "Cargo.toml",
        root: "src/main.rs",
        edition: "2024",
    };
    let ws_1 = Some(blaze_ids::ContentId::of("ws test", b"workspace-1"));
    let ws_2 = Some(blaze_ids::ContentId::of("ws test", b"workspace-2"));
    let crate_1 = blaze_id::CrateItemKey(blaze_ids::ContentId::of("crate test", b"crate-1"));
    let crate_2 = blaze_id::CrateItemKey(blaze_ids::ContentId::of("crate test", b"crate-2"));

    let run_shape = blaze_ids::ContentId::of("blaze run: the start list of a program 1", app_a.root.as_bytes());
    assert_ne!(build_program_shape(&app_a, ws_1, crate_1), run_shape, "blaze build root must not overwrite blaze run root");
    assert_ne!(
        build_program_shape(&app_a, ws_1, crate_1),
        build_program_shape(&app_a, ws_2, crate_1),
        "unrelated workspaces with identical package/bin/root must not clobber each other"
    );
    assert_ne!(
        build_program_shape(&app_a, ws_1, crate_1),
        build_program_shape(&app_a, ws_1, crate_2),
        "unrelated single-crate projects with different crate identity must not collide"
    );
    assert_ne!(
        build_program_shape(&app_a, ws_1, crate_1),
        build_program_shape(&app_b, ws_1, crate_1),
        "distinct packages with src/main.rs must not collide"
    );
    assert_eq!(
        build_program_shape(&app_a, ws_1, crate_1),
        build_program_shape(&app_a, ws_1, crate_1),
        "same program across worktrees shares one root"
    );
}

#[test]
fn export_keep_program_roots_non_toolchain_code_across_gc_and_control_sweeps_it() {
    use core::time::Duration;
    use blaze_cas::Key as CasKey;
    use blaze_cas::plain::{GRACE_NS, LEASE_NS, Liveness, Settings as StoreSettings};
    use blaze_core::FileName;
    use blaze_core::sim::{Faults, Sim};
    use blaze_ids::ContentId;
    use blaze_keyed::kind::{Namespace, ReservedTag};
    use blaze_ladder::code_records::{CodeClass, CodeStore};
    use crate::store::plain_place::{Facts, after_answer, config, open, test_cx};

    let run_history = |root_program: bool| -> (usize, usize, bool) {
        let alloc = blaze_own::testing::heap().alloc();
        let open_proc = |sim: Sim, nonce: u64| {
            let mut cfg = config(must_some(FileName::new("store"), "dir"), &StoreSettings::default(), Facts { boot: Some(1), nonce }, alloc);
            cfg.liveness = Liveness::Reached;
            must_ok(open(sim, cfg, alloc), "open store")
        };
        let code_key = |tag: &'static str, n: u32| CodeKey(ContentId::of(tag, &n.to_le_bytes()));
        let payload = |n: u32| -> std::vec::Vec<u8> {
            (0..4096).map(|i| n.wrapping_mul(131).wrapping_add(i).to_le_bytes()[0]).collect()
        };
        let content_key = |bytes: &[u8]| CodeKey(ContentId::of("export gc test content", bytes));

        let picked = run_package::Program {
            package: "tieline-registryd",
            bin: "tieline-registryd",
            manifest: "crates/tieline-registryd/Cargo.toml",
            root: "crates/tieline-registryd/src/main.rs",
            edition: "2024",
        };
        let ws_id = Some(ContentId::of("export gc test ws", b"tieline"));
        let crate_key = blaze_id::CrateItemKey(ContentId::of("export gc test crate", b"tieline-registryd"));
        let ids_table = CasKey(ContentId::of("export gc test run_ids", b"table"));
        let today = crate::start_list::Today {
            certificate: crate::start_list::Certificate::for_tests([0x42; 32]),
            name: crate::start_list::ListName::of(&build_program_shape(&picked, ws_id, crate_key)),
            tables: [ids_table, ids_table],
        };

        let sim = Sim::new(77, Faults::default());
        let lent = open_proc(sim, 1);
        must_ok(lent.put(&ids_table, Namespace::LOCAL, ReservedTag::Drive.tag(), b"run-ids-table-bytes"), "put ids table");
        let mut codes = HomeCodeStore::new(&lent);
        for i in 0..8u32 {
            let bytes = payload(i);
            let ck = content_key(&bytes);
            must_ok(codes.put(CodeClass::Program, ck, &bytes), "put prog");
            must_ok(codes.point(CodeClass::Program, code_key("export prog key", i), ck), "point prog");
        }
        for i in 100..104u32 {
            let bytes = payload(i);
            let ck = content_key(&bytes);
            must_ok(codes.put(CodeClass::Toolchain, ck, &bytes), "put tool");
            must_ok(codes.point(CodeClass::Toolchain, code_key("export tool key", i), ck), "point tool");
        }
        let walked = codes.reached();
        let tool_made = codes.toolchain_made();
        drop(codes);
        if root_program {
            let kept = keep_export_roots(&lent, &today, blaze_toolchain::PINNED, &walked, &tool_made);
            must_ok(kept.program, "program root");
            must_ok(kept.toolchain, "toolchain root");
        } else {
            // Control (rule 23): pre-fix behavior that only called `keep_toolchain`.
            must_ok(crate::store::roots::keep_toolchain(&lent, blaze_toolchain::PINNED, &tool_made, &[]), "toolchain root");
        }
        must_ok(after_answer(&test_cx(), &lent, 0), "commit export");
        let mut sim = lent.into_store().into_driver();

        // Run GC compaction slices past lease + grace.
        sim.advance(Duration::from_nanos(LEASE_NS.max(GRACE_NS)) + Duration::from_secs(60));
        let gc = open_proc(sim, 2);
        let _ = must_ok(gc.compact_foreground(32), "gc compact");
        let mut sim = gc.into_store().into_driver();
        sim.advance(Duration::from_nanos(GRACE_NS) + Duration::from_secs(60));
        let gc2 = open_proc(sim, 3);
        let _ = must_ok(gc2.compact_foreground(32), "gc2 compact");
        let sim = gc2.into_store().into_driver();

        // Next `blaze build` probes all entries and the RunIds table.
        let verify = open_proc(sim, 4);
        let codes = HomeCodeStore::new(&verify);
        let mut prog_hits = 0usize;
        for i in 0..8u32 {
            if must_ok(entry_of(&codes, code_key("export prog key", i)), "read prog") == Some(payload(i).as_slice()) {
                prog_hits += 1;
            }
        }
        let mut tool_hits = 0usize;
        for i in 100..104u32 {
            if must_ok(entry_of(&codes, code_key("export tool key", i)), "read tool") == Some(payload(i).as_slice()) {
                tool_hits += 1;
            }
        }
        let has_ids_table = must_ok(verify.get(&ids_table), "read ids table").is_some();
        (prog_hits, tool_hits, has_ids_table)
    };

    let (prog_hits, tool_hits, has_ids_table) = run_history(true);
    assert_eq!(prog_hits, 8, "keep_export_roots must keep all 8 non-toolchain program code entries across GC");
    assert_eq!(tool_hits, 4, "keep_export_roots must keep all 4 toolchain entries across GC");
    assert!(has_ids_table, "keep_export_roots must keep the RunIds table across GC");

    let (ctrl_prog, ctrl_tool, ctrl_ids) = run_history(false);
    assert_eq!(ctrl_prog, 0, "control without keep_program must sweep all unrooted program code entries");
    assert_eq!(ctrl_tool, 4, "control still keeps toolchain entries");
    assert!(!ctrl_ids, "control without keep_program must sweep the unrooted RunIds table");
}

#[test]
fn keep_store_error_formats_class_and_cause() {
    let err = ExportCliError::KeepStore { class: "store commit", why: blaze_cas::plain::LentError::Arena { bytes: 4096 } };
    let msg = std::format!("{err}");
    assert!(msg.contains("keeping store commit in the store failed"), "{msg}");
    assert!(msg.contains("4096"), "{msg}");
    // The store's own error is carried whole, not as words: it is matched out by variant.
    let ExportCliError::KeepStore { why: blaze_cas::plain::LentError::Arena { bytes }, .. } = err else {
        panic!("KeepStore must carry the store's LentError: {msg}");
    };
    assert_eq!(bytes, 4096);
}

#[test]
fn lir_only_code_store_intercepts_stubs_and_forwards_real_entries() {
    use blaze_cas::Key as CasKey;
    use blaze_cas::plain::Settings as StoreSettings;
    use blaze_core::FileName;
    use blaze_core::sim::{Faults, Sim};
    use blaze_emit::{Isa, Os};
    use blaze_ids::ContentId;
    use blaze_ladder::body_ids::Read;
    use blaze_ladder::code_records::{CodeClass, CodeStore};
    use crate::store::plain_place::{Facts, config, open};

    let alloc = blaze_own::testing::heap().alloc();
    let sim = Sim::new(91, Faults::default());
    let cfg = config(
        must_some(FileName::new("store"), "dir"),
        &StoreSettings::default(),
        Facts { boot: Some(1), nonce: 1 },
        alloc,
    );
    let lent = must_ok(open(sim, cfg, alloc), "open store");
    let mut codes = HomeCodeStore::new(&lent);

    let stub_bytes = *b"BLZLRS01\x01\x02\x03\x04";
    assert!(stub_bytes.starts_with(LIR_STUB_MAGIC));
    let stub_content = CodeKey(ContentId::of("lir stub content test", &stub_bytes));
    let stub_inst = CodeKey(ContentId::of("lir stub inst test", b"inst-stub"));
    let lir_payload = b"BLZLIR02synthetic-payload";
    let reads = [Read { fact: [0x11; 32], digest: [0x22; 32] }];
    let ctx = LirKeyCtx {
        producer_digest: blaze_ladder::run::make_one::export_lto::LtoProducerId::for_tests(b"lir-only-store-test"),
        machine: export_lto_machine(Isa { arch: blaze_emit::Arch::Arm64, os: Os::MacOs, lse: true }),
        symbol: CodeSymbol::of_name("stub_fn"),
        body_key: [0x44; 32],
        reads: &reads,
    };
    let expected_lir_key = ctx.key_for(stub_content);

    let real_bytes = b"BZCEreal-code-record-payload";
    let real_content = CodeKey(ContentId::of("real entry content test", real_bytes));
    let real_inst = CodeKey(ContentId::of("real entry inst test", b"inst-real"));

    {
        let mut wrapped = LirOnlyCodeStore::new(&mut codes, true, Some(ctx));
        wrapped.stage_lir(None, lir_payload);
        must_ok(wrapped.put(CodeClass::Program, stub_content, &stub_bytes), "store BLZLIR02 + stub");
        must_ok(wrapped.point(CodeClass::Program, stub_inst, stub_content), "point stub under domain-separated key");
        assert_eq!(wrapped.resolved_lir_key(), Some(expected_lir_key));
    }
    {
        let mut full_write = LirOnlyCodeStore::new(&mut codes, false, None);
        must_ok(full_write.put(CodeClass::Program, real_content, real_bytes), "forward real put");
        must_ok(full_write.point(CodeClass::Program, real_inst, real_content), "forward real point");
    }

    // Write-before-publish invariant: paired `BLZLIR02` is in `lent` under `expected_lir_key`.
    let stored_lir = must_some(must_ok(lent.get(&CasKey(ContentId(expected_lir_key))), "read BLZLIR02"), "BLZLIR02 present");
    assert_eq!(stored_lir.bytes, lir_payload);

    // Store isolation invariant (Rule 21 & Rule 51): raw HomeCodeStore (`blaze run`/`blaze test`)
    // and `EmitMode::Full` (`lir_only_instance = false`) NEVER observe `BLZLRS01` under `stub_inst`.
    assert_eq!(must_ok(codes.pointed(stub_inst), "pointed stub inst"), None);
    assert_eq!(must_ok(entry_of(&codes, stub_inst), "entry_of stub"), None);
    {
        let full_store = LirOnlyCodeStore::new(&mut codes, false, None);
        assert_eq!(must_ok(full_store.pointed(stub_inst), "full mode pointed stub inst"), None);
        assert_eq!(must_ok(full_store.pointed(real_inst), "full mode pointed real inst"), Some(real_content));
    }

    // `EmitMode::LirOnly` (`lir_only_instance = true`) resolves `stub_inst -> stub_content` in O(1),
    // verifies & re-roots `BLZLIR02`, and strictly isolates against `BZCE` (`real_inst`).
    {
        let lir_store = LirOnlyCodeStore::new(&mut codes, true, Some(ctx));
        assert_eq!(must_ok(lir_store.pointed(stub_inst), "lir mode pointed stub inst"), Some(stub_content));
        assert_eq!(lir_store.resolved_lir_key(), Some(expected_lir_key));
        assert_eq!(must_ok(lir_store.get(stub_content), "lir mode get stub content"), Some(stub_bytes.as_slice()));
        assert_eq!(must_ok(lir_store.pointed(real_inst), "lir mode isolates BZCE"), None);
        assert_eq!(must_ok(lir_store.get(real_content), "lir mode isolates BZCE get"), None);
    }

    // Real CodeRecord entry passed straight through.
    assert_eq!(must_ok(codes.pointed(real_inst), "pointed real inst"), Some(real_content));
    assert_eq!(must_ok(entry_of(&codes, real_inst), "entry_of real"), Some(real_bytes.as_slice()));
}

#[test]
fn steal_next_lpt_batch_claims_heavy_head_one_by_one_and_covers_all_indices_once() {
    let next = bstd::sync::CachePadded::new(AtomicUsize::new(0));
    let count = 40usize;
    let single_prefix = 8usize;
    let tail_batch = 4usize;

    let mut seen = [0u8; 40];
    let alloc = blaze_own::testing::heap().alloc();
    let mut ranges = with alloc = alloc { crate::guarded::Scratch::new() };
    while let Some((s, e)) = steal_next_lpt_batch(&next, single_prefix, tail_batch, count) {
        with alloc = alloc { ranges.push((s, e)); }
        for slot in &mut seen[s..e] {
            *slot += 1;
        }
    }
    assert!(seen.iter().all(|&c| c == 1), "every index in 0..{count} must be claimed exactly once");
    for &(s, e) in ranges.as_slice().iter().take(single_prefix) {
        assert_eq!(e - s, 1, "head LPT items 0..{single_prefix} must be stolen 1-by-1 (got {s}..{e})");
    }
    assert!(
        ranges.iter().any(|&(s, e)| e - s == tail_batch),
        "middle bulk must steal in batches of {tail_batch}"
    );
    for &(s, e) in ranges.as_slice().iter().rev().take(single_prefix) {
        assert_eq!(e - s, 1, "tail items must be stolen 1-by-1 (got {s}..{e})");
    }
}

#[test]
fn parallel_assemble_helpers_match_serial_materialize_and_datum_bit_identically() {
    let frame = must_ok(Frame::with_reserve(1 << 20, bstd::mem::Tag::Other), "frame");
    let erased = Erased::new(&frame);
    let bump = erased.bump();
    let alloc = bump.alloc();
    let heap = blaze_own::testing::heap();
    let shared = heap.shared();

    // 1. `materialize_positionless_shared` matches `materialize_positionless` byte-for-byte.
    let encoded = position_record(alloc, 0x4567, 22);
    let sym = CodeSymbol::of_name("par_assemble_pos");

    let serial_view = must_ok(materialize_positionless(
        sym,
        encoded.as_slice(),
        "test",
        |_, _| -> Result<(u32, u32), &'static str> { Ok((99, 13)) },
        &frame,
        bump,
        heap,
    ), "serial");
    let par_rec = must_ok(materialize_positionless_shared(
        sym,
        encoded.as_slice(),
        "test",
        |_, _| -> Result<(u32, u32), &'static str> { Ok((99, 13)) },
        alloc,
        shared,
    ), "par");
    let AssembledRecord::Materialized(par_bytes) = par_rec else {
        panic!("position-bearing record must materialize");
    };
    let par_view = must_ok(read_record(par_bytes.as_slice()), "read par");
    assert_eq!(par_view.code(), serial_view.code());
    assert_eq!(par_view.relro(), serial_view.relro());
    assert_eq!(par_view.position_slots(), 0);

    // Zero-position native `bzcode10` record must stay zero-copy `Borrowed`.
    let zero_rec = must_ok(materialize_positionless_shared(
        sym,
        serial_view.bytes(),
        "test",
        |_, _| -> Result<(u32, u32), &'static str> { Ok((1, 1)) },
        alloc,
        shared,
    ), "zero");
    assert!(matches!(zero_rec, AssembledRecord::Borrowed(_)));

    // 2. `datum_to_export_shared` matches `datum_to_export` identically.
    let func_target = Target { space: Space::Func, symbol: CodeSymbol::of_name("g") };
    let d_bytes = writable_datum(alloc, 7, func_target);
    let dv = must_ok(DatumView::read(d_bytes.as_slice()), "read datum");
    let target = Target { space: Space::Static, symbol: CodeSymbol::of_name("S_PAR") };

    let s_out = must_ok(datum_to_export(target, &dv, bump, heap), "serial datum");
    let p_out = must_ok(datum_to_export_shared(target, &dv, shared), "par datum");
    assert_eq!(p_out.target, s_out.target);
    assert_eq!(p_out.bytes, s_out.bytes);
    assert_eq!(p_out.align, s_out.align);
    assert_eq!(p_out.place, s_out.place);
    assert_eq!(p_out.words.as_slice(), s_out.words);
    assert_eq!(p_out.outside.as_slice(), s_out.outside);
}

#[test]
fn cli_lto_scheduler_dst_interleavings_failures_and_oracle() {
    use core::sync::atomic::AtomicUsize;

    let shared = blaze_own::testing::heap().shared();
    blaze_sim::check(blaze_sim::Config::cases(100), |tape| {
        let worker_count = must_ok(usize::try_from(tape.int_in(1..=8u64, "workers")), "workers");
        let count = must_ok(usize::try_from(tape.int_in(0..=64u64, "count")), "count");
        let inject_worker_err = tape.coin("inject worker error");
        let inject_scope_err = tape.coin("inject scope error");
        let fail_worker = if inject_worker_err {
            Some(must_ok(usize::try_from(tape.int_in(0..=must_ok(u64::try_from(worker_count - 1), "w"), "fail worker")), "fw"))
        } else {
            None
        };
        let fail_after_steps = must_ok(usize::try_from(tape.int_in(0..=4u64, "fail after steps")), "steps");

        let batch = lto_batch_size(count, worker_count.min(count.max(1)));
        let next = bstd::sync::CachePadded::new(AtomicUsize::new(0));
        let eval_item = |idx: usize| -> u64 {
            let x = must_ok(u64::try_from(idx), "idx");
            x.wrapping_mul(0x9E37_79B9_7F4A_7C15).rotate_left(13) ^ x.wrapping_add(17)
        };

        // Sequential oracle.
        let mut oracle: Vec<u64, SharedAlloc<'static>> = Vec::with_capacity_in(count, shared);
        for idx in 0..count {
            oracle.push(eval_item(idx));
        }

        // Simulate concurrent step-by-step interleavings across `worker_count` workers sharing
        // the production atomic `steal_next_batch` cursor.
        struct SimWorker {
            pending: Option<(usize, usize)>,
            done: bool,
            steps: usize,
            failed: Option<&'static str>,
            out: Vec<(usize, u64), SharedAlloc<'static>>,
        }
        let mut workers: Vec<SimWorker, SharedAlloc<'static>> = Vec::with_capacity_in(worker_count, shared);
        for _ in 0..worker_count {
            workers.push(SimWorker {
                pending: None,
                done: false,
                steps: 0,
                failed: None,
                out: Vec::new_in(shared),
            });
        }
        let mut hits: Vec<usize, SharedAlloc<'static>> = Vec::with_capacity_in(count, shared);
        for _ in 0..count {
            hits.push(0);
        }

        loop {
            let mut active: Vec<usize, SharedAlloc<'static>> = Vec::with_capacity_in(worker_count, shared);
            for (w_idx, w) in workers.iter().enumerate() {
                if !w.done {
                    active.push(w_idx);
                }
            }
            if active.is_empty() {
                break;
            }
            let pick_pos = must_ok(usize::try_from(
                tape.int_in(0..=must_ok(u64::try_from(active.len() - 1), "active"), "pick worker"),
            ), "pick");
            let w_idx = active[pick_pos];
            let w = &mut workers[w_idx];

            if fail_worker == Some(w_idx) && w.steps >= fail_after_steps {
                w.failed = Some("injected worker cancellation");
                w.done = true;
                continue;
            }

            if let Some((cur, end)) = w.pending {
                hits[cur] += 1;
                w.out.push((cur, eval_item(cur)));
                w.steps += 1;
                if cur + 1 < end {
                    w.pending = Some((cur + 1, end));
                } else {
                    w.pending = None;
                }
            } else if let Some((start, end)) = steal_next_batch(&next, batch, count) {
                w.pending = Some((start, end));
            } else {
                w.done = true;
            }
        }

        // Shuffle worker completion order before merging through `collect_lto_worker_parts`.
        let mut order: Vec<usize, SharedAlloc<'static>> = Vec::with_capacity_in(worker_count, shared);
        for i in 0..worker_count {
            order.push(i);
        }
        for i in (1..order.len()).rev() {
            let j = must_ok(usize::try_from(tape.int_in(0..=must_ok(u64::try_from(i), "i"), "shuffle")), "j");
            order.swap(i, j);
        }

        let mut any_failed = inject_scope_err;
        let mut raw_parts: Vec<Option<Result<Vec<(usize, u64), SharedAlloc<'static>>, &'static str>>, SharedAlloc<'static>> =
            Vec::with_capacity_in(worker_count, shared);
        for w in workers {
            if let Some(err) = w.failed {
                any_failed = true;
                raw_parts.push(Some(Err(err)));
            } else {
                raw_parts.push(Some(Ok(w.out)));
            }
        }
        let mut shuffled_parts: Vec<Result<Vec<(usize, u64), SharedAlloc<'static>>, &'static str>, SharedAlloc<'static>> =
            Vec::with_capacity_in(worker_count, shared);
        for idx in order {
            if let Some(part) = raw_parts[idx].take() {
                shuffled_parts.push(part);
            }
        }

        let got = collect_lto_worker_parts(count, shuffled_parts, inject_scope_err, shared);
        if any_failed {
            assert!(
                got.is_err(),
                "expected worker/scope failure to propagate (worker_err={inject_worker_err}, scope_err={inject_scope_err})"
            );
        } else {
            let got = must_ok(got, "clean concurrent schedule must succeed");
            assert_eq!(got.as_slice(), oracle.as_slice(), "merged output must match sequential oracle");
            for (idx, &h) in hits.iter().enumerate() {
                assert_eq!(h, 1, "index {idx} must be executed exactly once, got {h}");
            }
        }
    });
}

#[test]
fn cli_lto_scheduler_dst_catches_planted_bugs() {
    let shared = blaze_own::testing::heap().shared();
    let oracle: [u64; 4] = [10, 20, 30, 40];

    // Planted bug 1: skipping index-order restoration (concatenating shuffled worker outputs).
    let mut p0 = Vec::new_in(shared);
    p0.push((2usize, 30u64));
    p0.push((3usize, 40u64));
    let mut p1 = Vec::new_in(shared);
    p1.push((0usize, 10u64));
    p1.push((1usize, 20u64));
    let mut buggy_concat: Vec<u64, SharedAlloc<'static>> = Vec::new_in(shared);
    for &(_, v) in p0.iter().chain(p1.iter()) {
        buggy_concat.push(v);
    }
    assert_ne!(
        buggy_concat.as_slice(),
        &oracle,
        "Rule 23 control: oracle must catch unordered worker concatenation"
    );
    let mut good_parts = Vec::new_in(shared);
    good_parts.push(Ok(p0));
    good_parts.push(Ok(p1));
    assert_eq!(
        must_ok(collect_lto_worker_parts(4, good_parts, false, shared), "valid").as_slice(),
        &oracle
    );

    // Planted bug 2: duplicate index emitted by two workers must be refused.
    let mut d0 = Vec::new_in(shared);
    d0.push((0usize, 10u64));
    d0.push((1usize, 20u64));
    let mut d1 = Vec::new_in(shared);
    d1.push((1usize, 20u64));
    d1.push((2usize, 30u64));
    d1.push((3usize, 40u64));
    let mut dup_parts = Vec::new_in(shared);
    dup_parts.push(Ok(d0));
    dup_parts.push(Ok(d1));
    assert!(
        collect_lto_worker_parts(4, dup_parts, false, shared).is_err(),
        "Rule 23 control: duplicate index must be caught"
    );

    // Planted bug 3: dropped index must be refused.
    let mut m0 = Vec::new_in(shared);
    m0.push((0usize, 10u64));
    m0.push((1usize, 20u64));
    let mut m1 = Vec::new_in(shared);
    m1.push((3usize, 40u64));
    let mut missing_parts = Vec::new_in(shared);
    missing_parts.push(Ok(m0));
    missing_parts.push(Ok(m1));
    assert!(
        collect_lto_worker_parts(4, missing_parts, false, shared).is_err(),
        "Rule 23 control: missing index must be caught"
    );

    // Planted bug 4: worker cancellation/failure must never be swallowed.
    let mut f0 = Vec::new_in(shared);
    f0.push((0usize, 10u64));
    let mut err_parts = Vec::new_in(shared);
    err_parts.push(Ok(f0));
    err_parts.push(Err("export LTO worker stopped"));
    assert!(
        collect_lto_worker_parts(4, err_parts, false, shared).is_err(),
        "Rule 23 control: worker failure must propagate"
    );
}

struct EightBodyBank<'a> {
    leaf_ids: [BodyId; 4],
    root_ids: [BodyId; 4],
    root_refs: [(RefId, RefId); 4],
    leaf_views: [View<'a>; 4],
}

impl Bodies for EightBodyBank<'_> {
    fn callee(&self, from: BodyId, reference: RefId) -> Option<(BodyId, View<'_>)> {
        for i in 0..4 {
            if from == self.root_ids[i] {
                let (r0, r1) = self.root_refs[i];
                if reference == r0 {
                    return Some((self.leaf_ids[i], self.leaf_views[i]));
                }
                if reference == r1 {
                    let next = (i + 1) % 4;
                    return Some((self.leaf_ids[next], self.leaf_views[next]));
                }
            }
        }
        None
    }

    fn target(&self, from: BodyId, reference: RefId) -> Option<LirTarget> {
        self.callee(from, reference).map(|(id, _)| LirTarget::Func(id))
    }
}

#[test]
fn cli_lto_runner_parallel_workers_match_sequential_lto() {
    let shared = blaze_own::testing::heap().shared();
    let alloc = Alloc::from(shared);
    let io: Io = must_ok(bstd::test::native("/tmp".as_ref()), "native test io");
    let clock = must_ok(io.need_clock(), "clock");
    let workers = must_some(NonZeroU32::new(4), "4 workers");

    io.with_test_workers(workers, |cx| {
        assert_eq!(cx.workers(), 4, "test pool must run with 4 real workers");
        let runner = CliLtoRunner { cx, clock: &clock, workers };

        // 1. Direct `CliLtoRunner::par_map` across serial threshold (<4) and parallel (>=4)
        //    batches, exercising scratch bump allocations and verifying exact-once execution.
        for &count in &[0usize, 1, 3, 4, 15, 64, 137] {
            let mut hit_vec: Vec<AtomicUsize, SharedAlloc<'static>> = Vec::with_capacity_in(count, shared);
            for _ in 0..count {
                hit_vec.push(AtomicUsize::new(0));
            }
            let hits = hit_vec.as_slice();
            let got = must_ok(runner
                .par_map(count, shared, |idx, scratch| {
                    hits[idx].fetch_add(1, Ordering::Relaxed);
                    // Exercise per-worker scratch frame reset/allocation.
                    with alloc = scratch {
                        let mut tmp = crate::guarded::Scratch::with_capacity(16);
                        for k in 0..16u64 {
                            tmp.push(must_ok(u64::try_from(idx), "idx").wrapping_mul(31).wrapping_add(k));
                        }
                        tmp.iter().copied().fold(0u64, u64::wrapping_add)
                    }
                }), "par_map succeeds");
            assert_eq!(got.len(), count);
            for idx in 0..count {
                assert_eq!(hits[idx].load(Ordering::Relaxed), 1, "count={count} idx={idx}");
                let mut want = 0u64;
                for k in 0..16u64 {
                    want = want.wrapping_add(must_ok(u64::try_from(idx), "idx").wrapping_mul(31).wrapping_add(k));
                }
                assert_eq!(got[idx], want, "count={count} idx={idx}");
            }
        }

        // 2. End-to-end `lto_optimize_module_par` running on real multi-threaded `CliLtoRunner`
        //    across an 8-body multi-level DAG (forcing parallel pre-simplify AND parallel
        //    wavefront SCC inlining with >=4 SCCs in a level) vs `lto_optimize_module`.
        let leaf_ids: [BodyId; 4] = [
            BodyId([31u8; 32]),
            BodyId([32u8; 32]),
            BodyId([33u8; 32]),
            BodyId([34u8; 32]),
        ];
        let root_ids: [BodyId; 4] = [
            BodyId([41u8; 32]),
            BodyId([42u8; 32]),
            BodyId([43u8; 32]),
            BodyId([44u8; 32]),
        ];

        let mut leaf_funcs = Vec::with_capacity_in(4, shared);
        for i in 0..4u64 {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let c = b.iconst(Ty::I64, u128::from(i + 3));
            let y = b.binary(Op::Add, Flags::NONE, x, c);
            b.ret(&[y]);
            leaf_funcs.push(must_ok(b.finish_checked(), "leaf").view().to_func_in(shared));
        }

        let mut root_funcs = Vec::with_capacity_in(4, shared);
        let mut root_refs: [(RefId, RefId); 4] = [(RefId(0), RefId(0)); 4];
        for i in 0..4usize {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let r0 = b.reference(RefKind::Func, 0);
            let r1 = b.reference(RefKind::Func, 1);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let a = b.call(Flags::NONE, r0, sig, &[x]);
            let bb = b.call(Flags::NONE, r1, sig, &[a]);
            b.ret(&[bb]);
            root_refs[i] = (r0, r1);
            root_funcs.push(must_ok(b.finish_checked(), "root").view().to_func_in(shared));
        }

        let bank = EightBodyBank {
            leaf_ids,
            root_ids,
            root_refs,
            leaf_views: [
                leaf_funcs[0].view(),
                leaf_funcs[1].view(),
                leaf_funcs[2].view(),
                leaf_funcs[3].view(),
            ],
        };

        let mut seq_mod = Vec::with_capacity_in(8, alloc);
        let mut par_mod = Vec::with_capacity_in(8, shared);
        for i in 0..4 {
            seq_mod.push(ModuleBody { id: root_ids[i], func: root_funcs[i].view().to_func_in(alloc) });
            par_mod.push(ModuleBody { id: root_ids[i], func: root_funcs[i].view().to_func_in(shared) });
        }
        for i in 0..4 {
            seq_mod.push(ModuleBody { id: leaf_ids[i], func: leaf_funcs[i].view().to_func_in(alloc) });
            par_mod.push(ModuleBody { id: leaf_ids[i], func: leaf_funcs[i].view().to_func_in(shared) });
        }

        let policy = InlinePolicy::default();
        let seq = must_ok(lto_optimize_module(seq_mod, &bank, &NoWeights, policy, alloc), "seq lto");
        let par = must_ok(lto_optimize_module_par(par_mod, &bank, &NoWeights, policy, shared, &runner), "par lto");

        assert_eq!(par.scc_count, seq.scc_count);
        assert_eq!(par.total_inlined_bodies, seq.total_inlined_bodies);
        assert!(par.total_inlined_bodies >= 8, "expected all 8 root->leaf calls inlined");
        assert_eq!(par.bodies.len(), seq.bodies.len());
        for (p, s) in par.bodies.iter().zip(seq.bodies.iter()) {
            assert_eq!(p.id, s.id);
            assert_eq!(p.summary.summary_hash, s.summary.summary_hash);
            assert_eq!(p.prev_summary.summary_hash, s.prev_summary.summary_hash);
            assert_eq!(p.read.as_slice(), s.read.as_slice());
            assert_eq!(p.imported_refs.as_slice(), s.imported_refs.as_slice());
            assert_eq!(p.func.view().ops, s.func.view().ops);
            assert_eq!(p.func.view().data, s.func.view().data);
            assert_eq!(p.func.view().extra, s.func.view().extra);
            must_ok(verify(p.func.view()), "verified post-LTO IR");
        }
    });
}

#[test]
fn cli_lto_runner_par_dag_breaks_level_barrier_and_parallelizes_multi_node_scc() {
    use blaze_ladder::run::make_one::export_lto::ExportLtoRunner;
    use blaze_lir::{
        BlockKind, Flags, IntCond, Op, Ty, View,
        body::{Bodies, BodyId, Target},
        builder::{Builder, Full, Param, Variadic},
        func::{Conv, RefId, RefKind},
        inline::{InlinePolicy, NoWeights},
        lto::{LtoNodeWatch, ModuleBody, lto_optimize_module, lto_optimize_module_par_with_watch},
        verify,
    };
    use core::num::NonZeroU32;
    use core::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

    let shared = blaze_own::testing::heap().shared();
    let alloc = Alloc::from(shared);
    let io: bstd::io::Io = must_ok(bstd::test::native("/tmp".as_ref()), "native test io");
    let clock = must_ok(io.need_clock(), "clock");
    let workers = must_some(NonZeroU32::new(4), "4 workers");

    io.with_test_workers(workers, |cx| {
        assert_eq!(cx.workers(), 4, "test pool must run with 4 real workers");
        let runner = CliLtoRunner { cx, clock: &clock, workers };
        assert_eq!(runner.max_workers(), 4);

        // 1. Direct Kahn DAG level-barrier elimination proof (Rule 23):
        //    Build 4 independent chains of depth 6 (`4 * 6 = 24` tasks).
        //    Task 0 (chain 0, level 0) holds until chain 1 reaches level 5 (task 11)!
        //    Under a level-barrier scheduler (`for lvl in 0..6`), task 11 could NEVER start until
        //    task 0 finished -> deadlock/false serialization. Under dynamic Kahn `par_dag`,
        //    chains 1..3 immediately advance across levels 0..5 in parallel while task 0 is still
        //    running, unlocking task 0 cleanly!
        const CHAINS: usize = 4;
        const DEPTH: usize = 6;
        const N: usize = CHAINS * DEPTH;
        let mut deps_count = [0u32; N];
        let mut dependents_offsets = [0u32; N + 1];
        let mut dependents = Vec::with_capacity_in(N, shared);
        let mut priorities = [0u64; N];
        for c in 0..CHAINS {
            for d in 0..DEPTH {
                let u = c * DEPTH + d;
                deps_count[u] = if d == 0 { 0 } else { 1 };
                priorities[u] = must_ok(u64::try_from((DEPTH - d) * 10 + (CHAINS - c)), "prio");
            }
        }
        for u in 0..N {
            dependents_offsets[u] = must_ok(u32::try_from(dependents.len()), "off");
            if (u % DEPTH) + 1 < DEPTH {
                dependents.push(must_ok(u32::try_from(u + 1), "next"));
            }
        }
        dependents_offsets[N] = must_ok(u32::try_from(dependents.len()), "end");

        let chain1_level5_reached = AtomicBool::new(false);
        let active_now = AtomicUsize::new(0);
        let peak_active = AtomicUsize::new(0);
        let out = must_ok(runner
            .par_dag(
                N,
                &deps_count,
                &dependents_offsets,
                dependents.as_slice(),
                &priorities,
                shared,
                |u, completed, _scratch| {
                    let cur = active_now.fetch_add(1, Ordering::AcqRel) + 1;
                    peak_active.fetch_max(cur, Ordering::AcqRel);
                    if u % DEPTH > 0 {
                        assert_eq!(completed.get(u - 1), Some(&(u - 1 + 100)), "dependency {u}-1 must be published before {u}");
                    }
                    if u == 0 {
                        // Wait (bounded) until chain 1 reaches level 5, proving level 1..5 ran
                        // WITHOUT waiting for level-0 straggler task 0!
                        let mut spins = 0u32;
                        while !chain1_level5_reached.load(Ordering::Acquire) && spins < 50_000_000 {
                            core::hint::spin_loop();
                            spins += 1;
                        }
                        assert!(
                            chain1_level5_reached.load(Ordering::Acquire),
                            "Kahn par_dag must advance chain 1 to level 5 while level-0 straggler 0 is still running!"
                        );
                    } else if u == DEPTH + (DEPTH - 1) {
                        chain1_level5_reached.store(true, Ordering::Release);
                    }
                    active_now.fetch_sub(1, Ordering::AcqRel);
                    u + 100
                },
            ), "Kahn par_dag succeeds without level-barrier deadlock");
        assert_eq!(out.len(), N);
        for u in 0..N {
            assert_eq!(out[u], u + 100);
        }
        assert!(
            peak_active.load(Ordering::Acquire) >= 2,
            "expected real multi-worker overlap across 4 workers (got peak {})",
            peak_active.load(Ordering::Acquire)
        );

        // 2. Cycle detection control: 2-node cycle fails cleanly with Refused (never hangs).
        let cyc_res = runner.par_dag(
            2,
            &[1u32, 1],
            &[0u32, 1, 2],
            &[1u32, 0],
            &[1u64, 1],
            shared,
            |u, _, _| u,
        );
        assert!(cyc_res.is_err(), "cyclic DAG must fail cleanly");

        // 3. End-to-end 4-worker `lto_optimize_module_par_with_watch` over a 64-node mutually-recursive
        //    SCC plus leaf and roots: bit-for-bit identical to sequential `lto_optimize_module`,
        //    concurrently fans out all 64 SCC members across all 4 workers, and measures 1-worker
        //    vs 4-worker wall time (Rule 16).
        const RING_N: usize = 64;
        const TOTAL_N: usize = 1 + RING_N + 4;
        let mut ids: Vec<BodyId, SharedAlloc<'static>> = Vec::with_capacity_in(TOTAL_N, shared);
        for i in 0..TOTAL_N {
            let mut bytes = [0u8; 32];
            bytes[0] = must_ok(u8::try_from(i + 1), "id");
            ids.push(BodyId(bytes));
        }
        let mut funcs: Vec<blaze_lir::Func<SharedAlloc<'static>>, SharedAlloc<'static>> =
            Vec::with_capacity_in(TOTAL_N, shared);
        // Node 0: leaf(x) = x * 3 + 7
        {
            let mut b = Builder::<_, Full>::new_in(64, shared);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let c3 = b.iconst(Ty::I64, 3);
            let c7 = b.iconst(Ty::I64, 7);
            let p = b.binary(Op::Mul, Flags::NONE, x, c3);
            let s = b.binary(Op::Add, Flags::NONE, p, c7);
            b.ret(&[s]);
            funcs.push(must_ok(b.finish_checked(), "leaf"));
        }
        // Nodes 1..=RING_N: 64-node mutually-recursive SCC calling leaf + next peer with non-trivial
        // arithmetic chain so LTO simplification/inlining exercises real per-body CPU work.
        for i in 0..RING_N {
            let mut b = Builder::<_, Full>::new_in(64, shared);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let leaf_ref = b.reference(RefKind::Func, 0);
            let next_ref = b.reference(RefKind::Func, 1);
            let entry = b.create_block(BlockKind::Normal);
            let rec = b.create_block(BlockKind::Normal);
            let done = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let zero = b.iconst(Ty::I64, 0);
            let gt = b.icmp(IntCond::Sgt, x, zero);
            b.br(Flags::NONE, gt, (rec, &[]), (done, &[]));
            b.begin(rec);
            let c1 = b.iconst(Ty::I64, 1);
            let xm1 = b.binary(Op::Sub, Flags::NONE, x, c1);
            let l = b.call(Flags::NONE, leaf_ref, sig, &[xm1]);
            let p = b.call(Flags::NONE, next_ref, sig, &[xm1]);
            let mut acc = b.binary(Op::Add, Flags::NONE, l, p);
            for step in 0..16u128 {
                let k = b.iconst(Ty::I64, must_ok(u128::try_from(i + 1), "k") + step * 3);
                let tmp = b.binary(Op::Xor, Flags::NONE, acc, k);
                acc = b.binary(Op::Add, Flags::NONE, tmp, xm1);
            }
            b.ret(&[acc]);
            b.begin(done);
            b.ret(&[x]);
            funcs.push(must_ok(b.finish_checked(), "ring"));
        }
        // 4 roots calling distinct ring entries
        for r in 0..4usize {
            let mut b = Builder::<_, Full>::new_in(64, shared);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let r0 = b.reference(RefKind::Func, 0);
            let r1 = b.reference(RefKind::Func, 1);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let a = b.call(Flags::NONE, r0, sig, &[x]);
            let c = b.call(Flags::NONE, r1, sig, &[x]);
            let s = b.binary(Op::Add, Flags::NONE, a, c);
            b.ret(&[s]);
            let _ = r;
            funcs.push(must_ok(b.finish_checked(), "root"));
        }

        struct BigRingBank<'a> {
            ids: &'a [BodyId],
            funcs: &'a [blaze_lir::Func<SharedAlloc<'static>>],
        }
        impl Bodies for BigRingBank<'_> {
            fn callee(&self, from: BodyId, reference: RefId) -> Option<(BodyId, View<'_>)> {
                let idx = self.ids.iter().position(|&id| id == from)?;
                let target = if idx >= 1 && idx <= RING_N {
                    if reference == RefId(0) {
                        0
                    } else if reference == RefId(1) {
                        1 + (idx % RING_N)
                    } else {
                        return None;
                    }
                } else if idx > RING_N {
                    let r = idx - (RING_N + 1);
                    if reference == RefId(0) {
                        1 + ((r * 16) % RING_N)
                    } else if reference == RefId(1) {
                        1 + ((r * 16 + 8) % RING_N)
                    } else {
                        return None;
                    }
                } else {
                    return None;
                };
                Some((self.ids[target], self.funcs[target].view()))
            }

            fn target(&self, from: BodyId, reference: RefId) -> Option<Target> {
                self.callee(from, reference).map(|(id, _)| Target::Func(id))
            }
        }

        struct PeakSccWatch {
            active: AtomicUsize,
            peak: AtomicUsize,
        }
        impl LtoNodeWatch for PeakSccWatch {
            fn begin_node(&self, _idx: usize) -> Option<usize> {
                let cur = self.active.fetch_add(1, Ordering::AcqRel) + 1;
                self.peak.fetch_max(cur, Ordering::AcqRel);
                Some(1)
            }

            fn end_node(&self, _slot: Option<usize>) {
                self.active.fetch_sub(1, Ordering::AcqRel);
            }
        }

        let bank = BigRingBank { ids: ids.as_slice(), funcs: funcs.as_slice() };
        let mut seq_mod = Vec::with_capacity_in(TOTAL_N, alloc);
        let mut par_mod = Vec::with_capacity_in(TOTAL_N, shared);
        for i in 0..TOTAL_N {
            seq_mod.push(ModuleBody { id: ids[i], func: funcs[i].view().to_func_in(alloc) });
            par_mod.push(ModuleBody { id: ids[i], func: funcs[i].view().to_func_in(shared) });
        }

        let policy = InlinePolicy::default();
        let seq = must_ok(lto_optimize_module(seq_mod, &bank, &NoWeights, policy, alloc), "seq big ring");

        let watch = PeakSccWatch { active: AtomicUsize::new(0), peak: AtomicUsize::new(0) };
        let par = must_ok(lto_optimize_module_par_with_watch(par_mod, &bank, &NoWeights, policy, shared, &runner, &watch), "par big ring");
        let peak_scc = watch.peak.load(Ordering::Acquire);

        assert_eq!(par.scc_count, 1 + 1 + 4, "leaf + 64-node recursive SCC + 4 roots = 6 SCCs");
        assert!(
            peak_scc >= 2,
            "64-node recursive SCC must execute concurrently across multiple workers (got peak {peak_scc})"
        );
        assert_eq!(par.scc_count, seq.scc_count);
        assert_eq!(par.total_inlined_bodies, seq.total_inlined_bodies);
        for (p, s) in par.bodies.iter().zip(seq.bodies.iter()) {
            assert_eq!(p.id, s.id);
            assert_eq!(p.summary.summary_hash, s.summary.summary_hash);
            assert_eq!(p.read.as_slice(), s.read.as_slice());
            assert_eq!(p.imported_refs.as_slice(), s.imported_refs.as_slice());
            assert_eq!(p.func.view().ops, s.func.view().ops);
            assert_eq!(p.func.view().data, s.func.view().data);
            assert_eq!(p.func.view().extra, s.func.view().extra);
            must_ok(verify(p.func.view()), "verified post-LTO IR");
        }
    });
}

#[test]
fn deferred_verify_uses_shared_answers_before_dispatch() {
    use blaze_ladder::body_ids::{Make, make_lir_stub_entry};
    use blaze_ladder::code_records::reads::{ReadLog, ReadPlant, Verdict};
    use blaze_ladder::front2::program::lazy::SharedLazyFront;

    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let item = ItemKey(42);
    let log = ReadLog::new(ReadPlant::None, alloc);
    log.ask_foreign_fn(item, Some("puts"));
    let mut ground = blaze_typeck::PortableTys::new_in(alloc);
    let reads = must_ok(log.seal(&mut ground, alloc), "seal reads");
    let stub = must_ok(make_lir_stub_entry(&mut [], &[], &[], &mut [], &mut [], &reads, alloc), "encode stub");
    let (question, answer) = must_some(reads.rows().next(), "one read");
    let key = CodeKey(ContentId([1; 32]));
    let under = CodeKey(ContentId([2; 32]));

    for (cached, holds) in [(None, false), (Some(ContentId([0; 32])), false), (Some(answer), true)] {
        let shared = SharedLazyFront::new_in(heap.shared());
        if let Some(cached) = cached {
            assert!(shared.put_verify_answer(question, cached));
        }
        let mut verified = crate::test_cache::VerifiedCache::new(alloc);
        let mut maker = DeferredVerifyMaker {
            verified: &mut verified,
            shared: &shared,
            alloc: heap.shared(),
            deferred: None,
        };
        let verdict = must_ok(maker.verify_keyed(key, under, item, b"caller", stub.as_slice()), "verify");
        if holds {
            assert_eq!(verdict, Some(Verdict::Holds));
            assert!(maker.deferred.is_none());
            assert!(maker.verified.contains(key, under));
            // The keyed proof answers the next lookup without reading the entry.
            assert_eq!(must_ok(maker.verify_keyed(key, under, item, b"caller", &[]), "cached verify"), Some(Verdict::Holds));
        } else {
            assert!(matches!(verdict, Some(Verdict::Needs { .. })));
            assert!(maker.deferred.is_some());
            assert!(!maker.verified.contains(key, under));
        }
    }
}

#[test]
fn attribute_parallel_verify_time_by_worker_share() {
    assert_eq!(attribute_parallel_verify_ns(120, 0, 0), 0);
    assert_eq!(attribute_parallel_verify_ns(120, 0, 30), 0);
    assert_eq!(attribute_parallel_verify_ns(120, 10, 30), 30);
    assert_eq!(attribute_parallel_verify_ns(120, 10, 0), 120);
    assert_eq!(attribute_parallel_verify_ns(u64::MAX, u64::MAX, u64::MAX), u64::MAX / 2);
}

#[test]
fn format_build_phases_line_renders_expected_columns() -> fmt::Result {
    let frame = must_ok(Frame::with_reserve(1 << 20, bstd::mem::Tag::Other), "frame");
    let erased = Erased::new(&frame);

    let mut phase_line = String::new_in(erased.handle());
    format_build_phases_line(
        &mut phase_line,
        ExportPhaseTimes {
            front_ns: 42_000_000,
            walk_ns: 318_000_000,
            lto_ns: 85_000_000,
            link_ns: 19_000_000,
            ..ExportPhaseTimes::default()
        },
        466_000_000,
        Some(184 * 1024 * 1024 + 205 * 1024),
    )?;
    assert_eq!(
        phase_line.as_str(),
        "build phases: front=42ms walk=318ms lto=85ms link=19ms total=466ms peak_rss_mb=184.2"
    );

    let mut with_verify = String::new_in(erased.handle());
    format_build_phases_line(
        &mut with_verify,
        ExportPhaseTimes {
            front_ns: 10_000_000,
            verify_ns: 95_000_000,
            walk_ns: 200_000_000,
            lto_ns: 30_000_000,
            link_ns: 15_000_000,
            ..ExportPhaseTimes::default()
        },
        255_000_000,
        None,
    )?;
    assert_eq!(
        with_verify.as_str(),
        "build phases: front=10ms walk=200ms (verify=95ms) lto=30ms link=15ms total=255ms"
    );

    let mut no_rss = String::new_in(erased.handle());
    format_build_phases_line(
        &mut no_rss,
        ExportPhaseTimes {
            front_ns: 1_000_000,
            walk_ns: 2_000_000,
            lto_ns: 3_000_000,
            link_ns: 4_000_000,
            ..ExportPhaseTimes::default()
        },
        10_000_000,
        None,
    )?;
    assert_eq!(
        no_rss.as_str(),
        "build phases: front=1ms walk=2ms lto=3ms link=4ms total=10ms"
    );
    Ok(())
}

#[test]
fn export_scheduler_dst_eliminates_starvation_under_skewed_giant_workloads_and_control_catches_it() {
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();

    // 1. Randomized blaze-sim DST across worker counts, skewed `tabled` keys, and arbitrary
    //    completion orders: verifies exact-once execution and zero starvation whenever work is
    //    queued.
    blaze_sim::check(blaze_sim::Config::cases(80), |tape| {
        let workers = must_ok(usize::try_from(tape.int_in(2..=12u64, "workers")), "workers");
        let total_jobs = must_ok(usize::try_from(tape.int_in(1..=96u64, "jobs")), "jobs");
        let hot_keys = must_ok(usize::try_from(tape.int_in(1..=4u64, "hot_keys")), "hot_keys");
        let cap = 6usize;
        let low_water = 2usize;

        let mut sched: blaze_ladder::run::closure::AffinityScheduler<'_, usize> =
            blaze_ladder::run::closure::AffinityScheduler::new_in(workers, cap, low_water, alloc);
        let (mut running, mut completed) = with alloc = alloc {
            let mut running = crate::guarded::Scratch::with_capacity(workers);
            for _ in 0..workers {
                running.push(crate::guarded::Scratch::new());
            }
            let mut completed = crate::guarded::Scratch::with_capacity(total_jobs);
            completed.resize(total_jobs, 0usize);
            (running, completed)
        };

        let mut next_job = 0usize;
        while next_job < total_jobs || sched.in_flight() > 0 || sched.queued() > 0 {
            // Enqueue a random burst of jobs (strongly skewed toward `hot_keys`).
            let burst = must_ok(usize::try_from(tape.int_in(1..=8u64, "burst")), "burst");
            for _ in 0..burst {
                if next_job >= total_jobs || sched.in_flight() >= sched.max_in_flight() {
                    break;
                }
                let skew = tape.coin("skewed");
                let tabled = if skew {
                    let k = tape.int_in(0..=must_ok(u64::try_from(hot_keys - 1), "hk"), "hot_k");
                    ItemKey(u128::from(k) + 1)
                } else {
                    ItemKey(u128::from(must_ok(u64::try_from(next_job), "nj")) + 10_000)
                };
                let job_id = next_job;
                next_job += 1;
                if let Some((w, id)) = sched.enqueue(tabled, job_id) {
                    with alloc = alloc { running[w].push(id); }
                }
            }
            while let Some((w, id)) = sched.next_refill() {
                with alloc = alloc { running[w].push(id); }
            }

            // Core zero-starvation invariant: whenever queued work exists, NO worker may sit
            // below `low_water`.
            if sched.queued() > 0 {
                for w in 0..workers {
                    assert!(
                        running[w].len() >= low_water,
                        "starved worker {w} has {} < {low_water} while {} jobs queued",
                        running[w].len(),
                        sched.queued()
                    );
                }
            }

            // Complete one job from a randomly chosen non-empty worker.
            let mut busy = with alloc = alloc { crate::guarded::Scratch::with_capacity(workers) };
            for w in 0..workers {
                if !running[w].is_empty() {
                    with alloc = alloc { busy.push(w); }
                }
            }
            if busy.is_empty() {
                break;
            }
            let pick = must_ok(usize::try_from(tape.int_in(0..=must_ok(u64::try_from(busy.len() - 1), "b"), "done_w")), "pick");
            let w = busy[pick];
            let finished = running[w].remove_shift(0);
            completed[finished] += 1;
            sched.on_complete(w);
            while let Some(id) = sched.next_dispatch_for(w) {
                with alloc = alloc { running[w].push(id); }
            }
            while let Some((rw, id)) = sched.next_refill() {
                with alloc = alloc { running[rw].push(id); }
            }
        }

        assert_eq!(sched.in_flight(), 0);
        assert_eq!(sched.queued(), 0);
        for (job_id, &hits) in completed.iter().enumerate() {
            assert_eq!(hits, 1, "job {job_id} must complete exactly once, got {hits}");
        }
    });

    // 2. Deterministic giant-function scenario + Rule 23 planted-bug control:
    //    8 workers, 64 jobs all hashing to the same `home` worker where job 0 is a giant
    //    function taking 40 ticks and jobs 1..64 take 1 tick each.
    let run_giant_scenario = |steal: bool| -> (usize, usize) {
        let workers = 8usize;
        let total = 64usize;
        let mut sched: blaze_ladder::run::closure::AffinityScheduler<'_, (usize, usize)> =
            blaze_ladder::run::closure::AffinityScheduler::new_in(workers, 4, 2, alloc);
        if !steal {
            sched.disable_stealing_for_test();
        }
        let giant_key = ItemKey(0xDEAD_BEEF_CAFE_BABEu128);
        let mut in_prog = with alloc = alloc {
            let mut queues = crate::guarded::Scratch::with_capacity(workers);
            for _ in 0..workers {
                queues.push(crate::guarded::guard(blaze_own::cap::VecDeque::new(), alloc));
            }
            queues
        };
        for id in 0..total {
            let dur = if id == 0 { 40usize } else { 1usize };
            if let Some((w, job)) = sched.enqueue(giant_key, (id, dur)) {
                with alloc = alloc { in_prog[w].0.push_back(job); }
            }
        }
        while let Some((w, job)) = sched.next_refill() {
            with alloc = alloc { in_prog[w].0.push_back(job); }
        }
        let mut ticks = 0usize;
        let mut idle_worker_ticks_while_queued = 0usize;
        let mut done = 0usize;
        while done < total {
            ticks += 1;
            if sched.queued() > 0 {
                for w in 0..workers {
                    if in_prog[w].0.is_empty() {
                        idle_worker_ticks_while_queued += 1;
                    }
                }
            }
            for w in 0..workers {
                if let Some(front) = in_prog[w].0.front_mut() {
                    front.1 -= 1;
                    if front.1 == 0 {
                        let _ = in_prog[w].0.pop_front();
                        done += 1;
                        sched.on_complete(w);
                        while let Some(job) = sched.next_dispatch_for(w) {
                            with alloc = alloc { in_prog[w].0.push_back(job); }
                        }
                    }
                }
            }
            while let Some((w, job)) = sched.next_refill() {
                with alloc = alloc { in_prog[w].0.push_back(job); }
            }
            assert!(ticks < 500, "bounded simulation progress");
        }
        (ticks, idle_worker_ticks_while_queued)
    };

    let (steal_ticks, steal_idle) = run_giant_scenario(true);
    assert_eq!(steal_idle, 0, "work-stealing scheduler must have 0 idle worker ticks while jobs are queued");
    // At most `per_worker_cap - 1` (= 3) pre-buffered small jobs can sit in the home worker's
    // inbox behind the 40-tick giant job; all remaining 60 small jobs are stolen by the 7
    // peers and finish in parallel well before tick 40 (independent of total job count).
    assert_eq!(steal_ticks, 43, "expected exact makespan 40 + (per_worker_cap - 1) = 43 ticks under 40-tick giant job, got {steal_ticks}");

    let (ctrl_ticks, ctrl_idle) = run_giant_scenario(false);
    assert!(ctrl_idle > 200, "Rule 23 control: disabling stealing must expose severe idle worker starvation ({ctrl_idle})");
    assert!(ctrl_ticks > 100, "Rule 23 control: disabling stealing serializes all 64 jobs behind the giant job ({ctrl_ticks})");
}

#[test]
fn pre_export_checkpoint_survives_linker_failure_and_gc_and_control_loses_it() {
    use core::time::Duration;
    use blaze_cas::Key as CasKey;
    use blaze_cas::plain::{GRACE_NS, LEASE_NS, Liveness, Settings as StoreSettings};
    use blaze_core::FileName;
    use blaze_core::sim::{Faults, Sim};
    use blaze_ids::ContentId;
    use blaze_keyed::kind::{Namespace, ReservedTag};
    use blaze_ladder::code_records::{CodeClass, CodeStore};
    use crate::store::plain_place::{Facts, config, open};

    let run_with_linker_failure = |checkpoint_before_export: bool| -> (usize, usize, usize) {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let open_proc = |sim: Sim, nonce: u64| {
            let mut cfg = config(must_some(FileName::new("store"), "dir"), &StoreSettings::default(), Facts { boot: Some(1), nonce }, alloc);
            cfg.liveness = Liveness::Reached;
            must_ok(open(sim, cfg, alloc), "open store")
        };
        let code_key = |tag: &'static str, n: u32| CodeKey(ContentId::of(tag, &n.to_le_bytes()));
        let payload = |n: u32| -> std::vec::Vec<u8> {
            (0..1024).map(|i| n.wrapping_mul(97).wrapping_add(i).to_le_bytes()[0]).collect()
        };
        let content_key = |bytes: &[u8]| CodeKey(ContentId::of("pre-export checkpoint content", bytes));

        let picked = run_package::Program {
            package: "blaze-cli",
            bin: "blaze",
            manifest: "crates/blaze-cli/Cargo.toml",
            root: "crates/blaze-cli/src/main.rs",
            edition: "2024",
        };
        let ws_id = Some(ContentId::of("pre-export ws", b"blaze"));
        let crate_key = blaze_id::CrateItemKey(ContentId::of("pre-export crate", b"blaze-cli"));
        let ids_table = CasKey(ContentId::of("pre-export run_ids", b"table"));
        let today = crate::start_list::Today {
            certificate: crate::start_list::Certificate::for_tests([0x77; 32]),
            name: crate::start_list::ListName::of(&build_program_shape(&picked, ws_id, crate_key)),
            tables: [ids_table, ids_table],
        };

        let sim = Sim::new(91, Faults::default());
        let lent = open_proc(sim, 1);
        must_ok(lent.put(&ids_table, Namespace::LOCAL, ReservedTag::Drive.tag(), b"run-ids-table"), "put ids table");

        let mut codes = HomeCodeStore::new(&lent);
        for i in 0..6u32 {
            let bytes = payload(i);
            let ck = content_key(&bytes);
            must_ok(codes.put(CodeClass::Program, ck, &bytes), "put prog");
            must_ok(codes.point(CodeClass::Program, code_key("pre-export prog", i), ck), "point prog");
        }
        for i in 100..104u32 {
            let bytes = payload(i);
            let ck = content_key(&bytes);
            must_ok(codes.put(CodeClass::Toolchain, ck, &bytes), "put tool");
            must_ok(codes.point(CodeClass::Toolchain, code_key("pre-export tool", i), ck), "point tool");
        }
        let mut dep_typed_keys: std::vec::Vec<CasKey> = std::vec::Vec::new();
        for i in 200..204u32 {
            let key = blaze_drive::Key(ContentId::of("pre-export dep typed", &i.to_le_bytes()));
            let bytes = payload(i);
            let wrote = must_ok(crate::engine_body_record::put_dep_typed_if_absent(
                &lent,
                key,
                blaze_ladder::code_records::CodeClass::Program,
                &bytes,
            ), "put dep typed");
            assert!(wrote);
            dep_typed_keys.push(CasKey(key.0));
        }

        if checkpoint_before_export {
            // Phase 3: checkpoint roots & commit BEFORE `blaze_export::export()` runs.
            must_ok(codes.ensure_persisted(), "ensure persisted");
            let mut walked = codes.reached();
            walked.extend_from_slice(&dep_typed_keys);
            let tool_made = codes.toolchain_made();
            let kept = keep_export_roots(&lent, &today, blaze_toolchain::PINNED, &walked, &tool_made);
            must_ok(kept.program, "program root");
            must_ok(kept.toolchain, "toolchain root");
            if lent.needs_commit() {
                must_ok(lent.commit(), "pre-export commit");
            }
        }
        // Simulate `blaze_export::export()` failing with a linker error: `export_program`
        // returns `Err(...)`, so `engine_check`'s closing `after_answer_printed_with` NEVER
        // runs — `codes` and `lent` are simply dropped on error unwind!
        drop(codes);
        let mut sim = lent.into_store().into_driver();

        // Advance past lease + grace and run two GC compaction rounds.
        sim.advance(Duration::from_nanos(LEASE_NS.max(GRACE_NS)) + Duration::from_secs(60));
        let gc1 = open_proc(sim, 2);
        let _ = must_ok(gc1.compact_foreground(32), "gc1");
        let mut sim = gc1.into_store().into_driver();
        sim.advance(Duration::from_nanos(GRACE_NS) + Duration::from_secs(60));
        let gc2 = open_proc(sim, 3);
        let _ = must_ok(gc2.compact_foreground(32), "gc2");
        let sim = gc2.into_store().into_driver();

        // Reopen in the next `blaze build` and probe all compiled CodeRecords and Typed entries.
        let verify = open_proc(sim, 4);
        let codes = HomeCodeStore::new(&verify);
        let mut prog_hits = 0usize;
        for i in 0..6u32 {
            if must_ok(entry_of(&codes, code_key("pre-export prog", i)), "read prog") == Some(payload(i).as_slice()) {
                prog_hits += 1;
            }
        }
        let mut tool_hits = 0usize;
        for i in 100..104u32 {
            if must_ok(entry_of(&codes, code_key("pre-export tool", i)), "read tool") == Some(payload(i).as_slice()) {
                tool_hits += 1;
            }
        }
        let mut typed_hits = 0usize;
        for (idx, cas_key) in dep_typed_keys.iter().enumerate() {
            let index = must_ok(u32::try_from(idx), "typed key index fits u32");
            if must_ok(verify.get(cas_key), "read typed").is_some_and(|l| l.bytes == payload(200 + index).as_slice()) {
                typed_hits += 1;
            }
        }
        (prog_hits, tool_hits, typed_hits)
    };

    let (prog, tool, typed) = run_with_linker_failure(true);
    assert_eq!(prog, 6, "pre-export checkpoint must preserve all 6 program CodeRecords across linker failure + GC");
    assert_eq!(tool, 4, "pre-export checkpoint must preserve all 4 toolchain CodeRecords across linker failure + GC");
    assert_eq!(typed, 4, "pre-export checkpoint must preserve all 4 persisted dep Typed records across linker failure + GC");

    let (ctrl_prog, ctrl_tool, ctrl_typed) = run_with_linker_failure(false);
    assert_eq!(ctrl_prog, 0, "Rule 23 control: skipping pre-export checkpoint discards uncommitted program CodeRecords on linker failure");
    assert_eq!(ctrl_tool, 0, "Rule 23 control: skipping pre-export checkpoint discards uncommitted toolchain CodeRecords on linker failure");
    assert_eq!(ctrl_typed, 0, "Rule 23 control: skipping pre-export checkpoint discards uncommitted dep Typed records on linker failure");
}

#[test]
fn format_lto_and_link_phases_lines_render_expected_fields() -> fmt::Result {
    let frame = must_ok(Frame::with_reserve(1 << 20, bstd::mem::Tag::Other), "frame");
    let erased = Erased::new(&frame);
    let mut lto_line = String::new_in(erased.handle());
    format_lto_phases_line(
        &mut lto_line,
        ExportLtoTimes {
            bfs_ns: 12_000_000,
            pgo_ns: 3_000_000,
            inline_ns: 45_000_000,
            prep_ns: 7_000_000,
            emit_ns: 19_000_000,
            lir_hits: 999,
            lir_misses: 1,
            emit_hits: 998,
            emit_misses: 2,
            lto_thin_cache_hits: 998,
            lto_thin_recompiled: 2,
            hot_pgo_opt_bodies: 5,
            mid_opt_bodies: 20,
            cold_fast_bodies: 100,
            direct_isel_hits: 82,
            direct_isel_unsupported: 18,
            pre_emit_lir_dedup_folded: 15,
        },
    )?;
    assert_eq!(
        lto_line.as_str(),
        "lto phases: bfs=12ms pgo=3ms inline=45ms prep=7ms emit=19ms (lir_hit=999/1000 emit_hit=998/1000 lto_thin_cache_hits=998 lto_thin_recompiled=2 hot_opt=5 mid_opt=20 cold_fast=100 direct_isel=82/100 lir_dedup=15)"
    );

    let mut link_line = String::new_in(erased.handle());
    format_link_phases_line(
        &mut link_line,
        11_000_000,
        ExportLinkTimes {
            eh_room_ns: 1_000_000,
            order_ns: 2_000_000,
            fold_ns: 3_000_000,
            reloc_ns: 4_000_000,
            fixups_ns: 5_000_000,
            eh_sections_ns: 6_000_000,
            write_ns: 7_000_000,
            uuid_ns: 8_000_000,
            sign_ns: 9_000_000,
            aot_io_backend: blaze_export::BulkIoBackend::LinuxPwriteFallback,
            aot_parallel_mmap_atoms: 12,
            aot_in_place_patched_atoms: 13,
            aot_full_relink_count: 14,
        },
        10_000_000,
    )?;
    assert_eq!(
        link_line.as_str(),
        "link phases: assemble=11ms eh_room=1ms order=2ms fold=3ms reloc=4ms fixups=5ms eh=6ms write=7ms uuid=8ms sign=9ms io=10ms aot_io_backend=linux-pwrite-fallback aot_parallel_mmap_atoms=12 aot_in_place_patched_atoms=13 aot_full_relink_count=14"
    );
    Ok(())
}

#[test]
fn cli_export_runner_parallel_matches_sequential_macho_and_elf() {
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let shared = heap.shared();

    // Build 64 synthetic ARM64 functions with calls + outside import to exercise parallel
    // folding, relocs, __text write, and Mach-O page signing through `CliExportRunner`.
    let stp: u32 = 0xA9BF_7BFD;
    let mov_fp: u32 = 0x9100_03FD;
    let ldp: u32 = 0xA8C1_7BFD;
    let ret: u32 = 0xD65F_03C0;
    let adrp_x16: u32 = 0x9000_0010;
    let ldr_x16: u32 = 0xF940_0210;
    let blr_x16: u32 = 0xD63F_0200;
    let nop: u32 = 0xD503_201F;

    let num_fns = 64usize;
    let syms: std::vec::Vec<CodeSymbol> = (0..num_fns)
        .map(|i| {
            if i == 0 {
                CodeSymbol::of_name("main")
            } else {
                CodeSymbol::of_name(&std::format!("cli_par_fn_{i}"))
            }
        })
        .collect();
    let mut encoded = with alloc = alloc { crate::guarded::Scratch::with_capacity(num_fns) };
    for i in 0..num_fns {
        let mut r = TierEmitted::new_in(alloc);
        with alloc = alloc {
            r.code.extend_from_slice(&stp.to_le_bytes());
            r.code.extend_from_slice(&mov_fp.to_le_bytes());
            let call_at = must_ok(u32::try_from(r.code.len()), "code offset fits u32");
            let t = must_ok(u32::try_from(r.targets.len()), "target index fits u32");
            r.targets.push(Target { space: Space::Func, symbol: syms[(i + 1) % num_fns] });
            r.code.extend_from_slice(&adrp_x16.to_le_bytes());
            r.code.extend_from_slice(&ldr_x16.to_le_bytes());
            r.code.extend_from_slice(&blr_x16.to_le_bytes());
            r.relocs.push(TierReloc { at: call_at, in_relro: false, kind: TierRelocKind::GotPage21, target: t, addend: 0 });
            r.relocs.push(TierReloc { at: call_at + 4, in_relro: false, kind: TierRelocKind::GotPageOff12, target: t, addend: 0 });
            if i == 0 {
                let exit_at = must_ok(u32::try_from(r.code.len()), "code offset fits u32");
                let exit_sym = CodeSymbol::of_name("exit");
                let te = must_ok(u32::try_from(r.targets.len()), "target index fits u32");
                r.targets.push(Target { space: Space::Outside, symbol: exit_sym });
                let name_at = must_ok(u32::try_from(r.text.len()), "name offset fits u32");
                r.text.extend_from_slice(b"exit");
                r.names.push((exit_sym, name_at, 4));
                r.code.extend_from_slice(&adrp_x16.to_le_bytes());
                r.code.extend_from_slice(&ldr_x16.to_le_bytes());
                r.code.extend_from_slice(&blr_x16.to_le_bytes());
                r.relocs.push(TierReloc { at: exit_at, in_relro: false, kind: TierRelocKind::GotPage21, target: te, addend: 0 });
                r.relocs.push(TierReloc { at: exit_at + 4, in_relro: false, kind: TierRelocKind::GotPageOff12, target: te, addend: 0 });
            }
            for _ in 0..1024 {
                r.code.extend_from_slice(&nop.to_le_bytes());
            }
            r.code.extend_from_slice(&ldp.to_le_bytes());
            r.code.extend_from_slice(&ret.to_le_bytes());
        }
        must_ok(declare_record(&mut r, &TestBuildDeclares), "declare");
        let buf = encode_record(&must_ok(seal_record(r), "seal"), alloc);
        with alloc = alloc { encoded.push(buf); }
    }
    let funcs: std::vec::Vec<RecordFunction<'_>> = syms
        .iter()
        .zip(encoded.iter())
        .map(|(&symbol, bytes)| RecordFunction {
            symbol,
            record: must_ok(read_record(bytes.as_slice()), "view"),
            tier: Tier::Fast,
        })
        .collect();
    let prog = RecordsProgramIn {
        name: "cli_export_runner_test",
        functions: &funcs,
        data: &[],
        entry: Entry::CMain { main: syms[0] },
        panic: Panic::Abort,
        personality: None,
        tls: None,
        profile: None,
        natives: None,
        exports: &[],
        inits: &[],
        bootstrap_init: None,
        symbol_names: &[],
        producer: Some(concat!("blaze ", env!("CARGO_PKG_VERSION"))),
    };

    use bstd::io::{Io, Limits, SimWorld};
    let io = Io::simulated(SimWorld::new(202, Limits::USUAL));
    let workers_4 = must_some(core::num::NonZeroU32::new(4), "4 workers");
    let phases = Phases::new(must_some(io.clock(), "sim clock"));
    let began = phases.now();
    io.with_test_workers(workers_4, |cx| {
        assert_eq!(cx.workers(), 4);
        let runner_1 = CliExportRunner {
            cx,
            workers: must_some(core::num::NonZeroU32::new(1), "1 worker"),
            shared,
            phases: &phases,
            began,
            progress: None,
        };
        let runner_4 = CliExportRunner {
            cx,
            workers: workers_4,
            shared,
            phases: &phases,
            began,
            progress: None,
        };
        for platform in [Platform::MacosArm64, Platform::LinuxArm64] {
            let mut out_1 = with alloc = alloc { crate::guarded::Scratch::new() };
            let mut out_4 = with alloc = alloc { crate::guarded::Scratch::new() };
            let (exp_1, _) = must_ok(
                with alloc = alloc { blaze_export::export_records_par(&prog, platform, &mut out_1, &runner_1) },
                "1-worker export_records_par",
            );
            let (exp_4, _) = must_ok(
                with alloc = alloc { blaze_export::export_records_par(&prog, platform, &mut out_4, &runner_4) },
                "4-worker export_records_par",
            );
            assert_eq!(exp_1, exp_4);
            assert_eq!(out_1.as_slice(), out_4.as_slice(), "CliExportRunner must be byte-identical across worker counts");
        }
    });
}

#[derive(Clone, Copy)]
enum DstIgnore {
    OracleWords,
}
impl bstd::error::Why for DstIgnore {
    fn id(self) -> &'static str {
        match self {
            DstIgnore::OracleWords => "oracle-words: DST oracle formats store error into its failure message",
        }
    }
}
fn dst_result<T, #[blaze::linear] E: fmt::Display>(
    alloc: Alloc<'static>,
    #[blaze::consumes] result: Result<T, E>,
    what: &str,
) -> Result<T, super::error::ErrorText> {
    result.map_err(|e| {
        let words = super::error::ErrorText::format(format_args!("{what}: {e}"), alloc);
        bstd::error::ignored(e, DstIgnore::OracleWords);
        words
    })
}

/// Deterministic simulation test (Rules 23, 43, 51) proving the `LirOnlyCodeStore`
/// write-before-publish protocol across:
/// 1. Mid-walk & post-walk crash-resume at commit boundaries (`Sim::crash()` + reboot): every
///    published `BLZLRS01` pointer on disk has its exact paired `BLZLIR02` under `ReservedTag::Code`.
/// 2. Warm `LirOnlyCodeStore::pointed` hits + `Liveness::Reached` GC sweep (`compact_foreground`):
///    BOTH `BLZLRS01` AND `BLZLIR02` survive GC while unreached records are swept.
/// 3. Legacy dirty store (orphaned `BLZLRS01` without `BLZLIR02`) and `BZCE` isolation (both
///    pointed and direct): `LirOnlyCodeStore::pointed` returns `Ok(None)` without touching `BZCE`.
/// 4. Planted-bug control (`plant_stub_before_lir = true`): the crash-resume oracle catches
///    split-brain immediately.
#[test]
fn lir_stub_write_before_publish_crash_resume_and_gc_dst() {
    with alloc = blaze_own::testing::heap().alloc() {
        run_lir_stub_write_before_publish_dst();
    }
}

fn run_lir_stub_write_before_publish_dst() using alloc: Alloc<'static> {
    use core::time::Duration;
    use blaze_cas::Key as CasKey;
    use blaze_cas::plain::{GRACE_NS, LEASE_NS, Lent, Liveness, Namespace, Settings as StoreSettings};
    use blaze_core::FileName;
    use blaze_core::sim::{Faults, Sim};
    use blaze_emit::{Isa, Os};
    use blaze_ids::ContentId;
    use blaze_keyed::kind::ReservedTag;
    use blaze_ladder::body_ids::Read;
    use blaze_ladder::code_records::{CodeClass, CodeStore};
    use crate::start_list::{Certificate, ListName, Today};
    use crate::store::plain_place::{Facts, StoreAlloc, after_answer, config, open, test_cx as root_cx};
    use crate::store::roots::{keep_program, keep_toolchain};

    let machine = export_lto_machine(Isa { arch: blaze_emit::Arch::Arm64, os: Os::MacOs, lse: true });
    let producer = blaze_ladder::run::make_one::export_lto::LtoProducerId::for_tests(b"dst-lir-stub-test");
    let reads = [Read { fact: [0x17; 32], digest: [0x29; 32] }];

    let open_reached = |sim: Sim, boot: u64, nonce: u64| -> Result<Lent<Sim, StoreAlloc>, super::error::ErrorText> {
        let mut settings = StoreSettings::default();
        settings.durable = true;
        let mut cfg = config(
            must_some(FileName::new("store"), "dir"),
            &settings,
            Facts { boot: Some(boot), nonce },
            alloc,
        );
        cfg.liveness = Liveness::Reached;
        dst_result(alloc, open(sim, cfg, alloc), "open store")
    };

    let stub_for = |seed: u64, id: u32| -> crate::guarded::Scratch<'static, u8> {
        let mut out = crate::guarded::Scratch::with_capacity(32);
        out.extend_from_slice(LIR_STUB_MAGIC);
        out.extend_from_slice(&seed.to_le_bytes());
        out.extend_from_slice(&id.to_le_bytes());
        out
    };
    let lir_for = |seed: u64, id: u32| -> crate::guarded::Scratch<'static, u8> {
        let mut out = crate::guarded::Scratch::with_capacity(48);
        out.extend_from_slice(b"BLZLIR02");
        out.extend_from_slice(&seed.to_le_bytes());
        out.extend_from_slice(&id.to_le_bytes());
        out.extend_from_iter((0..24u8).map(|k| k.wrapping_add(id.to_le_bytes()[0]).wrapping_mul(19)));
        out
    };
    let inst_key_for = |seed: u64, id: u32| -> CodeKey {
        let mut buf = [0u8; 12];
        buf[..8].copy_from_slice(&seed.to_le_bytes());
        buf[8..].copy_from_slice(&id.to_le_bytes());
        CodeKey(ContentId::of("dst lir stub inst", &buf))
    };
    let ctx_for = |seed: u64, id: u32| -> LirKeyCtx<'_> {
        let mut buf = [0u8; 12];
        buf[..8].copy_from_slice(&seed.to_le_bytes());
        buf[8..].copy_from_slice(&id.to_le_bytes());
        LirKeyCtx {
            producer_digest: producer,
            machine,
            symbol: CodeSymbol(ContentId::of("dst lir stub sym", &buf).0),
            body_key: ContentId::of("dst lir stub body", &buf).0,
            reads: &reads,
        }
    };

    let run_schedule = |seed: u64, plant_split_brain: bool| -> Result<(), super::error::ErrorText> {
        let mut sim = Sim::new(seed, Faults::default());
        let mut boot = 1u64;
        let mut nonce = 1u64;

        // --- Phase 1: Mid-walk writes with periodic commit boundaries + tail uncommitted crash ---
        let committed_rows = 4u32;
        let total_rows = 6u32;
        let isolated_lir_id = 100u32;
        {
            let lent = open_reached(sim, boot, nonce)?;
            nonce += 1;
            // Seed an unreached canary record in its OWN segment so GC is guaranteed to sweep it.
            let canary_key = CasKey(ContentId::of("dst gc canary", &seed.to_le_bytes()));
            dst_result(alloc, lent.put(&canary_key, Namespace::LOCAL, ReservedTag::Code.tag(), b"unrooted-canary"), "put canary")?;
            dst_result(alloc, lent.commit(), "commit canary segment")?;

            let mut codes = HomeCodeStore::new(&lent);
            // Put one `BLZLIR02` in its OWN segment before its `BLZLRS01`+pointer in the next
            // segment (simulating a `COMMIT_BYTES` flush between `put_lir_payload` and `put`):
            // if warm `pointed` failed to re-root `BLZLIR02`, GC would sweep its entire segment!
            {
                let iso_stub = stub_for(seed, isolated_lir_id);
                let iso_lir = lir_for(seed, isolated_lir_id);
                let iso_content = blaze_ladder::code_records::content_key(iso_stub.as_slice());
                let iso_inst = inst_key_for(seed, isolated_lir_id);
                let iso_ctx = ctx_for(seed, isolated_lir_id);
                let iso_lir_key = CodeKey(ContentId(iso_ctx.key_for(iso_content)));
                dst_result(alloc, codes.put_lir_payload(CodeClass::Program, iso_lir_key, iso_lir.as_slice()), "put isolated BLZLIR02")?;
                dst_result(alloc, lent.commit(), "commit isolated BLZLIR02 segment")?;
                dst_result(alloc, codes.put(CodeClass::Program, iso_content, iso_stub.as_slice()), "put isolated stub")?;
                dst_result(alloc, codes.point(CodeClass::Program, lir_stub_ptr_key(iso_inst), iso_content), "point isolated stub")?;
                dst_result(alloc, lent.commit(), "commit isolated stub segment")?;
            }

            for id in 0..total_rows {
                let stub = stub_for(seed, id);
                let lir = lir_for(seed, id);
                let stub_content = blaze_ladder::code_records::content_key(stub.as_slice());
                let inst = inst_key_for(seed, id);
                let ctx = ctx_for(seed, id);
                let class = if id % 2 == 0 { CodeClass::Program } else { CodeClass::Toolchain };
                {
                    let mut store = LirOnlyCodeStore::new(&mut codes, true, Some(ctx));
                    if plant_split_brain {
                        store.plant_stub_before_lir_for_test();
                    } else {
                        store.stage_lir(None, lir.as_slice());
                    }
                    dst_result(alloc, store.put(class, stub_content, stub.as_slice()), "put stub")?;
                    dst_result(alloc, store.point(class, inst, stub_content), "point stub")?;
                }
                // Commit after row 1 and row 3 (rows 0..4 durable); leave rows 4..6 uncommitted!
                if id == 1 || id == committed_rows - 1 {
                    dst_result(alloc, lent.commit(), "mid-walk commit")?;
                }
            }
            drop(codes);
            sim = lent.into_store().into_driver();
        }
        // Simulate hard crash + reboot right after mid-walk commit with uncommitted tail.
        sim.crash();
        boot += 1;

        // --- Phase 2: Crash-resume oracle & warm hit re-rooting ---
        {
            let lent = open_reached(sim, boot, nonce)?;
            nonce += 1;
            let mut codes = HomeCodeStore::new(&lent);
            for id in (0..total_rows).chain(core::iter::once(isolated_lir_id)) {
                let stub = stub_for(seed, id);
                let lir = lir_for(seed, id);
                let expected_content = blaze_ladder::code_records::content_key(stub.as_slice());
                let inst = inst_key_for(seed, id);
                let ctx = ctx_for(seed, id);
                let should_be_committed = id < committed_rows || id == isolated_lir_id;

                // Raw store oracle: ANY published `BLZLRS01` pointer on disk MUST have its
                // paired `BLZLIR02` present under `ReservedTag::Code` with exact bytes!
                if let Some(raw_target) = dst_result(alloc, codes.pointed(lir_stub_ptr_key(inst)), "raw pointed")? {
                    let lir_key = CasKey(ContentId(ctx.key_for(raw_target)));
                    let Some(lir_rec) = dst_result(alloc, lent.get(&lir_key), "oracle read BLZLIR02")? else {
                        return Err(super::error::ErrorText::format(format_args!("seed {seed} id {id}: split-brain! published BLZLRS01 pointer without paired BLZLIR02"), alloc));
                    };
                    if !ReservedTag::Code.is(lir_rec.tag) || lir_rec.bytes != lir.as_slice() {
                        return Err(super::error::ErrorText::format(format_args!("seed {seed} id {id}: paired BLZLIR02 tag/bytes mismatch"), alloc));
                    }
                }

                // `LirOnlyCodeStore::pointed` must hit for committed rows and re-root
                // both `BLZLRS01` and `BLZLIR02`, and cleanly miss for uncommitted rows 4..6.
                let store = LirOnlyCodeStore::new(&mut codes, true, Some(ctx));
                let got_target = dst_result(alloc, store.pointed(inst), "resume pointed")?;
                if should_be_committed {
                    if got_target != Some(expected_content) {
                        return Err(super::error::ErrorText::format(format_args!("seed {seed} id {id}: expected committed BLZLRS01 hit, got {got_target:?}"), alloc));
                    }
                    let got_stub = dst_result(alloc, store.get(expected_content), "resume get stub")?;
                    if got_stub != Some(stub.as_slice()) {
                        return Err(super::error::ErrorText::format(format_args!("seed {seed} id {id}: committed BLZLRS01 bytes mismatch"), alloc));
                    }
                } else if got_target.is_some() {
                    return Err(super::error::ErrorText::format(format_args!("seed {seed} id {id}: uncommitted tail row survived crash unexpectedly"), alloc));
                }
            }

            // Root ONLY what the warm `LirOnlyCodeStore::pointed` hits reached (`keep_program`
            // + empty `keep_toolchain`), proving warm hits explicitly re-root BOTH `BLZLRS01`
            // AND `BLZLIR02` (including `isolated_lir_id` whose `BLZLIR02` lives in its own segment!).
            let walked = codes.reached();
            for id in (0..committed_rows).chain(core::iter::once(isolated_lir_id)) {
                let stub = stub_for(seed, id);
                let expected_content = blaze_ladder::code_records::content_key(stub.as_slice());
                let ctx = ctx_for(seed, id);
                let expected_lir_cas = CasKey(ContentId(ctx.key_for(expected_content)));
                if !walked.contains(&expected_lir_cas) {
                    return Err(super::error::ErrorText::format(format_args!("seed {seed} id {id}: warm pointed hit did not re-root BLZLIR02 in HomeCodeStore::reached"), alloc));
                }
            }
            let tool_made = codes.toolchain_made();
            drop(codes);
            let ids_table = CasKey(ContentId::of("dst lir ids", &seed.to_le_bytes()));
            dst_result(alloc, lent.put(&ids_table, Namespace::LOCAL, ReservedTag::Drive.tag(), b"ids"), "put ids")?;
            let shape = ContentId::of("dst lir shape", &seed.to_le_bytes());
            let today = Today {
                certificate: Certificate::for_tests([0x77; 32]),
                name: ListName::of(&shape),
                tables: [ids_table, ids_table],
            };
            let _ = dst_result(alloc, keep_program(&lent, &today, None, &walked), "keep_program")?;
            let _ = dst_result(alloc, keep_toolchain(&lent, blaze_toolchain::PINNED, &tool_made, &[]), "keep_toolchain")?;
            dst_result(alloc, after_answer(&root_cx(), &lent, 0), "after_answer warm")?;
            sim = lent.into_store().into_driver();
        }

        // --- Phase 3: Advance past young-segment protection (`WINDOW`) + LEASE_NS/GRACE_NS and run foreground GC sweep ---
        for g in 0..=blaze_cas::plain::WINDOW {
            let bump_lent = open_reached(sim, boot, nonce)?;
            nonce += 1;
            let k = CasKey(ContentId::of("dst lir gc bump", &g.to_le_bytes()));
            dst_result(alloc, bump_lent.put(&k, Namespace::LOCAL, ReservedTag::Code.tag(), b"bump"), "put gc bump")?;
            dst_result(alloc, bump_lent.commit(), "commit gc bump")?;
            sim = bump_lent.into_store().into_driver();
        }
        sim.advance(Duration::from_nanos(LEASE_NS.max(GRACE_NS)) + Duration::from_secs(60));
        {
            let gc_lent = open_reached(sim, boot, nonce)?;
            nonce += 1;
            let _ = dst_result(alloc, gc_lent.compact_foreground(32), "compact_foreground")?;
            sim = gc_lent.into_store().into_driver();
        }

        // --- Phase 4: Verify BOTH BLZLRS01 AND BLZLIR02 survived GC, canary was swept,
        //     AND legacy dirty orphan stub + BZCE isolation hold ---
        {
            let lent = open_reached(sim, boot, nonce)?;
            let canary_key = CasKey(ContentId::of("dst gc canary", &seed.to_le_bytes()));
            if dst_result(alloc, lent.get(&canary_key), "check canary")?.is_some() {
                return Err(super::error::ErrorText::format(format_args!("seed {seed}: unrooted canary was not swept by GC"), alloc));
            }
            let mut codes = HomeCodeStore::new(&lent);
            for id in (0..committed_rows).chain(core::iter::once(isolated_lir_id)) {
                let stub = stub_for(seed, id);
                let lir = lir_for(seed, id);
                let expected_content = blaze_ladder::code_records::content_key(stub.as_slice());
                let inst = inst_key_for(seed, id);
                let ctx = ctx_for(seed, id);
                let lir_key = CasKey(ContentId(ctx.key_for(expected_content)));

                let Some(lir_rec) = dst_result(alloc, lent.get(&lir_key), "post-gc read BLZLIR02")? else {
                    return Err(super::error::ErrorText::format(format_args!("seed {seed} id {id}: BLZLIR02 swept by GC despite warm pointed hit"), alloc));
                };
                if !ReservedTag::Code.is(lir_rec.tag) || lir_rec.bytes != lir.as_slice() {
                    return Err(super::error::ErrorText::format(format_args!("seed {seed} id {id}: post-gc BLZLIR02 corrupt"), alloc));
                }
                let store = LirOnlyCodeStore::new(&mut codes, true, Some(ctx));
                if dst_result(alloc, store.pointed(inst), "post-gc pointed")? != Some(expected_content) {
                    return Err(super::error::ErrorText::format(format_args!("seed {seed} id {id}: BLZLRS01 lost after GC"), alloc));
                }
                if dst_result(alloc, store.get(expected_content), "post-gc get stub")? != Some(stub.as_slice()) {
                    return Err(super::error::ErrorText::format(format_args!("seed {seed} id {id}: BLZLRS01 bytes corrupt after GC"), alloc));
                }
            }

            // Legacy dirty store: orphaned `BLZLRS01` pointer without paired `BLZLIR02`
            // must return `Ok(None)` so walk self-heals cleanly.
            let orphan_stub = stub_for(seed, 999);
            let orphan_content = blaze_ladder::code_records::content_key(orphan_stub.as_slice());
            let orphan_inst = inst_key_for(seed, 999);
            let orphan_ctx = ctx_for(seed, 999);
            dst_result(alloc, codes.put(CodeClass::Program, orphan_content, orphan_stub.as_slice()), "put orphan stub")?;
            dst_result(alloc, codes.point(CodeClass::Program, lir_stub_ptr_key(orphan_inst), orphan_content), "point orphan stub")?;

            // `BZCE` isolation: both pointed and direct unpointed `BZCE` records from
            // `blaze run` / `blaze test` must be invisible to `lir_only_instance = true`
            // while remaining intact for raw `HomeCodeStore` and `lir_only_instance = false`.
            let bzce_bytes = b"BZCEtest-run-record";
            let bzce_content = CodeKey(ContentId::of("dst bzce content", &seed.to_le_bytes()));
            let bzce_inst = CodeKey(ContentId::of("dst bzce inst", &seed.to_le_bytes()));
            let bzce_direct = CodeKey(ContentId::of("dst bzce direct", &seed.to_le_bytes()));
            dst_result(alloc, codes.put(CodeClass::Program, bzce_content, bzce_bytes), "put bzce")?;
            dst_result(alloc, codes.point(CodeClass::Program, bzce_inst, bzce_content), "point bzce")?;
            dst_result(alloc, codes.put(CodeClass::Program, bzce_direct, bzce_bytes), "put direct bzce")?;

            {
                let lir_store = LirOnlyCodeStore::new(&mut codes, true, Some(orphan_ctx));
                if dst_result(alloc, lir_store.pointed(orphan_inst), "orphan pointed")?.is_some() {
                    return Err(super::error::ErrorText::format(format_args!("seed {seed}: legacy orphaned BLZLRS01 was not self-healed as None"), alloc));
                }
                if dst_result(alloc, lir_store.pointed(bzce_inst), "bzce pointed")?.is_some() {
                    return Err(super::error::ErrorText::format(format_args!("seed {seed}: pointed BZCE leaked into LirOnlyCodeStore"), alloc));
                }
                if dst_result(alloc, lir_store.get(bzce_content), "bzce get")?.is_some() {
                    return Err(super::error::ErrorText::format(format_args!("seed {seed}: BZCE bytes leaked via LirOnlyCodeStore::get"), alloc));
                }
                if dst_result(alloc, lir_store.pointed(bzce_direct), "bzce direct pointed")?.is_some() {
                    return Err(super::error::ErrorText::format(format_args!("seed {seed}: direct BZCE leaked via pointed"), alloc));
                }
                if dst_result(alloc, lir_store.get(bzce_direct), "bzce direct get")?.is_some() {
                    return Err(super::error::ErrorText::format(format_args!("seed {seed}: direct BZCE leaked via get after miss"), alloc));
                }
            }
            if dst_result(alloc, codes.pointed(bzce_inst), "raw bzce pointed")? != Some(bzce_content) {
                return Err(super::error::ErrorText::format(format_args!("seed {seed}: raw HomeCodeStore BZCE pointer corrupted"), alloc));
            }
            {
                let full_store = LirOnlyCodeStore::new(&mut codes, false, None);
                if dst_result(alloc, full_store.pointed(bzce_inst), "full bzce pointed")? != Some(bzce_content) {
                    return Err(super::error::ErrorText::format(format_args!("seed {seed}: EmitMode::Full store failed to resolve BZCE"), alloc));
                }
            }
        }
        Ok(())
    };

    for seed in 1..=12u64 {
        if let Err(why) = run_schedule(seed, false) {
            panic!("LirOnlyCodeStore DST failed on seed {seed}: {why}");
        }
    }

    // Planted-bug control (Rules 23, 43): skipping `BLZLIR02` write-before-publish MUST be caught!
    let planted = run_schedule(1, true);
    assert!(
        planted.is_err(),
        "planted-bug control failed: DST oracle did not catch split-brain when plant_stub_before_lir = true"
    );
}

#[test]
fn walk_edge_cache_persists_separates_exact_cert_vs_closed_and_refuses_corrupt() {
    let heap = blaze_own::testing::heap();
    let frame = must_ok(Frame::with_reserve(1 << 20, bstd::mem::Tag::Other), "frame");
    let erased = Erased::new(&frame);
    let alloc = erased.handle();

    let sim = Sim::new(7, Faults::default());
    let mut cfg = config(
        must_some(FileName::new("store"), "dir"),
        &StoreSettings::default(),
        Facts { boot: Some(1), nonce: 1 },
        heap.alloc(),
    );
    cfg.liveness = Liveness::Reached;
    let lent = must_ok(open(sim, cfg, heap.alloc()), "open store");

    let shape = blaze_ids::ContentId::of("walk edge test shape", b"bin");
    let cert_a = [0x11u8; 32];
    let cert_b = [0x22u8; 32];
    let closed_a = [0x33u8; 32];
    let closed_b = [0x44u8; 32];
    let producer = [0x55u8; 32];
    let verified = crate::test_cache::VerifiedCache::new(heap.alloc());
    let mut roots = with alloc = alloc { crate::guarded::Scratch::new() };

    // Cold load: empty cache.
    let mut rec = must_ok(WalkEdgeRecorder::load_in(
        &lent,
        shape,
        cert_a,
        closed_a,
        producer,
        &verified,
        &mut roots,
        &frame,
        alloc,
        heap,
    ), "cold load");
    assert!(rec.prev.is_empty());
    assert!(!rec.prev_closed_only);

    let sym_closed = CodeSymbol([0xAAu8; 32]);
    let digest_closed = [0xA1u8; 32];
    let sym_ws = CodeSymbol([0xBBu8; 32]);
    let digest_ws = [0xB1u8; 32];
    let callee_closed: &[(ItemKey, &[u8])] = &[(ItemKey(10), b"std::io")];
    let callee_ws: &[(ItemKey, &[u8])] = &[(ItemKey(20), b"app::main")];

    must_ok(rec.next_full
        .insert(sym_closed, digest_closed, callee_closed, &[], &[], &[], alloc), "insert full closed");
    must_ok(rec.next_full
        .insert(sym_ws, digest_ws, callee_ws, &[], &[], &[], alloc), "insert full ws");
    must_ok(rec.next_closed
        .insert(sym_closed, digest_closed, callee_closed, &[], &[], &[], alloc), "insert closed only");

    must_ok(rec.save_into(&lent, shape, cert_a, closed_a, producer, &mut roots, &frame, heap), "save BLZCEG01");

    // 0-edit warm rebuild (`cert_a`, `closed_a`): hits exact-cert full cache (both rows!).
    let warm_exact = must_ok(WalkEdgeRecorder::load_in(
        &lent,
        shape,
        cert_a,
        closed_a,
        producer,
        &verified,
        &mut roots,
        &frame,
        alloc,
        heap,
    ), "exact cert load");
    assert!(!warm_exact.prev_closed_only);
    assert!(warm_exact.prev.get(sym_closed, digest_closed).is_some());
    assert!(warm_exact.prev.get(sym_ws, digest_ws).is_some());

    // 1-line workspace edit (`cert_b`, `closed_a`): hits settled closed cache ONLY!
    let warm_edit = must_ok(WalkEdgeRecorder::load_in(
        &lent,
        shape,
        cert_b,
        closed_a,
        producer,
        &verified,
        &mut roots,
        &frame,
        alloc,
        heap,
    ), "closed crates load");
    assert!(warm_edit.prev_closed_only);
    assert!(warm_edit.prev.get(sym_closed, digest_closed).is_some());
    assert!(warm_edit.prev.get(sym_ws, digest_ws).is_none());

    // Dependency/toolchain change (`cert_b`, `closed_b`): misses cleanly.
    let cold_dep = must_ok(WalkEdgeRecorder::load_in(
        &lent,
        shape,
        cert_b,
        closed_b,
        producer,
        &verified,
        &mut roots,
        &frame,
        alloc,
        heap,
    ), "dep change miss");
    assert!(cold_dep.prev.is_empty());

    // Corrupt `BLZCEG01` payload under pointer must be refused cleanly (Rule 3).
    let corrupt_ptr = walk_edge_cache_ptr_key(shape, [0x99u8; 32], producer, false);
    let corrupt_bytes = b"NOT_BLZCEG01";
    let corrupt_rec = walk_edge_cache_rec_key(corrupt_bytes);
    let tag = blaze_keyed::kind::ReservedTag::Drive.tag();
    must_ok(lent.put(&corrupt_rec, Namespace::LOCAL, tag, corrupt_bytes), "put corrupt");
    must_ok(lent.point(tag, &corrupt_ptr, &corrupt_rec), "point corrupt");
    bstd::test::assert_err(WalkEdgeRecorder::load_in(
        &lent,
        shape,
        [0x99u8; 32],
        closed_b,
        producer,
        &verified,
        &mut roots,
        &frame,
        alloc,
        heap,
    ));
}

#[test]
fn lpt_assemble_dispatch_order_places_largest_first_with_deterministic_symbol_tiebreak() {
    let frame = must_ok(Frame::with_reserve(1 << 20, bstd::mem::Tag::Other), "frame");
    let erased = Erased::new(&frame);
    let alloc = erased.handle();

    let small = [1u8; 8];
    let med_a = [2u8; 32];
    let med_b = [3u8; 32];
    let huge = [4u8; 256];

    let sym_hi = CodeSymbol([0xFFu8; 32]);
    let sym_lo = CodeSymbol([0x01u8; 32]);
    let sym_mid = CodeSymbol([0x55u8; 32]);

    let inputs = [
        AssembleRowInput {
            symbol: sym_hi,
            tabled: ItemKey(1),
            kind: RowKind::Instance,
            payload: AssemblePayload::Entry { entry_bytes: &small },
        },
        AssembleRowInput {
            symbol: sym_hi,
            tabled: ItemKey(2),
            kind: RowKind::Instance,
            payload: AssemblePayload::LtoCached { raw_lto_bytes: &med_a },
        },
        AssembleRowInput {
            symbol: sym_lo,
            tabled: ItemKey(3),
            kind: RowKind::Instance,
            payload: AssemblePayload::LtoCached { raw_lto_bytes: &med_b },
        },
        AssembleRowInput {
            symbol: sym_mid,
            tabled: ItemKey(4),
            kind: RowKind::Instance,
            payload: AssemblePayload::UnbuiltStub { stub_bytes: &huge },
        },
    ];

    let order = with alloc = alloc { lpt_assemble_dispatch_order(&inputs) };
    // Row 3 (256B) first, then tie between row 2 (32B, sym_lo) before row 1 (32B, sym_hi),
    // then row 0 (8B) last.
    assert_eq!(order.as_slice(), &[3, 2, 1, 0]);
}

#[test]
fn read_existing_output_file_treats_only_not_found_as_absent_and_surfaces_io_errors() {
    use bstd::io::{Io, Limits, SimWorld};

    let heap = blaze_own::testing::heap();
    let io = Io::simulated(SimWorld::new(303, Limits::USUAL));
    let fs = must_some(io.fs(), "sim fs");
    let workers_1 = must_some(core::num::NonZeroU32::new(1), "1 worker");
    io.with_test_workers(workers_1, |cx| {
        let frame = must_ok(Frame::with_reserve(1 << 20, bstd::mem::Tag::Other), "frame");
        // Cold path: missing file returns Ok(None).
        let missing = must_ok(read_existing_output_file(cx, &fs, "out/app.blaze-slots", &frame, "missing", heap), "NotFound must map to Ok(None)");
        assert!(missing.is_none());

        // Existing regular file returns Ok(Some(bytes)).
        let file_path = must_ok(Path::new("out/app"), "path");
        must_ok(fs.root()
            .publish(cx, &file_path, Content::bytes(b"macho-bytes"), Durable::No), "publish file");
        let read = read_existing_output_file(cx, &fs, "out/app", &frame, "present", heap);
        let present = must_some(must_ok(read, "present file"), "Some(bytes)");
        assert_eq!(present.as_slice(), b"macho-bytes");

        // Rule 3: reading a directory path (IsADirectory) or invalid path MUST return Err, not Ok(None).
        bstd::test::assert_err(read_existing_output_file(cx, &fs, "out", &frame, "dir", heap));
        bstd::test::assert_err(read_existing_output_file(cx, &fs, "", &frame, "bad", heap));
    });
}

#[test]
fn make_unbuilt_stub_record_resets_row_scratch_and_returns_decodable_shared_record() {
    let heap = blaze_own::testing::heap();
    let mut row_scratch = must_ok(Frame::with_reserve(1 << 20, bstd::mem::Tag::Other), "row scratch");
    let sym = CodeSymbol::of_name("unbuilt_cold_callee");
    let mut first_used = 0usize;
    for i in 0..32usize {
        // A `match`, not `.expect`: the error is must-handle, and `expect` would drop it.
        let bytes = match make_unbuilt_stub_record(blaze_emit::Arch::Arm64, sym, format_args!("blaze build: called unbuilt function #{i}"), &mut row_scratch, heap) {
            Ok(bytes) => bytes,
            Err(e) => panic!("stub record: {e}"),
        };
        let view = must_ok(read_record(bytes.as_slice()), "decode stub RecordView");
        assert_eq!(view.position_slots(), 0);
        assert_eq!(view.code().len(), 14 * 4);
        let reason = crate::unbuilt_stub::reason(bytes.as_slice());
        let expected = blaze_own::text::format(&row_scratch, core::format_args!("blaze build: called unbuilt function #{i}"));
        assert_eq!(reason, expected.as_str());
        if i == 0 {
            first_used = row_scratch.used();
        } else {
            // `row_scratch` is reset before each stub so repeated calls never grow linearly.
            assert!(row_scratch.used() <= first_used.saturating_add(64));
        }
    }
}

/// The export walk's stub keeps a why longer than the old 512-byte cap whole (issue #3043) on
/// both AArch64 (`bzcode09`) and x86-64 (`bzcode10`).
#[test]
fn make_unbuilt_stub_record_keeps_a_long_why_whole() {
    let heap = blaze_own::testing::heap();
    let mut row_scratch = must_ok(Frame::with_reserve(1 << 20, bstd::mem::Tag::Other), "row scratch");
    let sym = CodeSymbol::of_name("unbuilt_cold_callee");
    let why = "the head of `variadics_please::AllTuplesParsed` it reads could not be frozen; ".repeat(12);
    assert!(why.len() > 512);
    for arch in [blaze_emit::Arch::Arm64, blaze_emit::Arch::X86_64] {
        let bytes = match make_unbuilt_stub_record(arch, sym, format_args!("blaze build: called unbuilt function: {why}END"), &mut row_scratch, heap) {
            Ok(bytes) => bytes,
            Err(e) => panic!("stub record ({arch:?}): {e}"),
        };
        let reason = crate::unbuilt_stub::reason(bytes.as_slice());
        assert_eq!(reason, std::format!("blaze build: called unbuilt function: {why}END"));
    }
}

#[test]
fn export_put_flusher_commits_at_batch_threshold_and_flushes_remainder() {
    use blaze_cas::Key as CasKey;
    use blaze_cas::plain::{Liveness, Namespace, Settings as StoreSettings};
    use blaze_core::FileName;
    use blaze_core::sim::{Faults, Sim};
    use blaze_ids::ContentId;
    use blaze_keyed::kind::ReservedTag;
    use crate::store::plain_place::{Facts, config, open};

    assert_eq!(EXPORT_PUT_FLUSH_BATCH, 4096);

    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let open_proc = |sim: Sim, nonce: u64| {
        let mut cfg = config(
            must_some(FileName::new("store"), "dir"),
            &StoreSettings::default(),
            Facts { boot: Some(1), nonce },
            alloc,
        );
        cfg.liveness = Liveness::Reached;
        must_ok(open(sim, cfg, alloc), "open store")
    };

    let sim = Sim::new(404, Faults::default());
    let lent = open_proc(sim, 1);
    let mut codes = HomeCodeStore::new(&lent);
    let mut flusher = ExportPutFlusher::new(EXPORT_PUT_FLUSH_BATCH);

    let k1 = CasKey(ContentId::of("export put flusher test", b"rec-1"));
    let k2 = CasKey(ContentId::of("export put flusher test", b"rec-2"));
    let k3 = CasKey(ContentId::of("export put flusher test", b"rec-3"));
    let tag = ReservedTag::Code.tag();

    // Accumulating up to `EXPORT_PUT_FLUSH_BATCH - 1` must NOT trigger a commit yet.
    must_ok(lent.put(&k1, Namespace::LOCAL, tag, b"code-record-1"), "put k1");
    assert!(!must_ok(flusher.record_and_maybe_flush(EXPORT_PUT_FLUSH_BATCH - 1, &mut codes), "below threshold"));
    assert_eq!(flusher.unflushed_puts, EXPORT_PUT_FLUSH_BATCH - 1);
    assert!(lent.needs_commit());
    assert_eq!(lent.counts().commits, 0);

    // Reaching `EXPORT_PUT_FLUSH_BATCH` triggers `codes.commit_and_pin_if_needed()` and resets `unflushed_puts`.
    must_ok(lent.put(&k2, Namespace::LOCAL, tag, b"code-record-2"), "put k2");
    assert!(must_ok(flusher.record_and_maybe_flush(1, &mut codes), "at threshold"));
    assert_eq!(flusher.unflushed_puts, 0);
    assert!(!lent.needs_commit());
    assert_eq!(lent.counts().commits, 1);

    // Partial remainder below threshold is committed on explicit walk-exit flush.
    must_ok(lent.put(&k3, Namespace::LOCAL, tag, b"code-record-3"), "put k3");
    assert!(!must_ok(flusher.record_and_maybe_flush(1, &mut codes), "remainder below threshold"));
    assert_eq!(flusher.unflushed_puts, 1);
    assert!(lent.needs_commit());
    assert!(must_ok(flusher.flush(&mut codes), "closing flush"));
    assert_eq!(flusher.unflushed_puts, 0);
    assert!(!lent.needs_commit());
    assert_eq!(lent.counts().commits, 2);

    // Repeated flush with `unflushed_puts == 0` is a no-op (zero extra commits).
    assert!(!must_ok(flusher.flush(&mut codes), "noop flush"));
    assert_eq!(lent.counts().commits, 2);

    // Reopen store without calling closing `after_answer` (simulating mid-build exit/cancel):
    // all periodically and exit-flushed records are durable in CAS.
    drop(codes);
    let sim = lent.into_store().into_driver();
    let verify = open_proc(sim, 2);
    assert_eq!(must_ok(verify.get(&k1), "get k1").map(|l| l.bytes), Some(&b"code-record-1"[..]));
    assert_eq!(must_ok(verify.get(&k2), "get k2").map(|l| l.bytes), Some(&b"code-record-2"[..]));
    assert_eq!(must_ok(verify.get(&k3), "get k3").map(|l| l.bytes), Some(&b"code-record-3"[..]));
}

#[test]
fn jit_root_budget_commits_boot_tables_once() {
    let run_jit_budget = |commit_budget: bool| -> (bool, bool, bool, bool, bool) {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let open_proc = |sim: Sim, nonce: u64| {
            let mut cfg = config(
                must_some(FileName::new("store"), "dir"),
                &StoreSettings::default(),
                Facts { boot: Some(1), nonce },
                alloc,
            );
            cfg.liveness = Liveness::Reached;
            must_ok(open(sim, cfg, alloc), "open store")
        };

        let picked = run_package::Program {
            package: "jit-demo",
            bin: "jit-demo",
            manifest: "Cargo.toml",
            root: "src/main.rs",
            edition: "2024",
        };
        let ws_id = Some(ContentId::of("jit budget test ws", b"demo"));
        let crate_key = blaze_id::CrateItemKey(ContentId::of("jit budget test crate", b"jit-demo"));
        let build_shape = build_program_shape(&picked, ws_id, crate_key);
        let jit_boot_shape = ContentId::of(JIT_BUILD_SHAPE, &build_shape.0);

        let ids_table = CasKey(ContentId::of("jit budget test ids", b"table"));
        let native_cas = CasKey(ContentId::of("jit budget test native", b"image"));
        let pgo_ptr = CasKey(ContentId::of("jit budget test pgo ptr", b"ptr"));
        let pgo_rec = CasKey(ContentId::of("jit budget test pgo rec", b"rec"));
        let canary = CasKey(ContentId::of("jit budget test canary", b"unrooted"));

        let sim = Sim::new(505, Faults::default());
        let lent = open_proc(sim, 1);
        let tag = ReservedTag::Drive.tag();

        // Place the unrooted canary in its own committed segment so GC sweeps it cleanly.
        must_ok(lent.put(&canary, Namespace::LOCAL, tag, b"unrooted-jit-canary"), "put canary");
        must_ok(lent.commit(), "commit canary segment");

        must_ok(lent.put(&ids_table, Namespace::LOCAL, tag, b"jit-run-ids-bytes"), "put ids");
        must_ok(lent.put(&native_cas, Namespace::LOCAL, tag, b"jit-native-image-bytes"), "put native");
        must_ok(lent.put(&pgo_ptr, Namespace::LOCAL, tag, b"jit-pgo-ptr-bytes"), "put pgo ptr");
        must_ok(lent.put(&pgo_rec, Namespace::LOCAL, tag, b"jit-pgo-rec-bytes"), "put pgo rec");

        let jit_today = crate::start_list::Today {
            certificate: crate::start_list::Certificate::for_tests([0x5Au8; 32]),
            name: crate::start_list::ListName::of(&jit_boot_shape),
            tables: [ids_table, native_cas],
        };
        let extra_keys = with alloc = alloc {
            let mut keys = crate::guarded::Scratch::with_capacity(2);
            keys.extend_from_slice(&[pgo_ptr, pgo_rec]);
            keys
        };

        if commit_budget {
            let _committed: JitRootsCommitted =
                must_ok(JitRootBudget::new(jit_today, extra_keys).commit_boot_only(&lent, heap), "commit boot roots");
        }
        must_ok(after_answer(&test_cx(), &lent, 0), "commit jit build");
        let mut sim = lent.into_store().into_driver();

        // Advance past lease + grace and run two GC compaction rounds.
        sim.advance(Duration::from_nanos(LEASE_NS.max(GRACE_NS)) + Duration::from_secs(60));
        let gc1 = open_proc(sim, 2);
        let _ = must_ok(gc1.compact_foreground(32), "gc1");
        let mut sim = gc1.into_store().into_driver();
        sim.advance(Duration::from_nanos(GRACE_NS) + Duration::from_secs(60));
        let gc2 = open_proc(sim, 3);
        let _ = must_ok(gc2.compact_foreground(32), "gc2");
        let sim = gc2.into_store().into_driver();

        let verify = open_proc(sim, 4);
        let has_ids = must_ok(verify.get(&ids_table), "read ids").is_some_and(|l| l.bytes == b"jit-run-ids-bytes");
        let has_native = must_ok(verify.get(&native_cas), "read native").is_some_and(|l| l.bytes == b"jit-native-image-bytes");
        let has_pgo_ptr = must_ok(verify.get(&pgo_ptr), "read pgo ptr").is_some_and(|l| l.bytes == b"jit-pgo-ptr-bytes");
        let has_pgo_rec = must_ok(verify.get(&pgo_rec), "read pgo rec").is_some_and(|l| l.bytes == b"jit-pgo-rec-bytes");
        let has_canary = must_ok(verify.get(&canary), "read canary").is_some();
        (has_ids, has_native, has_pgo_ptr, has_pgo_rec, has_canary)
    };

    let (has_ids, has_native, has_pgo_ptr, has_pgo_rec, has_canary) = run_jit_budget(true);
    assert!(has_ids, "JitRootBudget::commit_boot_only must root RunIds table across GC");
    assert!(has_native, "JitRootBudget::commit_boot_only must root NativeImage across GC");
    assert!(has_pgo_ptr, "JitRootBudget::commit_boot_only must root PGO pointer across GC");
    assert!(has_pgo_rec, "JitRootBudget::commit_boot_only must root PGO record across GC");
    assert!(!has_canary, "unrooted canary must be swept by GC");

    // Rule 23 control: skipping JitRootBudget::commit_boot_only sweeps all four boot records.
    let (c_ids, c_native, c_pgo_ptr, c_pgo_rec, c_canary) = run_jit_budget(false);
    assert!(!c_ids && !c_native && !c_pgo_ptr && !c_pgo_rec && !c_canary);
}

/// Regression DST + planted-bug control (Rules 23, 43, 51): proves that `BLZLIR02` payloads
/// produced or observed during `export_walk` (both warm `LirOnlyCodeStore::pointed` ->
/// `has_and_reach_code` hits AND cold `LirOnlyCodeStore::put` -> `put_lir_payload` flushed by
/// `ExportPutFlusher`) survive mid-walk concurrent GC compaction and are always readable in
/// `lent` by `HomeLtoCache` (`NoFallbackLirBuilder` never hits `ExportLtoError::MissingBuiltLir`).
#[test]
fn export_walk_blzlir02_survives_mid_walk_concurrent_gc_without_missing_built_lir() {
    with alloc = blaze_own::testing::heap().alloc() {
        run_export_walk_concurrent_gc_dst();
    }
}

fn run_export_walk_concurrent_gc_dst() using alloc: Alloc<'static> {
    use core::time::Duration;
    use blaze_cas::Key as CasKey;
    use blaze_cas::plain::{GRACE_NS, LEASE_NS, Lent, Liveness, Settings as StoreSettings};
    use blaze_core::FileName;
    use blaze_core::sim::{Faults, Sim};
    use blaze_emit::{Isa, Os};
    use blaze_ids::ContentId;
    use blaze_keyed::kind::ReservedTag;
    use blaze_ladder::body_ids::Read;
    use blaze_ladder::code_records::{CodeClass, CodeStore};
    use crate::start_list::{Certificate, ListName, Today};
    use crate::store::plain_place::{Facts, StoreAlloc, config, open};

    #[derive(Clone)]
    struct SharedSim(std::rc::Rc<core::cell::RefCell<Sim>>);

    impl blaze_core::Driver for SharedSim {
        fn submit(&mut self, effects: &mut std::vec::Vec<blaze_core::Effect>) {
            self.0.borrow_mut().submit(effects);
        }
        fn poll(&mut self, out: &mut std::vec::Vec<blaze_core::Completion>, until: blaze_core::wait::Deadline) -> usize {
            self.0.borrow_mut().poll(out, until)
        }
        fn in_flight(&self) -> usize {
            self.0.borrow().in_flight()
        }
        fn now(&self) -> Duration {
            self.0.borrow().now()
        }
        fn wall_ns(&self) -> u64 {
            self.0.borrow().wall_ns()
        }
        fn boot(&self) -> Result<blaze_core::Boot, blaze_core::NoBoot> {
            self.0.borrow().boot()
        }
    }

    let machine = export_lto_machine(Isa { arch: blaze_emit::Arch::Arm64, os: Os::MacOs, lse: true });
    let producer = blaze_ladder::run::make_one::export_lto::LtoProducerId::for_tests(b"dst-export-walk-lir-test");
    let reads = [Read { fact: [0x11; 32], digest: [0x22; 32] }];

    let open_reached = |sim: &std::rc::Rc<core::cell::RefCell<Sim>>, boot: u64, nonce: u64| -> Result<Lent<SharedSim, StoreAlloc>, super::error::ErrorText> {
        let mut settings = StoreSettings::default();
        settings.durable = true;
        let mut cfg = config(
            must_some(FileName::new("store"), "dir"),
            &settings,
            Facts { boot: Some(boot), nonce },
            alloc,
        );
        cfg.liveness = Liveness::Reached;
        dst_result(alloc, open(SharedSim(std::rc::Rc::clone(sim)), cfg, alloc), "open store")
    };

    let stub_for = |id: u32| -> crate::guarded::Scratch<'static, u8> {
        let mut out = crate::guarded::Scratch::with_capacity(32);
        out.extend_from_slice(LIR_STUB_MAGIC);
        out.extend_from_slice(&id.to_le_bytes());
        out.extend_from_slice(b"export-walk-stub");
        out
    };
    let lir_for = |id: u32| -> crate::guarded::Scratch<'static, u8> {
        let mut out = crate::guarded::Scratch::with_capacity(64);
        out.extend_from_slice(b"BLZLIR02");
        out.extend_from_slice(&id.to_le_bytes());
        out.extend_from_iter((0..32u8).map(|k| k.wrapping_add(id.to_le_bytes()[0]).wrapping_mul(13)));
        out
    };
    let inst_key_for = |id: u32| -> CodeKey {
        CodeKey(ContentId::of("dst export_walk lir inst", &id.to_le_bytes()))
    };
    let ctx_for = |id: u32| -> LirKeyCtx<'_> {
        LirKeyCtx {
            producer_digest: producer,
            machine,
            symbol: CodeSymbol(ContentId::of("dst export_walk lir sym", &id.to_le_bytes()).0),
            body_key: ContentId::of("dst export_walk lir body", &id.to_le_bytes()).0,
            reads: &reads,
        }
    };

    let run_scenario = |seed: u64, plant_skip_lir_pinning: bool| -> Result<(), super::error::ErrorText> {
        let sim = std::rc::Rc::new(core::cell::RefCell::new(Sim::new(seed, Faults::default())));
        let boot = 1u64;
        let mut nonce = 1u64;

        // Seed 2 pre-existing unrooted `BLZLIR02` + `BLZLRS01` rows (ids 0, 1) in an old segment
        // whose lease + grace have expired so concurrent GC is allowed to sweep them mid-walk.
        let warm_ids = [0u32, 1u32];
        let cold_ids = [2u32, 3u32, 4u32, 5u32];
        {
            let lent_seed = open_reached(&sim, boot, nonce)?;
            nonce += 1;
            let mut codes_seed = HomeCodeStore::new(&lent_seed);
            for id in warm_ids {
                let stub = stub_for(id);
                let lir = lir_for(id);
                let content = blaze_ladder::code_records::content_key(stub.as_slice());
                let inst = inst_key_for(id);
                let ctx = ctx_for(id);
                let mut store = LirOnlyCodeStore::new(&mut codes_seed, true, Some(ctx));
                store.stage_lir(None, lir.as_slice());
                dst_result(alloc, store.put(CodeClass::Program, content, stub.as_slice()), "seed put")?;
                dst_result(alloc, store.point(CodeClass::Program, inst, content), "seed point")?;
            }
            dst_result(alloc, codes_seed.commit_and_pin(CodeKey(ContentId([0; 32]))), "seed commit")?;
        }
        // Advance past lease + grace so the seeded unrooted segments become eligible for GC sweep,
        // and create enough dummy generations past young-window (`WINDOW = 16`) so compaction sweeps them.
        sim.borrow_mut().advance(Duration::from_nanos(LEASE_NS.max(GRACE_NS)) + Duration::from_secs(60));
        for g in 0..20u32 {
            let lent_bump = open_reached(&sim, boot, nonce)?;
            nonce += 1;
            let k = CasKey(ContentId::of("dst gen bump", &g.to_le_bytes()));
            dst_result(
                alloc,
                lent_bump.put(&k, blaze_cas::plain::Namespace::LOCAL, ReservedTag::Code.tag(), b"bump"),
                "bump put",
            )?;
            dst_result(alloc, lent_bump.commit(), "bump commit")?;
        }
        sim.borrow_mut().advance(Duration::from_nanos(LEASE_NS.max(GRACE_NS)) + Duration::from_secs(60));

        // Open the build process (`export_walk`).
        let lent_build = open_reached(&sim, boot, nonce)?;
        nonce += 1;
        let ids_table = CasKey(ContentId::of("dst export_walk lir ids", &seed.to_le_bytes()));
        dst_result(
            alloc,
            lent_build.put(&ids_table, blaze_cas::plain::Namespace::LOCAL, ReservedTag::Drive.tag(), b"ids"),
            "put ids",
        )?;
        let mut codes = HomeCodeStore::new(&lent_build);
        if plant_skip_lir_pinning {
            codes.disable_lir_pinning_for_test();
        }
        let mut flusher = ExportPutFlusher::new(2);

        // 1. Warm hits via `LirOnlyCodeStore::pointed` (`has_and_reach_code`).
        let mut expected_lir_keys = crate::guarded::Scratch::new();
        for id in warm_ids {
            let stub = stub_for(id);
            let expected_content = blaze_ladder::code_records::content_key(stub.as_slice());
            let inst = inst_key_for(id);
            let ctx = ctx_for(id);
            let store = LirOnlyCodeStore::new(&mut codes, true, Some(ctx));
            let got = dst_result(alloc, store.pointed(inst), "warm pointed")?;
            if got != Some(expected_content) {
                return Err(super::error::ErrorText::format(format_args!("warm id {id}: expected hit {expected_content:?}, got {got:?}"), alloc));
            }
            let Some(lir_key) = store.resolved_lir_key() else {
                return Err(super::error::ErrorText::format(format_args!("warm id {id}: missing resolved lir key"), alloc));
            };
            expected_lir_keys.push((id, CasKey(ContentId(lir_key))));
        }

        // 2. Concurrent GC runs mid-walk and sweeps the unrooted warm segment!
        {
            let lent_gc = open_reached(&sim, boot, nonce)?;
            nonce += 1;
            let _ = dst_result(alloc, lent_gc.compact_foreground(32), "mid-walk gc 1")?;
        }

        // 3. Cold `export_walk` writes `cold_ids` via `LirOnlyCodeStore::put` + periodic
        //    `ExportPutFlusher` commits (adopting GC's manifest mid-walk!).
        for id in cold_ids {
            let stub = stub_for(id);
            let lir = lir_for(id);
            let content = blaze_ladder::code_records::content_key(stub.as_slice());
            let inst = inst_key_for(id);
            let ctx = ctx_for(id);
            let lir_key = {
                let mut store = LirOnlyCodeStore::new(&mut codes, true, Some(ctx));
                store.stage_lir(None, lir.as_slice());
                dst_result(alloc, store.put(CodeClass::Program, content, stub.as_slice()), "cold put")?;
                dst_result(alloc, store.point(CodeClass::Program, inst, content), "cold point")?;
                let Some(lk) = store.resolved_lir_key() else {
                    return Err(super::error::ErrorText::format(format_args!("cold id {id}: missing resolved lir key"), alloc));
                };
                lk
            };
            expected_lir_keys.push((id, CasKey(ContentId(lir_key))));
            dst_result(alloc, flusher.record_and_maybe_flush(2, &mut codes), "periodic flush")?;
        }
        dst_result(alloc, flusher.flush(&mut codes), "walk exit flush")?;

        // 4. Mirror `checkpoint_export_roots`: `ensure_persisted`, root, closing `commit_and_pin`,
        //    and post-commit adopted-flip restore check.
        let _ = dst_result(alloc, codes.ensure_persisted(), "ensure_persisted")?;
        let walked = codes.reached();
        let tool_made = codes.toolchain_made();
        let shape = ContentId::of("dst export_walk lir shape", &seed.to_le_bytes());
        let today = Today {
            certificate: Certificate::for_tests([0x77; 32]),
            name: ListName::of(&shape),
            tables: [ids_table, ids_table],
        };
        let kept = keep_export_roots(&lent_build, &today, blaze_toolchain::PINNED, &walked, &tool_made);
        let _ = dst_result(alloc, kept.program, "keep program root")?;
        let _ = dst_result(alloc, kept.toolchain, "keep toolchain root")?;
        let gen_before = lent_build.generation();
        if lent_build.needs_commit() {
            dst_result(alloc, codes.commit_and_pin(CodeKey(ContentId([0; 32]))), "closing commit")?;
            if lent_build.generation() > gen_before.saturating_add(1) {
                let restored = dst_result(alloc, codes.ensure_persisted(), "post-commit ensure_persisted")?;
                if restored > 0 && lent_build.needs_commit() {
                    dst_result(alloc, codes.commit_and_pin(CodeKey(ContentId([0; 32]))), "post-restore commit")?;
                }
            }
        }

        // 5. Export LTO oracle (`HomeLtoCache::get_slice_with` -> `lent.get`): EVERY walked
        //    `BLZLIR02` payload MUST be present with exact bytes (zero `MissingBuiltLir`!).
        for &(id, lir_cas_key) in expected_lir_keys.as_slice() {
            let expected = lir_for(id);
            match dst_result(alloc, lent_build.get(&lir_cas_key), "lto read BLZLIR02")? {
                Some(rec) if ReservedTag::Code.is(rec.tag) && rec.bytes == expected.as_slice() => {}
                Some(_) => return Err(super::error::ErrorText::format(format_args!("id {id}: BLZLIR02 tag/bytes corrupt"), alloc)),
                None => {
                    return Err(super::error::ErrorText::format(
                        format_args!("id {id}: MissingBuiltLir — BLZLIR02 payload vanished across mid-walk concurrent GC"),
                        alloc,
                    ));
                }
            }
        }
        Ok(())
    };

    // Fixed protocol MUST preserve 100% of BLZLIR02 payloads across mid-walk concurrent GC.
    for seed in 0..8u64 {
        if let Err(why) = run_scenario(seed, false) {
            panic!("export_walk BLZLIR02 DST failed on seed {seed}: {why}");
        }
    }

    // Planted-bug control (Rules 23, 43): disabling BLZLIR02 pinning MUST be caught by the oracle!
    let caught = run_scenario(0, true);
    assert!(
        caught.is_err(),
        "control failed: oracle did not catch MissingBuiltLir when BLZLIR02 pinning is disabled"
    );
}

#[test]
fn x86_64_bzcode10_opt_cas_persists_positionless_and_rejects_position_slots() {
    let frame = must_ok(Frame::with_reserve(1 << 20, bstd::mem::Tag::Other), "frame");
    let erased = Erased::new(&frame);
    let bump = erased.bump();
    let alloc = bump.alloc();
    let heap = blaze_own::testing::heap();

    // 1. Positionless x86-64 `bzcode10` record (`ret` = 0xC3).
    let mut x64_clean = TierEmitted::new_in(alloc);
    with alloc = alloc { x64_clean.code.push(0xC3); }
    let x64_clean_bytes = encode_record(&must_ok(seal_x86_64_record(x64_clean), "seal x86_64 clean"), alloc);

    assert!(
        is_positionless_opt_record(x64_clean_bytes.as_slice()),
        "positionless x86-64 bzcode10 record must be accepted for public opt CAS"
    );

    // 2. Position-bearing x86-64 `bzcode10` record must be rejected.
    let mut x64_pos = TierEmitted::new_in(alloc);
    with alloc = alloc {
        x64_pos.code.push(0xC3);
        x64_pos.relro.extend_from_slice(&[0u8; 4]);
        x64_pos.position_slots.push(PositionRow {
            part: PositionPart::Relro,
            at: 0,
            field: PositionField::Line,
            item: 0x42,
            site: 1,
        });
    }
    let x64_pos_bytes = encode_record(&must_ok(seal_x86_64_record(x64_pos), "seal x86_64 pos"), alloc);
    assert!(
        !is_positionless_opt_record(x64_pos_bytes.as_slice()),
        "x86-64 bzcode10 record with unresolved position_slots must NOT enter public opt CAS"
    );

    // 3. Positionless AArch64 `bzcode10` records are accepted; position-bearing AArch64 and
    //    corrupt/legacy payloads are rejected.
    let mut arm_clean = TierEmitted::new_in(alloc);
    with alloc = alloc { arm_clean.code.extend_from_slice(&0xD65F_03C0u32.to_le_bytes()); }
    let arm_clean_bytes = encode_record(&must_ok(seal_record(arm_clean), "seal arm64 clean"), alloc);
    assert!(is_positionless_opt_record(arm_clean_bytes.as_slice()));

    let mut arm_pos = TierEmitted::new_in(alloc);
    with alloc = alloc {
        arm_pos.code.extend_from_slice(&0xD65F_03C0u32.to_le_bytes());
        arm_pos.relro.extend_from_slice(&[0u8; 4]);
        arm_pos.position_slots.push(PositionRow {
            part: PositionPart::Relro,
            at: 0,
            field: PositionField::Line,
            item: 0x42,
            site: 1,
        });
    }
    let arm_pos_bytes = encode_record(&must_ok(seal_record(arm_pos), "seal arm64 pos"), alloc);
    assert!(!is_positionless_opt_record(arm_pos_bytes.as_slice()));

    assert!(!is_positionless_opt_record(b"bzcode10truncated"));
    assert!(!is_positionless_opt_record(b"bzcode09truncated"));
    assert!(!is_positionless_opt_record(b""));

    // 4. End-to-end persistence through `persist_public_toolchain_opt_record` into a simulated
    //    `Lent` store under `Namespace::PUBLIC` + `ReservedTag::Code`.
    let sim = Sim::new(404, Faults::default());
    let settings = StoreSettings { trusted_writer: true, ..StoreSettings::default() };
    let cfg = config(
        must_some(FileName::new("store"), "dir"),
        &settings,
        Facts { boot: Some(1), nonce: 1 },
        heap.alloc(),
    );
    let lent = must_ok(open(sim, cfg, heap.alloc()), "open sim store");
    let mut dep_typed_toolchain = with alloc = heap.alloc() { crate::guarded::Scratch::new() };

    let clean_key = CasKey(ContentId::of("test x64 opt cas clean", b"k1"));
    let saved = must_ok(persist_public_toolchain_opt_record(
        &lent,
        clean_key,
        x64_clean_bytes.as_slice(),
        &mut dep_typed_toolchain,
        heap,
    ), "persist x64 bzcode10");
    assert!(saved, "positionless x86-64 bzcode10 must persist");
    assert_eq!(dep_typed_toolchain.as_slice(), &[clean_key]);
    let fetched = must_some(must_ok(lent.get(&clean_key), "read saved opt key"), "opt key present");
    assert!(ReservedTag::Code.is(fetched.tag));
    let decoded = must_ok(read_record(fetched.bytes), "decode stored x86-64 bzcode10");
    assert!(decoded.is_x86_64());
    assert_eq!(decoded.position_slots(), 0);

    let puts_before_pos = lent.counts().puts;
    let pos_key = CasKey(ContentId::of("test x64 opt cas pos", b"k2"));
    let saved_pos = must_ok(persist_public_toolchain_opt_record(
        &lent,
        pos_key,
        x64_pos_bytes.as_slice(),
        &mut dep_typed_toolchain,
        heap,
    ), "skip position-bearing x64 bzcode10");
    assert!(!saved_pos, "position-bearing x86-64 bzcode10 must be skipped");
    assert_eq!(lent.counts().puts, puts_before_pos, "skipped record must perform zero store puts");
    assert_eq!(dep_typed_toolchain.as_slice(), &[clean_key]);
    assert!(must_ok(lent.get(&pos_key), "read pos opt key").is_none());
}

#[test]
fn write_export_outputs_overlapped_and_delta_stage1_early_bailout_skips_binary_read() {
    use bstd::io::{Io, Limits, SimWorld};

    let frame = must_ok(Frame::with_reserve(2 << 20, bstd::mem::Tag::Other), "frame");
    let erased = Erased::new(&frame);
    let alloc = erased.bump().alloc();
    let heap = blaze_own::testing::heap();
    let shared = heap.shared();

    // Build a valid minimal Mach-O program + its `BLZSLT01` sidecar via `export_records_with_slots`.
    let sym = CodeSymbol::of_name("delta_stage1_main");
    let mut rec = TierEmitted::new_in(alloc);
    with alloc = alloc { rec.code.extend_from_slice(&0xD65F_03C0u32.to_le_bytes()); } // ret
    must_ok(declare_record(&mut rec, &TestBuildDeclares), "declare");
    let rec_bytes = encode_record(&must_ok(seal_record(rec), "seal"), alloc);
    let funcs = [RecordFunction {
        symbol: sym,
        record: must_ok(read_record(rec_bytes.as_slice()), "view"),
        tier: Tier::Fast,
    }];
    let prog_a = RecordsProgramIn {
        name: "delta_stage1_a",
        functions: &funcs,
        data: &[],
        entry: Entry::CMain { main: sym },
        panic: Panic::Abort,
        personality: None,
        tls: None,
        profile: None,
        natives: None,
        exports: &[],
        inits: &[],
        bootstrap_init: None,
        symbol_names: &[],
        producer: Some("blaze test"),
    };
    let mut exe_out = with alloc = alloc { crate::guarded::Scratch::new() };
    let (_exported, slot_table) = must_ok(with alloc = alloc {
        blaze_export::export_records_with_slots(&prog_a, Platform::MacosArm64, &mut exe_out)
    }, "export with slots");
    let slot_bytes = must_ok(with alloc = alloc { must_some(slot_table, "slot table").encode() }, "encode BLZSLT01");
    let slot_bytes = blaze_ladder::Covariant::new(slot_bytes, alloc);

    // `prog_b` changes `Panic::Abort` -> `Panic::Unwind` so `records_delta_inputs_digest` differs.
    let prog_b = RecordsProgramIn { panic: Panic::Unwind, ..prog_a };

    let io = Io::simulated(SimWorld::new(505, Limits::USUAL));
    let fs = must_some(io.fs(), "sim fs");
    let phases = Phases::new(must_some(io.clock(), "sim clock"));
    let workers_4 = must_some(core::num::NonZeroU32::new(4), "4 workers");

    io.with_test_workers(workers_4, |cx| {
        assert_eq!(cx.workers(), 4);

        must_ok(write_executable(cx, &fs, "app_out", exe_out.as_slice(), heap), "publish executable");
        let _io_ns = must_ok(write_export_outputs_slices_send(
            cx,
            &fs,
            ("app_out.blaze-slots", slot_bytes.as_slice()),
            &phases,
            shared,
        ), "overlapped write_export_outputs_slices_send");

        let mut read_exe = bstd::mem::Bytes::new_in(&frame, "read exe");
        must_ok(fs.root()
            .read_all(cx, &must_ok(Path::new("app_out"), "path"), &mut read_exe), "read app_out");
        assert_eq!(read_exe.as_slice(), exe_out.as_slice());

        let mut read_slots = bstd::mem::Bytes::new_in(&frame, "read slots");
        must_ok(fs.root()
            .read_all(cx, &must_ok(Path::new("app_out.blaze-slots"), "path"), &mut read_slots), "read app_out.blaze-slots");
        assert_eq!(read_slots.as_slice(), slot_bytes.as_slice());

        // 2. Stage-1 early bailout causality test (Rule 23, Rule 100):
        //    Write ONLY the valid `BLZSLT01` sidecar for `prog_a`, and place a DIRECTORY at
        //    `bail_out` so any attempt to read `prev_binary` would fail with a hard I/O error.
        //    Running `try_incremental_patch_link` on `prog_b` MUST bail out in Stage 1 with
        //    `DeltaSkipNote::InputsChanged` without ever touching `bail_out`.
        let _trap_dir = must_ok(fs
            .root()
            .make_dir(cx, &must_ok(Path::new("bail_out"), "dir"), Durable::No), "create trap directory at output_path");
        let _ = must_ok(write_export_outputs_slices_send(
            cx,
            &fs,
            ("bail_out.blaze-slots", slot_bytes.as_slice()),
            &phases,
            shared,
        ), "write bail_out sidecar");

        let runner = blaze_export::SequentialExportRunner;
        let attempt = must_ok(try_incremental_patch_link(
            cx,
            &fs,
            Platform::MacosArm64,
            "bail_out",
            "bail_out.blaze-slots",
            &prog_b,
            &frame,
            heap,
            &runner,
        ), "Stage 1 must bail cleanly without reading trap directory at output_path");
        match attempt {
            IncrementalPatchAttempt::NeedFullLink { reason: DeltaSkipNote::InputsChanged } => {}
            IncrementalPatchAttempt::NeedFullLink { reason } => {
                panic!("expected InputsChanged Stage-1 bailout, got NeedFullLink({reason:?})");
            }
            IncrementalPatchAttempt::Patched { .. } => {
                panic!("expected InputsChanged Stage-1 bailout, got Patched");
            }
        }
    });
}

#[test]
fn aot_link_publishes_cold_images_and_patches_warm_function_slots() {
    use blaze_export::{PatchCommitState, SlotTable, check};
    use bstd::io::{Limits, SimWorld};

    let frame = must_ok(Frame::with_reserve(8 << 20, bstd::mem::Tag::Other), "frame");
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let main = CodeSymbol::of_name("aot_image_main");
    let helper = CodeSymbol::of_name("aot_image_helper");
    let encode = |value: u32, nops: usize| {
        let mut record = TierEmitted::new_in(alloc);
        with alloc = alloc {
            record.code.extend_from_slice(&(0x5280_0000 | (value << 5)).to_le_bytes()); // mov w0, imm
            for _ in 0..nops {
                record.code.extend_from_slice(&0xD503_201Fu32.to_le_bytes()); // nop
            }
            record.code.extend_from_slice(&0xD65F_03C0u32.to_le_bytes()); // ret
        }
        must_ok(declare_record(&mut record, &TestBuildDeclares), "declare function");
        encode_record(&must_ok(seal_record(record), "seal function"), alloc)
    };
    let main_record = encode(0, 0);
    let helper_records = [encode(1, 0), encode(2, 0), encode(3, 128)];
    let io = Io::simulated(SimWorld::new(506, Limits::USUAL));
    let fs = must_some(io.fs(), "simulated filesystem");
    let clock = must_some(io.clock(), "simulated clock");
    let phases = Phases::new(must_some(io.clock(), "simulated clock"));
    let workers = must_some(NonZeroU32::new(4), "four workers");

    io.with_test_workers(workers, |cx| {
        for (platform, output) in [
            (Platform::MacosArm64, "out/macho"),
            (Platform::LinuxArm64, "out/elf"),
        ] {
            let path = must_ok(Path::new(output), "executable path");
            let slot_path = must_ok(Path::new(&std::format!("{output}{SLOTS_SIDECAR_SUFFIX}")), "sidecar path");
            let root = fs.root();
            let load_slots = || {
                let mapped = must_ok(root.map_read(cx, &slot_path), "map published sidecar");
                assert!(mapped.bytes().starts_with(b"BLZSLT01"));
                assert_eq!(&mapped.bytes()[8..12], &3u32.to_le_bytes());
                must_ok(SlotTable::decode(mapped.bytes(), alloc), "decode published sidecar")
            };
            let mut baseline = None;
            // Repeat the cold input once to exercise the zero-write fast path.
            for (step, helper_record) in [
                &helper_records[0], &helper_records[0], &helper_records[1], &helper_records[2],
            ].into_iter().enumerate() {
                let functions = [
                    RecordFunction { symbol: main, record: must_ok(read_record(main_record.as_slice()), "main record"), tier: Tier::Fast },
                    RecordFunction { symbol: helper, record: must_ok(read_record(helper_record.as_slice()), "helper record"), tier: Tier::Fast },
                ];
                let program = RecordsProgramIn {
                    name: "aot_image",
                    functions: &functions,
                    data: &[],
                    entry: Entry::CMain { main },
                    panic: Panic::Abort,
                    personality: None,
                    tls: None,
                    profile: None,
                    natives: None,
                    exports: &[],
                    inits: &[],
                    bootstrap_init: None,
                    symbol_names: &[],
                    producer: None,
                };
                let linked = must_ok(link_export_program(
                    cx, &fs, workers, &clock, platform, output, &program,
                    blaze_export::IncrementalLayoutConfig::PADDED, 4,
                    phases.now(), blaze_api::LinkMode::Incremental, &phases, &blaze_screen::Unwatched, &frame, heap,
                ), "link and publish AOT executable");
                assert_eq!(linked.link_times.aot_full_relink_count, u64::from(step == 0));
                if step == 0 {
                    assert!(linked.link_times.aot_parallel_mmap_atoms > 0);
                    assert!(matches!(linked.delta_report, DeltaLinkReport::FullLink { reason: DeltaSkipNote::NoBaseline }));
                } else {
                    let patched = usize::from(step >= 2);
                    let relocated = usize::from(step == 3);
                    assert_eq!(linked.link_times.aot_in_place_patched_atoms, u64::from(step >= 2));
                    assert!(matches!(
                        linked.delta_report,
                        DeltaLinkReport::Patched { patched_fns, relocated_fns, .. }
                            if patched_fns == patched && relocated_fns == relocated
                    ));
                    if step == 1 {
                        assert!(linked.next_slot_table_bytes.is_none());
                    }
                    if step >= 2 && platform.is_linux() {
                        assert_eq!(load_slots().commit_state(), PatchCommitState::InProgress);
                    }
                }
                // The executable must be present before the clean sidecar is published.
                let mapped = must_ok(root.map_read(cx, &path), "map linked executable");
                let image = mapped.bytes();
                if platform.is_linux() {
                    must_ok(check::elf(image), "valid ELF");
                } else {
                    must_ok(check::macho(image), "valid signed Mach-O");
                }
                must_ok(write_export_outputs(cx, &fs, &linked, &phases, heap), "publish clean sidecar");
                let slots = load_slots();
                assert_eq!(slots.platform(), platform);
                assert_eq!(slots.commit_state(), PatchCommitState::Clean);
                assert_eq!(slots.image_len(), must_ok(u64::try_from(image.len()), "image length fits u64"));
                let slot = must_some(slots.slot_of(helper), "helper slot");
                let start = must_ok(usize::try_from(slot.at), "slot offset fits usize");
                let first_instruction = u32::from_le_bytes(must_ok(image[start..][..4].try_into(), "instruction"));
                let value = [1, 1, 2, 3][step];
                assert_eq!(first_instruction, 0x5280_0000 | (value << 5));

                if step == 0 {
                    baseline = Some((*slot, slots.generation()));
                }
                let (original, generation) = must_some(baseline, "cold baseline");
                let edits = must_ok(u64::try_from(step.saturating_sub(1)), "edit count fits u64");
                assert_eq!(slots.generation(), generation + edits);
                assert_eq!(slot.home_at, original.home_at);
                if step < 3 {
                    assert_eq!(slot.at, original.at);
                } else {
                    assert!(slot.code_len > original.slot_cap);
                    assert!(slots.overflow_range().contains(&slot.at));
                    let home = &image[must_ok(usize::try_from(slot.home_at), "home offset fits usize")..];
                    let adrp = u32::from_le_bytes(must_ok(home[..4].try_into(), "adrp"));
                    let ldr = u32::from_le_bytes(must_ok(home[4..8].try_into(), "ldr"));
                    assert_eq!(adrp & 0x9F00_001F, 0x9000_0010);
                    assert_eq!(ldr & 0xFFC0_03FF, 0xF940_0210);
                    assert_eq!(home[8..12], 0xD61F_0200u32.to_le_bytes()); // br x16
                    let imm = ((adrp >> 5) & 0x7_FFFF) << 2 | ((adrp >> 29) & 3);
                    let pages = i64::from(i32::from_le_bytes((imm << 11).to_le_bytes()) >> 11);
                    let delta = pages * 4096 + i64::from((ldr >> 10) & 0xFFF) * 8;
                    assert_eq!((slot.home_at & !4095).checked_add_signed(delta), Some(slot.got_at));
                    let (at, mask) = if platform.is_linux() {
                        (slot.rela_at + 16, u64::MAX)
                    } else {
                        (slot.got_at, 0x000F_FFFF_FFFF)
                    };
                    let offset = must_ok(usize::try_from(at), "GOT offset fits usize");
                    let target = u64::from_le_bytes(must_ok(image[offset..][..8].try_into(), "GOT target"));
                    assert_eq!(target & mask, slot.at);
                }
            }
        }
    });
}

#[test]
fn emit_tls_specials_if_row_present_skips_store_reads_and_x64_tls_is_detected() {
    use blaze_cas::plain::Settings as StoreSettings;
    use blaze_core::FileName;
    use blaze_core::sim::{Faults, Sim};
    use blaze_export::seal_x86_64_record;
    use blaze_ladder::body_ids::Walk;
    use blaze_ladder::code_records::Builder;
    use blaze_ladder::run::OverflowChecks;

    use crate::store::plain_place::{Facts, config, open};

    let frame = must_ok(Frame::with_reserve(1 << 20, bstd::mem::Tag::Other), "frame");
    let erased = Erased::new(&frame);
    let alloc = erased.bump().alloc();
    let heap = blaze_own::testing::heap();

    // 1. With no `RowKind::ThreadLocal` rows in `Walk`, `emit_tls_specials_if_row_present`
    //    must perform ZERO CAS reads (old `detect_and_emit_tls_specials` scanned every function
    //    record serially from the store).
    let sim = Sim::new(606, Faults::default());
    let cfg = config(
        must_some(FileName::new("store"), "dir"),
        &StoreSettings::default(),
        Facts { boot: Some(1), nonce: 1 },
        heap.alloc(),
    );
    let lent = must_ok(open(sim, cfg, heap.alloc()), "open sim store");
    let mut codes = HomeCodeStore::new(&lent);
    let walk = Walk::new_in(heap.alloc());
    let producer = blaze_ids::producer::Producers::for_tests(b"tls-test")
        .get::<blaze_ids::producer::CodeBuilder>();
    let isa = blaze_emit::Isa {
        arch: blaze_emit::Arch::X86_64,
        os: blaze_emit::Os::Linux,
        lse: false,
    };
    let builder: Builder = must_ok(crate::run_parent::builder_for(
        "2024",
        OverflowChecks::Off,
        blaze_ladder::panic_strategy::of_profile(blaze_manifest::layout::panic::ProfilePanic::Abort),
        producer,
        isa,
    ), "x86_64 builder");

    let gets_before = lent.counts().gets;
    let res = must_ok(emit_tls_specials_if_row_present(&walk, 0, &mut codes, &builder, &frame, heap), "emit_tls_specials_if_row_present");
    assert!(res.is_none(), "empty walk without ThreadLocal rows must defer TLS special emission");
    assert_eq!(lent.counts().gets, gets_before, "fast TLS row check must perform zero CAS reads");

    // 2. Verify fused `code_touches_tls` handles x86-64 `bzcode10` records referencing
    //    `Space::Tls`, `tls_getter_symbol`, and `tls_desc_symbol`.
    let getter = blaze_ladder::symbols::tls_getter_symbol();
    let desc = blaze_ladder::symbols::tls_desc_symbol();

    let mut plain_x64 = TierEmitted::new_in(alloc);
    with alloc = alloc { plain_x64.code.push(0xC3); }
    let plain_bytes = encode_record(&must_ok(seal_x86_64_record(plain_x64), "seal plain x64"), alloc);
    assert!(!code_touches_tls(&must_ok(read_record(plain_bytes.as_slice()), "view"), getter, desc));

    let mut getter_x64 = TierEmitted::new_in(alloc);
    with alloc = alloc {
        getter_x64.code.push(0xC3);
        getter_x64.targets.push(Target { space: Space::Func, symbol: getter });
    }
    must_ok(declare_record(&mut getter_x64, &TestBuildDeclares), "declare");
    let getter_bytes = encode_record(&must_ok(seal_x86_64_record(getter_x64), "seal getter x64"), alloc);
    assert!(code_touches_tls(&must_ok(read_record(getter_bytes.as_slice()), "view"), getter, desc));

    let mut desc_x64 = TierEmitted::new_in(alloc);
    with alloc = alloc {
        desc_x64.code.push(0xC3);
        desc_x64.targets.push(Target { space: Space::Static, symbol: desc });
    }
    must_ok(declare_record(&mut desc_x64, &TestBuildDeclares), "declare");
    let desc_bytes = encode_record(&must_ok(seal_x86_64_record(desc_x64), "seal desc x64"), alloc);
    assert!(code_touches_tls(&must_ok(read_record(desc_bytes.as_slice()), "view"), getter, desc));
}
#[test]
fn export_target_completeness_reuses_typing_and_checks_dead_bodies() {
    let output = export_completeness_fixture(
        "fn unreachable() -> u32 { 99 }",
        true,
        Some(crate::engine_check::CheckDemand::AllWorkspaceBodies),
    );
    assert!(!output.is_empty(), "export did not publish an executable");

    #[cfg(unix)]
    {
        use bstd::procs::{ParentDeath, RunSpec, Streams};
        let dir = blaze_core::temp::TempDir::for_test("blaze-completeness-");
        let io = must_ok(bstd::test::native(dir.path()), "native executable test world");
        let cx = must_ok(io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME), "execution cx");
        let fs = must_ok(io.need_fs(), "execution fs");
        let at = must_ok(Path::new("app"), "executable path");
        must_ok(fs.root().publish(&cx, &at, Content::bytes(&output), Durable::No), "write linked executable");
        must_ok(fs.root().set_mode(&cx, &at, bstd::fs::FileMode::EXECUTABLE, Durable::No), "mark executable");
        let program = dir.join("app");
        let host = must_ok(io.need_host(), "execution host");
        let spawner = must_ok(host.spawner(), "spawner");
        let spec = RunSpec {
            program: must_some(program.to_str(), "executable path UTF-8"),
            arg0: None,
            args: &[],
            env: &[],
            dir: must_some(dir.path().to_str(), "test directory UTF-8"),
            streams: Streams::INHERIT,
            own_group: true,
            parent_death: ParentDeath::STRONGEST,
        };
        let started = must_ok(spawner.start(&cx, &spec), "execute linked binary");
        match must_ok(started.child.wait(cx.deadline()), "wait for linked binary") {
            bstd::procs::Waited::Ended(exit) => assert_eq!(exit, bstd::procs::Exit::Exited(37)),
            bstd::procs::Waited::Running(child) => {
                drop(child);
                panic!("linked executable exceeded the test deadline");
            }
        }
    }

    for bad_body in [
        "fn bad_type() { let _: u32 = \"nope\"; }",
        "struct Owned(u32); fn bad_borrow() { let s = Owned(0); let a = s; let b = s; let _ = (a, b); }",
        "fn outer() { fn bad_type() { let _: u32 = \"nope\"; } }",
        "const BAD: u32 = \"nope\";",
    ] {
        assert!(
            export_completeness_fixture(
                bad_body,
                false,
                Some(crate::engine_check::CheckDemand::AllWorkspaceBodies),
            )
            .is_empty()
        );
    }

    // Default `CheckDemand::ReachableFromEntry` for `blaze build`: dead uncalled functions are
    // skipped without draining the whole crate, while the reachable executable builds cleanly.
    let reachable_only = export_completeness_fixture(
        "fn dead_unreachable() { let _: u32 = \"nope\"; }",
        true,
        None,
    );
    assert!(
        !reachable_only.is_empty(),
        "default ReachableFromEntry export must skip unreachable dead bodies"
    );
}

fn export_completeness_fixture(
    extra: &str,
    succeeds: bool,
    demand_override: Option<crate::engine_check::CheckDemand<'static>>,
) -> bstd::test::List<u8> {
    use bstd::fs::{Content, Durable};
    use bstd::io::{Io, Limits, SimWorld};
    use bstd::mem::{Bytes, TASK_FRAME};
    use bstd::path::Path;
    use bstd::test::BUDGET;

    // Supply the SDK identity through Standing's existing seam: the host SDK resolver
    // reads real files, while this export's stubs belong to the simulated filesystem.
    let sdk = must_ok(blaze_apple_sdk::resolve(
        Some("/sdk"),
        || -> Result<&'static str, blaze_apple_sdk::XcrunFailed<'static>> { panic!("fixture supplies SDKROOT") },
        |_| -> Result<&'static str, blaze_apple_sdk::Unread<'static>> { Ok(r#"{"Version": "15.2"}"#) },
        |_| -> Result<&'static str, blaze_apple_sdk::Unread<'static>> {
            Ok("<plist><dict><key>ProductBuildVersion</key><string>24C101</string></dict></plist>")
        },
    ), "fixture SDK identity");
    let tbd = b"--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64-macos, x86_64-macos ]\ninstall-name: '/usr/lib/libSystem.B.dylib'\n...\n";
    let mut world = SimWorld::new(89, Limits::USUAL);
    world.env.push(("HOME".into(), "/h".into()));
    world.env.push(("SDKROOT".into(), "/sdk".into()));
    let io = Io::simulated(world);
    let heap = blaze_own::testing::heap();
    let cx = must_ok(io.cx(BUDGET, TASK_FRAME), "cx");
    let fs = must_ok(io.need_fs(), "fs");
    const CFG: &[(&str, Option<&str>)] = if cfg!(target_os = "macos") {
        &[("panic", Some("abort")), ("target_os", Some("macos")), ("unix", None)]
    } else if cfg!(target_os = "windows") {
        &[("panic", Some("abort")), ("target_os", Some("windows")), ("windows", None)]
    } else {
        &[("panic", Some("abort")), ("target_os", Some("linux")), ("unix", None)]
    };
    let (toolchain, shelf) = blaze_world::fixture::shelf(
        crate::graph::TRIPLE, blaze_world::fixture::STD, CFG, heap.alloc(),
    );
    let write = |path: &str, bytes: &[u8]| {
        let path = must_ok(Path::new(path), "path");
        must_ok(fs.root().publish(&cx, &path, Content::bytes(bytes), Durable::No), "publish fixture");
    };
    for name in ["libSystem.tbd", "libSystem.B.tbd", "libc.tbd", "libm.tbd", "libiconv.tbd"] {
        let path = blaze_own::text::format(heap.alloc(), format_args!("sdk/usr/lib/{name}"));
        write(path.as_str(), tbd);
    }
    for (name, bytes) in shelf {
        let path = blaze_own::text::format(
            heap.alloc(),
            format_args!("h/{}/{}", crate::toolchain::SHELF, name.as_str()),
        );
        write(path.as_str(), &bytes);
    }
    write("ws/Cargo.toml", b"[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[profile.release]\npanic = \"abort\"\n");
    write("ws/Cargo.lock", b"version = 4\n\n[[package]]\nname = \"app\"\nversion = \"0.1.0\"\n");
    let mut source = String::from_str_in(
        "#![no_main]\n#[unsafe(no_mangle)] pub extern \"C\" fn main() -> i32 { reached() }\nfn reached() -> i32 { 37 }\n",
        heap.alloc(),
    );
    source.push_str(extra);
    source.push_str("\n");
    write("ws/src/main.rs", source.as_bytes());
    let mut rng = must_ok(io.need_rng(), "rng");
    let out = must_ok(io.need_out(), "out");
    let err = must_ok(io.need_err(), "err");
    let host = must_ok(io.need_host(), "host");
    let env = io.env();
    let mut phases = crate::phases::Phases::new(must_ok(io.need_clock(), "clock"));
    let mut flags = crate::Flags::empty();
    flags.dir = Some("ws");
    flags.offline = true;
    let started = phases.now();
    let result = crate::engine_check::with_test_toolchain(toolchain, || {
        check_for_start(
            &cx, None, &fs, env.as_ref(), None, &host, &mut rng, &out, &err,
            &mut phases, heap, &flags, true, crate::engine_check::StartScope::Export(flags.select), None, None,
            |mut standing, phases, _| {
                assert!(standing.defer_target_bodies);
                assert_eq!(standing.eager_target_bodies_skipped, 3);
                assert_eq!(standing.bodies_skipped_unreachable, 0);
                assert!(standing.demand.is_reachable_only());
                if let Some(demand) = demand_override {
                    standing.demand = demand;
                }
                let expect_full_drain =
                    matches!(standing.demand, crate::engine_check::CheckDemand::AllWorkspaceBodies);
                assert_eq!(standing.errors, 0);
                assert_eq!(standing.failures, 0);
                let picked = must_some(standing.picked, "export target");
                standing.place.sdk = Ok(sdk);
                let summary = must_some(export_program(
                    &cx,
                    standing,
                    &picked,
                    &fs,
                    Some("export-app"),
                    must_some(TargetTriple::host(), "supported host"),
                    false,
                    false,
                    crate::code_pool::FailurePolicy::KeepGoing,
                    select_incremental_layout(false, true),
                    blaze_api::LinkMode::Incremental,
                    blaze_api::LtoMode::Thin,
                    None,
                    started,
                    phases,
                    &blaze_screen::Unwatched,
                    None,
                )?, "export with replay disabled");
                if expect_full_drain {
                    assert_eq!(summary.completeness.target_bodies_total, 3);
                    assert_eq!(summary.completeness.errors, 0);
                    assert_eq!(summary.completeness.timed_out, 0);
                    assert_eq!(summary.completeness.claimed_and_typed + summary.completeness.reused, 3);
                    assert!(summary.shared_front_stats.typed_hits > 0);
                    assert_eq!(summary.bodies_checked, 3);
                    assert_eq!(summary.bodies_skipped_unreachable, 0);
                } else {
                    assert_eq!(summary.completeness.target_bodies_total, 0);
                    assert_eq!(summary.bodies_checked, 2);
                    assert_eq!(summary.bodies_skipped_unreachable, 1);
                }
                Ok(())
            },
        )
    });
    let mut bytes = Bytes::new_in(cx.frame(), "linked executable");
    let read = fs.root().read_all(&cx, &must_ok(Path::new("export-app"), "output path"), &mut bytes);
    if succeeds {
        must_ok(result, "export succeeded");
        must_ok(read, "published binary");
    } else {
        let why = must_err(result, "bad unreachable body must fail export");
        let text = blaze_own::text::format(heap.alloc(), format_args!("{why}"));
        bstd::error::ignored(why, super::error::Ignore::KeptAsWords);
        assert!(text.contains("target completeness check failed"), "{}", text.as_str());
        let read_err = must_err(read, "failed export published a binary");
        bstd::error::ignored(read_err, super::error::Ignore::KeptAsWords);
    }
    bstd::test::collect(bytes.as_slice().iter().copied())
}
