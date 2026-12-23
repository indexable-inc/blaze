use std::collections::BTreeMap;

use syntax::{Edition, SourceFile};

use crate::{
    Decisions, WorkspaceSnapshot, analyze_workspace, build_questions, compile_file_functions,
    compile_struct_sm, convert_workspace, generate_comptime_scaffold,
    questions::AllocStrategy,
    rewrite::{SpanEdit, apply_span_edits, rewrite_manifest, rewrite_rust_source},
};

/// A test's root allocator (D102): the process heap's handle, through `blaze_own::testing`.
fn heap() -> blaze_own::Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

#[test]
fn compiles_multi_step_io_fn_with_exact_minimal_liveness() {
    let src = r#"
use std::{env, fs};

pub fn load_and_write(prefix: &str, unused_later: u32) -> Result<String, String> {
    let tag = format!("v-{unused_later}");
    let dir = env::var("APP_DIR")?;
    let path = format!("{dir}/{prefix}.txt");
    let text = fs::read_to_string(&path)?;
    let rendered = format!("{tag}: {text}");
    fs::write(&path, &rendered)?;
    Ok(rendered)
}
"#;

    let machines = with alloc = heap() { compile_file_functions(src, None) }.expect("load_and_write lifts");
    assert_eq!(machines.len(), 1, "expected 1 compiled state machine");
    let sm = &machines[0];
    assert_eq!(sm.fn_name, "load_and_write");
    assert_eq!(sm.machine_name, "LoadAndWriteMachine");
    assert!(sm.runtime_driver_code.contains("fs: &blaze_runtime::fs::Dir<blaze_runtime::fs::ReadWrite>"));
    assert!(sm.runtime_driver_code.contains("blaze_runtime::fs::write_atomic(cx, fs, &p, data.as_bytes())"));
    assert!(!sm.runtime_driver_code.contains("publish_unsynced"));
    assert_eq!(sm.state_count, 5, "Start + 3 suspend waits + Done");

    // Verify exact minimal liveness:
    // - At suspend 0 (`env::var`), `unused_later` is ALREADY DEAD because `tag` was built before!
    //   Only `prefix` and `tag` are needed after suspend 0.
    let saved0 = sm.liveness.saved_at_suspend.get(&0).expect("suspend 0");
    assert!(saved0.contains(&"prefix".to_owned()), "prefix must be saved across suspend 0: {saved0:?}");
    assert!(saved0.contains(&"tag".to_owned()), "tag must be saved across suspend 0: {saved0:?}");
    assert!(
        !saved0.contains(&"unused_later".to_owned()),
        "dead variable `unused_later` must be pruned from suspend 0: {saved0:?}"
    );

    // - At suspend 1 (`fs::read_to_string`), `prefix` and `dir` are DEAD; only `path` and `tag` live!
    let saved1 = sm.liveness.saved_at_suspend.get(&1).expect("suspend 1");
    assert!(saved1.contains(&"path".to_owned()), "path live at suspend 1: {saved1:?}");
    assert!(saved1.contains(&"tag".to_owned()), "tag live at suspend 1: {saved1:?}");
    assert!(!saved1.contains(&"prefix".to_owned()), "prefix dead at suspend 1: {saved1:?}");
    assert!(!saved1.contains(&"dir".to_owned()), "dir dead at suspend 1: {saved1:?}");

    // - At suspend 2 (`fs::write`), ONLY `rendered` is live (`path`, `tag`, `text` are all dead)!
    let saved2 = sm.liveness.saved_at_suspend.get(&2).expect("suspend 2");
    assert_eq!(saved2, &vec!["rendered".to_owned()], "only `rendered` is live at suspend 2");

    // Re-parse emitted sans-IO machine, runtime driver, and sim test with `syntax` -> 0 parse errors!
    for (label, code) in [
        ("sans_io_code", &sm.sans_io_code),
        ("runtime_driver_code", &sm.runtime_driver_code),
        ("sim_test_code", &sm.sim_test_code),
    ] {
        let parsed = SourceFile::parse(code, Edition::CURRENT);
        assert!(
            parsed.errors().is_empty(),
            "{label} had parse errors: {:?}\n---\n{code}",
            parsed.errors()
        );
    }
}

#[test]
fn compiles_if_and_loop_control_flow_across_io() {
    let src = r#"
use std::fs;

pub fn sync_files(paths: Vec<String>, write_out: bool) -> Result<usize, String> {
    let mut count: usize = 0;
    for p in paths {
        let content = fs::read_to_string(&p)?;
        if write_out {
            fs::write(&p, &content)?;
        }
        count += 1;
    }
    Ok(count)
}
"#;
    let machines = with alloc = heap() { compile_file_functions(src, None) }.expect("sync_files lifts");
    assert_eq!(machines.len(), 1);
    let sm = &machines[0];
    assert!(sm.sans_io_code.contains("enum SyncFilesEffect"));
    assert!(sm.sans_io_code.contains("ReadFileString"));
    assert!(sm.sans_io_code.contains("WriteFile"));

    let parsed = SourceFile::parse(&sm.sans_io_code, Edition::CURRENT);
    assert!(
        parsed.errors().is_empty(),
        "loop/if state machine had parse errors: {:?}\n{}",
        parsed.errors(),
        sm.sans_io_code
    );
}

#[test]
fn detects_and_splits_mixed_io_struct_and_custom_proc_macro() {
    let mut files = BTreeMap::new();
    files.insert(
        "crates/demo-bot/Cargo.toml".to_owned(),
        r#"[package]
name = "demo-bot"
version = "0.1.0"
edition = "2024"

[dependencies]
serde_json = "1"
blake3 = "1"
rusqlite = "0.32"
"#
        .to_owned(),
    );
    files.insert(
        "crates/demo-bot/src/lib.rs".to_owned(),
        r#"
use std::net::TcpStream;
use std::time::Instant;
use std::mem::swap;

pub enum Phase { Connecting, Play }

pub struct Bot {
    sock: TcpStream,
    core: TcpStream,
    core_: TcpStream,
    core_handle: TcpStream,
    phase: Phase,
    started: Instant,
    joined: bool,
    loaded: bool,
    id: u32,
}

pub fn hash_it(b: &[u8]) -> [u8; 32] {
    let _ = swap::<u32>;
    *blake3::hash(b).as_bytes()
}
"#
        .to_owned(),
    );
    files.insert(
        "crates/demo-derive/Cargo.toml".to_owned(),
        r#"[package]
name = "demo-derive"
version = "0.1.0"
edition = "2024"

[lib]
proc-macro = true

[dependencies]
syn = "2"
quote = "1"
proc-macro2 = "1"
"#
        .to_owned(),
    );
    files.insert(
        "crates/demo-derive/src/lib.rs".to_owned(),
        r#"
use proc_macro::TokenStream;

#[proc_macro_derive(Component)]
pub fn derive_component(input: TokenStream) -> TokenStream {
    // inspects ItemStruct and Fields::Named
    input
}
"#
        .to_owned(),
    );

    let snap = WorkspaceSnapshot { files };
    let analysis = analyze_workspace(&snap, heap());
    assert_eq!(analysis.crates.len(), 2);
    assert_eq!(analysis.total_sm_struct_candidates, 1);
    assert_eq!(analysis.total_proc_macro_crates, 1);

    let bot_crate = analysis.crates.iter().find(|c| c.name == "demo-bot").unwrap();
    assert_eq!(bot_crate.struct_sm_candidates.len(), 1);
    let struct_code = compile_struct_sm(&bot_crate.struct_sm_candidates[0]);
    let parsed_struct = SourceFile::parse(&struct_code, Edition::CURRENT);
    assert!(parsed_struct.errors().is_empty(), "struct SM parse errors: {:?}", parsed_struct.errors());

    let derive_crate = analysis.crates.iter().find(|c| c.name == "demo-derive").unwrap();
    assert_eq!(derive_crate.proc_macro_entries.len(), 1);
    let comptime_code = generate_comptime_scaffold(&derive_crate.name, &derive_crate.proc_macro_entries);
    let parsed_ct = SourceFile::parse(&comptime_code, Edition::CURRENT);
    assert!(parsed_ct.errors().is_empty(), "comptime scaffold parse errors: {:?}", parsed_ct.errors());

    // Questions should include `dep:rusqlite` and `procmacro:demo-derive`!
    let questions = build_questions(&analysis);
    assert!(questions.iter().any(|q| q.id == "dep:rusqlite"), "must ask about rusqlite");
    assert!(
        questions.iter().any(|q| q.id == "procmacro:demo-derive"),
        "must recommend comptime reflection for custom proc-macro crate"
    );

    // Decisions JSON round-trip via blaze-json!
    let decisions = Decisions::from_recommended(&questions);
    let json = decisions.to_json(heap()).expect("serialize decisions");
    let decoded = Decisions::from_json(&json, heap()).expect("deserialize decisions");
    assert_eq!(decisions, decoded);

    // Full conversion drives external deps to 0 when recommended decisions are chosen!
    let conv = convert_workspace(&snap, &analysis, &decisions, None, heap()).expect("workspace scratch");
    assert_eq!(conv.total_external_edges_before, 6);
    assert_eq!(conv.total_external_edges_after, 0);
    assert!(conv.files.contains_key("crates/demo-derive/src/comptime_migration.rs"));
    let machines = &conv.files["crates/demo-bot/src/sans_io_machines.rs"];
    assert!(machines.contains("#![no_std]\n#![forbid(unsafe_code)]"), "{machines}");
    assert!(machines.contains("blaze_own::cap::Vec<u8>"), "{machines}");
    assert!(!machines.contains("extern crate alloc;"), "{machines}");
    assert!(machines.contains("phase: T0,"), "{machines}");
    assert!(machines.contains("pub core__: BotCore<"), "{machines}");
    assert_eq!(machines.matches("pub core_handle:").count(), 1);
    assert_eq!(machines.matches("OnCore(").count(), 2);
    assert_eq!(machines.matches("OnCore_2(").count(), 2);
    assert!(!machines.contains("pub sock: TcpStream"), "{machines}");
    let bot = &conv.files["crates/demo-bot/src/lib.rs"];
    assert!(bot.contains("blaze_ids::b3::hash(b)"), "{bot}");
    assert!(!bot.contains(".as_bytes()"), "{bot}");
}

#[test]
fn conflicting_or_invalid_spans_leave_the_entire_source_unchanged() {
    let src = "éabcd";
    let valid = SpanEdit { start: 2, end: 5, replacement: "X".to_owned() };
    for (start, end) in [(0, 1), (1, 1), (1, 2), (2, 5), (3, 6), (3, 4), (4, 4), (6, 5), (5, usize::MAX)] {
        let bad = SpanEdit { start, end, replacement: "Y".to_owned() };
        assert_eq!(apply_span_edits(src, vec![valid.clone(), bad]), src, "{start}..{end}");
    }
}

#[test]
fn colocated_inserts_preserve_input_order() {
    let edits = vec![
        SpanEdit { start: 2, end: 3, replacement: "end".to_owned() },
        SpanEdit { start: 2, end: 2, replacement: "first".to_owned() },
        SpanEdit { start: 0, end: 2, replacement: "λx".to_owned() },
        SpanEdit { start: 2, end: 2, replacement: "second".to_owned() },
    ];
    assert_eq!(apply_span_edits("é!", edits), "λxfirstsecondend");
}

#[test]
fn package_editions_are_local_and_repeatable() {
    let convert = |text: &str| rewrite_manifest(text, &[], &[], &BTreeMap::new(), None, heap());
    let workspace = "[workspace.package]\nedition = '2024'\n";
    assert_eq!(convert(workspace), workspace);
    for edition in ["", "edition = '2021'", "edition.workspace = true", "edition = { workspace = true }",
        "[package.edition]\nworkspace = true"]
    {
        let src = format!("[package] # keep\nname = 'sample'\n{edition}\n{workspace}");
        let out = convert(&src);
        assert!(out.contains("edition = \"blaze-2026.11\""), "{out}");
        assert!(out.ends_with(workspace), "{out}");
        assert_eq!(convert(&out), out);
    }
}

#[test]
fn converted_library_uses_a_capability_vector_and_explicit_integer_conversion() {
    let mut snap = WorkspaceSnapshot::default();
    snap.files.insert("Cargo.toml".to_owned(), "[package]\nname = 'bytes'\nedition = '2024'\n".to_owned());
    snap.files.insert("src/lib.rs".to_owned(), r#"//! Byte buffer
pub fn bytes(n: u32) -> Vec<u8> {
    Vec::with_capacity(n as usize)
}
"#.to_owned());
    let analysis = analyze_workspace(&snap, heap());
    let result = convert_workspace(&snap, &analysis, &Decisions::default(), None, heap()).expect("workspace scratch");
    assert!(result.files["Cargo.toml"].contains("edition = \"blaze-2026.11\""));
    let code = &result.files["src/lib.rs"];
    assert!(code.contains("#![no_std]\n#![forbid(unsafe_code)]"), "{code}");
    assert!(code.contains("-> blaze_own::cap::Vec<u8>"), "{code}");
    assert!(code.contains("with alloc = alloc"), "{code}");
    assert!(code.contains("blaze_own::cap::Vec::with_capacity(blaze_int::Cast::<u32, usize>::widen(n))"), "{code}");
    assert!(!code.contains(" as ") && !code.contains("allow("), "{code}");
    assert!(SourceFile::parse(code, Edition::CURRENT).errors_with_bodies().is_empty(), "{code}");
}

#[test]
fn vector_parameters_and_results_share_the_element_lifetime() {
    let src = "fn echo(items: Vec<String>) -> Vec<String> { items }";
    let strategy = AllocStrategy::ExplicitAllocHandle;
    let (once, _, remaining) = rewrite_rust_source(src, &[], strategy);
    let ty = "blaze_own::cap::Vec<blaze_own::String<blaze_own::Alloc<'a>>>";
    let signature = format!("fn echo<'a>(items: {ty}, alloc: blaze_own::Alloc<'a>) -> {ty}");
    assert!(!remaining && once.contains(&signature), "{once}");
    assert_eq!(rewrite_rust_source(&once, &[], strategy).0, once);
}

#[test]
fn byte_fields_and_repeated_elements_do_not_store_a_grant() {
    let src = "pub struct Buffer { bytes: Vec<u8> } impl Buffer {}";
    let mut out = String::new();
    let stats = crate::rewrite::rewrite_struct_alloc_fields_into(src, &mut out);
    assert_eq!(stats.structs_changed, 1);
    assert_eq!(out, "pub struct Buffer { bytes: blaze_own::cap::Vec<u8> } impl Buffer {}");

    let strategy = AllocStrategy::ExplicitAllocHandle;
    let (once, _, remaining) = rewrite_rust_source("fn bytes() -> Vec<u8> { vec![7; 3] }", &[], strategy);
    assert!(!remaining, "{once}");
    assert!(once.contains("blaze_own::cap::Vec::from_elem(7, 3)"), "{once}");
    assert_eq!(once.matches("with alloc = alloc").count(), 1);
    assert_eq!(rewrite_rust_source(&once, &[], strategy).0, once);
}

#[test]
fn unsupported_conversions_preserve_the_snapshot() {
    for input in [
        "pub fn address(p: *const u8) -> usize { p as usize }",
        "fn shadow(x: u8) -> u32 { let x = 1.0; x as u32 }",
        "#[allow (dead_code)] fn unused() {}",
    ] {
        let mut snap = WorkspaceSnapshot::default();
        snap.files.insert("Cargo.toml".to_owned(), "[package]\nname = 'demo'\n".to_owned());
        snap.files.insert("src/lib.rs".to_owned(), input.to_owned());
        let analysis = analyze_workspace(&snap, heap());
        let result = convert_workspace(&snap, &analysis, &Decisions::default(), None, heap()).expect("workspace scratch");
        assert!(result.crate_summaries.is_empty(), "{input}");
        assert_eq!(result.files, snap.files);
    }
}

#[test]
fn byte_reader_lifts_into_a_capability_vector() {
    let source = r#"pub fn load() -> Result<Vec<u8>, String> { std::fs::read("f") }"#;
    let machines = with alloc = heap() { crate::compile_file_functions_opts(source, None, None, crate::SmAllocMode::ExplicitAlloc) }
        .expect("byte reader lifts");
    let machine = machines.first().expect("load");
    assert!(machine.sans_io_code.contains("blaze_own::cap::Vec<u8>"));
    assert!(machine.runtime_driver_code.contains("blaze_own::cap::Vec::try_from_slice(b.as_slice())"));
    assert!(machine.sim_test_code.contains("blaze_own::cap::Vec::new()"));
}

#[test]
fn manifest_additions_converge_on_the_first_pass() {
    let src = "[package]\nname = 'sample'\n";
    let dependencies = BTreeMap::from([("blaze-runtime".to_owned(), ["requests".to_owned()].into())]);
    let convert = |text: &str| {
        rewrite_manifest(text, &[], &[], &dependencies, None, heap())
    };
    let out = convert(src);
    assert!(out.contains("features = [\"requests\"]"), "{out}");
    assert_eq!(convert(&out), out);

    // A comment parses as TOML but can never establish the requested table.
    let invalid = rewrite_manifest(src, &[], &[], &BTreeMap::new(), Some("# placeholder"), heap());
    assert_eq!(invalid, src);
}

#[test]
fn manifest_insert_uses_the_real_table_and_preserves_multiline_text() {
    let package = r#"[package]
name = "sample"
description = """
[dependencies]
sample = "unchanged"
[example]
"""
# [dependencies]
"#;
    let bin = "[[bin]]\nname = \"demo\"\n";
    let src = format!("{package}[dependencies] # keep this comment\nrsa = \"1\"\n{bin}");
    let out = rewrite_manifest(&src, &[], &[], &BTreeMap::from([("blaze-own".to_owned(), Default::default())]), None, heap());
    let expected = package.replacen("[package]\n", "[package]\nedition = \"blaze-2026.11\"\n", 1);
    assert!(out.starts_with(expected.as_str()), "{out}");
    assert!(out.contains("# keep this comment"), "{out}");
    assert!(out.ends_with(bin), "{out}");
    let added = blaze_toml::Document::with_parsed(&out, blaze_toml::Limits::CARGO, heap(), |doc| {
        doc.root().get("dependencies").is_some_and(|deps| {
            deps.get("blaze-own").is_some() && deps.get("rsa").is_some()
        })
    }).expect("rewritten manifest parses");
    assert!(added, "{out}");
}

#[test]
fn rewrites_manifest_and_rust_paths_cleanly() {
    let manifest = r#"[package]
name = "sample"
version = "0.1.0"
edition = "2024"

[dependencies]
serde_json = "1"
toml = "0.8"
rsa = "0.9"
"#;
    let updated = rewrite_manifest(
        manifest,
        &["serde_json".to_owned(), "toml".to_owned()],
        &[],
        &BTreeMap::from([
            ("blaze-runtime".to_owned(), ["requests".to_owned()].into()),
            ("blaze-json".to_owned(), Default::default()),
            ("blaze-toml".to_owned(), Default::default()),
        ]),
        None,
        heap(),
    );
    assert!(!updated.contains("serde_json"), "serde_json removed:\n{updated}");
    assert!(!updated.contains("\ntoml ="), "toml removed:\n{updated}");
    assert!(updated.contains("blaze-toml = { workspace = true }"), "blaze-toml added:\n{updated}");
    assert!(updated.contains("rsa = \"0.9\""), "kept dep preserved:\n{updated}");
    assert!(updated.contains("blaze-runtime = { workspace = true"), "runtime added:\n{updated}");
    assert!(updated.contains("features = [\"requests\"]"), "feature added:\n{updated}");

    let rs = r#"
use std::mem::swap;
use std::collections::HashMap;
use blake3::hash;

fn f(alloc: blaze_own::Alloc<'_>) {
    let mut m: HashMap<u32, u32> = HashMap::new();
    let v = Vec::new();
    let _ = (m, v, hash(b"hi"), swap::<u32>);
}
"#;
    let (rewritten, count, rem_std) = rewrite_rust_source(
        rs,
        &[("blake3::hash", "blaze_ids::b3::hash")],
        AllocStrategy::ExplicitAllocHandle,
    );
    assert!(count >= 4, "expected >=4 AST edits, got {count}:\n{rewritten}");
    assert!(!rem_std);
    assert!(rewritten.contains("use core::mem::swap;"));
    assert!(rewritten.contains("use blaze_hash::HashMap;"));
    assert!(rewritten.contains("blaze_ids::b3::hash"));
    assert!(rewritten.contains("blaze_own::cap::Vec::new()"));
    assert!(rewritten.contains("blaze_hash::MapOpts"));
    assert!(rewritten.contains("m: blaze_hash::Map<u32, u32, blaze_hash::FixedState, blaze_own::Alloc<'_>>"), "{rewritten}");

    let parsed = SourceFile::parse(&rewritten, Edition::CURRENT);
    assert!(parsed.errors().is_empty(), "rewritten rust had parse errors: {:?}", parsed.errors());
}

fn compile_and_run_generated(tag: &str, harness: &str) {
    // A reused PID can point at a directory this invocation does not own.
    let root = std::env::temp_dir();
    let pid = std::process::id();
    let mut suffix = 0_u64;
    let tmp_dir = loop {
        let path = root.join(format!("blaze_bstd_convert_{tag}_{pid}_{suffix}"));
        match std::fs::create_dir(&path) {
            Ok(()) => break path,
            Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => suffix += 1,
            Err(error) => panic!("create harness directory {}: {error}", path.display()),
        }
    };
    let project_dir = tmp_dir.join("project");
    let src_dir = project_dir.join("src");
    std::fs::create_dir_all(&src_dir).expect("mkdir project");
    std::fs::write(
        project_dir.join("Cargo.toml"),
        format!("[workspace]\n[package]\nname = \"{tag}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n"),
    )
    .expect("write Cargo.toml");
    std::fs::write(
        project_dir.join("Cargo.lock"),
        format!("version = 4\n\n[[package]]\nname = \"{tag}\"\nversion = \"0.1.0\"\n"),
    )
    .expect("write Cargo.lock");
    std::fs::write(src_dir.join("main.rs"), harness).expect("write main.rs");

    let blaze = std::env::var("BLAZE_BIN").unwrap_or_else(|_| "blaze".to_owned());
    let run = std::process::Command::new(&blaze)
        .arg("run")
        .current_dir(&project_dir)
        .output()
        .expect("run blaze");
    std::fs::remove_dir_all(&tmp_dir).expect("remove harness directory");
    assert!(
        run.status.success(),
        "generated sans-IO state machine failed under blaze!\nstdout:\n{}\nstderr:\n{}\n---\nsource:\n{harness}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
}

#[test]
fn emitted_sans_io_state_machine_compiles_and_runs_under_blaze() {
    let src = r#"
use std::{env, fs};

pub fn load_and_write(prefix: &str, unused_later: u32) -> Result<String, String> {
    let tag = format!("v-{unused_later}");
    let dir = env::var("APP_DIR")?;
    let path = format!("{dir}/{prefix}.txt");
    let text = fs::read_to_string(&path)?;
    let rendered = format!("{tag}: {text}");
    fs::write(&path, &rendered)?;
    Ok(rendered)
}
"#;
    let machines = with alloc = heap() { compile_file_functions(src, None) }.expect("load_and_write lifts");
    assert_eq!(machines.len(), 1);
    let sm = &machines[0];

    // Write a standalone test harness that drives the ACTUAL generated `LoadAndWriteMachine`
    // step-by-step and asserts every Effect, Event, and final Result — then compile & run it!
    let harness = format!(
        "{}\n\n\
         fn main() {{\n\
             let mut m = LoadAndWriteMachine::new(\"cfg\".to_owned(), 7);\n\
             assert_eq!(\n\
                 m.step(LoadAndWriteEvent::Start),\n\
                 LoadAndWriteStep::Need(LoadAndWriteEffect::ReadEnv {{ name: \"APP_DIR\".to_owned() }})\n\
             );\n\
             assert_eq!(\n\
                 m.step(LoadAndWriteEvent::ReadEnvDone(Ok(\"/etc/app\".to_owned()))),\n\
                 LoadAndWriteStep::Need(LoadAndWriteEffect::ReadFileString {{ path: \"/etc/app/cfg.txt\".to_owned() }})\n\
             );\n\
             assert_eq!(\n\
                 m.step(LoadAndWriteEvent::ReadFileStringDone(Ok(\"hello\".to_owned()))),\n\
                 LoadAndWriteStep::Need(LoadAndWriteEffect::WriteFile {{ path: \"/etc/app/cfg.txt\".to_owned(), data: \"v-7: hello\".to_owned() }})\n\
             );\n\
             assert_eq!(\n\
                 m.step(LoadAndWriteEvent::WriteFileDone(Ok(()))),\n\
                 LoadAndWriteStep::Done(Ok(\"v-7: hello\".to_owned()))\n\
             );\n\
             assert!(m.is_done());\n\
         }}\n",
        sm.sans_io_code
    );

    compile_and_run_generated("sm_test", &harness);
}

#[test]
fn runtime_explicit_alloc_machine_and_grouped_use_and_capability_threading() {
    let src = r#"
use std::{collections::HashMap, mem::swap, time::Instant};

pub fn record_metric(label: &str) -> u64 {
    let mut m = HashMap::new();
    let v = Vec::with_capacity(8);
    let msg = format!("metric:{label}");
    let now = Instant::now();
    let _ = (m, v, msg, swap::<u64>);
    now.elapsed().as_nanos() as u64
}
"#;
    let (rewritten, count, rem_std) = rewrite_rust_source(src, &[], AllocStrategy::ExplicitAllocHandle);
    assert!(count >= 5, "expected grouped use + alloc + clock edits, got {count}:\n{rewritten}");
    assert!(!rem_std, "all std imports should have been split into core + Blaze packages:\n{rewritten}");
    assert!(rewritten.contains("use core::mem::swap;"), "core leaf split:\n{rewritten}");
    assert!(
        rewritten.contains("use blaze_hash::HashMap;") && rewritten.contains("use blaze_runtime::clock::Instant;"),
        "imports split by package:\n{rewritten}"
    );
    assert!(rewritten.contains("alloc: blaze_own::Alloc<'_>"), "alloc param threaded:\n{rewritten}");
    assert!(rewritten.contains("clock: &blaze_runtime::clock::Clock"), "clock capability threaded:\n{rewritten}");
    assert!(rewritten.contains("clock.now()"), "Instant::now rewritten to clock.now():\n{rewritten}");
    assert!(rewritten.contains("clock.now().since_start().saturating_sub(now.since_start())"), "{rewritten}");
    assert!(rewritten.contains("blaze_own::format_in!(alloc,"), "format! rewritten to format_in!:\n{rewritten}");
    assert!(
        rewritten.contains("blaze_own::cap::Vec::with_capacity(8)"),
        "Vec::with_capacity rewritten:\n{rewritten}"
    );
    let parsed = SourceFile::parse(&rewritten, Edition::CURRENT);
    assert!(parsed.errors().is_empty(), "rewritten file parse errors: {:?}\n{rewritten}", parsed.errors());

    // Verify `SmAllocMode::ExplicitAlloc` emits `Machine<'a>`, explicit `blaze_own::Alloc<'a>`,
    // and parses cleanly with 0 syntax errors!
    let io_src = r#"
use std::{env, fs};

pub fn sync_item(key: &str) -> Result<String, String> {
    let dir = env::var("DATA_DIR")?;
    let path = format!("{dir}/{key}");
    let body = fs::read_to_string(&path)?;
    Ok(body)
}
"#;
    let machines = with alloc = heap() {
        crate::compile_file_functions_opts(io_src, None, None, crate::SmAllocMode::ExplicitAlloc)
    }
    .expect("the explicit-alloc reader lifts");
    assert_eq!(machines.len(), 1);
    let sm = &machines[0];
    assert!(sm.sans_io_code.contains("alloc: blaze_own::Alloc<'a>"), "machine holds explicit Alloc:\n{}", sm.sans_io_code);
    assert!(sm.sans_io_code.contains("blaze_own::String<blaze_own::Alloc<'a>>"), "uses blaze_own String:\n{}", sm.sans_io_code);
    assert!(sm.sans_io_code.contains("blaze_own::format_in!(alloc,"), "uses format_in!:\n{}", sm.sans_io_code);
    assert!(sm.runtime_driver_code.contains("alloc: blaze_own::Alloc<'a>"), "driver threads explicit Alloc:\n{}", sm.runtime_driver_code);
    assert!(sm.runtime_driver_code.contains("fs: &blaze_runtime::fs::Dir<blaze_runtime::fs::ReadOnly>"), "driver narrows Dir<ReadOnly>:\n{}", sm.runtime_driver_code);
    assert!(sm.runtime_driver_code.contains("env: &blaze_runtime::env::Env"), "driver takes Env capability:\n{}", sm.runtime_driver_code);

    for (lbl, code) in [
        ("runtime_sans_io", &sm.sans_io_code),
        ("runtime_driver", &sm.runtime_driver_code),
        ("runtime_sim_test", &sm.sim_test_code),
    ] {
        let p = SourceFile::parse(code, Edition::CURRENT);
        assert!(p.errors().is_empty(), "{lbl} parse errors: {:?}\n{code}", p.errors());
    }
}

#[test]
fn cyclic_loop_with_mut_var_compiles_and_runs_under_blaze() {
    let src = r#"
use std::fs;

pub fn count_lines(paths: Vec<String>) -> Result<usize, String> {
    let mut total: usize = 0;
    for p in paths {
        let text = fs::read_to_string(&p)?;
        if !text.is_empty() {
            total += 1;
        }
    }
    Ok(total)
}
"#;
    let machines = with alloc = heap() { compile_file_functions(src, None) }.expect("count_lines lifts");
    assert_eq!(machines.len(), 1);
    let sm = &machines[0];
    assert!(!sm.sans_io_code.contains("unreachable!(\"bounded CFG"), "no depth limit fallback:\n{}", sm.sans_io_code);

    let harness = format!(
        "{}\n\n\
         fn main() {{\n\
             let mut m = CountLinesMachine::new(vec![\"a\".to_owned(), \"b\".to_owned(), \"c\".to_owned()]);\n\
             assert_eq!(m.step(CountLinesEvent::Start), CountLinesStep::Need(CountLinesEffect::ReadFileString {{ path: \"a\".to_owned() }}));\n\
             assert_eq!(m.step(CountLinesEvent::ReadFileStringDone(Ok(\"hi\".to_owned()))), CountLinesStep::Need(CountLinesEffect::ReadFileString {{ path: \"b\".to_owned() }}));\n\
             assert_eq!(m.step(CountLinesEvent::ReadFileStringDone(Ok(String::new()))), CountLinesStep::Need(CountLinesEffect::ReadFileString {{ path: \"c\".to_owned() }}));\n\
             assert_eq!(m.step(CountLinesEvent::ReadFileStringDone(Ok(\"ok\".to_owned()))), CountLinesStep::Done(Ok(2)));\n\
             assert!(m.is_done());\n\
         }}\n",
        sm.sans_io_code
    );

    compile_and_run_generated("loop_sm", &harness);
}

#[test]
fn c_and_cpp_interop_preserves_dependencies_of_live_build_scripts() {
    let mut files = BTreeMap::new();
    // 1. A C FFI crate using `bindgen` + `cc` in `build.rs`.
    files.insert(
        "crates/zstd-wrapper/Cargo.toml".to_owned(),
        r#"[package]
name = "zstd-wrapper"
version = "0.1.0"
edition = "2024"

[dependencies]

[build-dependencies]
bindgen = "0.72"
cc = "1.2"
"#
        .to_owned(),
    );
    files.insert(
        "crates/zstd-wrapper/build.rs".to_owned(),
        r#"fn main() {
    cc::Build::new()
        .file("vendor/zstd/zstd.c")
        .include("vendor/zstd/include")
        .define("ZSTD_STATIC_LINKING_ONLY", Some("1"))
        .compile("zstd");
    let bindings = bindgen::Builder::default()
        .header("vendor/zstd/include/zstd.h")
        .clang_arg("-Ivendor/zstd/include")
        .generate()
        .unwrap();
    bindings.write_to_file("bindings.rs").unwrap();
}
"#
        .to_owned(),
    );
    files.insert(
        "crates/zstd-wrapper/src/lib.rs".to_owned(),
        r#"include!(concat!(env!("OUT_DIR"), "/bindings.rs"));
"#
        .to_owned(),
    );

    // 2. A C++ FFI crate using `cxx` + `cxx-build`.
    files.insert(
        "crates/rocks-cpp/Cargo.toml".to_owned(),
        r#"[package]
name = "rocks-cpp"
version = "0.1.0"
edition = "2024"

[dependencies]
cxx = "1.0"

[build-dependencies]
cxx-build = "1.0"
"#
        .to_owned(),
    );
    files.insert(
        "crates/rocks-cpp/build.rs".to_owned(),
        r#"fn main() {
    cxx_build::bridge("src/lib.rs")
        .file("vendor/rocksdb/db.cc")
        .include("vendor/rocksdb/include")
        .std("c++20")
        .compile("rocks-cpp");
}
"#
        .to_owned(),
    );
    files.insert(
        "crates/rocks-cpp/src/lib.rs".to_owned(),
        r#"#[cxx::bridge]
mod ffi {
    unsafe extern "C++" {
        include!("rocksdb/db.h");
    }
}
"#
        .to_owned(),
    );

    let snap = WorkspaceSnapshot { files };
    let analysis = analyze_workspace(&snap, heap());
    assert_eq!(analysis.total_c_interop_crates, 2);

    let questions = build_questions(&analysis);
    let q_c = questions.iter().find(|q| q.id == "c_interop:zstd-wrapper").expect("C interop question");
    assert_eq!(q_c.default_key(), "blaze_c_import");
    assert!(q_c.prompt.contains("blaze::c::import!"));

    let q_cpp = questions.iter().find(|q| q.id == "c_interop:rocks-cpp").expect("C++ interop question");
    assert_eq!(q_cpp.default_key(), "blaze_c_import");
    assert!(q_cpp.prompt.contains("blaze::cpp::import!"));

    let decisions = Decisions::from_recommended(&questions);
    let converted = convert_workspace(&snap, &analysis, &decisions, None, heap()).expect("workspace scratch");
    assert_eq!(converted.total_c_interop_scaffolds, 2);
    for path in ["crates/zstd-wrapper/build.rs", "crates/rocks-cpp/build.rs"] {
        assert_eq!(converted.files[path], snap.files[path]);
    }

    // Check C migration scaffold & Cargo.toml.
    let c_mig = converted
        .files
        .get("crates/zstd-wrapper/src/c_interop_migration.rs")
        .expect("C migration scaffold");
    assert!(c_mig.contains("blaze::c::import! {"), "C macro:\n{c_mig}");
    assert!(c_mig.contains("header \"vendor/zstd/include/zstd.h\";"), "header extracted:\n{c_mig}");
    assert!(c_mig.contains("include \"vendor/zstd/include\";"), "include extracted:\n{c_mig}");
    assert!(c_mig.contains("define ZSTD_STATIC_LINKING_ONLY = \"1\";"), "define extracted:\n{c_mig}");
    assert!(c_mig.contains("crates/zstd-wrapper/src/lib.rs:1"), "OUT_DIR include noted:\n{c_mig}");
    let c_parse = SourceFile::parse(c_mig, Edition::CURRENT);
    assert!(c_parse.errors().is_empty(), "C scaffold parse errors: {:?}\n{c_mig}", c_parse.errors());

    let c_toml = converted.files.get("crates/zstd-wrapper/Cargo.toml").unwrap();
    assert!(c_toml.contains("bindgen ="), "bindgen needed by build.rs:\n{c_toml}");
    assert!(c_toml.contains("cc ="), "cc needed by build.rs:\n{c_toml}");
    assert!(c_toml.contains("[package.metadata.blaze.c]"), "blaze.c table added:\n{c_toml}");
    assert!(c_toml.contains("sources = [\"vendor/zstd/zstd.c\"]"), "sources added:\n{c_toml}");
    assert!(
        blaze_toml::Document::with_parsed(c_toml, blaze_toml::Limits::CARGO, heap(), |_| ()).is_ok(),
        "C Cargo.toml valid:\n{c_toml}"
    );

    // Check C++ migration scaffold & Cargo.toml.
    let cpp_mig = converted
        .files
        .get("crates/rocks-cpp/src/c_interop_migration.rs")
        .expect("C++ migration scaffold");
    assert!(cpp_mig.contains("blaze::cpp::import! {"), "C++ macro:\n{cpp_mig}");
    assert!(cpp_mig.contains("header \"rocksdb/db.h\";"), "C++ header extracted:\n{cpp_mig}");
    assert!(cpp_mig.contains("std \"c++20\";"), "C++20 std extracted:\n{cpp_mig}");
    let cpp_parse = SourceFile::parse(cpp_mig, Edition::CURRENT);
    assert!(cpp_parse.errors().is_empty(), "C++ scaffold parse errors: {:?}\n{cpp_mig}", cpp_parse.errors());

    let cpp_toml = converted.files.get("crates/rocks-cpp/Cargo.toml").unwrap();
    assert!(cpp_toml.contains("cxx-build ="), "cxx-build needed by build.rs:\n{cpp_toml}");
    assert!(cpp_toml.contains("[package.metadata.blaze.c]"), "blaze.c table added:\n{cpp_toml}");
    assert!(cpp_toml.contains("std = \"c++20\""), "std = c++20 in toml:\n{cpp_toml}");
    assert!(
        blaze_toml::Document::with_parsed(cpp_toml, blaze_toml::Limits::CARGO, heap(), |_| ()).is_ok(),
        "C++ Cargo.toml valid:\n{cpp_toml}"
    );
}

#[test]
fn transitive_whole_crate_alloc_and_capability_threading_rewrites_signatures_returns_and_call_sites() {
    let mut files = BTreeMap::new();
    files.insert(
        "crates/demo/Cargo.toml".to_owned(),
        r#"[package]
name = "demo"
version = "0.1.0"
edition = "2024"

[dependencies]
"#
        .to_owned(),
    );
    files.insert(
        "crates/demo/src/format.rs".to_owned(),
        r#"pub fn format_label(id: u32) -> String {
    format!("item-{id}")
}

pub fn make_boxed(id: u32) -> Box<String> {
    Box::new(format_label(id))
}
"#
        .to_owned(),
    );
    files.insert(
        "crates/demo/src/lib.rs".to_owned(),
        r#"use std::{env, time::Instant};
pub mod format;

pub fn build_labels(n: u32) -> Vec<String> {
    let mut out = Vec::with_capacity(n as usize);
    for i in 0..n {
        out.push(format::format_label(i));
    }
    out
}

pub fn timed_build(n: u32) -> (u64, Vec<String>) {
    let t0 = Instant::now();
    let labels = build_labels(n);
    (t0.elapsed().as_nanos() as u64, labels)
}

pub fn read_tag() -> Result<Option<&'static str>, ()> {
    let _ = env::var("APP_TAG");
    Ok(None)
}

#[test]
fn smoke_root_boundary() {
    let _ = format::format_label(7);
}
"#
        .to_owned(),
    );

    let snap = WorkspaceSnapshot { files };
    let analysis = analyze_workspace(&snap, heap());
    let questions = build_questions(&analysis);
    let decisions = Decisions::from_recommended(&questions);
    let converted = convert_workspace(&snap, &analysis, &decisions, None, heap()).expect("workspace scratch");

    let fmt_rs = converted.files.get("crates/demo/src/format.rs").expect("format.rs");
    let lib_rs = converted.files.get("crates/demo/src/lib.rs").expect("lib.rs");

    // 1. Leaf function gets `'a`, `alloc: blaze_own::Alloc<'a>`, and explicit-alloc `String` return type.
    assert!(
        fmt_rs.contains("pub fn format_label<'a>(id: u32, alloc: blaze_own::Alloc<'a>) -> blaze_own::String<blaze_own::Alloc<'a>>"),
        "format_label signature:\n{fmt_rs}"
    );
    // 2. Same-file caller `make_boxed` gets explicit `Box<String>` return type AND forwards `alloc` to `format_label(id, alloc)`.
    assert!(
        fmt_rs.contains("pub fn make_boxed<'a>(id: u32, alloc: blaze_own::Alloc<'a>) -> blaze_own::Box<blaze_own::String<blaze_own::Alloc<'a>>, blaze_own::Alloc<'a>>"),
        "make_boxed signature:\n{fmt_rs}"
    );
    assert!(fmt_rs.contains("format_label(id, alloc)"), "format_label call forwarded:\n{fmt_rs}");

    // 3. Cross-file caller `build_labels` gets explicit `Vec<String>` return type AND forwards `alloc` to `format::format_label(i, alloc)`.
    assert!(
        lib_rs.contains("pub fn build_labels<'a>(n: u32, alloc: blaze_own::Alloc<'a>) -> blaze_own::cap::Vec<blaze_own::String<blaze_own::Alloc<'a>>>"),
        "build_labels signature:\n{lib_rs}"
    );
    assert!(lib_rs.contains("format::format_label(i, alloc)"), "cross-file call forwarded:\n{lib_rs}");

    // 4. Transitive caller `timed_build` gets BOTH `alloc` (from `build_labels`) and `clock` (from `Instant::now()`),
    //    rewrites its tuple return type, and forwards `alloc` to `build_labels(n, alloc)`.
    assert!(
        lib_rs.contains("pub fn timed_build<'a>(n: u32, alloc: blaze_own::Alloc<'a>, clock: &blaze_runtime::clock::Clock) -> (u64, blaze_own::cap::Vec<blaze_own::String<blaze_own::Alloc<'a>>>)"),
        "timed_build signature:\n{lib_rs}"
    );
    assert!(lib_rs.contains("build_labels(n, alloc)"), "transitive call forwarded:\n{lib_rs}");
    assert!(lib_rs.contains("clock.now()"), "clock.now rewritten:\n{lib_rs}");
    assert!(lib_rs.contains("blaze_int::Cast::<u32, usize>::widen(n)"), "{lib_rs}");
    assert!(lib_rs.contains("blaze_int::Cast::<u128, u64>::truncate("), "{lib_rs}");
    assert!(!lib_rs.contains(" as "), "{lib_rs}");

    // 5. `env::var("APP_TAG")` rewritten to `env.get(&blaze_runtime::var!("APP_TAG"))` + threads `env: &blaze_runtime::env::Env`.
    assert!(lib_rs.contains("env.get(&blaze_runtime::var!(\"APP_TAG\"))"), "env.get rewritten:\n{lib_rs}");
    assert!(lib_rs.contains("env: &blaze_runtime::env::Env"), "env param threaded:\n{lib_rs}");

    // 6. Root `#[test]` boundary passes `blaze_own::Alloc::global()` instead of adding a parameter.
    assert!(
        lib_rs.contains("fn smoke_root_boundary()"),
        "test fn signature kept:\n{lib_rs}"
    );
    assert!(
        lib_rs.contains("format::format_label(7, blaze_own::Alloc::global())"),
        "test root passes Alloc::global():\n{lib_rs}"
    );

    // 7. Both rewritten files parse with 0 syntax errors!
    for (name, text) in [("format.rs", fmt_rs), ("lib.rs", lib_rs)] {
        let p = SourceFile::parse(text, Edition::CURRENT);
        assert!(p.errors().is_empty(), "{name} parse errors: {:?}\n{text}", p.errors());
    }
}

#[test]
fn cross_crate_propagation_struct_alloc_parameterization_and_vector_collection() {
    let mut files = BTreeMap::new();
    // Crate 1: `core-fmt` exports `pub fn make_id(n: u32) -> String`
    files.insert(
        "crates/core-fmt/Cargo.toml".to_owned(),
        r#"[package]
name = "core-fmt"
version = "0.1.0"
edition = "2024"

[dependencies]
"#
        .to_owned(),
    );
    files.insert(
        "crates/core-fmt/src/lib.rs".to_owned(),
        r#"pub fn make_id(n: u32) -> String {
    format!("id-{n}")
}
"#
        .to_owned(),
    );

    // Crate 2: `app` depends on `core-fmt`, calls both `core_fmt::make_id` and imported `make_id`,
    // uses `.collect::<Vec<_>>()`, and defines both a plain heap struct and a `#[repr(C)]` struct.
    files.insert(
        "crates/app/Cargo.toml".to_owned(),
        r#"[package]
name = "app"
version = "0.1.0"
edition = "2024"

[dependencies]
core-fmt = { path = "../core-fmt" }
"#
        .to_owned(),
    );
    files.insert(
        "crates/app/src/lib.rs".to_owned(),
        r#"use std::collections::HashMap;
use core_fmt::make_id;

pub struct Cache {
    pub items: Vec<String>,
    pub counts: HashMap<String, u32>,
}

impl Cache {
    pub fn total(&self) -> usize {
        self.items.len()
    }
}

#[repr(C)]
pub struct FfiHeader {
    pub raw: Vec<u8>,
}

pub fn collect_ids(n: u32) -> Vec<String> {
    (0..n).map(|i| make_id(i)).collect::<Vec<_>>()
}

pub fn make_qualified(n: u32) -> String {
    core_fmt::make_id(n)
}
"#
        .to_owned(),
    );

    let snap = WorkspaceSnapshot { files };
    let analysis = analyze_workspace(&snap, heap());
    let questions = build_questions(&analysis);
    let decisions = Decisions::from_recommended(&questions);
    let converted = convert_workspace(&snap, &analysis, &decisions, None, heap()).expect("workspace scratch");

    assert_eq!(converted.total_parameterized_structs, 1, "only Cache (not #[repr(C)] FfiHeader) parameterized");
    assert_eq!(converted.total_cross_crate_call_rewrites, 2, "both imported and qualified cross-crate calls forwarded");

    let core_rs = converted.files.get("crates/core-fmt/src/lib.rs").expect("core-fmt/src/lib.rs");
    let app_rs = converted.files.get("crates/app/src/lib.rs").expect("app/src/lib.rs");

    assert!(
        core_rs.contains("pub fn make_id<'a>(n: u32, alloc: blaze_own::Alloc<'a>) -> blaze_own::String<blaze_own::Alloc<'a>>"),
        "core-fmt::make_id rewritten:\n{core_rs}"
    );
    assert!(!app_rs.contains("CollectIn"), "{app_rs}");
    assert!(app_rs.contains("pub struct Cache<'a>"), "Cache parameterized:\n{app_rs}");
    assert!(
        app_rs.contains("pub items: blaze_own::cap::Vec<blaze_own::String<blaze_own::Alloc<'a>>>"),
        "Cache.items field rewritten:\n{app_rs}"
    );
    assert!(
        app_rs.contains("pub counts: blaze_hash::Map<blaze_own::String<blaze_own::Alloc<'a>>, u32, blaze_hash::FixedState, blaze_own::Alloc<'a>>"),
        "Cache.counts field rewritten:\n{app_rs}"
    );
    assert!(app_rs.contains("impl<'a> Cache<'a>"), "impl<'a> Cache<'a> updated:\n{app_rs}");
    assert!(app_rs.contains("pub struct FfiHeader {"), "#[repr(C)] FfiHeader untouched:\n{app_rs}");
    assert!(app_rs.contains("make_id(i, alloc)"), "imported cross-crate call forwarded:\n{app_rs}");
    assert!(app_rs.contains(".fold(blaze_own::cap::Vec::new()"), "{app_rs}");
    assert!(
        app_rs.contains("pub fn make_qualified<'a>(n: u32, alloc: blaze_own::Alloc<'a>) -> blaze_own::String<blaze_own::Alloc<'a>>"),
        "cross-crate caller signature propagated:\n{app_rs}"
    );
    assert!(app_rs.contains("core_fmt::make_id(n, alloc)"), "qualified cross-crate call forwarded:\n{app_rs}");

    for (name, text) in [("core-fmt/src/lib.rs", core_rs), ("app/src/lib.rs", app_rs)] {
        let p = SourceFile::parse(text, Edition::CURRENT);
        assert!(p.errors().is_empty(), "{name} parse errors: {:?}\n{text}", p.errors());
    }
}

#[test]
fn detects_primitive_obsession_and_emits_explicit_newtypes_module() {
    let mut files = BTreeMap::new();
    files.insert(
        "crates/netbuf/Cargo.toml".to_owned(),
        r#"[package]
name = "netbuf"
version = "0.1.0"
edition = "2024"

[dependencies]
"#
        .to_owned(),
    );
    files.insert(
        "crates/netbuf/src/lib.rs".to_owned(),
        r#"pub struct FrameHeader {
    pub offset: u64,
    pub len: u64,
    pub peer_id: u32,
    pub session_id: u64,
    pub port: u16,
    pub timeout_ms: u64,
    pub align: usize,
}
"#
        .to_owned(),
    );

    let snap = WorkspaceSnapshot { files };
    let analysis = analyze_workspace(&snap, heap());
    assert!(
        analysis.total_newtype_candidates >= 5,
        "expected offset/len, peer_id, session_id, port, timeout_ms, align; got {}",
        analysis.total_newtype_candidates
    );

    let questions = build_questions(&analysis);
    let q = questions
        .iter()
        .find(|q| q.id == "newtype:promote_primitives")
        .expect("newtype promotion question");
    assert_eq!(q.default_key(), "emit_newtypes_module");

    let decisions = Decisions::from_recommended(&questions);
    let converted = convert_workspace(&snap, &analysis, &decisions, None, heap()).expect("workspace scratch");
    assert_eq!(converted.total_newtype_scaffolds, 1);

    let nt_rs = converted.files.get("crates/netbuf/src/newtypes.rs").expect("src/newtypes.rs");
    assert!(nt_rs.contains("ByteOffset"), "ByteOffset re-exported:\n{nt_rs}");
    assert!(nt_rs.contains("ByteLen"), "ByteLen re-exported:\n{nt_rs}");
    assert!(nt_rs.contains("Alignment"), "Alignment re-exported:\n{nt_rs}");
    assert!(nt_rs.contains("Port"), "Port re-exported:\n{nt_rs}");
    assert!(nt_rs.contains("blaze_kit::id!"), "u32 peer_id -> blaze_kit::id!:\n{nt_rs}");
    assert!(nt_rs.contains("pub struct PeerId;"), "PeerId declared:\n{nt_rs}");
    assert!(nt_rs.contains("opaque pub struct SessionId(u64);"), "u64 session_id -> opaque newtype:\n{nt_rs}");
    assert!(nt_rs.contains("blaze_newtype::newtype! {"), "{nt_rs}");
    let p = SourceFile::parse(nt_rs, Edition::CURRENT);
    assert!(p.errors().is_empty(), "newtypes.rs parse errors: {:?}\n{nt_rs}", p.errors());
}

#[test]
fn conversion_respects_existing_modules_and_unresolved_dependencies() {
    let mut snap = WorkspaceSnapshot::default();
    snap.files.insert("Cargo.toml".to_owned(), r#"[package]
name = "demo"
[dependencies]
renamed = { package = "bytes", version = "1" }
serde_json = { version = "1", optional = true }
blake3 = "1"
[features]
json = ["dep:serde_json"]
"#.to_owned());
    snap.files.insert("src/lib.rs".to_owned(), r#"
pub struct Connection {
    socket: std::net::TcpStream,
    joined: bool,
}
macro_rules! hash { () => { blake3::hash(b"data") } }
"#.to_owned());
    let existing = "src/sans_io_machines.rs";
    snap.files.insert(existing.to_owned(), "// handwritten\n".to_owned());
    let analysis = analyze_workspace(&snap, heap());
    let decisions = Decisions::from_recommended(&build_questions(&analysis));
    let result = convert_workspace(&snap, &analysis, &decisions, None, heap()).expect("workspace scratch");
    assert_eq!(result.files[existing], snap.files[existing]);
    assert_eq!(result.total_refactored_structs, 0);
    assert_eq!(result.total_external_edges_after, 3);
    for entry in ["renamed =", "serde_json =", "blake3 ="] {
        assert!(result.files["Cargo.toml"].contains(entry));
    }
}

#[test]
fn manifest_features_round_trip_without_reinterpreting_text() {
    let src = "[dependencies.blaze-runtime]\nworkspace = true\nfeatures = [\"old\"] # keep\n[dependencies]\n";
    let out = rewrite_manifest(src, &[], &[], &BTreeMap::from([
        ("blaze-runtime".to_owned(), ["new".to_owned()].into()),
        ("extra".to_owned(), Default::default()),
    ]), None, heap());
    assert!(out.contains("features = [\"new\", \"old\"] # keep"), "{out}");
    assert!(out.contains("[dependencies]\nextra ="), "{out}");
}

#[test]
fn decision_schema_errors_cannot_trigger_recommended_edits() {
    for input in [r#"{"answers":[]}"#, r#"{"version":2,"answers":{}}"#, r#"{"answers":{"dep:x":false}}"#] {
        assert!(Decisions::from_json(input, heap()).is_err(), "{input}");
    }
}

#[test]
fn long_effect_chain_and_nested_manifest_boundary() {
    let mut snap = WorkspaceSnapshot::default();
    snap.files.insert("Cargo.toml".to_owned(), "[package]\nname = 'demo'\n".to_owned());
    snap.files.insert("nested/Cargo.toml".to_owned(), "[workspace]\n".to_owned());
    snap.files.insert("nested/src/lib.rs".to_owned(), "fn unrelated() {}".to_owned());
    let mut src = String::new();
    for n in 0..90 {
        src.push_str(&format!("fn f{n}() {{ f{}(); }}\n", n + 1));
    }
    src.push_str("fn f90() { let _ = std::fs::read_to_string(\"é\"); }");
    snap.files.insert("src/lib.rs".to_owned(), src);
    let analysis = analyze_workspace(&snap, heap());
    assert_eq!(analysis.total_rs_files, 1);
    let entry = analysis.crates[0].functions.iter().find(|f| f.name == "f0").unwrap();
    assert!(entry.transitive_effects.contains(&crate::catalog::EffectKind::ReadFileString));
}

#[test]
fn return_type_edits_ignore_foreign_paths_and_const_token_trees() {
    use crate::rewrite::rewrite_return_type_with_alloc;
    assert_eq!(rewrite_return_type_with_alloc("Vec<u8>", "'a, u8"), None);
    assert_eq!(rewrite_return_type_with_alloc("other::Vec<u8>", "'a"), None);
    let input = "(Vec<u8,>, Wrap<{ f(1, 2) }>, items!(String, Vec<u8>))";
    let output = rewrite_return_type_with_alloc(input, "'a").expect("standard Vec");
    assert!(output.contains("blaze_own::cap::Vec<u8,>"), "{output}");
    assert!(output.ends_with("Wrap<{ f(1, 2) }>, items!(String, Vec<u8>))"), "{output}");
}

#[test]
fn only_rust_paths_are_rewritten() {
    let input = r####"// std::mem::swap
const TEXT: &str = r###"std::mem::swap "Vec::new()" "###;
macro_rules! example { () => { std::mem::swap(a, b) } }
fn sample() { other::vec![1]; std::mem::drop(0); }
"####;
    let (output, _, _) = rewrite_rust_source(input, &[], AllocStrategy::ExplicitAllocHandle);
    assert_eq!(output, input.replace("std::mem::drop", "core::mem::drop"));
}

#[test]
fn path_replacement_does_not_expand_its_own_output() {
    let src = "fn f() { foo::run(); foobar::run(); }";
    let rules = [("foo::", "foo::bar::")];
    let (once, _, _) = rewrite_rust_source(src, &rules, AllocStrategy::ExplicitAllocHandle);
    assert!(once.contains("foobar::run()"), "{once}");
    let (twice, _, _) = rewrite_rust_source(&once, &rules, AllocStrategy::ExplicitAllocHandle);
    assert_eq!(twice, once);
}

#[test]
fn vector_collection_preserves_existing_grouped_imports() {
    let src = "use blaze_own::{CollectIn as _};\nfn f() { let _ = (0..2).collect::<Vec<_>>(); }";
    let (once, _, _) = rewrite_rust_source(src, &[], AllocStrategy::ExplicitAllocHandle);
    assert!(once.contains(".fold(blaze_own::cap::Vec::new()"), "{once}");
    assert_eq!(once.matches("CollectIn").count(), 1, "{once}");
    let (twice, _, _) = rewrite_rust_source(&once, &[], AllocStrategy::ExplicitAllocHandle);
    assert_eq!(twice, once);
}

#[test]
fn conditional_collect_import_does_not_cover_unconditional_call() {
    let src = "#[cfg(test)]\nuse blaze_own::CollectIn as _;\nfn f() { let _ = (0..2).collect::<Vec<_>>(); }";
    let (once, _, _) = rewrite_rust_source(src, &[], AllocStrategy::ExplicitAllocHandle);
    assert!(once.starts_with("#[cfg(test)]\nuse blaze_own::CollectIn as _;"), "{once}");
    assert!(once.contains(".fold(blaze_own::cap::Vec::new()"), "{once}");
    let (twice, _, _) = rewrite_rust_source(&once, &[], AllocStrategy::ExplicitAllocHandle);
    assert_eq!(twice, once);
}

#[test]
fn alloc_import_is_inserted_once_despite_lexical_lookalikes() {
    use crate::rewrite::rewrite_rust_no_std_core;
    let header = "//! use alloc::vec::Vec;\n";
    let body = r##"const TEXT: &str = r#"use alloc::vec::Vec;"#;
type VecLike = Vec<u8>;
"##;
    let (once, _, _, _) = rewrite_rust_no_std_core(&format!("{header}{body}"));
    assert_eq!(once, format!("{header}use alloc::vec::Vec;\n{body}"));
    let (twice, edits, _, _) = rewrite_rust_no_std_core(&once);
    assert_eq!(twice, once);
    assert_eq!(edits, 0);
}

#[test]
fn comments_and_strings_are_not_crate_attributes() {
    let attr = "#![cfg_attr(not(test), /*keep*/ no_std)]\n";
    let modern = crate::rewrite::insert_no_std_header(attr, false);
    assert_eq!(modern.trim(), "/*keep*/\n\n#![no_std]\n#![forbid(unsafe_code)]");
    let src = "//! #![no_std]\n#![doc = \"extern crate alloc;\"]\n/// attached\npub struct Item;";
    let output = crate::rewrite::insert_no_std_header(src, true);
    assert!(output.contains("#![no_std]\n#![forbid(unsafe_code)]\nextern crate alloc;\n/// attached"), "{output}");
    assert_eq!(crate::rewrite::insert_no_std_header(&output, true), output);
}

#[test]
fn capability_binding_survives_intervening_trivia() {
    let src = "fn f(mut /* keep */ rng: &mut Rng) { rng.foo(); }";
    let (output, edits, _) = rewrite_rust_source(src, &[], AllocStrategy::ExplicitAllocHandle);
    assert_eq!(output, src);
    assert_eq!(edits, 0);
}

#[test]
fn custom_container_and_local_rng_do_not_authorize_capability_edits() {
    let src = "struct Vec<T>(T); struct Data { field: Vec<u8> } fn f(custom: Custom) { let rng = 1; consume(rng); custom.to_vec(); }";
    let (rewritten, count, _) = rewrite_rust_source(src, &[], AllocStrategy::ExplicitAllocHandle);
    assert_eq!(count, 0);
    assert_eq!(rewritten, src);
    let mut out = String::new();
    let stats = crate::rewrite::rewrite_struct_alloc_fields_into(src, &mut out);
    assert_eq!(stats.structs_changed, 0);
    assert_eq!(out, src);
}

#[test]
fn an_unsupported_policy_never_selects_a_different_hasher() {
    let mut decisions = Decisions::default();
    decisions.answers.insert("map:hasher".to_owned(), "sip_key".to_owned());
    assert!(decisions.validate_conversion().is_err());
    let mut snapshot = WorkspaceSnapshot::default();
    snapshot.files.insert("Cargo.toml".to_owned(), "[package]\nname='demo'\n".to_owned());
    snapshot.files.insert("src/lib.rs".to_owned(), "fn f() { let _ = HashMap::new(); }".to_owned());
    let analysis = analyze_workspace(&snapshot, heap());
    let result = convert_workspace(&snapshot, &analysis, &decisions, None, heap()).expect("workspace scratch");
    assert_eq!(result.files, snapshot.files);
    assert!(result.crate_summaries.is_empty());
}

#[test]
fn vector_storage_has_no_allocator_lifetime() {
    let src = "fn out() -> Vec<u8> { vec![1] }";
    let (code, _, remaining) = rewrite_rust_source(src, &[], AllocStrategy::CxFrameScratch);
    assert!(!remaining, "{code}");
    assert!(code.contains("fn out(cx: &blaze_runtime::Cx) -> blaze_own::cap::Vec<u8>"), "{code}");
    assert!(code.contains("with alloc = blaze_own::Alloc::of(cx.frame())"), "{code}");
    assert!(code.contains("[1].into_iter().fold(blaze_own::cap::Vec::new()"), "{code}");
    assert_eq!(rewrite_rust_source(&code, &[], AllocStrategy::CxFrameScratch).0, code);
}

#[test]
fn qualified_alloc_macros_and_std_only_apis_are_distinguished() {
    use crate::rewrite::rewrite_rust_no_std_core;
    let src = r#"fn f() { let _ = std::vec![1]; let _ = std::format!("ok"); }"#;
    let (code, _, remaining, alloc) = rewrite_rust_no_std_core(src);
    assert!(alloc && !remaining, "{code}");
    assert!(code.contains("alloc::vec![1]") && code.contains("alloc::format!"), "{code}");
    let system = "use std::alloc::System;";
    let (code, _, remaining, _) = rewrite_rust_no_std_core(system);
    assert!(remaining && code == system, "{code}");
    let locks = "use std::sync::{Mutex, RwLock};";
    let (code, _, remaining) = rewrite_rust_source(locks, &[], AllocStrategy::ExplicitAllocHandle);
    assert!(remaining && code == locks, "{code}");
}

#[test]
fn incompatible_third_party_paths_keep_their_dependency() {
    let mut snap = WorkspaceSnapshot::default();
    snap.files.insert("Cargo.toml".to_owned(),
        "[package]\nname = \"buf\"\nversion = \"0.1.0\"\n[dependencies]\nbytes = \"1\"\n".to_owned());
    let src = "pub fn make() -> bytes::BytesMut { bytes::BytesMut::new() }";
    snap.files.insert("src/lib.rs".to_owned(), src.to_owned());
    let analysis = analyze_workspace(&snap, heap());
    let out = convert_workspace(&snap, &analysis, &Decisions::default(), None, heap()).expect("workspace scratch");
    assert!(out.files["src/lib.rs"].contains(src));
    assert!(out.files["Cargo.toml"].contains("bytes = \"1\""));
    assert_eq!(out.total_external_edges_after, 1);
}

#[test]
fn automatic_rewrites_preserve_api_specific_results() {
    let mut snap = WorkspaceSnapshot::default();
    snap.files.insert("Cargo.toml".to_owned(),
        "[package]\nname = \"digest\"\nversion = \"0.1.0\"\n[dependencies]\nblake3 = \"1\"\nmemchr = \"2\"\n".to_owned());
    snap.files.insert("src/lib.rs".to_owned(), r#"
pub fn inspect(b: &[u8]) {
    let _ = blake3::hash(b).to_hex();
    let _ = *blake3::hash(b).as_bytes();
    let _ = memchr::Memchr::new(0, b);
}
"#.to_owned());
    let analysis = analyze_workspace(&snap, heap());
    let out = convert_workspace(&snap, &analysis, &Decisions::default(), None, heap()).expect("workspace scratch");
    let code = &out.files["src/lib.rs"];
    assert!(code.contains("blake3::hash(b).to_hex()"), "{code}");
    assert!(code.contains("let _ = blaze_ids::b3::hash(b);"), "{code}");
    assert!(code.contains("memchr::Memchr::new(0, b)"), "{code}");
    assert!(!out.files["Cargo.toml"].contains("blaze-memchr"));
    assert_eq!(out.total_external_edges_after, 2);
}

#[test]
fn plain_alloc_lifts_get_one_module_prelude() {
    let mut snap = WorkspaceSnapshot::default();
    snap.files.insert("Cargo.toml".to_owned(),
        "[package]\nname = \"reader\"\nversion = \"0.1.0\"\n".to_owned());
    snap.files.insert("src/lib.rs".to_owned(), r#"
pub fn read(path: &str) -> Result<String, String> {
    println!("reading");
    let text = std::fs::read_to_string(path)?;
    Ok(text)
}
"#.to_owned());
    let mut decisions = Decisions::default();
    decisions.answers.insert("alloc:strategy".to_owned(), "keep_alloc_for_now".to_owned());
    let analysis = analyze_workspace(&snap, heap());
    let out = convert_workspace(&snap, &analysis, &decisions, None, heap()).expect("workspace scratch");
    let code = &out.files["src/sans_io_machines.rs"];
    for line in ["extern crate alloc;", "use self::alloc::string::String;",
        "use self::alloc::string::ToString;", "use self::alloc::format;"]
    {
        assert_eq!(code.matches(line).count(), 1, "{code}");
    }
    assert!(SourceFile::parse(code, Edition::CURRENT).errors_with_bodies().is_empty(), "{code}");
}

fn analyze_idioms(src: &str) -> crate::WorkspaceAnalysis {
    let mut snapshot = WorkspaceSnapshot::default();
    snapshot.files.insert("Cargo.toml".to_owned(), "[package]\nname = 'idioms'\n".to_owned());
    snapshot.files.insert("src/lib.rs".to_owned(), src.to_owned());
    let analysis = analyze_workspace(&snapshot, heap());
    let krate = analysis.crates.first().expect("idioms crate");
    assert!(krate.walls.is_empty(), "{:?}", krate.walls);
    analysis
}

#[test]
fn scanner_treats_literals_and_comments_as_opaque_across_passes() {
    let src = r###"fn inert() {
    // std::fs::write( macro_rules! { UnmanagedVec
    /* ] /* blaze_own::Vec<u8, A> */ HashMap::new() } */
    let _ = r"std::fs::write( macro_rules! }";
    let _ = r##""# /* Vec::new() blaze_own::Vec<u8, A> ["##;
    let _ = br#"std::fs::write("x", b"") // )"#;
    let _ = cr#"UnmanagedVec<u8> macro_rules! { HashMap"#;
    let _ = "\"Vec::new(\\\" std::fs::write(";
    let _ = ('}', '\'', '"', b'(');
}
"###;
    let analysis = analyze_idioms(src);
    let krate = analysis.crates.first().expect("inert crate");
    assert!(krate.advisories.is_empty() && krate.std_modules.is_empty());
    assert_eq!((krate.alloc_sites, krate.map_sites), (0, 0));
    assert!(krate.functions.first().expect("inert function").direct_effects.is_empty());
    let machines = with alloc = heap() { compile_file_functions(src, None) }.expect("valid source");
    assert!(machines.is_empty());
    assert_eq!(rewrite_rust_source(src, &[], AllocStrategy::ExplicitAllocHandle), (src.to_owned(), 0, false));
    assert_eq!(crate::rewrite::rewrite_rust_no_std_core(src), (src.to_owned(), 0, false, false));
}

#[test]
fn malformed_or_deep_files_are_refused_without_partial_edits() {
    for tail in [
        "fn truncated() {".to_owned(),
        "fn mismatched() { (] }".to_owned(),
        "}".to_owned(),
        "const S: &str = r##\"Vec::new()\"#;".to_owned(),
        "/* outer /* inner */ std::fs::write()".to_owned(),
        format!("fn f() {{ {}0{} }}", "(".repeat(2048), ")".repeat(2048)),
        format!("fn f() {{ {}0{} }}", "{".repeat(2048), "}".repeat(2048)),
        format!("tokens! {{ {}x{} }}", "[".repeat(2048), "]".repeat(2048)),
        format!("type T = {}u8{};", "Vec<".repeat(2048), ">".repeat(2048)),
    ] {
        let src = format!("use std::mem::swap;\n{tail}");
        let mut snapshot = WorkspaceSnapshot::default();
        snapshot.files.insert("Cargo.toml".to_owned(), "[package]\nname='deep'\n".to_owned());
        snapshot.files.insert("src/lib.rs".to_owned(), src.clone());
        let analysis = analyze_workspace(&snapshot, heap());
        let krate = analysis.crates.first().expect("deep crate");
        assert!(krate.walls.iter().any(|wall| wall.kind == crate::analyze::WallKind::ParseError && wall.line == 2));
        let machines = with alloc = heap() { compile_file_functions(&src, None) };
        assert!(machines.is_err());
        assert_eq!(rewrite_rust_source(&src, &[], AllocStrategy::ExplicitAllocHandle), (src.clone(), 0, true));
        assert_eq!(crate::rewrite::rewrite_rust_no_std_core(&src), (src, 0, true, false));
    }
}

#[test]
fn migration_reports_agree_on_rules_locations_and_guidance() {
    use crate::report::{render_analysis_json, render_analysis_markdown};
    let src = r#"// café
macro_rules! make { () => { std::fs::write("hidden", b"") } }
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[cfg_attr(feature = "wire", derive(Custom))]
struct Data(Vec<u8, A>);
fn save(root: &std::path::Path) {
    let file = root.join("item");
    ::std /* retain */ ::fs::write(file, b"data");
}
"#;
    let analysis = analyze_idioms(src);
    let krate = analysis.crates.first().expect("idioms crate");
    let markdown = render_analysis_markdown(&analysis);
    let json = render_analysis_json(&analysis, heap()).expect("report");
    let report = blaze_json::read_in(json.as_bytes(), blaze_json::Limits::SHIPPED, heap()).expect("valid JSON");
    let rows = report.get("advisories").and_then(|v| v.as_list()).expect("advisory list");
    let expected = [
        ("macro-rules", 2, "comptime fn"),
        ("derive", 3, "#[blaze::reflect]"),
        ("derive", 4, "#[blaze::reflect]"),
        ("legacy-vector", 5, "blaze_own::cap::Vec"),
        ("safe-join", 7, "blaze_runtime::path::RelPath"),
        ("atomic-write", 8, "blaze_runtime::fs::write_atomic"),
    ];
    assert_eq!(krate.advisories.len(), expected.len(), "{:?}", krate.advisories);
    assert_eq!(rows.len(), expected.len(), "{json}");
    for (rule, line, guidance) in expected {
        let site = krate.advisories.iter().find(|site| site.rule == rule && site.line == line)
            .expect("expected rule at source line");
        assert_eq!(site.file, "src/lib.rs");
        assert!(site.detail.contains(guidance), "{}", site.detail);
        assert!(markdown.contains(guidance), "{markdown}");
        assert!(rows.iter().any(|row| {
            row.get("rule").and_then(|v| v.as_str()) == Some(rule)
                && row.get("line").and_then(|v| v.as_u64()) == Some(u64::try_from(line).expect("fixture line"))
                && row.get("file").and_then(|v| v.as_str()) == Some("src/lib.rs")
                && row.get("detail").and_then(|v| v.as_str()) == Some(site.detail)
        }), "{json}");
    }
    assert!(markdown.contains("inline for") && markdown.contains("join_under"), "{markdown}");
    for name in ["Serialize", "Deserialize"] {
        assert_eq!(krate.builtin_derives_used.get(name), Some(&1));
    }
    let (preserved, edits, _) = rewrite_rust_source(src, &[], AllocStrategy::KeepAllocForNow);
    assert_eq!(edits, 0);
    assert_eq!(preserved, src);
    let repeated = analyze_idioms(&preserved);
    assert_eq!(render_analysis_json(&repeated, heap()).expect("repeat report"), json);
}

#[test]
fn vector_advice_uses_type_paths_and_top_level_argument_count() {
    let analysis = analyze_idioms(r#"type A = UnmanagedVec<u8>;
type B = FrameVec<u8>;
type C = RegionVec<u8>;
type D = Vec<(u8, u16), Alloc<'static>,>;
type E = blaze_own::Vec<Result<u8, Error>, A>;
type F = blaze_own::Vec<u8, /* keep */ A>;
type Plain = Vec<Result<u8, Error>,>;
type Other = foreign::Vec<u8, A>;
type Many = Vec<u8, A, B>;
type Modern = blaze_own::cap::Vec<u8>;
type Branded<'id> = blaze_own::cap::BrandedVec<'id, u8>;
"#);
    let sites = &analysis.crates.first().expect("idioms crate").advisories;
    assert!(sites.iter().all(|site| site.rule == "legacy-vector"));
    assert_eq!(sites.iter().map(|site| site.line).collect::<Vec<_>>(), [1, 2, 3, 4, 5, 6]);
    assert!(sites.iter().all(|site| !site.detail.contains("blaze_own::cap::BrandedVec")));
}

#[test]
fn path_advice_requires_path_evidence_and_preserves_driver_calls() {
    let src = r#"use std::path::PathBuf;
fn store(root: &std::path::Path, name: &str) {
    let base = PathBuf::from("base");
    let a = base.join(name);
    let b = std::path::PathBuf::from("base").join(name);
    let c = PathBuf::join(&base, name);
    let d = root.join(name);
    std::fs::write(d, b"keep");
    let _ = ["a", "b"].join("/");
}
"#;
    let analysis = analyze_idioms(src);
    let sites = &analysis.crates.first().expect("idioms crate").advisories;
    let joins = sites.iter().filter(|site| site.rule == "safe-join").map(|site| site.line);
    assert_eq!(joins.collect::<Vec<_>>(), [4, 5, 6, 7]);
    assert_eq!(sites.len(), 5);
    let strategy = AllocStrategy::ExplicitAllocHandle;
    let (once, edits, remaining) = rewrite_rust_source(src, &[], strategy);
    assert_eq!(once, src);
    assert!(remaining && edits == 0);
    assert_eq!(rewrite_rust_source(&once, &[], strategy).0, once);
}

#[test]
fn opaque_input_and_unrelated_names_do_not_trigger_migration_advice() {
    let src = r##"// macro_rules! ignored { () => {} }
const TEXT: &str = "#[derive(Debug)] FrameVec<u8> std::fs::write()";
tokens! { #[derive(Clone)] type Buffer = RegionVec<u8>; std::fs::write(a, b); }
#[blaze::reflect]
struct Record;
fn other(handle: Handle) {
    handle.join("part");
    foreign::PathBuf::from("base").join("part");
    foreign::fs::write("file", b"");
    let writer = std::fs::write;
    blaze_runtime::fs::write_atomic(cx, dir, path, data);
    blaze_runtime::path::RelPath::parse("part")?.join_under(root);
}
"##;
    let analysis = analyze_idioms(src);
    let sites = &analysis.crates.first().expect("idioms crate").advisories;
    assert!(sites.is_empty(), "{sites:?}");
}

#[test]
fn advisory_matching_respects_shadowing_and_call_arity() {
    let analysis = analyze_idioms(r#"struct Vec<T, A>(T, A);
type Local = Vec<u8, Tag>;
fn join(root: &std::path::Path) {
    { let root = ["a", "b"]; root.join("/"); }
    root.join("child");
    root.join();
    std::fs::write("missing data");
}
fn unrelated(root: Other) { root.join("other"); }
"#);
    let sites = &analysis.crates.first().expect("idioms crate").advisories;
    assert_eq!(sites.len(), 1, "{sites:?}");
    let site = sites.first().expect("unshadowed root");
    assert_eq!((site.rule, site.line), ("safe-join", 5));

    let analysis = analyze_idioms(r#"fn visit(root: &std::path::Path) {
    if let Some(root) = children(root.join("if")) {
        root.join("/");
    } else {
        root.join("else");
    }
    while let Some(root) = children(root.join("while")) {
        root.join("/");
    }
    for root in children(root.join("for")) {
        root.join("/");
    }
    root.join("after");
}
"#);
    let sites = &analysis.crates.first().expect("idioms crate").advisories;
    assert!(sites.iter().all(|site| site.rule == "safe-join"));
    assert_eq!(sites.iter().map(|site| site.line).collect::<Vec<_>>(), [2, 5, 7, 10, 13]);
}

#[test]
fn a_path_binding_survives_closures_and_its_own_shadowing_initializer() {
    let analysis = analyze_idioms(r#"use blaze_own::Vec;
type Bytes<'a> = Vec<u8, blaze_own::Alloc<'a>>;
fn f(root: &Path) {
    let callback = |root: Other| root.join("opaque");
    let root = root.join("first");
    let _ = callback;
}
"#);
    let sites = &analysis.crates.first().expect("idioms crate").advisories;
    assert_eq!(sites.iter().map(|site| (site.rule, site.line)).collect::<Vec<_>>(),
        [("legacy-vector", 2), ("safe-join", 5)]);
}

#[test]
fn vector_factories_move_the_handle_to_growth_and_keep_the_element() {
    let strategy = AllocStrategy::ExplicitAllocHandle;
    for (factory, expected) in [
        ("new_in(alloc)", "blaze_own::cap::Vec::new()"),
        ("with_capacity_in(n, alloc)", "with alloc = alloc { blaze_own::cap::Vec::with_capacity(n) }"),
    ] {
        let src = format!(
            "fn make<'a>(n: usize, alloc: blaze_own::Alloc<'a>) -> blaze_own::Vec<(&'a str, u32), blaze_own::Alloc<'a>> {{ blaze_own::Vec::{factory} }}"
        );
        let (code, edits, remaining) = rewrite_rust_source(&src, &[], strategy);
        assert!(!remaining && edits == 2, "{code}");
        assert!(code.contains("-> blaze_own::cap::Vec<(&'a str, u32)>"), "{code}");
        assert!(code.contains(expected), "{code}");
        assert_eq!(rewrite_rust_source(&code, &[], strategy).0, code);
        let mut snapshot = WorkspaceSnapshot::default();
        snapshot.files.insert("Cargo.toml".to_owned(), "[package]\nname='buffer'\nedition='2024'\n".to_owned());
        snapshot.files.insert("src/lib.rs".to_owned(), src);
        let analysis = analyze_workspace(&snapshot, heap());
        let result = convert_workspace(&snapshot, &analysis, &Decisions::default(), None, heap()).expect("workspace scratch");
        let manifest = result.files.get("Cargo.toml").expect("converted manifest");
        assert!(manifest.contains("blaze-2026.11") && manifest.contains("blaze-own"), "{manifest}");
        assert!(result.files.get("src/lib.rs").is_some_and(|text| text.contains(&code)));
    }
}
