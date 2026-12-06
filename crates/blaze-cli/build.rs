//! Links the `blaze` binary on macOS with `-dead_strip_dylibs`: ld64 then drops every library a
//! crate's `#[link]` named that no symbol of the binary is bound to, so dyld neither loads nor
//! initialises it at each start. Measured 2026-11-16 on a release `blaze` (the coordinator's
//! harness): without it the binary linked VideoToolbox, CoreVideo, CoreMedia, libobjc, Foundation,
//! Security and libiconv besides CoreFoundation, CoreServices and libSystem; with it only the
//! last three, and `blaze` with no arguments started about 0.4 ms sooner. Safe for this binary:
//! nothing in it relies on a library loaded for its initialisers alone (an Objective-C category,
//! a `+load` method, a constructor with no symbol bound), which this flag would drop.
//! `tests/links.rs` holds the result: the binary links libSystem and nothing else.
//!
//! Also computes all 5 compiler-stage source-closure digests (`EXPANDER_SOURCE`,
//! `LOWERING_SOURCE`, `BODY_CHECKER_SOURCE`, `NAMES_SOURCE`, `CODE_BUILDER_SOURCE`; D105,
//! `docs/plan/design/producer-id.md`, Rule 21) via a single `blaze-producers` workspace walk
//! mixed with target/debug_assertions build settings, written to `$OUT_DIR/stage_producers.rs`.
//! Rebuilding `blaze-cli` after editing CLI/TUI/linker glue changes the binary's `LC_UUID`
//! without invalidating cached compiler records in `~/.blaze`.

use core::fmt::Write as _;
use std::fs;
use std::io::ErrorKind;
use std::path::Path;
use std::process::ExitCode;

use blaze_ids::Hasher;
use blaze_ids::producer::Row;
use blaze_producers::{Digest, Entry, Step, Walk};

const EXPANDER_CFG_DOMAIN: &str = "blaze-cli expander cfg 1";
const LOWERING_CFG_DOMAIN: &str = "blaze-cli lowering cfg 1";
const BODY_CHECKER_CFG_DOMAIN: &str = "blaze-cli body-checker cfg 1";
const NAMES_CFG_DOMAIN: &str = "blaze-cli names cfg 1";
const CODE_BUILDER_CFG_DOMAIN: &str = "blaze-cli code-builder cfg 1";
const FILE_ITEMS_CFG_DOMAIN: &str = "blaze-cli file-items cfg 1";
const HEADS_CFG_DOMAIN: &str = "blaze-cli heads cfg 1";
const UNITS_CFG_DOMAIN: &str = "blaze-cli units cfg 1";
const SCRIPTS_CFG_DOMAIN: &str = "blaze-cli scripts cfg 1";
const LINT_CFG_DOMAIN: &str = "blaze-cli lint cfg 1";
const NATIVE_CFG_DOMAIN: &str = "blaze-cli native cfg 1";
const PACK_FILE_ITEMS_CFG_DOMAIN: &str = "blaze-cli pack-file-items cfg 1";
const PACK_FILE_ITEMS_ROOTS: [&str; 2] = ["blaze-file-items", "blaze-drive"];
const PACK_FILE_ITEMS_CLI_FILES: [&str; 3] = [
    "crates/blaze-cli/src/engine_bodies.rs",
    "crates/blaze-cli/src/front_load.rs",
    "crates/blaze-cli/src/sweep.rs",
];
const FILE_ITEMS_ROOTS: [&str; 4] = ["blaze-file-items", "blaze-drive", "blaze-lex", "blaze-lint"];
const FILE_ITEMS_CLI_FILES: [&str; 11] = [
    "crates/blaze-cli/src/body_types.rs",
    "crates/blaze-cli/src/data_include.rs",
    "crates/blaze-cli/src/engine_bodies.rs",
    "crates/blaze-cli/src/engine_check.rs",
    "crates/blaze-cli/src/engine_heads.rs",
    "crates/blaze-cli/src/engine_tasks.rs",
    "crates/blaze-cli/src/front_load.rs",
    "crates/blaze-cli/src/lints.rs",
    "crates/blaze-cli/src/signature.rs",
    "crates/blaze-cli/src/sweep.rs",
    "crates/blaze-cli/src/work.rs",
];
const HEADS_CLI_FILES: [&str; 6] = [
    "crates/blaze-cli/src/engine_heads.rs",
    "crates/blaze-cli/src/engine_heads_once.rs",
    "crates/blaze-cli/src/engine_head_consts.rs",
    "crates/blaze-cli/src/engine_head_notes.rs",
    "crates/blaze-cli/src/front_load.rs",
    "crates/blaze-cli/src/signature.rs",
];
const UNITS_ROOTS: [&str; 8] = [
    "blaze-unit-graph",
    "blaze-manifest",
    "blaze-fetch",
    "blaze-drive",
    "blaze-paths",
    "blaze-toolchain",
    "blaze-world",
    "blaze-run",
];
const UNITS_CLI_FILES: [&str; 10] = [
    "crates/blaze-cli/src/engine_units.rs",
    "crates/blaze-cli/src/units.rs",
    "crates/blaze-cli/src/graph.rs",
    "crates/blaze-cli/src/graph_payload.rs",
    "crates/blaze-cli/src/fetch.rs",
    "crates/blaze-cli/src/engine_plan_cfg.rs",
    "crates/blaze-cli/src/engine_check.rs",
    "crates/blaze-cli/src/sweep.rs",
    "crates/blaze-cli/src/test_args.rs",
    "crates/blaze-cli/src/test_cache.rs",
];
const SCRIPTS_ROOTS: [&str; 8] = [
    "blaze-proc-macro",
    "blaze-build-script",
    "blaze-drive",
    "blaze-world",
    "blaze-apple-sdk",
    "blaze-ladder",
    "blaze-emit",
    "blaze-export",
];
const SCRIPTS_CLI_FILES: [&str; 13] = [
    "crates/blaze-cli/src/engine_native.rs",
    "crates/blaze-cli/src/engine_scripts.rs",
    "crates/blaze-cli/src/engine_script_reads.rs",
    "crates/blaze-cli/src/macros.rs",
    "crates/blaze-cli/src/native_image.rs",
    "crates/blaze-cli/src/native_module_compile.rs",
    "crates/blaze-cli/src/native_sysroot.rs",
    "crates/blaze-cli/src/proc_env.rs",
    "crates/blaze-cli/src/proc_runner.rs",
    "crates/blaze-cli/src/script_modules.rs",
    "crates/blaze-cli/src/scripts.rs",
    "crates/blaze-cli/src/sdk.rs",
    "crates/blaze-cli/src/unbuilt_stub.rs",
];
const LINT_ROOTS: [&str; 3] = ["blaze-lint", "blaze-effects", "blaze-drive"];
const LINT_CLI_FILES: [&str; 2] = [
    "crates/blaze-cli/src/lints.rs",
    "crates/blaze-cli/src/engine_lints.rs",
];
const NATIVE_ROOTS: [&str; 8] = [
    "blaze-native",
    "blaze-export",
    "blaze-apple-sdk",
    "blaze-build-script",
    "blaze-drive",
    "blaze-scope",
    "blaze-lower",
    "blaze-file-items",
];
const NATIVE_EXTRA_FILES: [&str; 5] = [
    "crates/blaze-ladder/src/natives.rs",
    "crates/blaze-ladder/src/native_links.rs",
    "crates/blaze-ladder/src/front2/links.rs",
    "crates/blaze-cli/src/engine_native.rs",
    "crates/blaze-cli/src/native_image.rs",
];
const LTO_DRIVER_CFG_DOMAIN: &str = "blaze-cli lto-driver cfg 1";
const LTO_DRIVER_CLI_FILES: [&str; 8] = [
    "crates/blaze-cli/src/build/lto.rs",
    "crates/blaze-cli/src/build/mod.rs",
    "crates/blaze-cli/src/build/walk.rs",
    "crates/blaze-cli/src/build/walk_cache.rs",
    "crates/blaze-cli/src/code_pool/worker.rs",
    "crates/blaze-cli/src/code_pool/unified.rs",
    "crates/blaze-cli/src/own_process.rs",
    "crates/blaze-cli/src/run_parent.rs",
];

const fn row_cfg_domain(row: Row) -> &'static str {
    match row {
        Row::Expander => EXPANDER_CFG_DOMAIN,
        Row::Lowering => LOWERING_CFG_DOMAIN,
        Row::BodyChecker => BODY_CHECKER_CFG_DOMAIN,
        Row::Names => NAMES_CFG_DOMAIN,
        Row::CodeBuilder => CODE_BUILDER_CFG_DOMAIN,
        Row::Whole => "blaze-cli whole cfg 1",
        Row::FileItems => FILE_ITEMS_CFG_DOMAIN,
        Row::Heads => HEADS_CFG_DOMAIN,
        Row::Units => UNITS_CFG_DOMAIN,
        Row::Scripts => SCRIPTS_CFG_DOMAIN,
        Row::Lint => LINT_CFG_DOMAIN,
        Row::Native => NATIVE_CFG_DOMAIN,
    }
}

const fn row_const_name(row: Row) -> &'static str {
    match row {
        Row::Expander => "EXPANDER_SOURCE",
        Row::Lowering => "LOWERING_SOURCE",
        Row::BodyChecker => "BODY_CHECKER_SOURCE",
        Row::Names => "NAMES_SOURCE",
        Row::CodeBuilder => "CODE_BUILDER_SOURCE",
        Row::Whole => "WHOLE_SOURCE",
        Row::FileItems => "FILE_ITEMS_SOURCE",
        Row::Heads => "HEADS_SOURCE",
        Row::Units => "UNITS_SOURCE",
        Row::Scripts => "SCRIPTS_SOURCE",
        Row::Lint => "LINT_SOURCE",
        Row::Native => "NATIVE_SOURCE",
    }
}

fn cargo_directive(args: core::fmt::Arguments<'_>) {
    println!("cargo::{args}");
}

fn main() -> ExitCode {
    #[expect(clippy::disallowed_methods, reason = "cargo hands a build script its target only as `CARGO_CFG_TARGET_OS`")]
    let Ok(os) = std::env::var("CARGO_CFG_TARGET_OS") else {
        eprintln!("blaze-cli build.rs: cargo must set CARGO_CFG_TARGET_OS");
        return ExitCode::FAILURE;
    };
    if os == "macos" {
        cargo_directive(format_args!("rustc-link-arg-bins=-Wl,-dead_strip_dylibs"));
    }
    // The tool's identity is the linker's id of the binary (src/build_id.rs): ld64 writes
    // LC_UUID by default, and Blaze's own ELF exporter always writes a deterministic build-id
    // note natively (`crates/blaze-export/src/elf.rs`). Under external linkers, ask GNU ld/lld
    // for a sha1 build-id note on Linux.
    if os == "linux" {
        cargo_directive(format_args!("rustc-link-arg=-Wl,--build-id=sha1"));
    }
    cargo_directive(format_args!("rerun-if-changed=build.rs"));
    cargo_directive(format_args!("rerun-if-env-changed=CARGO_CFG_DEBUG_ASSERTIONS"));

    let alloc = blaze_own::Heap::process().alloc();
    if let Err(why) = emit_producers(&os, alloc) {
        eprintln!("blaze-cli build.rs: failed to compute producer digests: {why}");
        return ExitCode::FAILURE;
    }
    ExitCode::SUCCESS
}

fn emit_producers(os: &str, alloc: blaze_own::Alloc<'_>) -> Result<(), String> {
    #[expect(clippy::disallowed_methods, reason = "cargo hands a build script its manifest/out dirs and cfg via env")]
    let manifest_dir = std::env::var("CARGO_MANIFEST_DIR").map_err(|_| String::from("missing or non-UTF-8 CARGO_MANIFEST_DIR"))?;
    #[expect(clippy::disallowed_methods, reason = "cargo hands a build script its out dir via env")]
    let out_dir = std::env::var("OUT_DIR").map_err(|_| String::from("missing or non-UTF-8 OUT_DIR"))?;
    #[expect(clippy::disallowed_methods, reason = "cargo hands a build script its target arch via env")]
    let arch = std::env::var("CARGO_CFG_TARGET_ARCH").map_err(|_| String::from("missing or non-UTF-8 CARGO_CFG_TARGET_ARCH"))?;
    #[expect(clippy::disallowed_methods, reason = "cargo hands a build script its target env via env")]
    let env_name = std::env::var("CARGO_CFG_TARGET_ENV").unwrap_or_default();
    #[expect(clippy::disallowed_methods, reason = "cargo sets CARGO_CFG_DEBUG_ASSERTIONS when debug assertions are on")]
    let debug_assertions = std::env::var_os("CARGO_CFG_DEBUG_ASSERTIONS").is_some();

    let workspace_root = Path::new(&manifest_dir).join("../..");
    let out_dir_path = Path::new(&out_dir);
    let read_opt = |path: &Path, label: &str| match fs::read(path) {
        Ok(b) => Ok(Some(b)),
        Err(e) if e.kind() == ErrorKind::NotFound => Ok(None),
        Err(e) => Err(format!("read {label}: {e}")),
    };
    let drive_walk = |walk: &mut Walk<'_>| {
        loop {
            let (is_list, path) = match walk.next().map_err(|why| format!("{why}"))? {
                Step::Done => return Ok(()),
                Step::Read(path) => (false, path.to_owned()),
                Step::List(path) => (true, path.to_owned()),
            };
            let full = workspace_root.join(&path);
            if !is_list {
                let bytes = read_opt(&full, &path)?;
                walk.read(bytes.as_deref()).map_err(|why| format!("{why}"))?;
                continue;
            }
            let dir = match fs::read_dir(&full) {
                Ok(d) => d,
                Err(e) if e.kind() == ErrorKind::NotFound => {
                    walk.listed(None).map_err(|why| format!("{why}"))?;
                    continue;
                }
                Err(e) => return Err(format!("list {path}: {e}")),
            };
            let mut names = blaze_own::Vec::new_in(alloc);
            for entry in dir {
                let entry = entry.map_err(|e| format!("list {path}: {e}"))?;
                let Ok(name) = entry.file_name().into_string() else {
                    continue;
                };
                let is_dir = fs::metadata(entry.path())
                    .map_err(|e| format!("metadata {path}/{name}: {e}"))?
                    .is_dir();
                names.push((name, is_dir));
            }
            let mut entries = blaze_own::Vec::with_capacity_in(names.len(), alloc);
            for (n, d) in names.iter() {
                entries.push(Entry { name: n.as_str(), is_dir: *d });
            }
            walk.listed(Some(entries.as_slice())).map_err(|why| format!("{why}"))?;
        }
    };
    let append_const = |generated: &mut blaze_own::String<blaze_own::Alloc<'_>>, doc: &str, const_name: &str, digest: &[u8; 32]| {
        generated.push_str(doc);
        let _ = write!(generated, "pub(crate) const {const_name}: [u8; 32] = [");
        for (i, b) in digest.iter().enumerate() {
            if i > 0 {
                generated.push_str(", ");
            }
            let _ = write!(generated, "0x{b:02x}");
        }
        generated.push_str("];\n");
    };
    let write_if_changed = |file_name: &str, content: &[u8]| {
        let out_path = out_dir_path.join(file_name);
        let unchanged = read_opt(&out_path, file_name).ok().flatten().is_some_and(|old| old == content);
        if unchanged {
            Ok(())
        } else {
            fs::write(&out_path, content).map_err(|e| format!("write {}: {e}", out_path.display()))
        }
    };

    // 1. All 5 compiler-stage producer rows (`Expander`, `Lowering`, `BodyChecker`, `Names`,
    // `CodeBuilder`) via a single `blaze-producers` workspace walk + build cfg.
    let mut stage_walk = Walk::new(alloc);
    drive_walk(&mut stage_walk)?;
    let digests = stage_walk.finish().map_err(|why| format!("{why}"))?;
    for rel in digests.watch.iter() {
        cargo_directive(format_args!("rerun-if-changed={}", workspace_root.join(rel.as_str()).display()));
    }
    let mut stage_generated = blaze_own::String::new_in(alloc);
    let mut expander_mixed = [0u8; 32];
    let mut lowering_mixed = [0u8; 32];
    let mut body_checker_mixed = [0u8; 32];
    let mut names_mixed = [0u8; 32];
    let mut code_builder_mixed = [0u8; 32];
    for (row, digest) in digests.rows {
        let row_digest = match digest {
            Digest::Source(bytes) => bytes,
            Digest::Refused(why) => return Err(format!("{} row refused: {why}", row.name())),
        };
        let mut hasher = Hasher::new(row_cfg_domain(row));
        hasher
            .part(&row_digest)
            .part(arch.as_bytes())
            .part(os.as_bytes())
            .part(env_name.as_bytes())
            .part(&[u8::from(debug_assertions)]);
        let mixed = hasher.finish().0;
        match row {
            Row::Expander => expander_mixed = mixed,
            Row::Lowering => lowering_mixed = mixed,
            Row::BodyChecker => body_checker_mixed = mixed,
            Row::Names => names_mixed = mixed,
            Row::CodeBuilder => code_builder_mixed = mixed,
            _ => {}
        }
        let doc = format!(
            "/// Compile-time `ProducerId` digest for `{}` from `blaze-producers` + build cfg (Rule 21).\n",
            row.name()
        );
        append_const(&mut stage_generated, &doc, row_const_name(row), &mixed);
    }

    let compute_crates_closure = |label: &str, domain: &'static str, roots: &[&str], extra_files: &[&str]| -> Result<[u8; 32], String> {
        let mut walk = Walk::for_crates(roots, alloc).map_err(|why| format!("{why}"))?;
        drive_walk(&mut walk)?;
        let finished = walk.finish_crates(label).map_err(|why| format!("{why}"))?;
        let closure_digest = match finished.digest {
            Digest::Source(bytes) => bytes,
            Digest::Refused(why) => return Err(format!("{label} closure refused: {why}")),
        };
        for rel in finished.watch.iter() {
            cargo_directive(format_args!("rerun-if-changed={}", workspace_root.join(rel.as_str()).display()));
        }
        let mut hasher = Hasher::new(domain);
        hasher.part(&closure_digest);
        for &rel in extra_files {
            let full = workspace_root.join(rel);
            cargo_directive(format_args!("rerun-if-changed={}", full.display()));
            let bytes = match read_opt(&full, rel)? {
                Some(b) => b,
                None => return Err(format!("missing {rel}")),
            };
            hasher.part(rel.as_bytes()).part(&bytes);
        }
        hasher
            .part(arch.as_bytes())
            .part(os.as_bytes())
            .part(env_name.as_bytes())
            .part(&[u8::from(debug_assertions)]);
        Ok(hasher.finish().0)
    };

    // Dedicated CLI-stage rows (`FileItems`, `Heads`, `Units`, `Scripts`, `Lint`, `Native`),
    // replacing `Row::Whole` (`LC_UUID`) across all `Kind`s while keeping every key Rule-21 sound.
    let file_items_digest = compute_crates_closure("file-items", FILE_ITEMS_CFG_DOMAIN, &FILE_ITEMS_ROOTS, &FILE_ITEMS_CLI_FILES)?;
    append_const(
        &mut stage_generated,
        "/// Compile-time `ProducerId` digest for `file-items` (`FileItems`/`Surface`/`Owners`; Rule 21).\n",
        row_const_name(Row::FileItems),
        &file_items_digest,
    );

    let mut heads_hasher = Hasher::new(HEADS_CFG_DOMAIN);
    heads_hasher.part(&body_checker_mixed).part(&names_mixed);
    for &rel in &HEADS_CLI_FILES {
        let full = workspace_root.join(rel);
        cargo_directive(format_args!("rerun-if-changed={}", full.display()));
        let bytes = match read_opt(&full, rel)? {
            Some(b) => b,
            None => return Err(format!("missing {rel}")),
        };
        heads_hasher.part(rel.as_bytes()).part(&bytes);
    }
    heads_hasher
        .part(arch.as_bytes())
        .part(os.as_bytes())
        .part(env_name.as_bytes())
        .part(&[u8::from(debug_assertions)]);
    let heads_digest = heads_hasher.finish().0;
    append_const(
        &mut stage_generated,
        "/// Compile-time `ProducerId` digest for `heads` (`Signature`/`ImplBucket`; Rule 21).\n",
        row_const_name(Row::Heads),
        &heads_digest,
    );

    let units_digest = compute_crates_closure("units", UNITS_CFG_DOMAIN, &UNITS_ROOTS, &UNITS_CLI_FILES)?;
    append_const(
        &mut stage_generated,
        "/// Compile-time `ProducerId` digest for `units` (`Units`/`UnitGraph`/`Fetch`/`Given`/`Test`; Rule 21).\n",
        row_const_name(Row::Units),
        &units_digest,
    );

    // Fold all 5 compiler-stage digests (`Expander`, `Lowering`, `BodyChecker`, `Names`,
    // `CodeBuilder`) alongside the `SCRIPTS_ROOTS` closure (`blaze-export`, `blaze-emit`,
    // `blaze-ladder`, `blaze-proc-macro`, `blaze-build-script`, etc.) and `SCRIPTS_CLI_FILES`
    // (including `unbuilt_stub.rs`, `native_module_compile.rs`, `native_sysroot.rs`,
    // `proc_runner.rs`) so ANY compiler pipeline change invalidates `ProducerId<Scripts>`
    // for both proc-macro and build-script native modules (Issue #3075, Rule 21).
    let scripts_closure_digest = compute_crates_closure("scripts", SCRIPTS_CFG_DOMAIN, &SCRIPTS_ROOTS, &SCRIPTS_CLI_FILES)?;
    let mut scripts_hasher = Hasher::new(SCRIPTS_CFG_DOMAIN);
    scripts_hasher
        .part(&scripts_closure_digest)
        .part(&expander_mixed)
        .part(&lowering_mixed)
        .part(&body_checker_mixed)
        .part(&names_mixed)
        .part(&code_builder_mixed);
    let scripts_digest = scripts_hasher.finish().0;
    append_const(
        &mut stage_generated,
        "/// Compile-time `ProducerId` digest for `scripts` (`MacroModule`/`Script`; Rule 21).\n",
        row_const_name(Row::Scripts),
        &scripts_digest,
    );

    let lint_digest = compute_crates_closure("lint", LINT_CFG_DOMAIN, &LINT_ROOTS, &LINT_CLI_FILES)?;
    append_const(
        &mut stage_generated,
        "/// Compile-time `ProducerId` digest for `lint` (`Lint`; Rule 21).\n",
        row_const_name(Row::Lint),
        &lint_digest,
    );

    let native_digest = compute_crates_closure("native", NATIVE_CFG_DOMAIN, &NATIVE_ROOTS, &NATIVE_EXTRA_FILES)?;
    append_const(
        &mut stage_generated,
        "/// Compile-time `ProducerId` digest for `native` (`Links`/`Native`; Rule 21).\n",
        row_const_name(Row::Native),
        &native_digest,
    );

    let mut lto_driver_hasher = Hasher::new(LTO_DRIVER_CFG_DOMAIN);
    for &rel in &LTO_DRIVER_CLI_FILES {
        let full = workspace_root.join(rel);
        cargo_directive(format_args!("rerun-if-changed={}", full.display()));
        let bytes = match read_opt(&full, rel)? {
            Some(b) => b,
            None => return Err(format!("missing {rel}")),
        };
        lto_driver_hasher.part(rel.as_bytes()).part(&bytes);
    }
    lto_driver_hasher
        .part(arch.as_bytes())
        .part(os.as_bytes())
        .part(env_name.as_bytes())
        .part(&[u8::from(debug_assertions)]);
    let lto_driver_digest = lto_driver_hasher.finish().0;
    append_const(
        &mut stage_generated,
        "/// Compile-time source digest for `blaze-cli` LTO/BLZLIR driver files + build cfg (Rule 21, Rule 54).\n",
        "LTO_DRIVER_SOURCE",
        &lto_driver_digest,
    );

    let _ = writeln!(stage_generated, "#[cfg(test)] pub(crate) const CODE_BUILDER_TARGET_ENV: &str = \"{env_name}\";");
    write_if_changed("stage_producers.rs", stage_generated.as_bytes())?;

    // 2. `PACK_FILE_ITEMS_SOURCE`: dedicated pack `FileItems` closure (`blaze-file-items` +
    // `blaze-drive`) plus the exact `blaze-cli` pack `FileItems` encode/decode/domain files
    // (`engine_bodies.rs`, `front_load.rs`, `sweep.rs`) and build cfg. Excludes codegen crates
    // (`blaze-emit`, `blaze-lir`, `blaze-ladder`, etc.) and unrelated CLI files (Rule 21, 52, 54).
    let pfi_digest = compute_crates_closure("pack-file-items", PACK_FILE_ITEMS_CFG_DOMAIN, &PACK_FILE_ITEMS_ROOTS, &PACK_FILE_ITEMS_CLI_FILES)?;
    let mut pfi_generated = blaze_own::String::new_in(alloc);
    append_const(
        &mut pfi_generated,
        "/// Compile-time pack `FileItems` producer digest (`blaze-file-items` + `blaze-drive` closures + CLI pack `FileItems` files + build cfg; Rule 21, 52, 54).\n",
        "PACK_FILE_ITEMS_SOURCE",
        &pfi_digest,
    );
    write_if_changed("pack_file_items_producer.rs", pfi_generated.as_bytes())?;
    Ok(())
}
