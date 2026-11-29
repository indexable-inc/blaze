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
//! `docs/v2/plan/design/producer-id.md`, Rule 21) via a single `blaze-producers` workspace walk
//! mixed with target/debug_assertions build settings, written to `$OUT_DIR/stage_producers.rs`.
//! Rebuilding `blaze-cli` after editing CLI/TUI/linker glue changes the binary's `LC_UUID`
//! without invalidating cached compiler records in `~/.blaze/v2`.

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
const PACK_FILE_ITEMS_CFG_DOMAIN: &str = "blaze-cli pack-file-items cfg 1";
const PACK_FILE_ITEMS_ROOTS: [&str; 2] = ["blaze-file-items", "blaze-drive"];
const PACK_FILE_ITEMS_CLI_FILES: [&str; 3] = [
    "crates/blaze-cli/src/engine_bodies.rs",
    "crates/blaze-cli/src/front_load.rs",
    "crates/blaze-cli/src/sweep.rs",
];

const fn row_cfg_domain(row: Row) -> &'static str {
    match row {
        Row::Expander => EXPANDER_CFG_DOMAIN,
        Row::Lowering => LOWERING_CFG_DOMAIN,
        Row::BodyChecker => BODY_CHECKER_CFG_DOMAIN,
        Row::Names => NAMES_CFG_DOMAIN,
        Row::CodeBuilder => CODE_BUILDER_CFG_DOMAIN,
        Row::Whole => "blaze-cli whole cfg 1",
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
        let doc = format!(
            "/// Compile-time `ProducerId` digest for `{}` from `blaze-producers` + build cfg (Rule 21).\n",
            row.name()
        );
        append_const(&mut stage_generated, &doc, row_const_name(row), &mixed);
    }
    let _ = writeln!(stage_generated, "#[cfg(test)] pub(crate) const CODE_BUILDER_TARGET_ENV: &str = \"{env_name}\";");
    write_if_changed("stage_producers.rs", stage_generated.as_bytes())?;

    // 2. `PACK_FILE_ITEMS_SOURCE`: dedicated pack `FileItems` closure (`blaze-file-items` +
    // `blaze-drive`) plus the exact `blaze-cli` pack `FileItems` encode/decode/domain files
    // (`engine_bodies.rs`, `front_load.rs`, `sweep.rs`) and build cfg. Excludes codegen crates
    // (`blaze-emit`, `blaze-lir`, `blaze-ladder`, etc.) and unrelated CLI files (Rule 21, 52, 54).
    let mut pfi_walk = Walk::for_crates(&PACK_FILE_ITEMS_ROOTS, alloc).map_err(|why| format!("{why}"))?;
    drive_walk(&mut pfi_walk)?;
    let pfi = pfi_walk.finish_crates("pack-file-items").map_err(|why| format!("{why}"))?;
    let pfi_closure_digest = match pfi.digest {
        Digest::Source(bytes) => bytes,
        Digest::Refused(why) => return Err(format!("pack-file-items closure refused: {why}")),
    };
    for rel in pfi.watch.iter() {
        cargo_directive(format_args!("rerun-if-changed={}", workspace_root.join(rel.as_str()).display()));
    }
    let mut pfi_hasher = Hasher::new(PACK_FILE_ITEMS_CFG_DOMAIN);
    pfi_hasher.part(&pfi_closure_digest);
    for rel in PACK_FILE_ITEMS_CLI_FILES {
        let full = workspace_root.join(rel);
        cargo_directive(format_args!("rerun-if-changed={}", full.display()));
        let bytes = match read_opt(&full, rel)? {
            Some(b) => b,
            None => return Err(format!("missing {rel}")),
        };
        pfi_hasher.part(rel.as_bytes()).part(&bytes);
    }
    pfi_hasher
        .part(arch.as_bytes())
        .part(os.as_bytes())
        .part(env_name.as_bytes())
        .part(&[u8::from(debug_assertions)]);
    let pfi_digest = pfi_hasher.finish().0;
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
