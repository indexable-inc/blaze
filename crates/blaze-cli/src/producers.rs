//! The producers' table, made once at the entry (decision D105; docs/plan/design/producer-id.md).
//!
//! - All 5 compiler-stage rows (`Expander`, `Lowering`, `Names`, `BodyChecker`, `CodeBuilder`)
//!   are keyed by their compile-time `blaze-producers` transitive crate-closure digests
//!   ([`EXPANDER_SOURCE`], [`LOWERING_SOURCE`], [`NAMES_SOURCE`], [`BODY_CHECKER_SOURCE`],
//!   [`CODE_BUILDER_SOURCE`]) computed by `build.rs` plus target & `debug_assertions` cfg,
//!   EXCLUDING `blaze-cli` CLI/TUI glue (and `blaze-export` for `CodeBuilder`). Rebuilding
//!   `blaze-cli` after editing CLI/TUI/linker glue changes the binary's `LC_UUID` without
//!   invalidating cached front-end or codegen records in `~/.blaze` (Rule 21, Rule 52).
//! - `Row::Whole` stays keyed by the running binary's linker id (`Host::build_id`).
//! - [`table_from_code_ids`] is the Stage-3 per-fn `code_id_of` seam over [`Producers::of_code`],
//!   ready to flip once Stage-2 carries `BlazeCodeId` without breaking Stage-1 bootstrap.

use blaze_ids::producer::{Producers, Row};

include!(concat!(env!("OUT_DIR"), "/stage_producers.rs"));
include!(concat!(env!("OUT_DIR"), "/pack_file_items_producer.rs"));

/// The table: all 11 source-keyed stage rows (`Expander`, `Lowering`, `Names`, `BodyChecker`,
/// `CodeBuilder`, `FileItems`, `Heads`, `Units`, `Scripts`, `Lint`, `Native`) from their
/// compile-time source-closure digests, and `Row::Whole` from the running binary's linker id.
pub fn table(build_id: &[u8]) -> Producers {
    Producers::of_build_with_sources(
        build_id,
        &[
            (Row::Expander, EXPANDER_SOURCE),
            (Row::Lowering, LOWERING_SOURCE),
            (Row::Names, NAMES_SOURCE),
            (Row::BodyChecker, BODY_CHECKER_SOURCE),
            (Row::CodeBuilder, CODE_BUILDER_SOURCE),
            (Row::FileItems, FILE_ITEMS_SOURCE),
            (Row::Heads, HEADS_SOURCE),
            (Row::Units, UNITS_SOURCE),
            (Row::Scripts, SCRIPTS_SOURCE),
            (Row::Lint, LINT_SOURCE),
            (Row::Native, NATIVE_SOURCE),
        ],
    )
}

/// Canonical 64-hex compiler/producer identity folded into `<store>/proc-macro/modules/<key>`
/// (`blaze_proc_macro::module::CrateId::compiler`, Issue #3075, Rule 21) so upgrading `blaze`
/// never reuses an older `blaze`'s compiled proc-macro shared library or baked-in stubs.
pub(crate) fn proc_macro_compiler_id(
    producer: blaze_ids::producer::ProducerId<blaze_ids::producer::Scripts>,
) -> std::string::String {
    std::format!("{}", blaze_hex::Hex(&producer.id().0))
}

/// Canonical strongly-typed [`blaze_ladder::run::make_one::export_lto::LtoProducerId`] for this
/// `blaze` binary and codegen `builder` (Rule 21, Rule 54): binds `CodeBuilder` source closure,
/// builder settings/ISA/toolchain, binary ABI magics (`bzcode10`, `BLZLIR02`, `BLZOLT01`, LIR
/// `SCHEMA`), `LTO_DRIVER_SOURCE`, and `CARGO_PKG_VERSION` so two different `blaze` binary
/// versions sharing `~/.blaze/store` can never collide on a `HomeLtoCache` key.
pub(crate) fn lto_producer_id(
    builder: &blaze_ladder::code_records::Builder,
) -> blaze_ladder::run::make_one::export_lto::LtoProducerId {
    blaze_ladder::run::make_one::export_lto::LtoProducerId::derive(
        builder,
        &LTO_DRIVER_SOURCE,
        env!("CARGO_PKG_VERSION").as_bytes(),
    )
}

/// Short 4-byte content tag folded from all 5 compiler-stage source digests so dev banners
/// distinguish exact compiler source revisions without spawning git in sandboxed `build.rs`.
pub(crate) const fn compiler_source_tag() -> [u8; 4] {
    [
        EXPANDER_SOURCE[0] ^ LOWERING_SOURCE[0] ^ NAMES_SOURCE[0] ^ BODY_CHECKER_SOURCE[0] ^ CODE_BUILDER_SOURCE[0],
        EXPANDER_SOURCE[1] ^ LOWERING_SOURCE[1] ^ NAMES_SOURCE[1] ^ BODY_CHECKER_SOURCE[1] ^ CODE_BUILDER_SOURCE[1],
        EXPANDER_SOURCE[2] ^ LOWERING_SOURCE[2] ^ NAMES_SOURCE[2] ^ BODY_CHECKER_SOURCE[2] ^ CODE_BUILDER_SOURCE[2],
        EXPANDER_SOURCE[3] ^ LOWERING_SOURCE[3] ^ NAMES_SOURCE[3] ^ BODY_CHECKER_SOURCE[3] ^ CODE_BUILDER_SOURCE[3],
    ]
}

/// Stage-3 per-function `code_id_of` producer table seam: constructs [`Producers`] from
/// compile-time behaviour digests (`core::reflect::code_id_of`) under `"blaze producer of code 1"`,
/// keeping `Row::Whole` on `build_id` unless overridden.
#[allow(dead_code, reason = "Stage-3 per-fn code_id_of seam; wired once Stage-2 carries BlazeCodeId")]
pub fn table_from_code_ids(build_id: &[u8], code_ids: &[(Row, [u8; 32])]) -> Producers {
    Producers::of_code(build_id, code_ids)
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use blaze_ids::Hasher;
    use blaze_ids::producer::{
        BodyChecker, CodeBuilder, Expander, FileItems, Heads, Lint, Lowering, Names, Native, Row,
        Scripts, Units, Whole,
    };
    use blaze_producers::{Digest, Entry, Step, Walk};

    use super::*;

    const EXPANDER_DOMAIN: &str = "blaze-cli expander cfg 1";
    const LOWERING_DOMAIN: &str = "blaze-cli lowering cfg 1";
    const BODY_CHECKER_DOMAIN: &str = "blaze-cli body-checker cfg 1";
    const NAMES_DOMAIN: &str = "blaze-cli names cfg 1";
    const CODE_BUILDER_DOMAIN: &str = "blaze-cli code-builder cfg 1";
    const PACK_FILE_ITEMS_DOMAIN: &str = "blaze-cli pack-file-items cfg 1";
    const PACK_FILE_ITEMS_ROOTS: [&str; 2] = ["blaze-file-items", "blaze-drive"];
    const PACK_FILE_ITEMS_CLI_FILES: [&str; 3] = [
        "crates/blaze-cli/src/engine_bodies.rs",
        "crates/blaze-cli/src/front_load.rs",
        "crates/blaze-cli/src/sweep.rs",
    ];
    const FILE_ITEMS_DOMAIN: &str = "blaze-cli file-items cfg 1";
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

    fn drive_walk_with_override(
        workspace_root: &Path,
        walk: &mut Walk<'_>,
        override_file: Option<(&str, &[u8])>,
    ) {
        loop {
            let (is_list, path) = match walk.next().expect("walk.next") {
                Step::Done => break,
                Step::Read(path) => (false, path.to_owned()),
                Step::List(path) => (true, path.to_owned()),
            };
            if !is_list {
                if let Some((ov_path, ov_bytes)) = override_file
                    && ov_path == path
                {
                    walk.read(Some(ov_bytes)).expect("walk.read override");
                    continue;
                }
                let full = workspace_root.join(&path);
                let bytes = match std::fs::read(&full) {
                    Ok(b) => Some(b),
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
                    Err(e) => panic!("read {path}: {e}"),
                };
                walk.read(bytes.as_deref()).expect("walk.read");
                continue;
            }
            let full = workspace_root.join(&path);
            let dir = match std::fs::read_dir(&full) {
                Ok(d) => d,
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                    walk.listed(None).expect("walk.listed none");
                    continue;
                }
                Err(e) => panic!("list {path}: {e}"),
            };
            let mut names: Vec<(String, bool)> = Vec::new();
            for entry in dir {
                let entry = entry.expect("dir entry");
                let Ok(name) = entry.file_name().into_string() else { continue };
                let is_dir = entry
                    .file_type()
                    .unwrap_or_else(|e| panic!("file_type {}: {e}", entry.path().display()))
                    .is_dir();
                names.push((name, is_dir));
            }
            let entries: Vec<Entry<'_>> =
                names.iter().map(|(n, d)| Entry { name: n.as_str(), is_dir: *d }).collect();
            walk.listed(Some(&entries)).expect("walk.listed");
        }
    }

    fn walk_workspace_row(
        workspace_root: &Path,
        row: Row,
        domain: &'static str,
        override_file: Option<(&str, &[u8])>,
    ) -> [u8; 32] {
        let alloc = blaze_own::testing::heap().alloc();
        let mut walk = Walk::for_row(row, alloc).expect("for_row");
        drive_walk_with_override(workspace_root, &mut walk, override_file);
        let single = walk.finish_row(row).expect("finish_row");
        let row_digest = match single.digest {
            Digest::Source(bytes) => bytes,
            Digest::Refused(why) => panic!("{} row refused: {why}", row.name()),
        };
        let mut hasher = Hasher::new(domain);
        hasher
            .part(&row_digest)
            .part(std::env::consts::ARCH.as_bytes())
            .part(std::env::consts::OS.as_bytes())
            .part(CODE_BUILDER_TARGET_ENV.as_bytes())
            .part(&[u8::from(cfg!(debug_assertions))]);
        hasher.finish().0
    }

    fn walk_workspace_code_builder(
        workspace_root: &Path,
        override_file: Option<(&str, &[u8])>,
    ) -> [u8; 32] {
        walk_workspace_row(workspace_root, Row::CodeBuilder, CODE_BUILDER_DOMAIN, override_file)
    }

    fn walk_workspace_pack_file_items(
        workspace_root: &Path,
        override_file: Option<(&str, &[u8])>,
    ) -> [u8; 32] {
        let alloc = blaze_own::testing::heap().alloc();
        let mut walk = Walk::for_crates(&PACK_FILE_ITEMS_ROOTS, alloc).expect("for_crates pack-file-items");
        drive_walk_with_override(workspace_root, &mut walk, override_file);
        let finished = walk.finish_crates("pack-file-items").expect("finish_crates");
        let closure_digest = match finished.digest {
            Digest::Source(bytes) => bytes,
            Digest::Refused(why) => panic!("pack-file-items closure refused: {why}"),
        };
        let mut hasher = Hasher::new(PACK_FILE_ITEMS_DOMAIN);
        hasher.part(&closure_digest);
        for rel in PACK_FILE_ITEMS_CLI_FILES {
            let bytes = match override_file {
                Some((ov_path, ov_bytes)) if ov_path == rel => ov_bytes.to_vec(),
                _ => std::fs::read(workspace_root.join(rel)).unwrap_or_else(|e| panic!("read {rel}: {e}")),
            };
            hasher.part(rel.as_bytes()).part(&bytes);
        }
        hasher
            .part(std::env::consts::ARCH.as_bytes())
            .part(std::env::consts::OS.as_bytes())
            .part(CODE_BUILDER_TARGET_ENV.as_bytes())
            .part(&[u8::from(cfg!(debug_assertions))]);
        hasher.finish().0
    }

    #[test]
    fn all_eleven_stage_producers_are_nonzero_deterministic_and_decoupled_from_build_id() {
        for (name, digest) in [
            ("EXPANDER_SOURCE", EXPANDER_SOURCE),
            ("LOWERING_SOURCE", LOWERING_SOURCE),
            ("NAMES_SOURCE", NAMES_SOURCE),
            ("BODY_CHECKER_SOURCE", BODY_CHECKER_SOURCE),
            ("CODE_BUILDER_SOURCE", CODE_BUILDER_SOURCE),
            ("FILE_ITEMS_SOURCE", FILE_ITEMS_SOURCE),
            ("HEADS_SOURCE", HEADS_SOURCE),
            ("UNITS_SOURCE", UNITS_SOURCE),
            ("SCRIPTS_SOURCE", SCRIPTS_SOURCE),
            ("LINT_SOURCE", LINT_SOURCE),
            ("NATIVE_SOURCE", NATIVE_SOURCE),
        ] {
            assert_ne!(digest, [0u8; 32], "{name} must be non-zero");
        }
        let t1 = table(b"build-a");
        let t2 = table(b"build-b");
        assert_eq!(t1.get::<Expander>(), t2.get::<Expander>(), "Expander stays identical across LC_UUID rebuilds");
        assert_eq!(t1.get::<Lowering>(), t2.get::<Lowering>(), "Lowering stays identical across LC_UUID rebuilds");
        assert_eq!(t1.get::<Names>(), t2.get::<Names>(), "Names stays identical across LC_UUID rebuilds");
        assert_eq!(t1.get::<BodyChecker>(), t2.get::<BodyChecker>(), "BodyChecker stays identical across LC_UUID rebuilds");
        assert_eq!(t1.get::<CodeBuilder>(), t2.get::<CodeBuilder>(), "CodeBuilder stays identical across LC_UUID rebuilds");
        assert_eq!(t1.get::<FileItems>(), t2.get::<FileItems>(), "FileItems stays identical across LC_UUID rebuilds");
        assert_eq!(t1.get::<Heads>(), t2.get::<Heads>(), "Heads stays identical across LC_UUID rebuilds");
        assert_eq!(t1.get::<Units>(), t2.get::<Units>(), "Units stays identical across LC_UUID rebuilds");
        assert_eq!(t1.get::<Scripts>(), t2.get::<Scripts>(), "Scripts stays identical across LC_UUID rebuilds");
        assert_eq!(t1.get::<Lint>(), t2.get::<Lint>(), "Lint stays identical across LC_UUID rebuilds");
        assert_eq!(t1.get::<Native>(), t2.get::<Native>(), "Native stays identical across LC_UUID rebuilds");
        assert_eq!(table(b"build-a"), t1, "table must be deterministic");
        assert_ne!(t1.get::<Whole>(), t2.get::<Whole>(), "Whole still tracks binary build id");

        let c1 = table_from_code_ids(b"build-a", &[(Row::CodeBuilder, CODE_BUILDER_SOURCE)]);
        let c2 = table_from_code_ids(b"build-b", &[(Row::CodeBuilder, CODE_BUILDER_SOURCE)]);
        assert_eq!(c1.get::<CodeBuilder>(), c2.get::<CodeBuilder>());
        assert_ne!(c1.get::<CodeBuilder>(), t1.get::<CodeBuilder>(), "of_code is domain-separated from of_build_with_sources");
        assert_ne!(c1.get::<Whole>(), c2.get::<Whole>());
    }

    fn workspace_root() -> std::path::PathBuf {
        let manifest = Path::new(env!("CARGO_MANIFEST_DIR"));
        manifest
            .parent()
            .and_then(Path::parent)
            .map_or_else(|| manifest.join("../.."), Path::to_path_buf)
    }

    #[test]
    fn code_builder_changes_on_codegen_edit_and_ignores_export_and_cli_edits() {
        let workspace_root = workspace_root();
        for (row, domain, expected) in [
            (Row::Expander, EXPANDER_DOMAIN, EXPANDER_SOURCE),
            (Row::Lowering, LOWERING_DOMAIN, LOWERING_SOURCE),
            (Row::BodyChecker, BODY_CHECKER_DOMAIN, BODY_CHECKER_SOURCE),
            (Row::Names, NAMES_DOMAIN, NAMES_SOURCE),
            (Row::CodeBuilder, CODE_BUILDER_DOMAIN, CODE_BUILDER_SOURCE),
        ] {
            let live = walk_workspace_row(&workspace_root, row, domain, None);
            assert_eq!(live, expected, "build.rs {} must match deterministic workspace walk", row.name());
            let with_cli_edit = walk_workspace_row(
                &workspace_root,
                row,
                domain,
                Some(("crates/blaze-cli/src/build/mod.rs", b"// simulated cli edit\n")),
            );
            assert_eq!(with_cli_edit, expected, "editing blaze-cli glue must keep {} stable", row.name());
        }

        // Editing a codegen crate (`blaze-emit`) MUST change `ProducerId<CodeBuilder>`.
        let with_emit_edit = walk_workspace_code_builder(
            &workspace_root,
            Some(("crates/blaze-emit/src/opt/mod.rs", b"// simulated codegen edit\n")),
        );
        assert_ne!(
            with_emit_edit, CODE_BUILDER_SOURCE,
            "editing blaze-emit MUST invalidate ProducerId<CodeBuilder> (Rule 21)"
        );

        // Editing `blaze-export` MUST NOT change `ProducerId<CodeBuilder>`.
        let with_export_edit = walk_workspace_code_builder(
            &workspace_root,
            Some(("crates/blaze-export/src/lib.rs", b"// simulated export edit\n")),
        );
        assert_eq!(
            with_export_edit, CODE_BUILDER_SOURCE,
            "editing blaze-export must keep ProducerId<CodeBuilder> stable"
        );

        // Editing backend crates (`blaze-emit`, `blaze-lir`, `blaze-export`, `blaze-tier`,
        // `blaze-code`, `blaze-native`) MUST NOT invalidate `ProducerId<BodyChecker>` (Rule 52).
        for rel in [
            "crates/blaze-emit/src/opt/mod.rs",
            "crates/blaze-lir/src/lib.rs",
            "crates/blaze-export/src/lib.rs",
            "crates/blaze-tier/src/lib.rs",
            "crates/blaze-code/src/lib.rs",
            "crates/blaze-native/src/lib.rs",
        ] {
            let edited = walk_workspace_row(
                &workspace_root,
                Row::BodyChecker,
                BODY_CHECKER_DOMAIN,
                Some((rel, b"// simulated backend edit\n")),
            );
            assert_eq!(
                edited, BODY_CHECKER_SOURCE,
                "editing backend crate {rel} must NOT invalidate ProducerId<BodyChecker>"
            );
        }
    }

    /// Rule 21 / Rule 52 / Rule 54 proof for `PACK_FILE_ITEMS_SOURCE`:
    /// - Positive: editing ANY file on the pack-`FileItems` production/encoding/decoding path
    ///   (`blaze-file-items`, `blaze-surface`, `parser`, `blaze-drive`, `front_load.rs`,
    ///   `engine_bodies.rs`, `sweep.rs`) invalidates `PACK_FILE_ITEMS_SOURCE` and
    ///   `pack_file_items_key_with_producer`.
    /// - Negative: editing unrelated codegen crates (`blaze-emit`, `blaze-lir`, `blaze-ladder`,
    ///   `blaze-export`) or unrelated CLI files (`main.rs`, `engine_export.rs`) keeps
    ///   `PACK_FILE_ITEMS_SOURCE` and `pack_file_items_key_with_producer` unchanged so warm
    ///   toolchain/dependency `FileItems` CAS records stay hot across routine codegen/CLI work.
    #[test]
    fn pack_file_items_producer_covers_complete_path_and_ignores_unrelated_codegen_and_cli_edits() {
        assert_ne!(PACK_FILE_ITEMS_SOURCE, [0u8; 32], "PACK_FILE_ITEMS_SOURCE must be non-zero");
        assert_ne!(
            PACK_FILE_ITEMS_SOURCE, CODE_BUILDER_SOURCE,
            "PACK_FILE_ITEMS_SOURCE must be a dedicated producer distinct from CODE_BUILDER_SOURCE"
        );

        let workspace_root = workspace_root();
        let live = walk_workspace_pack_file_items(&workspace_root, None);
        assert_eq!(
            live, PACK_FILE_ITEMS_SOURCE,
            "build.rs PACK_FILE_ITEMS_SOURCE must match deterministic workspace walk"
        );

        let sample_digest = blaze_ids::ContentId::of(
            "producers test pack file",
            b"struct S; impl S { #[cfg_attr(a, inline)] fn f() {} }",
        );
        let base_pack_key = crate::front_load::pack_file_items_key_with_producer(
            blaze_surface::Edition::E2024,
            sample_digest,
            PACK_FILE_ITEMS_SOURCE,
        );

        for rel in [
            "crates/blaze-file-items/src/names_digest.rs",
            "crates/blaze-surface/src/file_items.rs",
            "crates/parser/src/lib.rs",
            "crates/blaze-drive/src/record.rs",
            "crates/blaze-cli/src/front_load.rs",
            "crates/blaze-cli/src/engine_bodies.rs",
            "crates/blaze-cli/src/sweep.rs",
        ] {
            let edited = walk_workspace_pack_file_items(
                &workspace_root,
                Some((rel, b"// simulated pack-file-items path edit\n")),
            );
            assert_ne!(
                edited, PACK_FILE_ITEMS_SOURCE,
                "editing {rel} MUST invalidate PACK_FILE_ITEMS_SOURCE (Rule 21)"
            );
            let edited_pack_key = crate::front_load::pack_file_items_key_with_producer(
                blaze_surface::Edition::E2024,
                sample_digest,
                edited,
            );
            assert_ne!(
                edited_pack_key, base_pack_key,
                "editing {rel} MUST move pack_file_items_key (Rule 21, Rule 54)"
            );
        }

        for rel in [
            "crates/blaze-emit/src/opt/mod.rs",
            "crates/blaze-lir/src/lib.rs",
            "crates/blaze-ladder/src/lib.rs",
            "crates/blaze-export/src/lib.rs",
            "crates/blaze-cli/src/main.rs",
            "crates/blaze-cli/src/build/mod.rs",
        ] {
            let edited = walk_workspace_pack_file_items(
                &workspace_root,
                Some((rel, b"// simulated unrelated edit\n")),
            );
            assert_eq!(
                edited, PACK_FILE_ITEMS_SOURCE,
                "editing unrelated {rel} must NOT invalidate PACK_FILE_ITEMS_SOURCE (Rule 52)"
            );
            let edited_pack_key = crate::front_load::pack_file_items_key_with_producer(
                blaze_surface::Edition::E2024,
                sample_digest,
                edited,
            );
            assert_eq!(
                edited_pack_key, base_pack_key,
                "editing unrelated {rel} must keep pack_file_items_key warm (Rule 52)"
            );
        }

        // Watch list emitted by `build.rs` must include reached crate root directories (even when
        // no `build.rs` exists yet) and source subdirectories so Cargo reruns `build.rs` if a new
        // `build.rs` or `.rs` file is added inside any reached crate (Rule 21).
        let alloc = blaze_own::testing::heap().alloc();
        let mut pfi_walk = Walk::for_crates(&PACK_FILE_ITEMS_ROOTS, alloc).expect("for_crates pack-file-items");
        drive_walk_with_override(&workspace_root, &mut pfi_walk, None);
        let pfi = pfi_walk.finish_crates("pack-file-items").expect("finish_crates");
        for expected in [
            "crates/blaze-file-items",
            "crates/blaze-file-items/src",
            "crates/blaze-file-items/src/walk",
            "crates/blaze-drive",
            "crates/blaze-drive/src",
            "crates/blaze-surface",
            "crates/parser",
            "pins",
        ] {
            assert!(
                pfi.watch.iter().any(|w| w.as_str() == expected),
                "pack-file-items watch must include `{expected}` so newly added files trigger build.rs reruns"
            );
        }
        for excluded in ["crates/blaze-emit", "crates/blaze-lir", "crates/blaze-ladder"] {
            assert!(
                !pfi.watch.iter().any(|w| w.as_str() == excluded),
                "unrelated codegen crate root `{excluded}` must NOT be in pack-file-items watch"
            );
        }
    }

    /// Rule 21 guardrail for `crates/blaze-ladder/Cargo.toml`'s
    /// `[package.metadata.blaze.producer-exclude] code-builder = ["blaze-export"]`:
    /// no file on the `CodeRecord` production path in `blaze-ladder` may reference `blaze_export`.
    #[test]
    fn code_builder_never_calls_blaze_export() {
        let workspace_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let code_record_files = [
            "crates/blaze-ladder/src/code_records.rs",
            "crates/blaze-ladder/src/code_reads.rs",
            "crates/blaze-ladder/src/static_entry.rs",
            "crates/blaze-ladder/src/symbols.rs",
            "crates/blaze-ladder/src/body_ids.rs",
            "crates/blaze-ladder/src/run.rs",
            "crates/blaze-ladder/src/run/make_one.rs",
            "crates/blaze-ladder/src/run/lay_states.rs",
        ];
        for rel in code_record_files {
            let text = std::fs::read_to_string(workspace_root.join(rel))
                .unwrap_or_else(|e| panic!("read {rel}: {e}"));
            assert!(
                !text.contains("blaze_export"),
                "{rel} references `blaze_export` while `blaze-export` is excluded from `code-builder` (Rule 21)"
            );
        }
    }

    fn walk_workspace_file_items(
        workspace_root: &Path,
        override_file: Option<(&str, &[u8])>,
    ) -> [u8; 32] {
        let alloc = blaze_own::testing::heap().alloc();
        let mut walk = Walk::for_crates(&FILE_ITEMS_ROOTS, alloc).expect("for_crates file-items");
        drive_walk_with_override(workspace_root, &mut walk, override_file);
        let finished = walk.finish_crates("file-items").expect("finish_crates");
        let closure_digest = match finished.digest {
            Digest::Source(bytes) => bytes,
            Digest::Refused(why) => panic!("file-items closure refused: {why}"),
        };
        let mut hasher = Hasher::new(FILE_ITEMS_DOMAIN);
        hasher.part(&closure_digest);
        for rel in FILE_ITEMS_CLI_FILES {
            let bytes = match override_file {
                Some((ov_path, ov_bytes)) if ov_path == rel => ov_bytes.to_vec(),
                _ => std::fs::read(workspace_root.join(rel)).unwrap_or_else(|e| panic!("read {rel}: {e}")),
            };
            hasher.part(rel.as_bytes()).part(&bytes);
        }
        hasher
            .part(std::env::consts::ARCH.as_bytes())
            .part(std::env::consts::OS.as_bytes())
            .part(CODE_BUILDER_TARGET_ENV.as_bytes())
            .part(&[u8::from(cfg!(debug_assertions))]);
        hasher.finish().0
    }

    /// Rule 21 proof for `FILE_ITEMS_SOURCE`: every crate and `blaze-cli` module that shapes a
    /// `Kind::FileItems` CAS record (`blaze-lint`, `lints.rs`, `engine_check.rs`, `engine_heads.rs`,
    /// `engine_tasks.rs`, `body_types.rs`, `work.rs`) invalidates `FILE_ITEMS_SOURCE`.
    #[test]
    fn file_items_producer_covers_lints_and_outline_pipeline() {
        let workspace_root = workspace_root();
        let live = walk_workspace_file_items(&workspace_root, None);
        assert_eq!(live, FILE_ITEMS_SOURCE, "build.rs FILE_ITEMS_SOURCE must match deterministic workspace walk");
        for rel in [
            "crates/blaze-lint/src/engine.rs",
            "crates/blaze-cli/src/lints.rs",
            "crates/blaze-cli/src/engine_check.rs",
            "crates/blaze-cli/src/engine_heads.rs",
            "crates/blaze-cli/src/engine_tasks.rs",
            "crates/blaze-cli/src/body_types.rs",
            "crates/blaze-cli/src/work.rs",
        ] {
            let edited = walk_workspace_file_items(
                &workspace_root,
                Some((rel, b"// simulated file-items path edit\n")),
            );
            assert_ne!(
                edited, FILE_ITEMS_SOURCE,
                "editing {rel} MUST invalidate FILE_ITEMS_SOURCE (Rule 21)"
            );
        }
    }
}
