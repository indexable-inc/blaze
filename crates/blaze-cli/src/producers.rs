//! The producers' table, made once at the entry (decision D105; docs/plan/design/producer-id.md).
//!
//! Rule 21 permits reuse across builds only for rows with complete transitive code IDs.
//! Until both compilers supply them, the running binary's linker ID and configuration
//! determine every row. Auxiliary driver digests always track the binary image.

use blaze_ids::Hasher;
use blaze_ids::producer::{Producers, SubsystemCodeIds};

const BUILD_CFG_DOMAIN: &str = "blaze-cli build configuration 3";
const BUILD_CFG_ONLY_DOMAIN: &str = "blaze-cli build cfg 1";
const IMAGE_IDENTITY_DOMAIN: &str = "blaze-cli image identity 1";
const PACK_FILE_ITEMS_CFG_DOMAIN: &str = "blaze-cli pack-file-items cfg 2";
const LTO_DRIVER_CFG_DOMAIN: &str = "blaze-cli lto-driver cfg 2";
const SCRIPTS_CFG_DOMAIN: &str = "blaze-cli scripts cfg 2";
const PINNED_TOOLCHAIN: &str = include_str!("../../../pins/toolchain");

/// Configuration shared by semantically identical builds, independent of image and revision.
fn build_cfg_digest() -> [u8; 32] {
    let mut hasher = Hasher::new(BUILD_CFG_ONLY_DOMAIN);
    hasher
        .part(env!("CARGO_PKG_VERSION").as_bytes())
        .part(PINNED_TOOLCHAIN.trim().as_bytes())
        .part(std::env::consts::ARCH.as_bytes())
        .part(std::env::consts::OS.as_bytes())
        .part(&[u8::from(cfg!(debug_assertions))]);
    hasher.finish().0
}

fn mix_build_cfg(domain: &'static str, build_id: &[u8], cfg_digest: &[u8; 32]) -> [u8; 32] {
    let mut hasher = Hasher::new(domain);
    hasher.part(build_id).part(cfg_digest);
    // Only build-bound keys include the revision.
    if let Some(sha) = option_env!("BLAZE_GIT_SHA").filter(|s| !s.is_empty()) {
        hasher.part(sha.as_bytes());
    }
    hasher.finish().0
}

/// The CodeBuilder identity with the same target, ABI, edition, toolchain and
/// settings as an emitted record. Fix the per-instance fields as in LtoProducerId
/// so new builder inputs automatically partition launch descriptors too.
pub(crate) fn semantic_producer(builder: &blaze_ladder::code_records::Builder) -> blaze_ids::ContentId {
    use blaze_ladder::code_records::{KeyParts, code_key};
    let fixed = KeyParts {
        symbol: blaze_code::record::Symbol([0; 32]),
        body: blaze_ids::ContentId([0; 32]),
        ground: blaze_ids::ContentId([0; 32]),
    };
    code_key(&fixed, builder).0
}

/// Deterministic 32-byte identity of the currently running `blaze` binary image (zero `build.rs`,
/// O(1) in-place mapped header read via [`bstd::host::build_id_self`]).
/// JIT/test images without a linker ID still mix in `build_cfg_digest()` and
/// `BLAZE_GIT_SHA` when available.
pub(crate) fn image_identity() -> [u8; 32] {
    let cfg_digest = build_cfg_digest();
    match bstd::host::build_id_self() {
        Some(id) => mix_build_cfg(IMAGE_IDENTITY_DOMAIN, id.as_bytes(), &cfg_digest),
        None => mix_build_cfg(IMAGE_IDENTITY_DOMAIN, b"no-image-build-id", &cfg_digest),
    }
}

const TRANSITIVE_CODE_ID_READY: bool = false;

/// Keep all rows build-bound until both Rule 21 prerequisites hold.
/// 1. Wire `crates/blaze-ladder/src/front2/code_id.rs::compute_fn_code_id` into
///    `ConstWorld::code_id`. Today `crates/blaze-ladder/src/front2/consts.rs::item_code_id`
///    hashes only one item's key and available text, missing callee changes.
/// 2. Make `crates/blaze-bootstrap/src/lower.rs::code_id_of` cover bodies and callees.
///    Its current nonzero hash of `ItemKey` alone would pass the zero-digest guard.
fn compiled_subsystem_code_ids() -> SubsystemCodeIds {
    const { assert!(!TRANSITIVE_CODE_ID_READY, "wire the compiled subsystem roots before enabling reuse") };
    SubsystemCodeIds::EMPTY
}

/// Derive the default table from the code identities supported by the compiler.
pub(crate) fn table(build_id: &[u8]) -> Producers {
    table_from_code_ids(build_id, &compiled_subsystem_code_ids())
}

/// Supplied IDs must cover the entire call graph of each subsystem's entry points.
fn table_from_code_ids(build_id: &[u8], code_ids: &SubsystemCodeIds) -> Producers {
    table_from_code_ids_with_reflect_patches(build_id, code_ids, blaze_proc_macro::hook::ComptimePatch::On)
}

/// Disabling reflect patches isolates every row, including rows keyed by subsystem code.
/// The default patch mode uses the binary's table.
pub(crate) fn table_with_reflect_patches(
    build_id: &[u8],
    mode: blaze_proc_macro::hook::ComptimePatch,
) -> Producers {
    table_from_code_ids_with_reflect_patches(build_id, &compiled_subsystem_code_ids(), mode)
}

fn table_from_code_ids_with_reflect_patches(
    build_id: &[u8],
    code_ids: &SubsystemCodeIds,
    mode: blaze_proc_macro::hook::ComptimePatch,
) -> Producers {
    let mut cfg_seed = build_cfg_digest();
    let mut fallback_seed = mix_build_cfg(BUILD_CFG_DOMAIN, build_id, &cfg_seed);
    if mode == blaze_proc_macro::hook::ComptimePatch::Off {
        fallback_seed = without_reflect_patches(&fallback_seed);
        cfg_seed = without_reflect_patches(&cfg_seed);
    }
    Producers::of_subsystems(&fallback_seed, &cfg_seed, code_ids)
}

fn without_reflect_patches(seed: &[u8; 32]) -> [u8; 32] {
    let mut hash = Hasher::new("blaze-cli producers without reflect patches 1");
    hash.part(seed).part(blaze_proc_macro::comptime_patch::COMPTIME_PATCH_VERSION);
    hash.finish().0
}

fn derive_image_source(domain: &'static str) -> [u8; 32] {
    let mut hasher = Hasher::new(domain);
    hasher.part(&image_identity());
    hasher.finish().0
}

/// Pack `FileItems` producer digest (`front_load::pack_file_items_key`; Rule 21, Rule 52, Rule 54),
/// bound to the running binary's linker build ID and compiler build cfg with zero `build.rs`.
pub(crate) fn pack_file_items_source() -> [u8; 32] {
    derive_image_source(PACK_FILE_ITEMS_CFG_DOMAIN)
}

/// LTO/BLZLIR driver producer digest (`lto_producer_id`; Rule 21, Rule 54), bound to the running
/// binary's linker build ID and build cfg with zero `build.rs`.
pub(crate) fn lto_driver_source() -> [u8; 32] {
    derive_image_source(LTO_DRIVER_CFG_DOMAIN)
}

/// Default scripts producer seed when no explicit `Producers` table is supplied (tests/probes).
pub(crate) fn scripts_source() -> [u8; 32] {
    derive_image_source(SCRIPTS_CFG_DOMAIN)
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
/// `blaze` binary and codegen `builder` (Rule 21, Rule 54): binds `CodeBuilder` producer,
/// builder settings/ISA/toolchain, binary ABI magics (`bzcode10`, `BLZLIR02`, `BLZOLT01`, LIR
/// `SCHEMA`), [`lto_driver_source`], and `CARGO_PKG_VERSION` so two different `blaze` binary
/// versions sharing `~/.blaze/store` can never collide on a `HomeLtoCache` key.
pub(crate) fn lto_producer_id(
    builder: &blaze_ladder::code_records::Builder,
) -> blaze_ladder::run::make_one::export_lto::LtoProducerId {
    let driver = lto_driver_source();
    blaze_ladder::run::make_one::export_lto::LtoProducerId::derive(
        builder,
        &driver,
        env!("CARGO_PKG_VERSION").as_bytes(),
    )
}

/// Short 4-byte content tag folded from the running binary's linker build identity and build cfg
/// so version banners distinguish exact compiler builds with zero `build.rs`.
pub(crate) fn compiler_source_tag() -> [u8; 4] {
    let id = image_identity();
    [id[0], id[1], id[2], id[3]]
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use blaze_ids::producer::{CodeBuilder, Producers, Row, SubsystemCodeIds, Whole};
    use blaze_proc_macro::hook::ComptimePatch;

    use super::{
        lto_driver_source, pack_file_items_source, scripts_source, table, table_from_code_ids,
        table_from_code_ids_with_reflect_patches, table_with_reflect_patches,
    };

    fn complete_ids() -> SubsystemCodeIds {
        let mut ids = SubsystemCodeIds::new();
        for row in Row::SUBSYSTEMS {
            ids = ids.with(row, [1; 32]);
        }
        ids
    }

    #[test]
    fn unrelated_driver_emitter_and_checker_edits_have_distinct_scopes() {
        let ids = complete_ids();
        let base = table_from_code_ids(b"build-a", &ids);
        let driver = table_from_code_ids(b"build-b", &ids);
        let emitter = table_from_code_ids(b"build-a", &ids.with(Row::CodeBuilder, [2; 32]));
        let checker = table_from_code_ids(b"build-a", &ids.with(Row::BodyChecker, [2; 32]));
        for row in Row::ALL {
            assert_eq!(base.row(row) != driver.row(row), row == Row::Whole, "driver edit at {row:?}");
            assert_eq!(base.row(row) != emitter.row(row), row == Row::CodeBuilder, "emitter edit at {row:?}");
            assert_eq!(
                base.row(row) != checker.row(row),
                matches!(row, Row::BodyChecker | Row::CodeBuilder),
                "checker edit at {row:?}"
            );
        }
    }

    #[test]
    fn disabling_reflect_patches_isolates_every_row_with_complete_ids() {
        let ids = complete_ids();
        let on = table_from_code_ids_with_reflect_patches(b"build-a", &ids, ComptimePatch::On);
        let off = table_from_code_ids_with_reflect_patches(b"build-a", &ids, ComptimePatch::Off);
        let other = table_from_code_ids_with_reflect_patches(b"build-b", &ids, ComptimePatch::Off);
        assert_eq!(on, table_from_code_ids(b"build-a", &ids));
        for row in Row::ALL {
            assert_ne!(on.row(row), off.row(row), "patch mode must move {row:?}");
            assert_eq!(off.row(row) != other.row(row), row == Row::Whole, "unpatched {row:?}");
        }
    }

    #[test]
    fn missing_checker_uses_build_keys_for_its_dependents_in_both_patch_modes() {
        let ids = complete_ids();
        let partial = ids.with(Row::BodyChecker, [0; 32]);
        for mode in [ComptimePatch::On, ComptimePatch::Off] {
            let complete = table_from_code_ids_with_reflect_patches(b"build", &ids, mode);
            let empty = table_from_code_ids_with_reflect_patches(b"build", &SubsystemCodeIds::EMPTY, mode);
            let mixed = table_from_code_ids_with_reflect_patches(b"build", &partial, mode);
            for row in Row::ALL {
                let build_bound = matches!(row, Row::Whole | Row::BodyChecker | Row::CodeBuilder);
                let expected = if build_bound { empty.row(row) } else { complete.row(row) };
                assert_eq!(mixed.row(row), expected, "{mode:?} at {row:?}");
            }
        }
    }

    #[test]
    fn all_twelve_producers_are_nonzero_deterministic_and_track_build_id() {
        let t1 = table(b"build-a");
        let t2 = table(b"build-b");
        let unpatched = table_with_reflect_patches(b"build-a", ComptimePatch::Off);
        let unpatched_rebuild = table_with_reflect_patches(b"build-b", ComptimePatch::Off);
        assert_eq!(table(b"build-a"), t1, "table must be deterministic for the same build_id");
        assert_eq!(table_with_reflect_patches(b"build-a", ComptimePatch::On), t1);
        assert_eq!(table_with_reflect_patches(b"build-a", ComptimePatch::Off), unpatched);

        for row in Row::ALL {
            assert_ne!(t1.row(row).0, [0u8; 32], "{row:?} must be non-zero");
            assert_ne!(t1.row(row), unpatched.row(row), "patch mode must move {row:?}");
            assert_ne!(unpatched.row(row), unpatched_rebuild.row(row), "unpatched build must move {row:?}");
            assert_ne!(
                t1.row(row),
                t2.row(row),
                "Rule 21: different binary build_id must move {row:?}"
            );
        }

        let pfi = pack_file_items_source();
        let lto = lto_driver_source();
        let scr = scripts_source();
        assert_ne!(pfi, [0u8; 32], "pack_file_items_source must be non-zero");
        assert_ne!(lto, [0u8; 32], "lto_driver_source must be non-zero");
        assert_ne!(scr, [0u8; 32], "scripts_source must be non-zero");
        assert_eq!(pfi, pack_file_items_source(), "pack_file_items_source must be deterministic");
        assert_eq!(lto, lto_driver_source(), "lto_driver_source must be deterministic");
        assert_eq!(scr, scripts_source(), "scripts_source must be deterministic");
        assert_ne!(pfi, lto, "pack_file_items_source and lto_driver_source must be domain-separated");
        assert_ne!(pfi, scr, "pack_file_items_source and scripts_source must be domain-separated");
        assert_ne!(lto, scr, "lto_driver_source and scripts_source must be domain-separated");

        let c1 = Producers::of_code(b"build-a", &[(Row::CodeBuilder, lto)]);
        let c2 = Producers::of_code(b"build-b", &[(Row::CodeBuilder, lto)]);
        assert_eq!(c1.get::<CodeBuilder>(), c2.get::<CodeBuilder>());
        assert_ne!(
            c1.get::<CodeBuilder>(),
            t1.get::<CodeBuilder>(),
            "of_code is domain-separated from of_build"
        );
        assert_ne!(c1.get::<Whole>(), c2.get::<Whole>());
    }

    /// Rule 21 guardrail: no file on the `CodeRecord` production path in `blaze-ladder` may
    /// reference `blaze_export`.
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
                "{rel} references `blaze_export` (Rule 21)"
            );
        }
    }
}
