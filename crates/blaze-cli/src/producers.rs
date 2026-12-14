//! The producers' table, made once at the entry (decision D105; docs/plan/design/producer-id.md).
//!
//! **Zero `build.rs`:** Every producer row and auxiliary driver digest (`pack_file_items_source`,
//! `lto_driver_source`, `scripts_source`, `compiler_source_tag`) is derived directly from the
//! running binary's linker build identity (`Host::build_id` / `bstd::host::build_id_self` —
//! Mach-O `LC_UUID` on macOS, `.note.gnu.build-id` on Linux, PE `RSDS` on Windows) mixed with
//! build configuration (`CARGO_PKG_VERSION`, `pins/toolchain`, target arch/OS, `debug_assertions`,
//! optional `BLAZE_GIT_SHA`).
//!
//! Cache-key soundness (Rule 21): rebuilding `blaze` after editing ANY compiler or driver crate
//! produces a distinct binary build ID, so every cached record key moves automatically with zero
//! manual version bumps and zero build-script execution overhead.

use blaze_ids::Hasher;
use blaze_ids::producer::Producers;

const BUILD_CFG_DOMAIN: &str = "blaze-cli build configuration 3";
const IMAGE_IDENTITY_DOMAIN: &str = "blaze-cli image identity 1";
const PACK_FILE_ITEMS_CFG_DOMAIN: &str = "blaze-cli pack-file-items cfg 2";
const LTO_DRIVER_CFG_DOMAIN: &str = "blaze-cli lto-driver cfg 2";
const SCRIPTS_CFG_DOMAIN: &str = "blaze-cli scripts cfg 2";
const PINNED_TOOLCHAIN: &str = include_str!("../../../pins/toolchain");

/// Mixes `build_id` with target/version/toolchain/profile build configuration under `domain`.
fn mix_build_cfg(domain: &'static str, build_id: &[u8]) -> [u8; 32] {
    let mut hasher = Hasher::new(domain);
    hasher
        .part(build_id)
        .part(env!("CARGO_PKG_VERSION").as_bytes())
        .part(PINNED_TOOLCHAIN.trim().as_bytes())
        .part(std::env::consts::ARCH.as_bytes())
        .part(std::env::consts::OS.as_bytes())
        .part(&[u8::from(cfg!(debug_assertions))]);
    // Some callers have no linker ID (see image_identity). Keep the revision as
    // identity evidence even when the build configuration otherwise matches.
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
pub(crate) fn image_identity() -> [u8; 32] {
    match bstd::host::build_id_self() {
        Some(id) => mix_build_cfg(IMAGE_IDENTITY_DOMAIN, id.as_bytes()),
        None => mix_build_cfg(IMAGE_IDENTITY_DOMAIN, b"no-image-build-id"),
    }
}

/// The table: all 12 producer rows derived deterministically from `build_id` + build cfg
/// (zero `build.rs`, 100% Rule 21 cache-key sound across every compiler or driver edit).
pub fn table(build_id: &[u8]) -> Producers {
    let seed = mix_build_cfg(BUILD_CFG_DOMAIN, build_id);
    Producers::of_build(&seed)
}

/// A request that disables patches has its own producer keys for checked and native code and
/// for proc-macro and build-script modules. The default patch mode uses the binary's table.
pub(crate) fn table_with_reflect_patches(
    build_id: &[u8],
    mode: blaze_proc_macro::hook::ComptimePatch,
) -> Producers {
    if mode == blaze_proc_macro::hook::ComptimePatch::On {
        return table(build_id);
    }
    let mut hash = Hasher::new("blaze-cli producers without reflect patches 1");
    hash.part(build_id).part(blaze_proc_macro::comptime_patch::COMPTIME_PATCH_VERSION);
    table(&hash.finish().0)
}

/// Pack `FileItems` producer digest (`front_load::pack_file_items_key`; Rule 21, Rule 52, Rule 54),
/// bound to the running binary's linker build ID and compiler build cfg with zero `build.rs`.
pub(crate) fn pack_file_items_source() -> [u8; 32] {
    let id = image_identity();
    let mut hasher = Hasher::new(PACK_FILE_ITEMS_CFG_DOMAIN);
    hasher.part(&id);
    hasher.finish().0
}

/// LTO/BLZLIR driver producer digest (`lto_producer_id`; Rule 21, Rule 54), bound to the running
/// binary's linker build ID and build cfg with zero `build.rs`.
pub(crate) fn lto_driver_source() -> [u8; 32] {
    let id = image_identity();
    let mut hasher = Hasher::new(LTO_DRIVER_CFG_DOMAIN);
    hasher.part(&id);
    hasher.finish().0
}

/// Default scripts producer seed when no explicit `Producers` table is supplied (tests/probes).
pub(crate) fn scripts_source() -> [u8; 32] {
    let id = image_identity();
    let mut hasher = Hasher::new(SCRIPTS_CFG_DOMAIN);
    hasher.part(&id);
    hasher.finish().0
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

    use blaze_ids::producer::{CodeBuilder, Row, Whole};

    use super::*;

    #[test]
    fn all_twelve_producers_are_nonzero_deterministic_and_track_build_id() {
        use blaze_proc_macro::hook::ComptimePatch;

        let t1 = table(b"build-a");
        let t2 = table(b"build-b");
        let unpatched = table_with_reflect_patches(b"build-a", ComptimePatch::Off);
        assert_eq!(table(b"build-a"), t1, "table must be deterministic for the same build_id");
        assert_eq!(table_with_reflect_patches(b"build-a", ComptimePatch::On), t1);
        assert_eq!(table_with_reflect_patches(b"build-a", ComptimePatch::Off), unpatched);

        for row in Row::ALL {
            assert_ne!(t1.row(row).0, [0u8; 32], "{row:?} must be non-zero");
            assert_ne!(t1.row(row), unpatched.row(row), "patch mode must move {row:?}");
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
