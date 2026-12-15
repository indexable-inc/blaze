//! The producers' table, made once at the entry (decision D105; docs/plan/design/producer-id.md).
//!
//! Subsystem rows combine reflected implementations and configuration. Records
//! assembled by this driver also depend on the running binary's identity.

use blaze_ids::Hasher;
use blaze_ids::producer::{MissingSubsystem, Producers, Row, SubsystemCodeIds};
use blaze_ladder::{front2, run::make_one};
#[cfg(blaze)]
use bstd::reflect::code_id_of;

// The bootstrap target descriptions omit cfg(blaze). In that configuration
// bstd's portability wrapper returns zero. Bind the same const-only intrinsic
// directly so a compiler without it cannot manufacture a production table.
#[cfg(not(blaze))]
#[rustc_intrinsic]
const fn blaze_code_id<F>() -> [u8; 32];

#[cfg(not(blaze))]
const fn code_id_of<F: Copy>(_: F) -> [u8; 32] {
    blaze_code_id::<F>()
}

const BUILD_CFG_DOMAIN: &str = "blaze-cli build configuration 3";
const BUILD_CFG_ONLY_DOMAIN: &str = "blaze-cli build cfg 2";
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
        // The reflected roots live in dependencies. They cannot see
        // feature gates on the driver that calls them.
        .part(&[
            u8::from(cfg!(debug_assertions)),
            u8::from(cfg!(panic = "abort")),
            u8::from(cfg!(blaze)),
            u8::from(cfg!(feature = "fetch")),
            u8::from(cfg!(feature = "sandbox")),
            u8::from(cfg!(feature = "publish")),
        ]);
    hasher.finish().0
}

fn mix_build_cfg(domain: &'static str, build_id: &[u8], cfg_digest: &[u8; 32]) -> Option<[u8; 32]> {
    if build_id.iter().all(|&byte| byte == 0) {
        return None;
    }
    let mut hasher = Hasher::new(domain);
    hasher.part(build_id).part(cfg_digest);
    // Only build-bound keys include the revision.
    if let Some(sha) = option_env!("BLAZE_GIT_SHA").filter(|s| !s.is_empty()) {
        hasher.part(sha.as_bytes());
    }
    Some(hasher.finish().0)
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
/// An image without a linker ID cannot authorize reuse of a cached result.
fn image_identity() -> Option<[u8; 32]> {
    let id = bstd::host::build_id_self()?;
    mix_build_cfg(IMAGE_IDENTITY_DOMAIN, id.as_bytes(), &build_cfg_digest())
}

/// Derive the default table from the code identities supported by the compiler.
pub(crate) fn table(build_id: &[u8]) -> Producers {
    table_with_reflect_patches(build_id, blaze_proc_macro::hook::ComptimePatch::On)
}

/// Disabling reflect patches isolates every row, including rows keyed by subsystem code.
/// The default patch mode uses the binary's table.
pub(crate) fn table_with_reflect_patches(
    build_id: &[u8],
    mode: blaze_proc_macro::hook::ComptimePatch,
) -> Producers {
    let (build, cfg) = producer_seeds(build_id, mode);
    Producers::of_subsystems(&build, &cfg, &compiled_subsystem_code_ids(build))
        .unwrap_or_else(|MissingSubsystem(row)| panic!("missing compiled code identity for {}", row.name()))
}

/// A missing constituent must reach the table as zero, before any rehashing.
fn roots(row: Row, entries: &[[u8; 32]]) -> [u8; 32] {
    if entries.is_empty() || entries.contains(&[0; 32]) {
        return [0; 32];
    }
    let mut h = Hasher::new("blaze-cli subsystem entry points 1");
    h.part(row.name().as_bytes());
    for entry in entries {
        h.part(entry);
    }
    h.finish().0
}

type Records = &'static front2::source::Records<'static>;
type Project = front2::project::ProjectWorld<'static, Records>;

// The scope resolver drives eager and nested expansion with its private
// ExpandCx. Keep this shared entry in the expander and names roots.
const RESOLVE_CRATE: [u8; 32] = code_id_of(
    blaze_scope::crate_scope::resolve_crate_verified_with::<blaze_world::Texts<'static>, blaze_scope::task::Serial>,
);

/// Keep function items uncoerced. The runtime intrinsic builder refuses reflection,
/// so even the individual calls in a multi-entry row must be constant expressions.
fn compiled_subsystem_code_ids(build: [u8; 32]) -> SubsystemCodeIds {
    let mut ids = SubsystemCodeIds::new();
    for row in Row::SUBSYSTEMS {
        let digest = match row {
            Row::Expander => roots(row, &const { [
                code_id_of(blaze_expand::prepare),
                RESOLVE_CRATE,
            ] }),
            Row::Lowering => roots(row, &const { [
                code_id_of(blaze_zir::body::lower_body_expanding_marked_in_context_with_extensions),
                code_id_of(blaze_zir::body::lower_signature_in_context_with_extensions_and_scratch),
                code_id_of(blaze_zir::body::lower_anon_const_expanding_with_marks),
            ] }),
            Row::BodyChecker => roots(row, &const { [
                code_id_of(front2::tables::task::check_body_item),
                code_id_of(Project::check_borrows),
                code_id_of(Project::check_borrows_from_checked),
                code_id_of(front2::borrows::lower_and_encode_air),
                code_id_of(blaze_typeck::checked_record::encode_decided),
            ] }),
            Row::Names => roots(row, &const { [
                RESOLVE_CRATE,
                code_id_of(blaze_scope::resolve::solve_held_body_from_records::<blaze_world::Texts<'static>>),
                code_id_of(blaze_world::check_scope::check_scope),
                // Section 6 of the stored CrateScope, in both encoding paths.
                code_id_of(blaze_ladder::native_links::scope_table),
            ] }),
            Row::CodeBuilder => roots(row, &const { [
                code_id_of(make_one::make_instance::<make_one::RecordsProgram<'static>, make_one::SecondCheck>),
                code_id_of(blaze_emit::emit_record),
                code_id_of(blaze_emit::opt::emit_opt_record_routed_with_bpg2),
            ] }),
            Row::FileItems => const { code_id_of(blaze_zir::file_items::outline_with_extensions) },
            Row::Heads => roots(row, &const { [
                code_id_of(front2::tables::head::freeze::<Records>),
                code_id_of(front2::buckets::impl_tables_task),
                code_id_of(front2::head_record::encode_with_digests_into),
            ] }),
            Row::Units => roots(row, &const { [
                code_id_of(blaze_manifest::layout::Layout::pass),
                code_id_of(blaze_unit_graph::Resolution::pass),
                code_id_of(blaze_fetch::fetch::Machine::poll),
                code_id_of(blaze_fetch::fetch::Machine::answered),
                code_id_of(blaze_run::plan::Plan::decide::<blaze_own::Vec<blaze_run::plan::Effect, blaze_own::Alloc<'static>>>),
            ] }),
            Row::Scripts => roots(row, &const { [
                code_id_of(blaze_proc_macro::host::Runtime::expand),
                code_id_of(blaze_proc_macro::script::ScriptRuntime::run),
                code_id_of(blaze_proc_macro::native_unit::native_outputs),
                code_id_of(blaze_proc_macro::native_script::run_script),
            ] }),
            Row::Lint => roots(row, &const { [
                code_id_of(blaze_lint::lint_own_with),
                code_id_of(blaze_lint::lint_file_imports),
                code_id_of(blaze_lint::lint_in_with),
            ] }),
            Row::Native => roots(row, &const { [
                code_id_of(blaze_native::resolve::plan),
                code_id_of(blaze_native::layout::lay),
            ] }),
            Row::Whole => unreachable!("the whole producer belongs to the running image"),
        };
        // Every kind in home::row_of has a driver-side producer. A library
        // root cannot cover changes to its caller (e.g. names.rs encodes the
        // sections and their order). Lowering alone has no such kind, and
        // its direct probe and native compilation keys also read Whole.
        let code = if row == Row::Lowering { digest } else { roots(row, &[digest, build]) };
        ids = ids.with(row, code);
    }
    ids
}

fn producer_seeds(
    build_id: &[u8],
    mode: blaze_proc_macro::hook::ComptimePatch,
) -> ([u8; 32], [u8; 32]) {
    let mut cfg_seed = build_cfg_digest();
    let mut build_seed = mix_build_cfg(BUILD_CFG_DOMAIN, build_id, &cfg_seed)
        .unwrap_or_else(|| panic!("producer table: {}", bstd::host::NoBuildId));
    if mode == blaze_proc_macro::hook::ComptimePatch::Off {
        build_seed = without_reflect_patches(&build_seed);
        cfg_seed = without_reflect_patches(&cfg_seed);
    }
    (build_seed, cfg_seed)
}

fn without_reflect_patches(seed: &[u8; 32]) -> [u8; 32] {
    let mut hash = Hasher::new("blaze-cli producers without reflect patches 1");
    hash.part(seed).part(blaze_proc_macro::comptime_patch::COMPTIME_PATCH_VERSION);
    hash.finish().0
}

fn derive_image_source(domain: &'static str) -> [u8; 32] {
    let mut hasher = Hasher::new(domain);
    let image = image_identity().unwrap_or_else(|| panic!("{domain}: {}", bstd::host::NoBuildId));
    hasher.part(&image);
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

/// Display only. A zero tag marks an image without a linker ID in version banners.
pub(crate) fn compiler_source_tag() -> [u8; 4] {
    let Some(id) = image_identity() else { return [0; 4] };
    [id[0], id[1], id[2], id[3]]
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use blaze_ids::producer::{CodeBuilder, MissingSubsystem, Producers, Row, SubsystemCodeIds, Whole};
    use blaze_proc_macro::hook::ComptimePatch;

    use super::{
        lto_driver_source, pack_file_items_source, producer_seeds, scripts_source, table,
        table_with_reflect_patches,
    };

    fn table_from_code_ids(build_id: &[u8], ids: &SubsystemCodeIds) -> Producers {
        let (build, cfg) = producer_seeds(build_id, ComptimePatch::On);
        Producers::of_subsystems(&build, &cfg, ids).unwrap()
    }

    fn complete_ids() -> SubsystemCodeIds {
        let mut ids = SubsystemCodeIds::new();
        for row in Row::SUBSYSTEMS {
            ids = ids.with(row, [1; 32]);
        }
        ids
    }

    #[test]
    fn build_id_and_individual_root_changes_have_distinct_scopes() {
        let ids = complete_ids();
        let base = table_from_code_ids(b"build-a", &ids);
        let driver = table_from_code_ids(b"build-b", &ids);
        let emitter = table_from_code_ids(b"build-a", &ids.with(Row::CodeBuilder, [2; 32]));
        let checker = table_from_code_ids(b"build-a", &ids.with(Row::BodyChecker, [2; 32]));
        for row in Row::ALL {
            assert_eq!(base.row(row) != driver.row(row), row == Row::Whole, "driver edit at {row:?}");
            assert_eq!(
                base.row(row) != emitter.row(row),
                matches!(row, Row::CodeBuilder | Row::Native | Row::Scripts),
                "CodeBuilder root change at {row:?}"
            );
            assert_eq!(
                base.row(row) != checker.row(row),
                matches!(row, Row::BodyChecker | Row::CodeBuilder | Row::Native | Row::Scripts),
                "BodyChecker root change at {row:?}"
            );
        }
    }

    #[test]
    fn shared_type_dependency_moves_heads_through_native_linking() {
        // Model a shared type definition read by heads and by the checker.
        // CodeBuilder and Native receive no direct change to their own roots.
        let make = |ty: &[u8]| {
            let mut ids = complete_ids();
            for reader in [Row::Heads, Row::BodyChecker] {
                let mut h = blaze_ids::Hasher::new("test shared type reader");
                h.part(reader.name().as_bytes()).part(ty);
                ids = ids.with(reader, h.finish().0);
            }
            table_from_code_ids(b"build", &ids)
        };
        let before = make(b"ty-a");
        let after = make(b"ty-b");
        for row in Row::ALL {
            assert_eq!(
                before.row(row) != after.row(row),
                matches!(row, Row::Heads | Row::BodyChecker | Row::CodeBuilder | Row::Native | Row::Scripts),
                "{row:?}"
            );
        }
    }

    #[test]
    fn disabling_reflect_patches_isolates_every_row_with_complete_ids() {
        let ids = complete_ids();
        let on = table_from_code_ids(b"build-a", &ids);
        let (build, cfg) = producer_seeds(b"build-a", ComptimePatch::Off);
        let off = Producers::of_subsystems(&build, &cfg, &ids).unwrap();
        let (other_build, other_cfg) = producer_seeds(b"build-b", ComptimePatch::Off);
        let other = Producers::of_subsystems(&other_build, &other_cfg, &ids).unwrap();
        for row in Row::ALL {
            assert_ne!(on.row(row), off.row(row), "patch mode must move {row:?}");
            assert_eq!(off.row(row) != other.row(row), row == Row::Whole, "unpatched {row:?}");
        }
    }

    #[test]
    fn missing_checker_refuses_both_patch_modes() {
        let ids = complete_ids();
        let partial = ids.with(Row::BodyChecker, [0; 32]);
        for mode in [ComptimePatch::On, ComptimePatch::Off] {
            let (build, cfg) = producer_seeds(b"build", mode);
            assert_eq!(
                Producers::of_subsystems(&build, &cfg, &partial),
                Err(MissingSubsystem(Row::BodyChecker))
            );
        }
    }

    #[test]
    fn one_missing_entry_refuses_an_entire_subsystem() {
        for row in Row::SUBSYSTEMS {
            for entries in [&[][..], &[[1; 32], [0; 32]][..]] {
                let ids = complete_ids().with(row, super::roots(row, entries));
                assert_eq!(ids.validate(), Err(MissingSubsystem(row)));
            }
        }
    }

    #[test]
    fn driver_owned_records_track_build_id_in_both_patch_modes() {
        assert_eq!(super::mix_build_cfg(super::BUILD_CFG_DOMAIN, b"", &[1; 32]), None);
        assert_eq!(super::mix_build_cfg(super::BUILD_CFG_DOMAIN, &[0; 32], &[1; 32]), None);
        assert_eq!(super::compiled_subsystem_code_ids([1; 32]).validate(), Ok(()));
        assert_eq!(super::compiled_subsystem_code_ids([0; 32]).validate(), Err(MissingSubsystem(Row::Expander)));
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
            assert_eq!(unpatched.row(row) != unpatched_rebuild.row(row), row != Row::Lowering, "{row:?}");
            assert_eq!(t1.row(row) != t2.row(row), row != Row::Lowering, "{row:?}");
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
            "of_code is domain-separated from of_subsystems"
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
