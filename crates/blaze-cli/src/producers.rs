//! The producers' table, made once at the entry (decision D105; docs/plan/design/producer-id.md).
//!
//! Subsystem rows combine reflected implementations, configuration and stage sources.
//! Only builds without any stage metadata use image-bound driver keys.

pub(crate) use blaze_cli_core::list_name::semantic_producer;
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

/// Identity of the running image from the mapped header via [`bstd::host::build_id_self`].
/// An image without a linker ID cannot authorize reuse of a cached result.
fn image_identity() -> Option<[u8; 32]> {
    let id = bstd::host::build_id_self()?;
    mix_build_cfg(IMAGE_IDENTITY_DOMAIN, id.as_bytes(), &build_cfg_digest())
}

#[cfg(test)]
#[path = "build_id_graph.rs"]
mod build_id_graph;

pub(crate) const STAGE_SCHEMA_VERSION: u32 = 1;

#[derive(Debug, PartialEq, Eq)]
enum ManifestError<'a> {
    UnsupportedSchema(&'a str),
    MissingSchema(&'static str),
    MissingDigest(&'static str),
    InvalidDigest(&'static str),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct StageManifest {
    schema: u32,
    units: [u8; 32],
    lowering: [u8; 32],
    expander: [u8; 32],
    file_items: [u8; 32],
    lint: [u8; 32],
    names: [u8; 32],
    heads: [u8; 32],
    body_checker: [u8; 32],
    code_builder: [u8; 32],
    native: [u8; 32],
    scripts: [u8; 32],
    pack_file_items: [u8; 32],
    lto_driver: [u8; 32],
    scripts_driver: [u8; 32],
}

impl StageManifest {
    // Keep the lookup injectable so partially specified manifests can be tested
    // without changing the build environment.
    fn read<'a>(
        schema: Option<&'a str>,
        lookup: impl Fn(&'static str) -> Option<&'a str>,
    ) -> Result<Option<Self>, ManifestError<'a>> {
        let schema = match schema {
            Some("1") => STAGE_SCHEMA_VERSION,
            Some(raw) => return Err(ManifestError::UnsupportedSchema(raw)),
            None => {
                for (name, _) in Self::VARS {
                    if lookup(name).is_some() {
                        return Err(ManifestError::MissingSchema(name));
                    }
                }
                return Ok(None);
            }
        };
        let digest = |name| {
            let text = lookup(name).ok_or(ManifestError::MissingDigest(name))?;
            let bytes = blaze_hex::decode_array::<32>(text.as_bytes()).map_err(|_| ManifestError::InvalidDigest(name))?;
            if bytes == [0; 32] {
                return Err(ManifestError::InvalidDigest(name));
            }
            Ok(bytes)
        };
        Ok(Some(Self {
            schema,
            units: digest("BLAZE_STAGE_UNITS_DIGEST")?,
            lowering: digest("BLAZE_STAGE_LOWERING_DIGEST")?,
            expander: digest("BLAZE_STAGE_EXPANDER_DIGEST")?,
            file_items: digest("BLAZE_STAGE_FILE_ITEMS_DIGEST")?,
            lint: digest("BLAZE_STAGE_LINT_DIGEST")?,
            names: digest("BLAZE_STAGE_NAMES_DIGEST")?,
            heads: digest("BLAZE_STAGE_HEADS_DIGEST")?,
            body_checker: digest("BLAZE_STAGE_BODY_CHECKER_DIGEST")?,
            code_builder: digest("BLAZE_STAGE_CODE_BUILDER_DIGEST")?,
            native: digest("BLAZE_STAGE_NATIVE_DIGEST")?,
            scripts: digest("BLAZE_STAGE_SCRIPTS_DIGEST")?,
            pack_file_items: digest("BLAZE_STAGE_PACK_FILE_ITEMS_DIGEST")?,
            lto_driver: digest("BLAZE_STAGE_LTO_DRIVER_DIGEST")?,
            scripts_driver: digest("BLAZE_STAGE_SCRIPTS_DRIVER_DIGEST")?,
        }))
    }

    const VARS: [(&'static str, Option<&'static str>); 14] = [
        ("BLAZE_STAGE_UNITS_DIGEST", option_env!("BLAZE_STAGE_UNITS_DIGEST")),
        ("BLAZE_STAGE_LOWERING_DIGEST", option_env!("BLAZE_STAGE_LOWERING_DIGEST")),
        ("BLAZE_STAGE_EXPANDER_DIGEST", option_env!("BLAZE_STAGE_EXPANDER_DIGEST")),
        ("BLAZE_STAGE_FILE_ITEMS_DIGEST", option_env!("BLAZE_STAGE_FILE_ITEMS_DIGEST")),
        ("BLAZE_STAGE_LINT_DIGEST", option_env!("BLAZE_STAGE_LINT_DIGEST")),
        ("BLAZE_STAGE_NAMES_DIGEST", option_env!("BLAZE_STAGE_NAMES_DIGEST")),
        ("BLAZE_STAGE_HEADS_DIGEST", option_env!("BLAZE_STAGE_HEADS_DIGEST")),
        ("BLAZE_STAGE_BODY_CHECKER_DIGEST", option_env!("BLAZE_STAGE_BODY_CHECKER_DIGEST")),
        ("BLAZE_STAGE_CODE_BUILDER_DIGEST", option_env!("BLAZE_STAGE_CODE_BUILDER_DIGEST")),
        ("BLAZE_STAGE_NATIVE_DIGEST", option_env!("BLAZE_STAGE_NATIVE_DIGEST")),
        ("BLAZE_STAGE_SCRIPTS_DIGEST", option_env!("BLAZE_STAGE_SCRIPTS_DIGEST")),
        ("BLAZE_STAGE_PACK_FILE_ITEMS_DIGEST", option_env!("BLAZE_STAGE_PACK_FILE_ITEMS_DIGEST")),
        ("BLAZE_STAGE_LTO_DRIVER_DIGEST", option_env!("BLAZE_STAGE_LTO_DRIVER_DIGEST")),
        ("BLAZE_STAGE_SCRIPTS_DRIVER_DIGEST", option_env!("BLAZE_STAGE_SCRIPTS_DRIVER_DIGEST")),
    ];

    fn compiled() -> Result<Option<&'static Self>, &'static str> {
        static STAGES: std::sync::OnceLock<Result<Option<StageManifest>, std::string::String>> = std::sync::OnceLock::new();
        let compiled = STAGES.get_or_init(|| {
            Self::read(option_env!("BLAZE_STAGE_SCHEMA"), |name| {
                Self::VARS.iter().find(|entry| entry.0 == name).and_then(|entry| entry.1)
            }).map_err(|error| std::format!(
                "invalid BLAZE_STAGE_SCHEMA or digests (expected v{STAGE_SCHEMA_VERSION}): {error:?}"
            ))
        });
        match compiled {
            Ok(stages) => Ok(stages.as_ref()),
            Err(message) => Err(message.as_str()),
        }
    }

    fn get(&self, row: Row) -> Result<[u8; 32], MissingSubsystem> {
        Ok(match row {
            Row::Units => self.units,
            Row::Lowering => self.lowering,
            Row::Expander => self.expander,
            Row::FileItems => self.file_items,
            Row::Lint => self.lint,
            Row::Names => self.names,
            Row::Heads => self.heads,
            Row::BodyChecker => self.body_checker,
            Row::CodeBuilder => self.code_builder,
            Row::Native => self.native,
            Row::Scripts => self.scripts,
            Row::Whole => return Err(MissingSubsystem(row)),
        })
    }
}

pub(crate) struct ImageIdentity {
    pub(crate) build_seed: [u8; 32],
}

pub(crate) enum ProducerInputs {
    Complete(StageManifest),
    BootstrapImage(ImageIdentity),
}

pub(crate) fn producer_inputs_kind() -> &'static str {
    match StageManifest::compiled() {
        Ok(Some(_)) => "stage-manifest-v1",
        Ok(None) => "bootstrap-image",
        Err(message) => message,
    }
}

/// Derive the default table from the code identities supported by the compiler.
pub(crate) fn table(build_id: &[u8]) -> Result<Producers, &'static str> {
    table_with_reflect_patches(build_id, blaze_proc_macro::hook::ComptimePatch::On)
}

/// Disabling reflect patches isolates every row, including rows keyed by subsystem code.
/// The default patch mode uses the binary's table.
pub(crate) fn table_with_reflect_patches(
    build_id: &[u8],
    mode: blaze_proc_macro::hook::ComptimePatch,
) -> Result<Producers, &'static str> {
    table_with_stages(build_id, mode, StageManifest::compiled()?)
}

fn table_with_stages(
    build_id: &[u8],
    mode: blaze_proc_macro::hook::ComptimePatch,
    stages: Option<&StageManifest>,
) -> Result<Producers, &'static str> {
    let (build, cfg) = producer_seeds(build_id, mode)?;
    let inputs = match stages {
        Some(manifest) => ProducerInputs::Complete(*manifest),
        None => ProducerInputs::BootstrapImage(ImageIdentity { build_seed: build }),
    };
    compiled_subsystem_code_ids_with(&inputs)
        .and_then(|ids| Producers::of_subsystems(&build, &cfg, &ids))
        .map_err(|MissingSubsystem(row)| match row {
            Row::Whole => "the whole image cannot supply a subsystem digest",
            Row::Units => "missing compiled code identity for units",
            Row::Lowering => "missing compiled code identity for lowering",
            Row::Expander => "missing compiled code identity for expander",
            Row::FileItems => "missing compiled code identity for file-items",
            Row::Lint => "missing compiled code identity for lint",
            Row::Names => "missing compiled code identity for names",
            Row::Heads => "missing compiled code identity for heads",
            Row::BodyChecker => "missing compiled code identity for body-checker",
            Row::CodeBuilder => "missing compiled code identity for code-builder",
            Row::Native => "missing compiled code identity for native",
            Row::Scripts => "missing compiled code identity for scripts",
        })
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
fn compiled_subsystem_code_ids_with(inputs: &ProducerInputs) -> Result<SubsystemCodeIds, MissingSubsystem> {
    let mut ids = SubsystemCodeIds::new();
    for row in Row::SUBSYSTEMS {
        let digest = match row {
            Row::Expander => roots(row, &const { [
                code_id_of(blaze_expand::prepare),
                code_id_of(blaze_expand::prepare_for_edition),
                RESOLVE_CRATE,
            ] }),
            Row::Lowering => roots(row, &const { [
                code_id_of(blaze_zir::body::lower_body_expanding_marked_in_context_with_extensions),
                code_id_of(blaze_zir::body::lower_signature_in_context_with_extensions_and_scratch),
                code_id_of(blaze_zir::body::lower_anon_const_expanding_with_marks_and_extensions),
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
                code_id_of(blaze_run::plan::Plan::decide::<blaze_run::guarded::GuardedVec<'static, blaze_run::plan::Effect>>),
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
            Row::Whole => return Err(MissingSubsystem(row)),
        };
        // Lowering has no driver-owned kind. Bootstrap can still use its reflected roots alone.
        let code = match inputs {
            ProducerInputs::Complete(stages) => roots(row, &[digest, stages.get(row)?]),
            ProducerInputs::BootstrapImage(_) if row == Row::Lowering => digest,
            ProducerInputs::BootstrapImage(image) => roots(row, &[digest, image.build_seed]),
        };
        ids = ids.with(row, code);
    }
    Ok(ids)
}

fn producer_seeds(
    build_id: &[u8],
    mode: blaze_proc_macro::hook::ComptimePatch,
) -> Result<([u8; 32], [u8; 32]), &'static str> {
    let mut cfg_seed = build_cfg_digest();
    let mut build_seed = mix_build_cfg(BUILD_CFG_DOMAIN, build_id, &cfg_seed)
        .ok_or("producer table requires a nonzero image build ID")?;
    if mode == blaze_proc_macro::hook::ComptimePatch::Off {
        build_seed = without_reflect_patches(&build_seed);
        cfg_seed = without_reflect_patches(&cfg_seed);
    }
    Ok((build_seed, cfg_seed))
}

fn without_reflect_patches(seed: &[u8; 32]) -> [u8; 32] {
    let mut hash = Hasher::new("blaze-cli producers without reflect patches 1");
    hash.part(seed).part(blaze_proc_macro::comptime_patch::COMPTIME_PATCH_VERSION);
    hash.finish().0
}

fn derive_image_source(domain: &'static str) -> Result<[u8; 32], &'static str> {
    let mut hasher = Hasher::new(domain);
    let image = image_identity().ok_or("producer source requires the running image build ID")?;
    hasher.part(&image);
    Ok(hasher.finish().0)
}

fn stage_or_image_source(domain: &'static str, stage: fn(&StageManifest) -> [u8; 32]) -> Result<[u8; 32], &'static str> {
    let Some(stages) = StageManifest::compiled()? else { return derive_image_source(domain) };
    let mut hash = Hasher::new(domain);
    hash.part(&stage(stages)).part(&build_cfg_digest());
    Ok(hash.finish().0)
}

pub(crate) fn pack_file_items_source() -> Result<[u8; 32], &'static str> {
    stage_or_image_source(PACK_FILE_ITEMS_CFG_DOMAIN, |stages| stages.pack_file_items)
}

pub(crate) fn lto_driver_source() -> Result<[u8; 32], &'static str> {
    stage_or_image_source(LTO_DRIVER_CFG_DOMAIN, |stages| stages.lto_driver)
}

/// Default scripts producer seed when no explicit table is supplied (tests/probes).
pub(crate) fn scripts_source() -> Result<[u8; 32], &'static str> {
    stage_or_image_source(SCRIPTS_CFG_DOMAIN, |stages| stages.scripts_driver)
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
) -> Result<blaze_ladder::run::make_one::export_lto::LtoProducerId, &'static str> {
    let driver = lto_driver_source()?;
    Ok(blaze_ladder::run::make_one::export_lto::LtoProducerId::derive(
        builder,
        &driver,
        env!("CARGO_PKG_VERSION").as_bytes(),
    ))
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

    use super::build_id_graph::{Inputs, SPECS, WorkspaceGraph, digest_for_spec_with_crate_digests};
    use super::{
        lto_driver_source, pack_file_items_source, producer_seeds, scripts_source, table,
        table_with_reflect_patches, table_with_stages, StageManifest, ManifestError, ProducerInputs, ImageIdentity,
    };

    fn table_from_code_ids(build_id: &[u8], ids: &SubsystemCodeIds) -> Producers {
        let (build, cfg) = producer_seeds(build_id, ComptimePatch::On).unwrap_or_else(|why| panic!("producer inputs: {why}"));
        Producers::of_subsystems(&build, &cfg, ids).unwrap_or_else(|why| panic!("producer fixture: {why:?}"))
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
        let (build, cfg) = producer_seeds(b"build-a", ComptimePatch::Off).unwrap_or_else(|why| panic!("producer inputs: {why}"));
        let off = Producers::of_subsystems(&build, &cfg, &ids).unwrap_or_else(|why| panic!("producer fixture: {why:?}"));
        let (other_build, other_cfg) = producer_seeds(b"build-b", ComptimePatch::Off).unwrap_or_else(|why| panic!("producer inputs: {why}"));
        let other = Producers::of_subsystems(&other_build, &other_cfg, &ids).unwrap_or_else(|why| panic!("producer fixture: {why:?}"));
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
            let (build, cfg) = producer_seeds(b"build", mode).unwrap_or_else(|why| panic!("producer inputs: {why}"));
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

    fn manifest_from(get: impl Fn(&super::build_id_graph::StageSpec) -> [u8; 32]) -> StageManifest {
        let data: std::collections::BTreeMap<_, _> = super::build_id_graph::SPECS.iter()
            .map(|spec| (spec.env_var, std::format!("{}", blaze_hex::Hex(&get(spec)))))
            .collect();
        StageManifest::read(Some("1"), |name| data.get(name).map(String::as_str)).unwrap_or_else(|why| panic!("stage manifest: {why:?}")).unwrap_or_else(|| panic!("missing stage manifest"))
    }

    #[test]
    fn stage_manifest_is_all_or_nothing() {
        let valid = "Af".repeat(32);
        assert_eq!(StageManifest::read(None, |_| None), Ok(None));
        for schema in ["", "01", "2"] {
            assert_eq!(StageManifest::read(Some(schema), |_| Some(valid.as_str())),
                       Err(ManifestError::UnsupportedSchema(schema)));
        }
        let complete = StageManifest::read(Some("1"), |_| Some(valid.as_str())).unwrap_or_else(|why| panic!("stage manifest: {why:?}")).unwrap_or_else(|| panic!("missing stage manifest"));
        assert_eq!(complete.schema, super::STAGE_SCHEMA_VERSION);
        assert_eq!(complete.body_checker, [0xaf; 32]);
        for spec in super::build_id_graph::SPECS {
            let key = spec.env_var;
            let orphan = StageManifest::read(None, |name| (name == key).then_some(valid.as_str()));
            assert_eq!(orphan, Err(ManifestError::MissingSchema(key)));
            let partial = StageManifest::read(Some("1"), |name| (name != key).then_some(valid.as_str()));
            assert_eq!(partial, Err(ManifestError::MissingDigest(key)));
            for raw in ["a", &"0".repeat(64), &"ff".repeat(33), &"xz".repeat(32)] {
                let broken = StageManifest::read(Some("1"), |name| {
                    Some(if name == key { raw } else { valid.as_str() })
                });
                assert_eq!(broken, Err(ManifestError::InvalidDigest(key)));
            }
        }
    }

    #[test]
    fn only_image_inputs_bind_driver_roots_to_the_build() {
        assert_eq!(super::mix_build_cfg(super::BUILD_CFG_DOMAIN, b"", &[1; 32]), None);
        assert_eq!(super::mix_build_cfg(super::BUILD_CFG_DOMAIN, &[0; 32], &[1; 32]), None);
        let validate = |build_seed| {
            let image = ProducerInputs::BootstrapImage(ImageIdentity { build_seed });
            super::compiled_subsystem_code_ids_with(&image)?.validate()
        };
        assert_eq!(validate([1; 32]), Ok(()));
        assert_eq!(validate([0; 32]), Err(MissingSubsystem(Row::Expander)));
        let full = manifest_from(|_| [1; 32]);
        for mode in [ComptimePatch::On, ComptimePatch::Off] {
            for stages in [None, Some(&full)] {
                let a = table_with_stages(b"build-a", mode, stages).unwrap_or_else(|why| panic!("producer inputs: {why}"));
                let b = table_with_stages(b"build-b", mode, stages).unwrap_or_else(|why| panic!("producer inputs: {why}"));
                for row in Row::ALL {
                    let bound = row == Row::Whole || (stages.is_none() && row != Row::Lowering);
                    assert_eq!(a.row(row) != b.row(row), bound, "{row:?}");
                    assert_ne!(a.row(row).0, [0; 32]);
                }
            }
            let a = table_with_stages(b"build-a", mode, Some(&full)).unwrap_or_else(|why| panic!("producer inputs: {why}"));
            for changed in Row::SUBSYSTEMS {
                let edited = manifest_from(|spec| if spec.name == changed.name() { [2; 32] } else { [1; 32] });
                let b = table_with_stages(b"build-a", mode, Some(&edited)).unwrap_or_else(|why| panic!("producer inputs: {why}"));
                for row in Row::ALL {
                    assert_eq!(a.row(row) != b.row(row), row.depends_on(changed), "{changed:?} -> {row:?}");
                }
            }
        }
    }

    #[test]
    fn stage_manifest_matches_workspace_and_bootstrap_specs() -> std::io::Result<()> {
        fn section<'a>(source: &'a str, name: &str) -> std::io::Result<&'a str> {
            let begin = std::format!("// BEGIN SHARED {name}\n");
            let end = std::format!("// END SHARED {name}\n");
            assert_eq!(source.matches(begin.as_str()).count(), 1, "{begin}");
            assert_eq!(source.matches(end.as_str()).count(), 1, "{end}");
            source.split_once(begin.as_str())
                .and_then(|(_, rest)| rest.split_once(end.as_str()))
                .map(|(body, _)| body)
                .filter(|body| !body.trim().is_empty())
                .ok_or_else(|| std::io::Error::other(std::format!("invalid shared section {name}")))
        }

        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let bootstrap = std::fs::read_to_string(root.join("crates/blaze-bootstrap/src/graph.rs"))?;
        let driver = "crates/blaze-cli/src/build_id_graph.rs";
        let cli = std::fs::read_to_string(root.join(driver))?;
        for name in ["STAGE_SPECS", "STAGE_INPUTS"] {
            assert_eq!(section(&bootstrap, name)?, section(&cli, name)?, "{name}");
        }
        let outputs = super::build_id_graph::compute_all_stage_digests(&root).unwrap_or_else(|why| panic!("producer fixture: {why:?}"));
        assert!(outputs.watches.contains(Path::new(driver)), "unwatched stage source {driver}");
        assert!(outputs.watches.contains(Path::new("crates/blaze-cli/RELEASE")), "unwatched blaze-tool-rt release");
        let live = manifest_from(|spec| {
            outputs.digests.iter().find(|(s, _)| s.env_var == spec.env_var).unwrap_or_else(|| panic!("missing stage specification")).1
        });
        for (spec, digest) in outputs.digests {
            let mapped = match spec.name {
                "pack-file-items" => live.pack_file_items,
                "lto-driver" => live.lto_driver,
                "scripts-driver" => live.scripts_driver,
                name => live.get(Row::named(name).unwrap_or_else(|| panic!("missing stage specification"))).unwrap_or_else(|why| panic!("subsystem row: {why:?}")),
            };
            assert_eq!(mapped, digest, "{}", spec.env_var);
        }
        if let Some(compiled) = StageManifest::compiled().unwrap_or_else(|why| panic!("producer inputs: {why}")) {
            assert_eq!(compiled, &live);
        }
        Ok(())
    }

    #[test]
    fn stage_digest_matches_independent_sha256_vector() -> std::io::Result<()> {
        use super::build_id_graph::{StageSpec, compute_stage_digests};
        use std::fs;
        use std::io::Error;

        const FIXTURE: &[StageSpec] = &[StageSpec {
            name: "fixture",
            env_var: "BLAZE_STAGE_FIXTURE_DIGEST",
            domain_tag: "blaze-cli stage fixture",
            root_crates: &["app"],
            cli_driver_files: &["crates/blaze-cli/src/driver.rs"],
        }];

        let root = blaze_core::temp::TempDir::new("blaze-stage-digest-")?;
        for name in ["app", "blaze-fetch", "blaze-cli"] {
            fs::create_dir_all(root.join("crates").join(name).join("src"))?;
        }
        fs::write(root.join("Cargo.toml"), concat!(
            "[workspace.dependencies]\n",
            "app = { path = \"crates/app\" }\n",
            "blaze-fetch = { path = \"crates/blaze-fetch\" }\n",
        ))?;
        fs::write(root.join("crates/blaze-cli/Cargo.toml"), "[package]\nname = \"blaze-cli\"\n")?;
        fs::write(root.join("crates/blaze-cli/src/driver.rs"), "fn drive() {}")?;
        fs::write(root.join("crates/app/Cargo.toml"),
            "[package]\nname = \"app\"\n[dependencies]\nblaze-fetch.workspace = true\n")?;
        fs::write(root.join("crates/app/src/lib.rs"), "pub fn app() {}")?;
        fs::write(root.join("crates/blaze-fetch/Cargo.toml"), "[package]\nname = \"blaze-fetch\"\n")?;
        fs::write(root.join("crates/blaze-fetch/src/lib.rs"), "pub fn fetch() {}")?;
        fs::write(root.join("crates/blaze-fetch/corrections.json"), "{}")?;

        // OpenSSL SHA-256 over u64 big-endian length-prefixed parts at each
        // level. The transitive crate includes corrections.json before src.
        for _ in 0..2 {
            let output = compute_stage_digests(root.path(), FIXTURE)
                .map_err(|e| Error::other(std::format!("{e:?}")))?;
            let [(spec, digest)] = output.digests.as_slice() else {
                return Err(Error::other("expected exactly one fixture stage"));
            };
            assert_eq!(spec.name, "fixture");
            assert_eq!(
                std::format!("{}", blaze_hex::Hex(digest)),
                "e26c53c7591129f5a28432840f10cbc15671b85379222d1bcf80307a71f88662",
            );
        }
        Ok(())
    }

    #[test]
    fn build_script_stage_watches_and_hashes_embedded_answers() -> std::io::Result<()> {
        use super::build_id_graph::{StageSpec, compute_stage_digests};
        use std::fs;
        use std::io::Error;

        // Isolate the reader so blaze-pins cannot supply the watch or digest.
        const FIXTURE: &[StageSpec] = &[StageSpec {
            name: "scripts",
            env_var: "BLAZE_STAGE_SCRIPTS_DIGEST",
            domain_tag: "blaze-cli scripts fixture",
            root_crates: &["blaze-build-script"],
            cli_driver_files: &[],
        }];
        let root = blaze_core::temp::TempDir::new("blaze-script-answers-")?;
        fs::create_dir_all(root.join("crates/blaze-cli"))?;
        fs::create_dir_all(root.join("crates/blaze-build-script/src"))?;
        fs::create_dir_all(root.join("pins/answers"))?;
        fs::write(root.join("Cargo.toml"),
            "[workspace.dependencies]\nblaze-build-script = { path = \"crates/blaze-build-script\" }\n")?;
        fs::write(root.join("crates/blaze-cli/Cargo.toml"), "[package]\nname = \"blaze-cli\"\n")?;
        fs::write(root.join("crates/blaze-build-script/Cargo.toml"), "[package]\nname = \"blaze-build-script\"\n")?;
        fs::write(root.join("crates/blaze-build-script/src/lib.rs"), "")?;
        let answers = ["pins/answers/rustc.json", "pins/answers/own_targets.json"];
        for path in answers {
            fs::write(root.join(path), "{}")?;
        }
        let digest = || {
            let output = compute_stage_digests(root.path(), FIXTURE)
                .map_err(|e| Error::other(std::format!("{e:?}")))?;
            for path in answers {
                assert!(output.watches.contains(Path::new(path)), "missing watch for {path}");
            }
            let [(_, value)] = output.digests.as_slice() else {
                return Err(Error::other("expected exactly one scripts stage"));
            };
            Ok(*value)
        };
        let baseline = digest()?;
        for path in answers {
            fs::write(root.join(path), r#"{"changed":true}"#)?;
            assert_ne!(baseline, digest()?, "missing digest input {path}");
            fs::write(root.join(path), "{}")?;
            assert_eq!(baseline, digest()?, "restoring {path} changed the digest");
        }
        Ok(())
    }

    /// Use the full TOML reader independently of the build script's manifest subset.
    /// Matching all reachable adjacency lists checks both the roots and their transitive inputs.
    #[test]
    fn stage_edges_match_workspace_manifests() -> std::io::Result<()> {
        use std::collections::{BTreeMap, BTreeSet};
        use std::io::Error;
        use blaze_toml::{Document, Item, Limits};

        fn read<R>(dir: &Path, visit: impl FnOnce(&Document<'_, '_>) -> R) -> std::io::Result<R> {
            let path = dir.join("Cargo.toml");
            let text = std::fs::read_to_string(&path)?;
            Document::with_parsed(&text, Limits::CARGO, blaze_own::testing::heap().alloc(), visit)
                .map_err(|e| Error::other(std::format!("{}: {}", path.display(), e.display(&text))))
        }

        fn is_check_target(key: &str) -> bool {
            // Match C isspace around and between tokens, including vertical tab.
            let space = |c: char| c.is_ascii_whitespace() || c == '\x0b';
            key.trim_matches(space).strip_prefix("cfg")
                .and_then(|rest| rest.trim_start_matches(space).strip_prefix('('))
                .and_then(|rest| rest.trim_start_matches(space).strip_prefix("blaze_check"))
                .is_some_and(|rest| rest.trim_start_matches(space) == ")")
        }

        assert!(is_check_target("cfg(blaze_check)"));
        assert!(is_check_target(" cfg(blaze_check) "));
        assert!(is_check_target("cfg \t( blaze_check )"));
        assert!(!is_check_target("cfg(blaze_ check)"));
        assert!(!is_check_target("cfg(blaze_check/*x*/)"));
        assert!(!is_check_target("c fg(blaze_check)"));
        assert!(!is_check_target("cfg(\u{a0}blaze_check)"));

        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize()?;
        let mut inherited = BTreeMap::new();
        let mut roots = BTreeMap::new();
        read(&root, |doc| {
            if let Some(deps) = doc.root().get("workspace").and_then(|ws| ws.get("dependencies")) {
                for dep in deps.children() {
                    let name = dep.get("package").and_then(|p| p.as_str()).unwrap_or(dep.key());
                    let dir = dep.get("path").and_then(|p| p.as_str()).map(|p| root.join(p));
                    if let Some(path) = &dir {
                        roots.insert(name.to_owned(), path.clone());
                    }
                    inherited.insert(dep.key().to_owned(), (name.to_owned(), dir));
                }
            }
        })?;
        let graph = WorkspaceGraph::load(&root).map_err(|e| Error::other(std::format!("{e:?}")))?;
        // Gate derives active features. This independent walk uses the feature
        // oracle mblaze checks, so optional edges are neither assumed off nor
        // inferred from the adjacency list we are trying to verify.
        let oracle = std::fs::read_to_string(root.join("tools/mblaze/tests/stage1_graph.awk"))?;
        let mut features = BTreeMap::<&str, BTreeSet<&str>>::new();
        for line in oracle.lines() {
            let Some(key) = line.trim().strip_prefix("expected[\"") else { continue };
            let (pkg, feature) = key.strip_suffix("\"] = 1").and_then(|s| s.split_once('/'))
                .ok_or_else(|| Error::other(std::format!("invalid Stage-1 feature row {line}")))?;
            assert!(features.entry(pkg).or_default().insert(feature), "{line}");
        }
        assert!(!features.is_empty(), "missing Stage-1 feature oracle");
        for bootstrap in [true, false] {
            let mut pending = Vec::new();
            let mut add_root = |name: &str| -> std::io::Result<()> {
                let dir = roots.get(name).ok_or_else(|| Error::other(std::format!("missing stage root {name}")))?;
                pending.push((name.to_owned(), dir.clone()));
                Ok(())
            };
            if bootstrap {
                add_root("blaze-bootstrap")?;
            } else {
                for spec in SPECS {
                    assert!(!spec.root_crates.is_empty(), "{}", spec.name);
                    for &name in spec.root_crates {
                        add_root(name)?;
                    }
                }
            }
            let mut dirs = BTreeMap::new();
            let mut edges = BTreeMap::new();
            while let Some((name, path)) = pending.pop() {
                let dir = path.canonicalize()?;
                let relative = dir.strip_prefix(&root).map_err(Error::other)?.to_path_buf();
                if let Some(previous) = dirs.insert(name.clone(), relative.clone()) {
                    assert_eq!(previous, relative, "{name}");
                    continue;
                }
                let mut direct = BTreeSet::new();
                read(&dir, |doc| -> std::io::Result<()> {
                    let package = doc.root().get("package").and_then(|p| p.get("name")).and_then(|n| n.as_str());
                    assert_eq!(package, Some(name.as_str()), "{}", dir.display());
                    let mut enabled = BTreeSet::new();
                    if bootstrap {
                        let definitions = doc.root().get("features");
                        let explicit: BTreeSet<_> = definitions.into_iter()
                            .flat_map(|table| table.children())
                            .flat_map(|list| list.children())
                            .filter_map(|item| item.as_str()?.strip_prefix("dep:"))
                            .collect();
                        for feature in features.remove(name.as_str()).unwrap_or_default() {
                            // A dep: entry anywhere suppresses implicit activation
                            // by an active feature with the dependency's name.
                            if !explicit.contains(feature) {
                                enabled.insert(feature);
                            }
                            let Some(list) = definitions.and_then(|t| t.get(feature)) else { continue };
                            for entry in list.children() {
                                let value = entry.as_str().ok_or_else(|| Error::other("invalid feature entry"))?;
                                if let Some(alias) = value.strip_prefix("dep:") {
                                    enabled.insert(alias);
                                } else if let Some((alias, _)) = value.split_once('/') {
                                    if !alias.ends_with('?') {
                                        enabled.insert(alias);
                                    }
                                } else if definitions.and_then(|t| t.get(value)).is_none() {
                                    enabled.insert(value);
                                }
                            }
                        }
                    }
                    let mut collect = |table: Item<'_, '_, '_>| -> std::io::Result<()> {
                        for key in ["dependencies", "build-dependencies", "build_dependencies"] {
                            if bootstrap && key != "dependencies" {
                                continue;
                            }
                            let Some(deps) = table.get(key) else { continue };
                            for dep in deps.children() {
                                if bootstrap && dep.get("optional").and_then(|v| v.as_bool()) == Some(true)
                                    && !enabled.contains(dep.key())
                                {
                                    continue;
                                }
                                let (target, path) = if dep.get("workspace").and_then(|v| v.as_bool()) == Some(true) {
                                    inherited.get(dep.key()).ok_or_else(|| {
                                        Error::other(std::format!("{name}: missing workspace dependency {}", dep.key()))
                                    })?.clone()
                                } else {
                                    let target = dep.get("package").and_then(|v| v.as_str()).unwrap_or(dep.key());
                                    (target.to_owned(), dep.get("path").and_then(|v| v.as_str()).map(|p| dir.join(p)))
                                };
                                if let Some(path) = path {
                                    direct.insert(target.clone());
                                    pending.push((target, path));
                                }
                            }
                        }
                        Ok(())
                    };
                    collect(doc.root())?;
                    if let Some(targets) = doc.root().get("target") {
                        for target in targets.children() {
                            if !bootstrap || !is_check_target(target.key()) {
                                collect(target)?;
                            }
                        }
                    }
                    Ok(())
                })??;
                edges.insert(name, direct);
            }
            if bootstrap {
                assert!(features.is_empty(), "unreachable Stage-1 features {features:?}");
                let mut rows = String::new();
                for (name, deps) in edges {
                    rows.push_str(&name);
                    for dep in deps {
                        rows.push(' ');
                        rows.push_str(&dep);
                    }
                    rows.push('\n');
                }
                assert_eq!(rows, std::fs::read_to_string(root.join("tools/mblaze/tests/stage1_graph.txt"))?);
            } else {
                assert_eq!(dirs, graph.dirs);
                assert_eq!(edges, graph.deps);
            }
        }
        Ok(())
    }

    fn workspace_inputs<'a>(root: &Path, graph: &'a WorkspaceGraph) -> Inputs<'a> {
        let mut inputs = Inputs::default();
        for name in graph.deps.keys() {
            inputs.crates.insert(name.as_str(), [1; 32]);
        }
        for spec in SPECS {
            for &path in spec.cli_driver_files {
                assert!(root.join(path).is_file(), "{path}");
                inputs.drivers.insert(path, [1; 32]);
            }
        }
        inputs
    }

    #[test]
    fn workspace_stages_cover_exact_inputs() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let graph = WorkspaceGraph::load(&root).unwrap_or_else(|why| panic!("producer fixture: {why:?}"));
        let mut inputs = workspace_inputs(&root, &graph);
        assert_eq!(SPECS.len(), Row::SUBSYSTEMS.len() + 3);
        for row in Row::SUBSYSTEMS {
            assert_eq!(SPECS.iter().filter(|s| s.name == row.name()).count(), 1);
        }
        for spec in SPECS {
            let closure = graph.closure(spec).unwrap_or_else(|why| panic!("producer fixture: {why:?}"));
            for &name in spec.root_crates {
                assert!(graph.deps.contains_key(name) && closure.contains(name), "{name}");
            }
            for &name in &closure {
                for edge in &graph.deps[name] {
                    assert!(closure.contains(edge.as_str()), "{name} -> {edge}");
                }
            }
            let backend = matches!(spec.name, "heads" | "body-checker" | "code-builder" | "lto-driver");
            for name in ["blaze-emit", "blaze-lir", "blaze-export", "blaze-build", "blaze-ladder"] {
                let native = spec.name == "native" && matches!(name, "blaze-lir" | "blaze-export");
                assert_eq!(closure.contains(name), backend || native, "{}: {name}", spec.name);
            }
            // Ladder uses the driver, whose cfg planner uses tool-rt's guarded scratch.
            for name in ["blaze-driver", "blaze-tool-rt", "blaze-screen", "blaze-cli-spec"] {
                assert_eq!(closure.contains(name), backend, "{}: {name}", spec.name);
            }
            for name in ["blaze-cli", "blaze-api", "blaze-code-db",
                         "blaze-causal", "blaze-env", "blaze-remote"] {
                assert!(!closure.contains(name), "{}: {name}", spec.name);
            }
            // The manifest walk includes optional dependencies such as git and cad
            // wherever blaze-std is reachable.
            for name in ["blaze-report", "blaze-git", "blaze-cad"] {
                let via_std = backend || matches!(spec.name, "units" | "file-items" | "lint" | "names" | "scripts" | "scripts-driver");
                assert_eq!(closure.contains(name), via_std, "{}: {name}", spec.name);
            }
            let digest = |data: &Inputs<'_>| digest_for_spec_with_crate_digests(spec, &closure, data).unwrap_or_else(|why| panic!("producer fixture: {why:?}"));
            let base = digest(&inputs);
            for name in graph.deps.keys().map(String::as_str) {
                inputs.crates.insert(name, [2; 32]);
                assert_eq!(base != digest(&inputs), closure.contains(name), "{}: {name}", spec.name);
                inputs.crates.insert(name, [1; 32]);
            }
            for driver in SPECS.iter().flat_map(|s| s.cli_driver_files.iter().copied()) {
                inputs.drivers.insert(driver, [2; 32]);
                assert_eq!(base != digest(&inputs), spec.cli_driver_files.contains(&driver), "{}: {driver}", spec.name);
                inputs.drivers.insert(driver, [1; 32]);
            }
        }
    }

    #[test]
    fn program_driver_edits_preserve_body_checker_keys_but_demand_edits_move_them() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let graph = WorkspaceGraph::load(&root).unwrap_or_else(|why| panic!("producer fixture: {why:?}"));
        let mut inputs = workspace_inputs(&root, &graph);
        let table_for = |inputs: &Inputs<'_>| {
            let stages = manifest_from(|spec| {
                let closure = graph.closure(spec).unwrap_or_else(|why| panic!("producer fixture: {why:?}"));
                digest_for_spec_with_crate_digests(spec, &closure, inputs).unwrap_or_else(|why| panic!("producer fixture: {why:?}"))
            });
            table_with_stages(b"build", ComptimePatch::On, Some(&stages)).unwrap_or_else(|why| panic!("producer inputs: {why}"))
        };
        let baseline = table_for(&inputs);
        // Ladder pulls in the emitter and type checking, so these edits begin at Heads.
        for name in ["blaze-emit", "blaze-typeck", "blaze-borrow"] {
            inputs.crates.insert(name, [2; 32]);
            let changed = table_for(&inputs);
            for row in Row::ALL {
                assert_eq!(baseline.row(row) != changed.row(row), row.depends_on(Row::Heads), "{name} -> {row:?}");
            }
            inputs.crates.insert(name, [1; 32]);
        }
        for (driver, root) in [
            ("crates/blaze-cli/src/program.rs", Row::CodeBuilder),
            ("crates/blaze-cli/src/engine_check/demand.rs", Row::BodyChecker),
            ("crates/blaze-lazy-demand/src/lib.rs", Row::Heads),
        ] {
            inputs.drivers.insert(driver, [2; 32]);
            let changed = table_for(&inputs);
            assert_eq!(
                baseline.row(Row::BodyChecker) == changed.row(Row::BodyChecker),
                root == Row::CodeBuilder,
                "{driver}"
            );
            for row in Row::ALL {
                assert_eq!(baseline.row(row) != changed.row(row), row.depends_on(root), "{driver} -> {row:?}");
            }
            inputs.drivers.insert(driver, [1; 32]);
        }
    }

    #[test]
    fn driver_sources_use_narrow_inputs_or_the_image() {
        let t1 = table(b"build-a").unwrap_or_else(|why| panic!("producer inputs: {why}"));
        assert_eq!(t1, table_with_reflect_patches(b"build-a", ComptimePatch::On).unwrap_or_else(|why| panic!("producer inputs: {why}")));
        let off = table_with_reflect_patches(b"build-a", ComptimePatch::Off).unwrap_or_else(|why| panic!("producer inputs: {why}"));
        for row in Row::ALL {
            assert_ne!(t1.row(row), off.row(row), "{row:?}");
        }
        let domain = super::LTO_DRIVER_CFG_DOMAIN;
        let expected = match StageManifest::compiled().unwrap_or_else(|why| panic!("producer inputs: {why}")) {
            Some(stages) => {
                let mut hash = blaze_ids::Hasher::new(domain);
                hash.part(&stages.lto_driver).part(&super::build_cfg_digest());
                hash.finish().0
            }
            None => super::derive_image_source(domain).unwrap_or_else(|why| panic!("producer inputs: {why}")),
        };
        assert_eq!(lto_driver_source().unwrap_or_else(|why| panic!("producer inputs: {why}")), expected);

        let pfi = pack_file_items_source().unwrap_or_else(|why| panic!("producer inputs: {why}"));
        let lto = lto_driver_source().unwrap_or_else(|why| panic!("producer inputs: {why}"));
        let scr = scripts_source().unwrap_or_else(|why| panic!("producer inputs: {why}"));
        assert_ne!(pfi, [0u8; 32], "pack_file_items_source must be non-zero");
        assert_ne!(lto, [0u8; 32], "lto_driver_source must be non-zero");
        assert_ne!(scr, [0u8; 32], "scripts_source must be non-zero");
        assert_eq!(pfi, pack_file_items_source().unwrap_or_else(|why| panic!("producer inputs: {why}")), "pack_file_items_source must be deterministic");
        assert_eq!(lto, lto_driver_source().unwrap_or_else(|why| panic!("producer inputs: {why}")), "lto_driver_source must be deterministic");
        assert_eq!(scr, scripts_source().unwrap_or_else(|why| panic!("producer inputs: {why}")), "scripts_source must be deterministic");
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
