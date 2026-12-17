//! The `Scripts` stage of `blaze engine-check` (end-state.md D157): every build
//! script's run and every module lookup as an engine task, entered once, before the names that
//! read it. Names tasks with no script producer may run ahead of this stage.
//!
//! - **Planned from text** (the unit graph and the names world, before the first phase):
//!   - wave 0: one `MacroModule` lookup a proc-macro crate (the graph record's parts, macros.rs)
//!     and one a build script's module (`Names::script_modules`, script_modules.rs), each keyed
//!     by the part source the old path names it by;
//!   - wave 1 and on: one `Script` task a run a crate of the world reads (scripts.rs `parts`),
//!     after every run of its `links` closure (blaze-proc-macro `links_closure`): its wave is one
//!     more than its producers' deepest.
//!
//!   Each task's reads are named in the plan: the graph, its module's lookup, its producers. A
//!   wrapped function that still answers `Need` names a read the plan did not see: a typed stop
//!   ([`EngineCheckError::Unseen`]), never a second entry.
//! - **Run**: workers execute the existing `script_modules::run`, `macros::run` and
//!   `scripts::pooled` implementations. The coordinator prepares their immutable inputs,
//!   receives the completed records, and files them in the engine's task order.
//! - **Read**: a run's record is marked in the names stage, whose crate task hands it to
//!   names/scope.rs `prepare` by its key (the store holds it after the phase's put).

use blaze_build_script::guarded::GuardedVec;
use blaze_drive::{Input, Key, Kind, Locate, Name, TaskFailure, Why};
use blaze_engine::{Buffer, CellId, Done, Phase, Planned, SVec, Stage, StoredPages as _, Task as EngineTask, Tools};
use blaze_ids::ContentId;
use blaze_own::{BTreeMap, SharedAlloc, Vec, cap, replace_linear};
use bstd::int::Int as _;
use blaze_proc_macro::patches::{build_scripts, is_registered_build_script};
use blaze_text::PutDisplay as _;
use blaze_unit_graph::UnitId;
use blaze_world::Side;
use blaze_world::crate_list::CrateGraph as _;
use bstd::cx::Cx;
use bstd::mem::Frame;
use core::fmt::Write as _;
use core::num::NonZeroUsize;

use crate::CliError;
use crate::engine_check::{EngineCheckError, Table};
use crate::engine_names::{Handles, NamesStage};
use crate::engine_script_reads::ReadKind;
use crate::engine_status::CoordinatorOp;
use crate::engine_tasks::WHOLE;
use crate::engine_units::{Discovered, Failure, Published, drive_task, published};
use crate::fetch::FetchEnv;
use crate::script_modules::LookupPlan;
use crate::scripts::{Prepared, Ran};
use crate::work::{self, Did};

/// Where the rule that refuses a task on this path is.
const RULE: &str = "engine_scripts.rs";

struct RunPlan<'f> {
    task: EngineTask,
    script: Option<(UnitId, &'f str, &'f str, Side)>,
    native: bool,
    inputs: usize,
    readers: Vec<usize, &'f Frame>,
}

fn build_script_custom_rustflags(flags: blaze_manifest::rustflags::RustflagsEnv<'_>) -> bool {
    flags.encoded.is_some() || flags.plain.is_some() || flags.build.is_some() || flags.target.is_some()
}

/// Mix at the command edge so ready preflight and full planning use identical keys.
pub(crate) fn tools_with_script_patch_policy(
    mut tools: blaze_engine::Tools,
    reflect_patches: blaze_proc_macro::hook::ComptimePatch,
    flags: blaze_manifest::rustflags::RustflagsEnv<'_>,
) -> blaze_engine::Tools {
    if build_script_custom_rustflags(flags) {
        for kind in [Kind::Script, Kind::MacroModule] {
            let slot = &mut tools.0[kind.index()];
            let blaze_drive::Tool(producer) = *slot;
            let mut key = blaze_ids::Hasher::new("blaze-cli script patch rustflags override 2");
            key.id(&producer).update(&[u8::from(reflect_patches == blaze_proc_macro::hook::ComptimePatch::On)]);
            for value in [flags.encoded, flags.plain, flags.build, flags.target] {
                key.opt_part(value.map(str::as_bytes));
            }
            *slot = blaze_drive::Tool(key.finish());
        }
    }
    tools
}

fn script_patches_enabled(handles: &Handles<'_, '_>) -> bool {
    handles.reflect_patches == blaze_proc_macro::hook::ComptimePatch::On
        && handles.env.toolchain == blaze_toolchain::PINNED
        && !build_script_custom_rustflags(handles.env.rustflags)
}

fn script_patch_target(env: &FetchEnv<'_>, side: Side) -> &'static str {
    match side {
        Side::Target => env.target.as_str(),
        Side::Macro => crate::graph::TRIPLE,
    }
}

// The lookup key binds the graph, producer, features and checkout closure.
// A source module promises a source attempt, never a successful evaluation.
// Dynamic observations belong to the Script record, including on a warm lookup.
fn source_module(Key(key): Key) -> ContentId {
    ContentId::of("blaze-cli build-script source module 1", &key.0)
}

/// Recheck restored source modules under the same policy as new lookups.
fn admits_source(
    handles: &Handles<'_, '_>, graph: &blaze_unit_graph::UnitGraph<'_>,
    script: UnitId, planned: Option<&PlannedProbe>,
) -> Result<bool, CliError> {
    let unit = graph.units.get(script.index())
        .ok_or_else(|| CliError::Text { what: "build-script module is outside the unit graph" })?;
    Ok(script_patches_enabled(handles) && planned.is_none()
        && !build_scripts::requires_archive(unit.name.as_str())
        && unit.kind == blaze_unit_graph::UnitKind::BuildScript
        && unit.root.as_str() == "build.rs" && unit.deps.is_empty() && unit.links.is_none()
        && blaze_proc_macro::script_unit::links_inputs(graph, script).is_empty())
}

fn patched_script_module(subject: ContentId) -> ContentId {
    ContentId::of("blaze-cli build-script module patched 3", &subject.0)
}

const RUSTVERSION_ARCHIVE: &str = "cf54715a573b99ac80df0bc206da022bcd442c974952c7b9720069370852e21f";

/// The version predicate in encoding_rs is the only audited script with a
/// build dependency. Bind the entire host closure, including the generator
/// that writes rustversion's version.expr. Never infer purity from its name.
fn audited_build_deps(
    handles: &Handles<'_, '_>, made: &crate::names::NamesWorld<'_>,
    unit: &blaze_unit_graph::Unit<'_>, alloc: blaze_own::Alloc<'_>,
) -> bool {
    use blaze_unit_graph::UnitKind;
    if unit.name.as_str() != "encoding_rs" {
        return unit.deps.is_empty();
    }
    let [edge] = unit.deps.as_slice() else { return false };
    let graph = made.graph();
    let Some(dep) = graph.units.get(edge.unit.index()) else { return false };
    let Some(build_id) = dep.build_script else { return false };
    let Some(build) = graph.units.get(build_id.index()) else { return false };
    let Some(lock) = handles.lock else { return false };
    let Some(parent) = lock.packages.get(unit.package.index()) else { return false };
    let Some(package) = lock.packages.get(dep.package.index()) else { return false };
    let blaze_manifest::lock::Checksum::Sha256(sum) = &package.checksum else { return false };
    edge.name.as_str() == "rustversion" && dep.name.as_str() == "rustversion"
        && dep.crate_name.as_str() == "rustversion" && dep.version.as_str() == "1.0.23"
        && lock.entry("rustversion 1.0.23") == Some(dep.package)
        && parent.deps.contains(&dep.package) && package.deps.is_empty() && package.source.is_crates_io()
        && sum.as_str() == RUSTVERSION_ARCHIVE
        && dep.kind == UnitKind::ProcMacro && dep.root.as_str() == "src/lib.rs"
        && build.package == dep.package && build.name == dep.name && build.version == dep.version
        && build.kind == UnitKind::BuildScript && build.crate_name.as_str() == "build_script_build"
        && build.edition == dep.edition && build.feature_side == dep.feature_side
        && build.root.as_str() == "build/build.rs" && build.build_script.is_none()
        && [dep, build].iter().all(|u| u.for_host && u.deps.is_empty() && u.features.is_empty() && u.links.is_none())
        // The generator and macro share the script's host cfg, with only the
        // macro unit receiving proc_macro. Extra cfgs can disable cfg! or
        // change the path rustversion uses to include version.expr.
        && unit.cfg.iter().filter(|atom| atom.name.as_str() != "feature").eq(build.cfg.iter())
        && dep.cfg.iter().filter(|atom| atom.name.as_str() != "proc_macro").eq(build.cfg.iter())
        && dep.cfg.iter().any(|atom| atom.name.as_str() == "proc_macro" && atom.value.is_none())
        && !dep.cfg.iter().any(|atom| matches!(atom.name.as_str(), "cfg_macro_not_allowed" | "host_os"))
        && blaze_proc_macro::script_unit::served(graph, build_id) == Some(edge.unit)
        && blaze_proc_macro::script_unit::links_inputs(graph, build_id).is_empty()
        && !handles.members.map_or(false, |members| members.iter().any(|entry| entry.id == dep.package))
        && !made.world().corrections.iter().any(|row| row.package == "rustversion" && row.version == "1.0.23")
        && blaze_fetch::correct::Table::checked_in(alloc).find("rustversion", &package.version).is_none()
}

struct PatchedScript<'a> {
    env: blaze_build_script::env::Env<'a>,
    output: build_scripts::BuildScriptPatchOutput,
}

fn try_patched_build_script<'a>(
    handles: &Handles<'_, '_>,
    world: &crate::names::Names<'_>,
    made: &crate::names::NamesWorld<'_>,
    run: blaze_world::crate_list::RunRow<'_>,
    verified_packs: &[(ContentId, &str, &str)],
    alloc: blaze_own::Alloc<'a>,
) -> Option<PatchedScript<'a>> {
    if !script_patches_enabled(handles) {
        return None;
    }
    let graph = made.graph();
    let unit_id = UnitId(run.unit);
    let unit = graph.units.get(unit_id.index())?;
    let crate_name = unit.name.as_str();
    let version = unit.version.as_str();
    let lock = handles.lock?;
    let package = lock.packages.get(unit.package.index())?;
    let blaze_manifest::lock::Checksum::Sha256(checksum) = &package.checksum else { return None };
    if unit.kind != blaze_unit_graph::UnitKind::BuildScript
        || !unit.for_host || unit.build_script.is_some() || unit.crate_name.as_str() != "build_script_build"
        || run.name != crate_name || run.version != version || run.producers().next().is_some()
        || !package.source.is_crates_io()
        || package.name.as_str() != crate_name
        || !build_scripts::matches_audited_archive(crate_name, version, checksum.as_str())
        || blaze_own::text::format(alloc, core::format_args!("{}", package.version)).as_str() != version
        || unit.root.as_str() != "build.rs"
        || !audited_build_deps(handles, made, unit, alloc)
        || handles.members.map_or(false, |members| members.iter().any(|entry| entry.id == unit.package))
        || unit.links.is_some()
        || !blaze_proc_macro::script_unit::links_inputs(graph, unit_id).is_empty()
        || made.world().corrections.iter().any(|row| row.package == crate_name && row.version == version)
    {
        return None;
    }
    // Standing-list worlds defer opening corrected sources, so the checked-in table also guards
    // eligibility when the world's corrections column has yet to be populated.
    let archive_only = build_scripts::requires_archive(crate_name);
    if archive_only {
        let script = Name::new(Kind::Script, ContentId(run.subject));
        let subject = world.script_module_for_run(script)?.subject;
        verified_packs.binary_search(&(subject, crate_name, version)).ok()?;
    }
    if (archive_only || !made.has_open_packs())
        && blaze_fetch::correct::Table::checked_in(alloc).find(crate_name, &package.version).is_some()
    {
        return None;
    }
    let served = blaze_proc_macro::script_unit::served(graph, unit_id)?;
    let library = graph.units.get(served.index())?;
    // Both units share the resolver's feature side. Refuse an inconsistent graph so the
    // patch and the native script see the same features.
    if library.package != unit.package || library.name != unit.name || library.version != unit.version
        || library.features != unit.features || library.feature_side != unit.feature_side
        || library.links.is_some() || library.edition != unit.edition
    {
        return None;
    }
    let target = script_patch_target(handles.env, run.side);
    let target_cfg = build_scripts::default_target_cfg(target)?;
    let side_cfg = match run.side {
        Side::Target => None,
        Side::Macro => {
            let script = Name::new(Kind::Script, ContentId(run.subject));
            let reader = world.script_readers(script).next()?;
            let krate = made.world().crates.get(reader)?;
            if krate.side != run.side {
                return None;
            }
            let cfg = krate.input.cfg;
            if made.has_open_packs() {
                Some(crate::scripts::side_atoms(cfg, alloc))
            } else {
                // The lightweight script world sorts and deduplicates the standing list's cfgs.
                with alloc = alloc {
                    let mut sorted = crate::guarded::Scratch::with_capacity(cfg.len());
                    sorted.extend_from_slice(cfg);
                    sorted.sort_unstable();
                    crate::guarded::dedup_sorted(&mut sorted);
                    Some(crate::scripts::side_atoms(sorted.as_slice(), alloc))
                }
            }
        }
    };
    let served_cfg = side_cfg.as_ref().map(|cfg| cfg.as_slice()).unwrap_or(library.cfg.as_slice());
    if archive_only {
        // Reconstruct the dev-profile cfg from the target shelf, without
        // cargo config flags. Even an unrelated extra --cfg adds a variable
        // to the sandbox. The host of an explicit --target gets no flags.
        let target_triple = handles.env.target;
        if target != target_triple.as_str() {
            return None;
        }
        let core = made.world().crates.get(made.world().sysroot.core?.index())?;
        let mut extra = Vec::with_capacity_in(core.input.cfg.len() + unit.features.len() + 1, alloc);
        extra.extend(core.input.cfg.iter().copied().filter(|(name, _)| {
            !matches!(*name, "panic" | "feature" | "debug_assertions")
        }));
        extra.push(("debug_assertions", None));
        extra.extend(unit.features.iter().map(|feature| ("feature", Some(feature.as_str()))));
        let expected = crate::graph::target_desc_for(target_triple, "unwind", extra.as_slice(), alloc);
        if served_cfg != expected.cfg.as_slice() {
            return None;
        }
        if !handles.env.target_given {
            // Build scripts use the host cut's panic strategy independently
            // of the profile used by the served library.
            let host = blaze_world::panic::row_panic(target, core.input.cfg.iter().copied()).ok()?;
            let panic = blaze_world::panic::cfg_value(host);
            let host_cfg = crate::graph::target_desc_for(target_triple, panic, extra.as_slice(), alloc);
            if unit.cfg.as_slice() != host_cfg.cfg.as_slice() {
                return None;
            }
        }
    }
    let env = blaze_build_script::env(&blaze_build_script::env::Given {
        package: blaze_build_script::env::PackageFacts {
            name: crate_name, version,
            meta: graph.meta_of(unit.package).map(|meta| meta.vars()), links: None,
        },
        seen: blaze_expand::seen::SeenRoot::Package,
        features: unit.features.as_slice(), target_cfg: served_cfg, target,
        host: crate::graph::TRIPLE, deps: &[],
    }, alloc);
    let differs = |name: &str, expected: &str| {
        let mut values = served_cfg.iter().filter(|atom| atom.name.as_str() == name);
        values.next().and_then(|atom| atom.value.as_ref()).map(|value| value.as_str()) != Some(expected)
            || values.next().is_some()
    };
    // Config-file flags can affect how the build script is compiled or supply extra CARGO_CFG_*
    // values through the served unit, even without rustflags environment variables.
    let has_custom_env_override = env.get("RUSTC") != Some("rustc")
        || env.get("TARGET") != Some(target) || env.get("HOST") != Some(crate::graph::TRIPLE)
        || env.get("OPT_LEVEL") != Some("0") || env.get("CARGO_ENCODED_RUSTFLAGS") != Some("")
        || ["RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER", "RUSTFLAGS", "RUSTC_BOOTSTRAP", "CARGO_CFG_SANITIZE"]
            .iter().any(|key| env.get(key).is_some())
        || target_cfg.into_iter().any(|(name, expected)| differs(name, expected))
        || unit.cfg.iter().chain(served_cfg.iter()).any(|atom| {
            let name = atom.name.as_str();
            // env::shout folds ASCII case, so e.g. --cfg SANITIZE="thread"
            // reaches exactly the same variable as --cfg sanitize="thread".
            name == "procmacro2_semver_exempt" || name.eq_ignore_ascii_case("sanitize") || name.starts_with("libc_unstable_")
                || (name == "feature" && !library.features.iter().any(|feature| Some(feature) == atom.value.as_ref()))
        });
    let mut features = Vec::with_capacity_in(library.features.len(), alloc);
    features.extend(library.features.iter().map(|feature| feature.as_str()));
    let (rustc_minor, is_nightly) = build_scripts::pinned_rustc_info()?;
    let output = build_scripts::try_patch_build_script(&build_scripts::BuildScriptPatchInput {
        crate_name,
        version,
        rustc_minor,
        is_nightly,
        target,
        features: features.as_slice(),
        has_custom_env_override,
    })?;
    Some(PatchedScript { env, output })
}

fn patched_record(
    name: Name, package: &str, patched: &build_scripts::BuildScriptPatchOutput,
    out_dir: &str, alloc: blaze_own::Alloc<'_>,
) -> Result<Ran, CliError> {
    let instructions = patched.to_cargo_instructions();
    let mut outputs = blaze_build_script::outputs::Outputs::read(
        instructions.as_bytes(), out_dir, blaze_build_script::instr::OutputLimits::DEFAULT, alloc,
    ).map_err(|_| CliError::Text { what: "invalid Cargo instructions from an audited build-script patch" })?;
    for (file, contents) in &patched.files {
        outputs.add_file(file, contents.as_bytes(), blaze_build_script::outputs::FileLimits::DEFAULT, alloc)
            .map_err(|_| CliError::Text { what: "a patched build script could not record a generated OUT_DIR file" })?;
    }
    Ok(crate::scripts::outputs_record(name, &[], crate::scripts::RanAs::Native, &outputs, package).fast_path())
}

/// Only actual completions release edges. The same frontier computes the publication depths.
struct Ready<'a> {
    left: Vec<usize, &'a Frame>,
    queue: Vec<usize, &'a Frame>,
}

impl<'a> Ready<'a> {
    fn new(runs: &[RunPlan<'_>], frame: &'a Frame) -> Self {
        let mut left = Vec::with_capacity_in(runs.len(), frame);
        let mut queue = Vec::with_capacity_in(runs.len(), frame);
        for (i, run) in runs.iter().enumerate() {
            left.push(run.inputs);
            if run.inputs == 0 {
                queue.push(i);
            }
        }
        Self { left, queue }
    }

    fn finish(&mut self, readers: &[usize]) -> Result<(), CliError> {
        for &reader in readers {
            let left = self.left.get_mut(reader).ok_or_else(|| CliError::Text { what: "unknown build script reader" })?;
            *left = left.checked_sub(1).ok_or_else(|| CliError::Text { what: "build script input completed twice" })?;
            if *left == 0 {
                self.queue.push(reader);
            }
        }
        Ok(())
    }
}

struct Previous<'f> {
    reads: &'f [(CellId, ContentId)],
    /// The stored row's out: a rerun that makes it again was entered for nothing it could see.
    out: ContentId,
}

/// A build script entered again this request whose record came out the same bytes (the profile's
/// `Scripts: identical again` lines): the script, and the `Given` cell whose answer moved and so
/// entered it (`None`: no `Given` moved, an input record did).
#[derive(Clone, Copy)]
struct IdenticalRun {
    script: Name,
    woke: Option<(Name, crate::engine_script_reads::ReadKind)>,
}

struct Completed<'f> {
    drive: blaze_drive::Task<'static>,
    made: Result<work::Made<'f>, Failure<'f>>,
    owed: bool,
    worker: Option<WorkerResult>,
}

struct WorkerResult {
    checkout: crate::engine_script_reads::ReadList,
    unkept: Option<crate::engine_script_reads::NoCell>,
    produced: bool,
    hole: bool,
}

enum ScriptWork<'f> {
    Script(crate::scripts::ScriptJob<'f>),
    Module(ModuleJob<'f>),
    #[cfg(test)]
    Double(&'static dyn ScriptRunner, Name, Option<KeptReads>, &'f [(Input, &'f [u8])]),
}

/// The worker gets only immutable bytes. Neither the coordinator's store nor its
/// single-threaded frame crosses the pool boundary.
enum ModuleJob<'a> {
    Build {
        wanted: crate::script_modules::Wanted<'a>,
        resume: Option<crate::scripts::ScriptJob<'a>>,
        home_root: Option<crate::store::HomeRoot<'a>>,
        scripts_producer: blaze_ids::producer::ProducerId<blaze_ids::producer::Scripts>,
        compile: Option<crate::native_module_compile::CompileInputs<'a>>,
    },
    Proc {
        elided: bool,
        crates: Option<std::sync::Arc<crate::macros::MacroCrates>>,
        home_root: Option<crate::store::HomeRoot<'a>>,
        checkout: &'a str,
        graph: Option<Input>,
        scripts_producer: blaze_ids::producer::ProducerId<blaze_ids::producer::Scripts>,
        compile: Option<crate::native_module_compile::CompileInputs<'a>>,
    },
    #[cfg(test)]
    Fixture,
}

impl ModuleJob<'_> {
    fn compile_mode(&self) -> crate::native_module_compile::CompileMode {
        match self {
            ModuleJob::Build { .. } => crate::native_module_compile::CompileMode::BuildScript,
            ModuleJob::Proc { .. } => crate::native_module_compile::CompileMode::ProcMacro,
            #[cfg(test)]
            ModuleJob::Fixture => crate::native_module_compile::CompileMode::ProcMacro,
        }
    }
}

enum ModuleAnswer {
    Found { out: ContentId, payload: Vec<u8, SharedAlloc<'static>> },
    Failed(TaskFailure, Option<blaze_own::String<SharedAlloc<'static>>>, bool),
}

enum WorkerOutput {
    Run(crate::scripts::PooledScript),
    Module(ModuleAnswer),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum ScriptLane { Native, ProcLookup, Other }

impl ScriptLane {
    fn can_dispatch(self, native_running: usize, max_native_roots: usize) -> bool {
        match self {
            Self::Native => native_running < max_native_roots,
            Self::ProcLookup | Self::Other => true,
        }
    }
}

/// The one graph record a proc-module lookup was handed. The normal lookup uses
/// `get_into` when building its identity table. Its table serves all following lookups.
struct LookupStore<'a> {
    name: Name,
    unexpected_list: bool,
    graph: Option<(Key, &'a [u8])>,
}

impl LookupStore<'_> {
    fn refused(&self) -> CliError {
        EngineCheckError::Unseen { task: self.name, read: Name::unit_graph() }.into()
    }
}

impl<'m> crate::store::Store<'m> for LookupStore<'_> {
    fn get(&mut self, _: &Cx, _: Key) -> Result<Option<crate::store::Held<'m>>, CliError> { Err(self.refused()) }
    fn get_into(&mut self, _: &Cx, key: Key, into: &mut bstd::mem::Bytes<'_>) -> Result<bool, CliError> {
        let Some((given, bytes)) = self.graph else { return Err(self.refused()) };
        if given != key { return Err(self.refused()); }
        into.try_extend(bytes).map_err(|error| CliError::Store(crate::store::StoreFailure::Copy(error)))?;
        Ok(true)
    }
    fn put(&mut self, _: &Cx, _: Key, _: &[u8]) -> Result<(), CliError> { Err(self.refused()) }
    fn put_parts(&mut self, _: &Cx, _: Key, _: &[&[u8]]) -> Result<(), CliError> { Err(self.refused()) }
    fn put_record(&mut self, _: &Cx, _: Key, _: blaze_keyed::kind::Tag, _: &[&[u8]], _: &[u8]) -> Result<blaze_keyed::store::Put, CliError> { Err(self.refused()) }
    fn index_beside(&mut self, _: &Cx, _: Key, _: &[Key]) -> Result<(), CliError> { Err(self.refused()) }
    fn map_all_for_maintenance(&mut self, _: &Cx) -> Result<(), CliError> { Err(self.refused()) }
    fn after_answer(&mut self, _: &Cx, _: &mut blaze_drive::profile::Profile) -> Result<(), CliError> { Err(self.refused()) }
    fn public_crates(&mut self, _: &[ContentId]) { self.unexpected_list = true; }
    fn toolchain_crates(&mut self, _: &[ContentId]) { self.unexpected_list = true; }
    fn keep_with_toolchain(&mut self, _: Key) -> Result<(), CliError> { Err(self.refused()) }
    fn kept(&self) -> crate::store::StoreKept { crate::store::StoreKept::default() }
}

/// One reservation governs both the physical pool and the nested native compiler.
/// Even an ordinary lookup can discover a miss on the worker.
#[derive(Clone, Copy)]
enum Reservation {
    Run,
    Cold { mode: crate::native_module_compile::CompileMode, slots: usize },
}

impl Reservation {
    fn slots(self) -> usize {
        match self {
            Self::Run => 1,
            Self::Cold { slots, .. } => slots,
        }
    }
}

impl ModuleJob<'_> {
    fn reserve(&mut self, reservation: Reservation) -> LookupPlan {
        match self {
            Self::Build { compile, .. } | Self::Proc { compile, .. } => {
                if let Some(inputs) = compile {
                    inputs.worker_budget = Some(reservation.slots());
                }
            }
            #[cfg(test)]
            Self::Fixture => {}
        }
        match reservation {
            Reservation::Run => LookupPlan::CheckStore,
            Reservation::Cold { .. } => LookupPlan::ConfirmedMiss,
        }
    }

    fn run(
        mut self,
        cx: &Cx,
        task: EngineTask,
        slot: crate::engine_status::SlotHandle<'_>,
        heap: &'static blaze_own::Heap,
        reservation: Reservation,
        clock: &bstd::clock::Clock,
    ) -> Result<WorkerOutput, CliError> {
        let plan = self.reserve(reservation);
        let span = cx.span(match plan {
            LookupPlan::CheckStore => "Scripts: module lookup",
            LookupPlan::ConfirmedMiss => "Scripts: module compilation",
        });
        let cx = &span;
        let frame = cx.frame();
        let erased = blaze_own::Erased::new(frame);
        let alloc = erased.handle();
        let name = task.planned.name;
        let drive = |inputs| drive_task(name, task.key, task.planned.source, inputs, Vec::new_in(alloc), alloc);
        let did = match self {
            Self::Build { wanted, home_root, scripts_producer, compile, resume } => {
                // Another run of the same script may already have published the module.
                let lookup = if resume.is_some() { LookupPlan::CheckStore } else { plan };
                let result = crate::script_modules::run(cx, home_root, wanted, lookup, scripts_producer, compile, slot, &drive(Vec::new_in(alloc)), frame)?;
                if let (Some(mut job), Did::Done(made)) = (resume, &result) {
                    job.admission = crate::scripts::Admission::Resumed(wanted, made.out);
                    return Ok(WorkerOutput::Run(crate::scripts::pooled(cx, &job, clock)));
                }
                result
            }
            #[cfg(test)]
            Self::Fixture => return Ok(WorkerOutput::Module(ModuleAnswer::Found {
                out: name.subject,
                payload: Vec::new_in(heap.shared()),
            })),
            Self::Proc { elided, mut crates, home_root, checkout, graph, scripts_producer, compile } => {
                let mut handed = LookupStore { name, graph: None, unexpected_list: false };
                let mut inputs = Vec::new_in(alloc);
                inputs.extend(graph);
                let rows = crate::sweep::Rows::new_in(frame);
                let place = crate::macros::Place { home_root, checkout, members: None, rows: &rows };
                let did = crate::macros::run(cx, &mut handed, None, &mut crates, place, scripts_producer, compile, elided, slot, &drive(inputs), frame, frame)?;
                if handed.unexpected_list { return Err(handed.refused()); }
                did
            }
        };
        let answer = match did {
            Did::Done(made) => {
                // Ready edits and pinned launches read the dependency-probe tag from this payload.
                let mut payload = Vec::with_capacity_in(made.payload.len(), heap.shared());
                payload.extend_from_slice(&made.payload);
                ModuleAnswer::Found { out: made.out, payload }
            }
            Did::Failed(failed) => ModuleAnswer::Failed(failed, None, false),
            Did::FailedSaying(failed, words) => ModuleAnswer::Failed(failed, Some(blaze_own::String::from_str_in(words, heap.shared())), false),
            Did::Hole(failed, words) => ModuleAnswer::Failed(failed, Some(blaze_own::String::from_str_in(words, heap.shared())), true),
            Did::Need(wants) => return Err(EngineCheckError::Unseen { task: name, read: wants.first().map_or(name, |want| want.name) }.into()),
        };
        Ok(WorkerOutput::Module(answer))
    }
}

enum Dispatch<'f, 'j> {
    Run(ScriptWork<'j>, blaze_drive::Task<'static>),
    /// Cold-missing `MacroModule` needing native self-compilation: queued in
    /// `ScriptQueue::cold_waiting` ordered by LPT heaviest-first weight (`weight`) and admitted
    /// with explicit `PoolSlots::take_n(reserved)` reservation so `BatchWalkDriver`'s
    /// `must_overlap` workers never starve back to single-threaded serial compilation.
    ColdCompile {
        job: ModuleJob<'j>,
        drive: blaze_drive::Task<'static>,
        weight: u32,
    },
    Answered(Completed<'f>),
}

/// Also signals when the pool rejects a job before calling its closure. Joining the handle
/// then gives the original task error. Publish before waking so coalesced wakes cannot
/// hide completed workers. A wave needs only a count when no particular job is awaited.
pub(crate) enum Notice<'a> {
    One { finished: &'a bstd::sync::Flag, waiter: &'a blaze_core::wait::Parker },
    Wave { completed: &'a bstd::sync::Seq, waiter: &'a blaze_core::wait::Parker },
}

impl Drop for Notice<'_> {
    fn drop(&mut self) {
        match self {
            Notice::One { finished, waiter } => {
                finished.set();
                waiter.unpark();
            }
            Notice::Wave { completed, waiter } => {
                completed.advance();
                waiter.unpark();
            }
        }
    }
}

struct WaitClock<'a>(&'a bstd::clock::Clock);

impl blaze_core::wait::Clock for WaitClock<'_> {
    fn now(&self) -> core::time::Duration {
        self.0.now().since_start()
    }
}

pub(crate) fn wait_finished(
    cx: &Cx, clock: &bstd::clock::Clock, waiter: &blaze_core::wait::Parker,
    ready: impl Fn() -> bool, task: &'static str, running: usize,
) -> Result<(), CliError> {
    let cx = cx.span(task);
    let wait_clock = WaitClock(clock);
    let cancel_slice = core::time::Duration::from_millis(25);
    while !ready() {
        crate::check_cancelled()?;
        if running == 0 {
            return Err(CliError::Text { what: "worker completion wait has no running producer (engine_scripts.rs `wait_finished`)" });
        }
        let now = blaze_core::wait::Clock::now(&wait_clock);
        let overall = cx.deadline().finite();
        let slice_end = blaze_core::wait::Deadline::after(now, cancel_slice);
        let bounded = match overall {
            Some(limit) if limit < slice_end => Some(limit),
            Some(_) | None => Some(slice_end),
        };
        // Parker retains an unpark token if completion arrives before park.
        let why = match waiter.park(task, bounded, &wait_clock) {
            Ok(blaze_core::wait::Waited::Ready(())) => continue,
            Ok(blaze_core::wait::Waited::Deadline) => {
                crate::check_cancelled()?;
                if ready() {
                    return Ok(());
                }
                if overall.map_or(true, |limit| !limit.passed(blaze_core::wait::Clock::now(&wait_clock))) {
                    continue;
                }
                bstd::task::TaskWhy::Unended {
                    running, stopped: bstd::Stopped::Deadline { span: task, at: cx.deadline().get() },
                }
            }
            Err(error) => bstd::task::TaskWhy::Failed(error.to_string()),
        };
        return Err(CliError::Pool(bstd::task::TaskError { scope: cx.name(), task, why }));
    }
    Ok(())
}

/// One memoized traversal of the fixed script plan per change to the engine's pending set.
pub(crate) struct ScriptReady<'a> {
    visited: BTreeMap<Name, (u64, bool), &'a Frame>,
    stack: Vec<(Name, bool), &'a Frame>,
    generation: u64,
}

impl<'a> ScriptReady<'a> {
    pub(crate) fn new(frame: &'a Frame) -> Self {
        Self { visited: BTreeMap::new_in(frame), stack: Vec::new_in(frame), generation: 0 }
    }

    pub(crate) fn clear(&mut self) { self.generation += 1; }
}

struct ColdCompileTask<'s> {
    task: EngineTask,
    lane: ScriptLane,
    mode: crate::native_module_compile::CompileMode,
    job: ModuleJob<'s>,
    drive: blaze_drive::Task<'static>,
}

struct Running<'s> {
    source: Option<crate::scripts::ScriptJob<'s>>,
    task: EngineTask,
    drive: blaze_drive::Task<'static>,
    finished: &'s bstd::sync::Flag,
    output: &'s blaze_core::lock::Lock<Option<(WorkerOutput, u64, u64)>>,
    handle: bstd::task::Task<'s, ()>,
    lane: ScriptLane,
    reserved_slots: usize,
    cold_mode: Option<crate::native_module_compile::CompileMode>,
}

/// Admission to the single physical pool, shared by both coordinator-side queues. The
/// simulated clock holds a slot until the same observation that joins the real worker.
pub(crate) struct PoolSlots {
    width: usize,
    used: core::cell::Cell<usize>,
}

impl PoolSlots {
    pub(crate) fn free(&self) -> bool { self.used.get() < self.width }
    pub(crate) fn free_slots(&self) -> usize { self.width - self.used.get() }
    pub(crate) fn used(&self) -> usize { self.used.get() }
    pub(crate) fn take(&self) -> Result<(), CliError> {
        self.take_n(1).then_some(()).ok_or_else(|| CliError::Text { what: "no worker slot available for Names" })
    }
    fn take_n(&self, n: usize) -> bool {
        if n == 0 || n > self.free_slots() {
            return false;
        }
        self.used.set(self.used.get() + n);
        true
    }
    pub(crate) fn release(&self) -> Result<(), CliError> {
        self.release_n(1).then_some(()).ok_or_else(|| CliError::Text { what: "no reserved Names worker slot to release" })
    }
    fn release_n(&self, n: usize) -> bool {
        let used = self.used.get();
        if n == 0 || n > used {
            return false;
        }
        self.used.set(used - n);
        true
    }
}

/// Handles live across driver iterations. Jobs borrow immutable mappings in the script
/// arena, so filing a result or preparing a Names task never borrows a running job.
pub(crate) struct ScriptQueue<'s> {
    scope: &'s bstd::task::Scope<'s>,
    jobs: &'s Frame,
    waiter: &'s blaze_core::wait::Parker,
    slots: &'s PoolSlots,
    width: usize,
    native_running: usize,
    cold_running_by_mode: [usize; 2],
    cold_warmed: [bool; 2],
    elided_macros: Option<&'s [ContentId]>,
    compile_inputs: Option<crate::native_module_compile::CompileInputs<'s>>,
    /// Strong wave lease holding `NativeWaveCache` alive across sequential and concurrent cold
    /// native compiles in `Stage::Scripts` so the isolated warmup leader's `SharedNativeCodeCache`,
    /// `WaveDepScopeCache`, and `SharedLazyFront` survive hand-off to all subsequent proc-macros
    /// and build scripts, reclaiming 100% of memory when `ScriptQueue` drops (Rule 51, Rule 70).
    wave_lease: Option<crate::native_module_compile::NativeWaveLease>,
    unit_weights: Vec<u32, &'s Frame>,
    macro_weights: Vec<(ContentId, u32), &'s Frame>,
    order: BTreeMap<(bool, Name), EngineTask, &'s Frame>,
    waiting: BTreeMap<(ScriptLane, bool, Name), EngineTask, &'s Frame>,
    lookups: BTreeMap<(ScriptLane, Name), SpawnWorkerArgs<'s>, &'s Frame>,
    cold_waiting: BTreeMap<(u32, bool, Name), ColdCompileTask<'s>, &'s Frame>,
    running: BTreeMap<Name, Running<'s>, &'s Frame>,
    answered: BTreeMap<Name, (EngineTask, u64, u64), &'s Frame>,
    joined_later: Vec<bstd::task::Task<'s, ()>, &'s Frame>,
    clock: &'s bstd::clock::Clock,
    #[cfg(test)]
    calendar: BTreeMap<(u64, Name), (), &'s Frame>,
}

impl<'s> ScriptQueue<'s> {
    pub(crate) fn new(scope: &'s bstd::task::Scope<'s>, jobs: &'s Frame, handles: &Handles<'s, '_>) -> Self {
        let width = scope.workers();
        #[cfg(test)]
        let width = if runner_clock().is_some() { handles.workers.get() } else { width };
        let width = usize::try_from(width.min(handles.workers.get())).unwrap_or(usize::MAX);
        Self {
            scope, jobs, waiter: jobs.alloc(blaze_core::wait::Parker::new()),
            slots: jobs.alloc(PoolSlots { width, used: core::cell::Cell::new(0) }),
            width, native_running: 0,
            cold_running_by_mode: [0, 0], cold_warmed: [false, false],
            elided_macros: None,
            compile_inputs: None,
            wave_lease: None,
            unit_weights: Vec::new_in(jobs),
            macro_weights: Vec::new_in(jobs),
            order: BTreeMap::new_in(jobs), waiting: BTreeMap::new_in(jobs),
            lookups: BTreeMap::new_in(jobs), cold_waiting: BTreeMap::new_in(jobs),
            running: BTreeMap::new_in(jobs),
            answered: BTreeMap::new_in(jobs),
            joined_later: Vec::new_in(jobs), clock: &handles.env.clock,
            #[cfg(test)]
            calendar: BTreeMap::new_in(jobs),
        }
    }

    /// Lazily prepares immutable inputs for on-demand native self-compilation of missing
    /// build-script or proc-macro modules (only when running against an on-disk checkout) and
    /// computes deterministic LPT heaviest-first priority weights from the decoded `UnitGraph`.
    fn ensure_compile_inputs<'f>(
        &mut self,
        cx: &Cx,
        store: &mut dyn crate::store::Store<'_>,
        graph_key: Option<Key>,
        handles: &Handles<'s, 'f>,
    ) -> Result<Option<crate::native_module_compile::CompileInputs<'s>>, CliError>
    where
        'f: 's,
    {
        if self.compile_inputs.is_some() {
            return Ok(self.compile_inputs);
        }
        let (Some(graph_key), Some(side), crate::engine_script_reads::Served::Root(root)) =
            (graph_key, handles.side, handles.env.served)
        else {
            return Ok(None);
        };
        let mut bytes = bstd::mem::Bytes::new_in(self.jobs, "unit graph for native module self-compile");
        if !store.get_into(cx, graph_key, &mut bytes)? {
            return Ok(None);
        }
        let held = self.jobs.alloc(bytes).as_slice();
        let Ok(blaze_drive::record::Stored::Whole(view)) = blaze_drive::record::open(held) else {
            return Ok(None);
        };
        let Ok(sections) = crate::graph_payload::sections(view.payload) else {
            return Ok(None);
        };
        if let Ok(scratch) = Frame::with_reserve(32 << 20, bstd::mem::Tag::Other) {
            let erased = blaze_own::Erased::new(&scratch);
            if let Ok(decoded) = blaze_unit_graph::record::decode(sections.graph, erased.handle()) {
                let (unit_weights, macro_weights) = compute_module_weights(&decoded.graph, self.jobs, &scratch);
                self.unit_weights = unit_weights;
                self.macro_weights = macro_weights;
            }
        }
        let mut members = Vec::new_in(self.jobs);
        if let Some(list) = handles.members {
            for entry in list {
                members.push((entry.id, work::held_str(entry.dir.as_str(), self.jobs), entry.kind));
            }
        }
        let built = crate::native_module_compile::CompileInputs {
            graph: sections.graph,
            lock: side.lock.text,
            checkout: Some(root),
            members: members.into_bump_slice(),
            producers: handles.producers,
            clock: &handles.env.clock,
            heap: handles.env.heap,
            probes: Some(handles.probes),
            reflect_patches: handles.reflect_patches,
            host_env: crate::native_module_compile::NativeHostEnv {
                exe_dir: handles.env.exe_dir,
                shelf_mode: handles.env.shelf_mode,
                cert_file: handles.env.cert_file,
                cert_dir: handles.env.cert_dir,
                linux_sysroot_env: handles.env.linux_sysroot_env,
            },
            worker_budget: None,
        };
        if self.wave_lease.is_none() {
            self.wave_lease = crate::native_module_compile::acquire_wave_lease(built);
        }
        if let Some(home_root) = handles.env.home_root() {
            let cached = crate::native_module_compile::has_cached_toolchain_code_on_disk(&home_root.store_dir());
            self.cold_warmed[0] |= cached[0];
            self.cold_warmed[1] |= cached[1];
        }
        self.compile_inputs = Some(built);
        Ok(self.compile_inputs)
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.order.is_empty()
    }

    pub(crate) fn queued_len(&self) -> usize {
        self.order.len().max(self.waiting.len() + self.lookups.len() + self.cold_waiting.len())
    }

    fn module_weight_for_unit(&self, unit: UnitId) -> u32 {
        self.unit_weights.get(unit.index()).copied().unwrap_or(0)
    }

    fn module_weight_for_macro(&self, subject: ContentId) -> u32 {
        self.macro_weights
            .binary_search_by_key(&subject, |(s, _)| *s)
            .ok()
            .and_then(|at| self.macro_weights.get(at))
            .map_or(0, |(_, w)| *w)
    }

    fn cold_admission(&self, fast: FastWork, max_native_roots: usize) -> Admission<(u32, bool, Name)> {
        cold_admission(
            &self.cold_waiting,
            |cold| cold.lane.can_dispatch(self.native_running, max_native_roots).then_some(cold.mode),
            self.slots,
            &self.cold_running_by_mode,
            &self.cold_warmed,
            fast,
        )
    }

    fn next_dispatchable(&self, max_native_roots: usize) -> Option<(ScriptLane, bool, Name)> {
        next_dispatchable_from(&self.waiting, self.native_running, max_native_roots)
    }

    /// True when every queued script task is an instantaneously-answered `Given` cell (zero
    /// `Script` or `MacroModule` tasks queued, waiting, or running). Finishing `Given` cells
    /// before admitting `Stage::Names` is worker-count invariant, keeps `Scripts` at 0 crate
    /// records read when no script runs, and lets `Names` run at full width once it is known
    /// whether any `Script` woke up.
    fn only_given(&self) -> bool {
        !self.order.is_empty() && self.order.values().all(|task| task.planned.name.kind == Kind::Given)
    }

    pub(crate) fn is_finished(&self, name: Name) -> bool { self.answered.contains_key(&name) }

    pub(crate) fn waiter(&self) -> &'s blaze_core::wait::Parker { self.waiter }
    pub(crate) fn slots(&self) -> &'s PoolSlots { self.slots }

    pub(crate) fn has_completion(&self) -> bool { self.running.values().any(|run| run.finished.is_set()) }

    pub(crate) fn wait_running(&self, cx: &Cx) -> Result<(), CliError> {
        wait_finished(cx, self.clock, self.waiter, || self.running.values().all(|run| run.finished.is_set()),
            "all submitted Scripts workers to return", self.running.len())
    }

    pub(crate) fn drain(&mut self, cx: &Cx) -> Result<(), CliError> {
        self.lookups.clear();
        self.cold_waiting.clear();
        let mut failure = None;
        while let Some((_, run)) = self.running.pop_first() {
            if let Err(error) = run.handle.join(cx) { crate::engine_names::keep_first(&mut failure, CliError::Pool(error)); }
            // Frame cells have no destructor. Drop an unconsumed worker result on error.
            drop(run.output.lock().take());
            if !self.slots.release_n(run.reserved_slots) {
                crate::engine_names::keep_first(&mut failure, CliError::Text { what: "invalid Scripts reservation during drain" });
            }
            if let Some(mode) = run.cold_mode {
                self.cold_running_by_mode[mode.index()] =
                    self.cold_running_by_mode[mode.index()].saturating_sub(1);
            }
        }
        while let Some(handle) = self.joined_later.pop() {
            if let Err(error) = handle.join(cx) { crate::engine_names::keep_first(&mut failure, CliError::Pool(error)); }
        }
        match failure {
            Some(error) => Err(error),
            None => Ok(()),
        }
    }

    pub(crate) fn first(&self) -> Option<EngineTask> {
        self.order.first_key_value().map(|(_, task)| *task)
    }

    pub(crate) fn first_ready(&self) -> Option<EngineTask> {
        self.order
            .iter()
            .find(|((_, name), _)| self.is_finished(*name))
            .map(|(_, task)| *task)
    }

    pub(crate) fn next_ready_in_phase(&self, phase: blaze_engine::Phase) -> Option<EngineTask> {
        self.order
            .iter()
            .find(|((_, name), task)| task.planned.phase == phase && self.is_finished(*name))
            .map(|(_, task)| *task)
    }

    pub(crate) fn active_scripts(&self) -> usize {
        self.waiting.len() + self.lookups.len() + self.cold_waiting.len() + self.running.len()
    }

    pub(crate) fn urgent(&self) -> bool {
        self.order.first_key_value().map_or(false, |((leaf, _), _)| !leaf)
    }

    pub(crate) fn urgent_ready(&self) -> bool {
        self.order.iter().any(|((leaf, name), _)| !*leaf && self.is_finished(*name))
    }

    #[cfg(test)]
    pub(crate) fn next_tick(&self) -> Option<u64> {
        self.calendar.first_key_value().map(|((tick, _), _)| *tick)
    }
}

impl<'f> Completed<'f> {
    fn answer(drive: blaze_drive::Task<'static>, did: Did<'f>) -> Result<Self, CliError> {
        let owed = !stands_on_reads(&did);
        let made = published(drive.name, did)?;
        Ok(Self { drive, made, owed, worker: None })
    }

    fn pooled(drive: blaze_drive::Task<'static>, pooled: crate::scripts::PooledScript, frame: &'f Frame) -> Result<Self, CliError> {
        let name = drive.name;
        let did = match pooled.did {
            Err(why) => Did::Failed(TaskFailure { name, why }),
            Ok(ran) => script_answer(name, ran, frame)?,
        };
        let produced = matches!(did, Did::Done(_));
        let hole = matches!(did, Did::Hole(..));
        let mut answer = Self::answer(drive, did)?;
        answer.worker = Some(WorkerResult { checkout: pooled.checkout, unkept: pooled.unkept, produced, hole });
        Ok(answer)
    }
}

fn script_answer(name: Name, ran: Ran, frame: &Frame) -> Result<Did<'_>, CliError> {
    match ran {
        Ran::NeedsModule => Err(CliError::Text { what: "a source refusal escaped native module admission" }),
        Ran::Made(record) | Ran::FastPath(record) => Ok(record.into_held(frame).map_or_else(|_| work::held_refused(name), Did::Done)),
        Ran::Failed { what, words, hole } => {
            let failure = TaskFailure { name, why: Why::Refused { what, rule: crate::scripts::RULE } };
            let said = core::str::from_utf8(&words).map_err(|_| CliError::Text { what: "a build script's failure words are not UTF-8" })?;
            let words = work::held_str(said, frame);
            Ok(if hole { Did::Hole(failure, words) } else { Did::FailedSaying(failure, words) })
        }
    }
}

/// The stage over one command's scripts and module lookups.
pub(crate) struct ScriptsStage<'f> {
    /// The command's scripts, opened by the first `Script` job (scripts.rs `Scripts::open`);
    /// dropped with the stage, which ends the native runner's jobserver.
    scripts: Option<Result<crate::scripts::Scripts<'f>, &'f str>>,
    /// The graph's proc-macro crates with their identities, listed once before dispatching
    /// proc-macro lookups so every lookup and native self-compile runs concurrently.
    macros: Option<std::sync::Arc<crate::macros::MacroCrates>>,
    /// Planned dependency-probe identities bound during `plan_dep_probe_tags`:
    /// - `planned_macro_probes` is keyed by exact `UnitId` for `macros::list` so duplicate
    ///   proc-macro subjects (distinct feature sets or host-feature sides) each validate against
    ///   their own unit's planned probe state rather than colliding by subject.
    /// - `planned_script_probes` is keyed by `MacroModule` subject for build scripts.
    planned_macro_probes: GuardedVec<'f, (blaze_unit_graph::UnitId, PlannedProbe)>,
    identity_pack: Option<ContentId>,
    /// Sorted module subjects and exact releases whose complete packs passed at planning.
    verified_packs: Vec<(ContentId, &'static str, &'static str), &'f Frame>,
    planned_script_probes: GuardedVec<'f, (ContentId, PlannedProbe)>,
    /// Each planned task's reads, by name, sorted: what its plan hands it.
    reads: Vec<(Name, Vec<Name, &'f Frame>), &'f Frame>,
    runs: Vec<RunPlan<'f>, &'f Frame>,
    /// Results received ahead of their turn to be filed by the driver.
    completed: BTreeMap<Name, Completed<'f>, &'f Frame>,
    previous: BTreeMap<Name, Previous<'f>, &'f Frame>,
    /// Each record entered or handed so far (the graph, then this stage's), by name: its key and
    /// out, `None` when it failed.
    made: Vec<(Name, Option<(Key, ContentId)>), &'f Frame>,
    /// Each task's result, in the order entered.
    pub(crate) results: GuardedVec<'f, Published<'f>>,
    /// Each planned `Given` cell of a build script's read, by name, sorted, with today's answer
    /// from the sweep's row (engine_script_reads.rs `plan`).
    given: Vec<(Name, ContentId, crate::engine_script_reads::ReadKind), &'f Frame>,
    /// Each newly observed `Given` cell made inline by a script in this request, by name, sorted,
    /// with the answer first merged: a later script observing a different answer for the same cell
    /// is reported as `CliError::Changed` instead of colliding in `engine.rs` `merge` (rule 21).
    made_given: BTreeMap<Name, ContentId, &'f Frame>,
    /// Each read of the checkout a run of this request made, with the script that read it: the
    /// leaf rows the answer keeps, and the `Given` records of reads no plan holds.
    fresh: Vec<(Name, crate::engine_script_reads::CheckoutRead), &'f Frame>,
    /// The kinds' tools, from [`ScriptsStage::plan`]: a `Given` record's key.
    tools: Option<Tools>,
    /// The bug a test plants in the runs' read lists (engine_script_reads.rs `ReadsPlant`).
    pub(crate) plant: crate::engine_script_reads::ReadsPlant,
    /// The request planned the reads' `Given` cells ([`ScriptsStage::plan_reads`]): only then are
    /// a member's reads kept as cells.
    reads_planned: bool,
    pub(crate) status_view: Option<crate::engine_script_reads::StatusView>,
    /// A test's runner in place of each `Script` task's job and run ([`ScriptRunner`]).
    #[cfg(test)]
    runner: Option<&'static dyn ScriptRunner>,
    #[cfg(test)]
    tick: u64,
    /// Runs this request whose record was kept with their reads as cells.
    kept_runs: u32,
    /// Runs this request that were holes, and the first one's words (its package, why).
    holes: (u32, Option<std::string::String>),
    /// Runs this request whose record is right for this command only (scripts.rs
    /// `PooledScript::unkept`), each with why, in the order run: used, owed, said once each.
    unkept: Vec<(Name, UnitId, &'f str, &'f str, Side, crate::engine_script_reads::NoCell), &'f Frame>,
    /// Scripts run this request that had a stored row ([`Previous`]): entered again.
    reran: u32,
    /// Of those, each whose record came out the bytes its stored row held, with what woke it.
    identical: Vec<IdenticalRun, &'f Frame>,
}

/// The note of a run whose outputs this command used and did not keep (rule 19: what, why).
pub(crate) struct UnkeptWords<'n>(pub(crate) Name, pub(crate) &'n crate::engine_script_reads::NoCell);

impl core::fmt::Display for UnkeptWords<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{}: its outputs are used by this command and not kept, and it runs again next command: {} (engine_scripts.rs `run_phase`)", self.0, self.1)
    }
}

/// What runs a `Script` task in a test: in place of its job (which opens the wasm runtime and
/// the real checkout) and its run, on the same workers as a production job. The production stage has no runner
/// and no such field; a test sets one for its thread with [`with_runner`].
#[cfg(test)]
pub(crate) type KeptReads = (crate::engine_script_reads::ReadsPlant, Option<crate::engine_script_reads::StatusView>);

#[cfg(test)]
pub(crate) trait ScriptRunner: Sync {
    /// The run of `name` over the checkout `root`; `kept`: its reads are cells, with the plant
    /// (`None`: they are a hole, as on the old path).
    fn run(&self, cx: &Cx, root: &bstd::fs::Dir<bstd::fs::ReadWrite>, name: Name, kept: Option<KeptReads>, producers: &[(Input, &[u8])]) -> crate::scripts::PooledScript;

    fn checkout_tree(&self) -> Option<blaze_proc_macro::script_sandbox::Tree> { None }

    fn clock(&self) -> Option<&dyn ScriptClock> { None }

    /// The bug planted in the sweep's keep of the status answers (engine_script_reads.rs).
    fn coverage_plant(&self) -> crate::engine_script_reads::CoveragePlant { crate::engine_script_reads::CoveragePlant::None }
}

#[cfg(test)]
pub(crate) fn runner_coverage_plant() -> crate::engine_script_reads::CoveragePlant {
    RUNNER.with(|cell| cell.get().map_or(crate::engine_script_reads::CoveragePlant::None, |runner| runner.coverage_plant()))
}

/// A simulated worker holds its slot and result until its finish tick. Admission, producer
/// handoff and publication use the real driver. Ties are broken by the run's plan index.
#[cfg(test)]
pub(crate) trait ScriptClock {
    fn now(&self) -> u64 { 0 }
    fn start(&self, name: Name, tick: u64) -> u64;
    fn end(&self, name: Name, tick: u64);
    fn omit_links_edge(&self, _producer: Name, _reader: Name) -> bool { false }
    fn names_admitted(&self, _name: Name, _krate: &str) -> u64 { 0 }
    fn names_entered(&self, _name: Name, _krate: &str) {}
    fn names_finished(&self, _name: Name, _tick: u64) {}
    fn global_names_barrier(&self) -> bool { false }
    fn drop_names_producer(&self) -> bool { false }
    fn simulate_macro_modules(&self) -> bool { false }
}

#[cfg(test)]
std::thread_local! {
    static RUNNER: core::cell::Cell<Option<&'static dyn ScriptRunner>> = const { core::cell::Cell::new(None) };
}

#[cfg(test)]
pub(crate) fn runner_tree() -> Option<blaze_proc_macro::script_sandbox::Tree> {
    RUNNER.with(|cell| cell.get().and_then(|runner| runner.checkout_tree()))
}

#[cfg(test)]
pub(crate) fn runner_clock() -> Option<&'static dyn ScriptClock> {
    RUNNER.with(|cell| cell.get().and_then(|runner| runner.clock()))
}

/// `work` with `runner` in place of every `Script` task's run of the stages made on this thread.
#[cfg(test)]
pub(crate) fn with_runner<R>(runner: &'static dyn ScriptRunner, work: impl FnOnce() -> R) -> R {
    struct Restore(Option<&'static dyn ScriptRunner>);
    impl Drop for Restore {
        fn drop(&mut self) {
            RUNNER.with(|cell| cell.set(self.0));
        }
    }
    let _restore = Restore(RUNNER.with(|cell| cell.replace(Some(runner))));
    work()
}

/// Planned dependency-probe state frozen for one `MacroModule` task during planning, so lookup
/// and on-miss compilation bind strictly to the planned digest (or report the planned refusal)
/// instead of silently filing a drifted live result under the planned task key (Rule 21).
pub(crate) enum PlannedProbe {
    Digest(crate::native_module_compile::Hex64),
    Failed(crate::scripts::ProbeSetupError),
}

impl PlannedProbe {
    pub(crate) fn source_hex(&self) -> crate::native_module_compile::Hex64 {
        match self {
            PlannedProbe::Digest(hex) => *hex,
            PlannedProbe::Failed(err) => crate::native_module_compile::probe_error_hex(err.kind),
        }
    }
}

/// Sorted `(subject, PlannedProbe)` and per-unit `(UnitId, PlannedProbe)` tables emitted by
/// [`plan_dep_probe_tags`].
pub(crate) struct PlannedDepProbes<'f> {
    /// Subject whose complete identity-macro pack was authenticated for this graph.
    identity_pack: Option<ContentId>,
    /// Per-subject aggregated probe tags for `MacroModule` task keying & ready-wake validation.
    pub(crate) proc_macros: GuardedVec<'f, (ContentId, PlannedProbe)>,
    /// Per-unit exact probe tags for `macros::list` (distinguishes duplicate proc-macro subjects
    /// with distinct feature sets or host-feature sides).
    proc_macro_units: GuardedVec<'f, (blaze_unit_graph::UnitId, PlannedProbe)>,
    pub(crate) script_modules: GuardedVec<'f, (ContentId, PlannedProbe)>,
}

impl<'f> PlannedDepProbes<'f> {
    pub(crate) fn empty(frame: &'f Frame) -> Self {
        let alloc = frame.arena().alloc();
        Self {
            proc_macros: GuardedVec::new_in(alloc),
            proc_macro_units: GuardedVec::new_in(alloc),
            identity_pack: None,
            script_modules: GuardedVec::new_in(alloc),
        }
    }

    /// Returns the verified 64-hex probe identity when this command planned at least one
    /// probe-dependent `MacroModule` with a live digest (excluding `PlannedProbe::Failed`),
    /// or `None` when no unit has a verified dependency-probe digest.
    pub(crate) fn digest(&self) -> Option<crate::native_module_compile::Hex64> {
        for (_, entry) in self.proc_macros.iter().chain(self.script_modules.iter()) {
            if let PlannedProbe::Digest(hex) = entry {
                return Some(*hex);
            }
        }
        None
    }

    /// Returns the 32-byte probe identity recorded as a `LeafKind::DepProbes` certificate leaf
    /// when this command planned at least one probe-dependent `MacroModule`, or `None` when no
    /// unit in the workspace has dependency build scripts (zero overhead on unrelated workspaces).
    pub(crate) fn leaf_id(&self) -> Option<ContentId> {
        if let Some(hex) = self.digest() {
            return Some(hex.to_content_id());
        }
        self.proc_macros
            .first()
            .or_else(|| self.script_modules.first())
            .map(|(_, entry)| entry.source_hex().to_content_id())
    }
}

struct ScopedModuleSets<'f> {
    scripts: &'f [Name],
    script_modules: &'f [ContentId],
    macro_modules: &'f [ContentId],
}

fn scoped_module_sets<'f>(
    world: &crate::names::Names<'_>,
    scoped: &crate::engine_check::ScopedUnits,
    frame: &'f Frame,
) -> ScopedModuleSets<'f> {
    let list = world.list();
    // Each run enters the work list once, even when several readers need its links.
    let runs = list.runs().count();
    let mut seen = blaze_own::BTreeSet::new_in(frame);
    let mut allowed_scripts = Vec::with_capacity_in(runs, frame);
    let mut script_modules = Vec::with_capacity_in(list.modules().count() + runs, frame);
    // The stored macro subjects are deduplicated. Distinct rows can share one.
    let macro_rows = (0..list.len()).filter(|&at| list.proc_macro(at)).count();
    let mut macro_modules = Vec::with_capacity_in(macro_rows, frame);
    for at in 0..list.len() {
        if !scoped.allows(at) {
            continue;
        }
        if list.proc_macro(at) {
            macro_modules.push(crate::macros::subject_of(list.package(at), list.version(at)));
        }
        if let Some(script) = world.script_of(at).filter(|script| seen.insert(*script)) {
            allowed_scripts.push(script);
        }
        if let Some(module) = world.script_module_of(at) {
            script_modules.push(module.subject);
        }
    }
    let mut next = 0;
    while let Some(&script) = allowed_scripts.get(next) {
        next += 1;
        if let Some(module) = world.script_module_for_run(script) {
            script_modules.push(module.subject);
        }
        if let Some(run) = world.script_run(script.subject) {
            for producer in run.producers() {
                let producer = Name::new(Kind::Script, ContentId(producer));
                if seen.insert(producer) {
                    allowed_scripts.push(producer);
                }
            }
        }
    }
    allowed_scripts.sort_unstable();
    script_modules.sort_unstable();
    script_modules.dedup();
    macro_modules.sort_unstable();
    macro_modules.dedup();
    ScopedModuleSets {
        scripts: allowed_scripts.into_bump_slice(),
        script_modules: script_modules.into_bump_slice(),
        macro_modules: macro_modules.into_bump_slice(),
    }
}

/// Classifies in-scope proc-macro and build-script units in `graph` against `scoped_sets`,
/// lazily computing `probes.dep_probe_identity_hex` ONLY when an in-scope unit has dependency
/// build scripts.
#[expect(clippy::too_many_arguments, reason = "pure dep-probe classification over the graph, elided and scoped modules, probes, and frame")]
fn classify_dep_probe_tags<'f>(
    cx: &Cx,
    graph: &blaze_unit_graph::UnitGraph<'_>,
    has_proc_macros: bool,
    elided_macros: &[ContentId],
    script_units: &[(ContentId, blaze_unit_graph::UnitId)],
    scoped_sets: Option<&ScopedModuleSets<'_>>,
    probes: crate::scripts::CommandProbes<'_>,
    frame: &'f Frame,
) -> PlannedDepProbes<'f> {
    let mut planned = PlannedDepProbes::empty(frame);
    let mut cached_probe: Option<Result<crate::native_module_compile::Hex64, crate::scripts::ProbeSetupError>> = None;
    let mut get_planned_probe = || -> PlannedProbe {
        let res = cached_probe.get_or_insert_with(|| probes.dep_probe_identity_hex(cx));
        match res {
            Ok(hex) => PlannedProbe::Digest(*hex),
            Err(err) => PlannedProbe::Failed(err.duplicate()),
        }
    };

    // 1. Proc-macro `MacroModule` units in `graph` (filtered to `scoped_sets`). Classify EVERY
    //    in-scope unit (even duplicate subjects on distinct feature sets / host-feature sides):
    //    - Record exact per-unit probe state in `proc_macro_units` for `macros::list`.
    //    - Aggregate per-subject probe state in `proc_macros` (errors win over `Digest`, never
    //      dropping a later duplicate's probe dependency or error).
    if has_proc_macros {
        let mut merge_subject = |subj: ContentId, entry: PlannedProbe| {
            if let Some((_, existing)) = planned.proc_macros.iter_mut().find(|(s, _)| *s == subj) {
                if matches!(entry, PlannedProbe::Failed(_)) && !matches!(existing, PlannedProbe::Failed(_)) {
                    *existing = entry;
                }
            } else {
                planned.proc_macros.push((subj, entry));
            }
        };
        for (idx, unit) in graph.units.iter().enumerate() {
            if !matches!(unit.kind, blaze_unit_graph::UnitKind::ProcMacro) {
                continue;
            }
            let subj = crate::macros::subject(unit);
            if elided_macros.binary_search(&subj).is_ok() {
                continue;
            }
            if scoped_sets.as_ref().map_or(false, |sets| sets.macro_modules.binary_search(&subj).is_err()) {
                continue;
            }
            let Ok(uid) = u32::try_from(idx) else { continue };
            let unit_id = blaze_unit_graph::UnitId(uid);
            match crate::native_module_compile::unit_has_dep_build_scripts(graph, unit_id, true, probes.shared()) {
                Ok(true) => {
                    let entry = get_planned_probe();
                    let unit_entry = match &entry {
                        PlannedProbe::Digest(hex) => PlannedProbe::Digest(*hex),
                        PlannedProbe::Failed(err) => PlannedProbe::Failed(err.duplicate()),
                    };
                    planned.proc_macro_units.push((unit_id, unit_entry));
                    merge_subject(subj, entry);
                }
                Ok(false) => {}
                Err(error) => {
                    planned.proc_macro_units.push((unit_id, PlannedProbe::Failed(error.duplicate())));
                    merge_subject(subj, PlannedProbe::Failed(error));
                }
            }
        }
    }

    // 2. Build-script `MacroModule` tasks (filtered to `scoped_sets`).
    for &(subject, script_unit) in script_units {
        if scoped_sets.as_ref().map_or(false, |sets| sets.script_modules.binary_search(&subject).is_err()) {
            continue;
        }
        match crate::native_module_compile::unit_has_dep_build_scripts(graph, script_unit, false, probes.shared()) {
            Ok(true) => planned.script_modules.push((subject, get_planned_probe())),
            Ok(false) => {}
            Err(error) => planned.script_modules.push((subject, PlannedProbe::Failed(error))),
        }
    }
    planned.proc_macros.sort_unstable_by_key(|(s, _)| *s);
    planned.proc_macro_units.sort_unstable_by_key(|(u, _)| *u);
    planned.script_modules.sort_unstable_by_key(|(s, _)| *s);
    planned
}

/// Whether an unscoped workspace has any proc-macro `MacroModule` task to classify for
/// dependency build-script probes: standalone proc-macro crates (e.g. `thiserror-impl`,
/// `serde_derive`) appear in `list.macros()` (`UnitKind::ProcMacro` in the unit graph) even when
/// no target-side crate row has `list.proc_macro(at) == true` (matching `engine_check.rs`).
/// `elided_macros` is sorted by subject.
pub(crate) fn has_unscoped_proc_macros(
    list: &blaze_world::crate_list::CrateList<'_>,
    elided_macros: &[ContentId],
) -> bool {
    list.macros().any(|subject| elided_macros.binary_search(&ContentId(subject)).is_err())
        || (0..list.len()).any(|at| {
            list.proc_macro(at)
                && elided_macros
                    .binary_search(&crate::macros::subject_of(list.package(at), list.version(at)))
                    .is_err()
        })
}

/// Computes deterministic dependency-probe tables for every proc-macro and build-script unit in
/// `scoped` (or the whole workspace when `scoped` is `None`) whose host-unit closure executes
/// dependency build scripts (shared between both `ready_preflight` and phase setup in
/// `engine_check.rs`, Rule 21):
/// - Workspaces (or scoped closures) with no build-script modules and no real proc-macro modules
///   return immediately with zero store reads, zero graph decodes, and zero probe I/O.
/// - Out-of-scope proc-macros and build scripts are skipped before dep-script classification, so
///   unrelated packages never trigger probe initialization or record `LeafKind::DepProbes`.
/// - Units whose closure has no dependency build scripts never call `dep_probe_identity_hex`.
/// - Refused stored graphs are propagated cleanly (never downgraded to empty probe tags, Rule 3).
#[expect(clippy::too_many_arguments, reason = "planning edge over the stored graph, scope, probes, and elision plan")]
pub(crate) fn plan_dep_probe_tags_at<'f>(
    cx: &Cx,
    world: &crate::names::Names<'_>,
    store: &mut dyn crate::store::Store<'_>,
    graph_key: blaze_drive::Key,
    scoped: Option<&crate::engine_check::ScopedUnits>,
    probes: crate::scripts::CommandProbes<'_>,
    skip_fixture: bool,
    elided_macros: &[ContentId],
    frame: &'f Frame,
) -> Result<PlannedDepProbes<'f>, CliError> {
    let planned = PlannedDepProbes::empty(frame);
    if skip_fixture {
        return Ok(planned);
    }
    let scoped_sets = scoped.map(|s| scoped_module_sets(world, s, frame));
    let has_proc_macros = match &scoped_sets {
        Some(sets) => sets.macro_modules.iter().any(|subject| elided_macros.binary_search(subject).is_err()),
        None => has_unscoped_proc_macros(world.list(), elided_macros),
    };
    let has_scripts = world.script_module_subjects().any(|s| {
        scoped_sets.as_ref().map_or(true, |sets| sets.script_modules.binary_search(&s).is_ok())
    });
    if !has_proc_macros && !has_scripts {
        return Ok(planned);
    }

    // Obtain `graph`: reuse the already-made world when present, else decode only the graph
    // section from the store (without making `NamesWorld` or opening toolchain shelves).
    // Propagate any `BackRefused` error cleanly instead of silently planning with empty probe tags.
    let decode_frame = if world.made().is_none() {
        Some(Frame::with_reserve(64 << 20, bstd::mem::Tag::Other).map_err(|_| CliError::Text {
            what: "failed to reserve frame for MacroModule dep-probe planning",
        })?)
    } else {
        None
    };
    let decode_erased = decode_frame.as_ref().map(blaze_own::Erased::new);
    let decoded = if let Some(erased) = &decode_erased {
        let alloc = erased.handle();
        match crate::engine_units::stored_graph_at(cx, store, graph_key)? {
            Ok((_view, sections)) => {
                let g = blaze_unit_graph::record::decode(sections.graph, alloc)
                    .map_err(|_| CliError::Text { what: "stored unit graph refused during MacroModule planning" })?;
                Some(g)
            }
            Err(why) => {
                return Err(EngineCheckError::NamesWorld(crate::names::WorldRefused {
                    needed_by: crate::names::NeededBy::ModuleLookup,
                    why: crate::names::WorldWhy::Back(why),
                })
                .into());
            }
        }
    } else {
        None
    };
    let graph = match (world.made(), &decoded) {
        (Some(made), _) => made.graph(),
        (None, Some(g)) => &g.graph,
        (None, None) => return Ok(planned),
    };

    let mut script_units: Vec<(ContentId, blaze_unit_graph::UnitId), &'f Frame> = Vec::new_in(frame);
    if has_scripts {
        let mut last = None;
        for subject in world.script_module_subjects() {
            if last == Some(subject) {
                continue;
            }
            last = Some(subject);
            if scoped_sets.as_ref().map_or(false, |sets| sets.script_modules.binary_search(&subject).is_err()) {
                continue;
            }
            let Some(module) = world.script_module(subject) else { continue };
            let Some(script_name) = world.script_of(module.crate_at) else { continue };
            let Some(run) = world.script_run(script_name.subject) else { continue };
            script_units.push((subject, blaze_unit_graph::UnitId(run.unit)));
        }
    }
    Ok(classify_dep_probe_tags(
        cx,
        graph,
        has_proc_macros,
        elided_macros,
        script_units.as_slice(),
        scoped_sets.as_ref(),
        probes,
        frame,
    ))
}

/// Phase-path wrapper over [`plan_dep_probe_tags_at`]: seals the proc-macro parts with their
/// elision decisions and probe tags before sibling preservation and script planning consume them.
#[expect(clippy::too_many_arguments, reason = "planning edge over the published graph, scope, probes, and elision plan")]
pub(crate) fn plan_dep_probe_tags<'f>(
    cx: &Cx,
    world: &crate::names::Names<'_>,
    store: &mut dyn crate::store::Store<'_>,
    graph_pub: &mut crate::engine_units::Published<'f>,
    tools: Tools,
    scoped: Option<&crate::engine_check::ScopedUnits>,
    probes: crate::scripts::CommandProbes<'_>,
    skip_fixture: bool,
    reflect_patches: blaze_proc_macro::hook::ComptimePatch,
    elided_macros: &[ContentId],
    frame: &'f Frame,
) -> Result<PlannedDepProbes<'f>, CliError> {
    let Ok(record) = &mut graph_pub.made else {
        return Ok(PlannedDepProbes::empty(frame));
    };
    let graph_key = tools.key(Name::unit_graph(), &graph_pub.source);
    let mut planned = plan_dep_probe_tags_at(cx, world, store, graph_key, scoped, probes, skip_fixture, elided_macros, frame)?;
    // The graph source binds the lock, overrides and unit shape. The local pack
    // can be absent or invalid under the same lock, so bind that fact separately
    // before the engine can restore a previous synthetic module.
    if cfg!(feature = "sandbox") && !skip_fixture && reflect_patches == blaze_proc_macro::hook::ComptimePatch::On {
        planned.identity_pack = world.made().and_then(|made| {
            let unit = made.graph().units.iter().find(|unit| {
                unit.kind == blaze_unit_graph::UnitKind::ProcMacro
                    && blaze_proc_macro::comptime_patch::total_macro_release(unit.name.as_str(), unit.version.as_str())
            })?;
            probes.audited_source_pack(unit, blaze_proc_macro::comptime_patch::IDENTITY_ARCHIVE)
                .then(|| crate::macros::subject(unit))
        });
    }
    for part in record.parts.iter_mut() {
        let (Kind::MacroModule, Locate::Source(base)) = (part.name.kind, part.locate) else {
            continue;
        };
        let subject = part.name.subject;
        let base = if planned.identity_pack == Some(subject) {
            ContentId::of("blaze-cli verified identity macro pack 1", &base.0)
        } else {
            base
        };
        let elided = elided_macros.binary_search(&subject).is_ok();
        let probe = planned.proc_macros.binary_search_by_key(&subject, |(s, _)| *s)
            .ok().and_then(|at| planned.proc_macros.get(at)).map(|row| &row.1);
        part.locate = Locate::Source(macro_module_task_source(base, reflect_patches, elided, probe));
    }
    Ok(planned)
}

fn macro_module_task_source(
    base: ContentId,
    reflect_patches: blaze_proc_macro::hook::ComptimePatch,
    elided: bool,
    probe: Option<&PlannedProbe>,
) -> ContentId {
    let source = crate::macros::part_source_with_elision(base, reflect_patches, elided);
    match probe {
        Some(probe) => crate::macros::part_source_with_dep_probes(source, probe.source_hex().as_str()),
        None => source,
    }
}

/// Checks on the ready-wake path whether any probe-dependent `MacroModule` task's stored row in
/// `stored` was recorded under a different dependency-probe tag than `planned`:
/// - Returns `Ok(None)` when every probe-dependent `MacroModule` task matches `planned` (so the
///   fast ready path may proceed).
/// - Returns `Ok(Some(name))` for the first `MacroModule` task whose stored source/payload
///   disagrees with `planned` (or is missing), so `ready_preflight` refuses ready wake with
///   `ReadyRefused::Kind { name }` and `Driver::Auto` routes to the phase path to re-key and
///   rerun that `MacroModule` cleanly.
///
/// A build-script module's key holds its lock-closure digest: `script_source(subject)` is its
/// closure-keyed source (the request's `Names::script_module_source` over `graph_source`; a
/// test's own). When no closure digests were kept this request (the ready setup does not walk
/// the lock, `ScriptClosure::NotKept`), that module's key cannot be recomputed here, so the wake
/// is refused by its name and the phase path re-keys it: a stated refusal, never a key compared
/// without its closure (rule 21).
pub(crate) fn ready_dep_probe_mismatch(
    cx: &Cx,
    script_source: impl Fn(ContentId) -> Result<ContentId, crate::names::ScriptClosure>,
    store: &mut dyn crate::store::Store<'_>,
    stored: &crate::engine_answer::Stored<'_>,
    graph_source: ContentId,
    reflect_patches: blaze_proc_macro::hook::ComptimePatch,
    planned: &PlannedDepProbes<'_>,
) -> Result<Option<Name>, CliError> {
    for (subject, _) in planned.script_modules.iter() {
        let name = crate::script_modules::name(*subject);
        let closure_source = match script_source(*subject) {
            Ok(source) => source,
            Err(crate::names::ScriptClosure::NotKept) => return Ok(Some(name)),
            Err(why) => return Err(crate::engine_check::EngineCheckError::ScriptClosure(why).into()),
        };
        let today_source = script_module_task_source(closure_source, *subject, planned.script_modules.as_slice());
        let header = stored.header(name).map_err(crate::engine_answer::page_error)?;
        if header.map_or(true, |h| h.facts.source != today_source) {
            return Ok(Some(name));
        }
    }
    let empty_files = crate::macro_files::empty_closure_digest();
    for (subject, entry) in planned.proc_macros.iter() {
        let name = Name::new(Kind::MacroModule, *subject);
        let Some(header) = stored.header(name).map_err(crate::engine_answer::page_error)? else {
            return Ok(Some(name));
        };
        let empty_base = crate::macros::part_source_with_files(graph_source, empty_files, *subject);
        let empty_expected = macro_module_task_source(empty_base, reflect_patches, false, Some(entry));
        if header.facts.source == empty_expected {
            continue;
        }
        // Workspace or `[patch.*]` path-dep proc-macros fold a non-empty `closure_digest` into
        // `header.facts.source`; check the stored `MacroModule` record's 64-byte probe payload
        // written by `macros::run` to verify exact probe-tag agreement without parsing `Cargo.lock`.
        if let (PlannedProbe::Digest(today_hex), false, Some(rec_key)) = (entry, header.facts.failed, header.record) {
            let Some(held) = store.get(cx, rec_key)? else { return Ok(Some(name)) };
            if matches!(blaze_drive::record::open(held.bytes), Ok(blaze_drive::record::Stored::Whole(view))
                if view.name == name && view.payload == today_hex.as_str().as_bytes())
            {
                continue;
            }
        }
        return Ok(Some(name));
    }
    Ok(None)
}

/// Resolves a build-script `MacroModule` task's source: `closure_source` is the lookup's
/// closure-keyed source (names.rs `Names::script_module_source`: graph, subject and lock-closure
/// digest), with any planned dependency-probe tag from `script_module_probes` (sorted by
/// `subject`) mixed in on top, so neither the closure nor the probes drop out of the key (rule 21).
pub(crate) fn script_module_task_source(
    closure_source: ContentId,
    subject: ContentId,
    script_module_probes: &[(ContentId, PlannedProbe)],
) -> ContentId {
    match script_module_probes.binary_search_by_key(&subject, |(s, _)| *s)
        .ok().and_then(|at| script_module_probes.get(at))
    {
        Some((_, probe)) => {
            let hex = probe.source_hex();
            crate::script_modules::part_source_with_dep_probes(closure_source, subject, hex.as_str())
        }
        // No dependency probe was planned for this module: the closure-keyed source is its whole key.
        None => closure_source,
    }
}

struct SpawnWorkerArgs<'s> {
    task: EngineTask,
    lane: ScriptLane,
    name: Name,
    job: ScriptWork<'s>,
    drive: blaze_drive::Task<'static>,
    reservation: Reservation,
}

impl<'f> ScriptsStage<'f> {
    pub(crate) fn in_plan(&self) -> bool { !self.runs.is_empty() }
    pub(crate) fn has_runner(&self) -> bool {
        #[cfg(test)]
        { self.runner.is_some() }
        #[cfg(not(test))]
        { false }
    }
    pub(crate) fn new(frame: &'f Frame) -> ScriptsStage<'f> {
        let alloc = frame.arena().alloc();
        ScriptsStage {
            scripts: None,
            macros: None,
            planned_macro_probes: GuardedVec::new_in(alloc),
            identity_pack: None,
            verified_packs: Vec::new_in(frame),
            planned_script_probes: GuardedVec::new_in(alloc),
            reads: Vec::new_in(frame),
            runs: Vec::new_in(frame),
            completed: BTreeMap::new_in(frame),
            previous: BTreeMap::new_in(frame),
            made: Vec::new_in(frame),
            results: GuardedVec::new_in(alloc),
            given: Vec::new_in(frame),
            made_given: BTreeMap::new_in(frame),
            fresh: Vec::new_in(frame),
            tools: None,
            plant: crate::engine_script_reads::ReadsPlant::None,
            reads_planned: false,
            status_view: None,
            #[cfg(test)]
            runner: RUNNER.with(|cell| cell.get()),
            #[cfg(test)]
            tick: 0,
            kept_runs: 0,
            holes: (0, None),
            unkept: Vec::new_in(frame),
            reran: 0,
            identical: Vec::new_in(frame),
        }
    }

    /// The `Given` cells planned this request whose answer moved since the stored answer read
    /// them: a cell `previous` read at another digest than today's.
    fn moved_givens(&self) -> u32 {
        let mut moved = 0u32;
        for (name, answer, _) in self.given.iter() {
            let was = self.previous.values().find_map(|row| row.reads.iter().find(|(cell, _)| cell.of == *name).map(|(_, digest)| *digest));
            if was.map_or(false, |was| was != *answer) {
                moved = moved.saturating_add(1);
            }
        }
        moved
    }

    /// What woke the script `name` (its stored row `previous`): the first `Given` cell it read
    /// whose answer is another today, with its kind.
    fn woke_by(&self, previous: &Previous<'_>) -> Option<(Name, crate::engine_script_reads::ReadKind)> {
        previous.reads.iter().filter(|(cell, _)| cell.of.kind == Kind::Given).find_map(|(cell, digest)| {
            let at = self.given.binary_search_by_key(&cell.of, |(name, _, _)| *name).ok()?;
            let &(name, answer, kind) = self.given.get(at)?;
            (answer != *digest).then_some((name, kind))
        })
    }

    /// Each run this request whose outputs it used and did not keep, with why: one note each
    /// (engine_check.rs prints them, [`UnkeptWords`]).
    pub(crate) fn unkept(&self) -> impl Iterator<Item = (Name, &crate::engine_script_reads::NoCell)> + '_ {
        self.unkept.iter().map(|(name, _, _, _, _, why)| (*name, why))
    }

    /// The profile's line of the scripts' reads of the checkout: the cells this request planned
    /// or made, by kind; the runs kept; the holes, and the first one's words.
    pub(crate) fn profile(&self, text: &mut blaze_own::String<&Frame>) {
        let mut cells = blaze_own::BTreeMap::new_in(*text.allocator());
        for (name, _, kind) in self.given.iter() {
            cells.insert(*name, *kind);
        }
        for (_, read) in self.fresh.iter() {
            cells.insert(read.name(), read.kind);
        }
        let count = |kind: ReadKind| cells.values().filter(|one| **one == kind).count();
        let (files, listings, stats, gits) = (count(ReadKind::File), count(ReadKind::Listing), count(ReadKind::Stat), count(ReadKind::Git));
        let _ = write!(text, "  Scripts: script reads: {} cells ({files} files, {listings} listings, {stats} stats, {gits} git facts); kept {} runs; unkept {}; holes {}", cells.len(), self.kept_runs, self.unkept.len(), self.holes.0);
        let _ = match &self.holes.1 {
            Some(first) => writeln!(text, " (first: {first})"),
            None => writeln!(text),
        };
        for (_, unit, package, version, side, why) in &self.unkept {
            let (variant, subject) = why.first_rejected();
            blaze_own::text::format_into(text, core::format_args!("  Scripts: unkept package={package} {version} unit={} side={side:?} subject={subject:?} NoCell={variant}\n", unit.0));
        }
        // The floor for an edit that moves no read of a script: 0 cells moved, 0 entered. A cell
        // that moved and woke a script that made the same bytes is named, with its path as the
        // run read it, so a coarse or over-wide read is seen by name (rule 77).
        let _ = writeln!(
            text,
            "  Scripts: given cells moved {}; scripts entered again {}; identical again {} (floor: 0, 0, 0 for an edit no script read); shared setups opened {} (floor: 0 when no script runs)",
            self.moved_givens(),
            self.reran,
            self.identical.len(),
            match &self.scripts {
                Some(Ok(scripts)) => scripts.setups_opened(),
                Some(Err(_)) | None => 0,
            },
        );
        for run in self.identical.iter() {
            match run.woke {
                Some((cell, kind)) => {
                    let path = self.fresh.iter().find(|(by, read)| *by == run.script && read.name() == cell).map(|(_, read)| read.path.as_str());
                    let _ = writeln!(text, "  Scripts: identical again {} woken by {cell} ({kind:?} {path:?})", run.script);
                }
                None => {
                    let _ = writeln!(text, "  Scripts: identical again {} woken by an input record, no Given cell moved", run.script);
                }
            }
        }
    }

    /// The `Given` tasks of the build scripts' reads of the checkout, one a script-read row of
    /// today's leaf rows (engine_check.rs hook H1: `planned.extend(scripts.plan_reads(&followed.now, alloc))`).
    pub(crate) fn plan_reads<'h>(&mut self, rows: &crate::sweep::Rows<'_>, alloc: SharedAlloc<'h>) -> SVec<'h, Planned> {
        self.reads_planned = true;
        let reads = crate::engine_script_reads::plan(rows, alloc);
        let mut planned = SVec::with_capacity_in(reads.len(), alloc);
        for (one, answer, kind) in reads.iter() {
            self.given.push((one.name, *answer, *kind));
            planned.push(*one);
        }
        self.given.sort_unstable_by_key(|(name, _, _)| *name);
        self.given.dedup_by_key(|(name, _, _)| *name);
        planned
    }

    /// Onto `out`, the leaf rows of the checkout reads the answer still reads: the build
    /// scripts', then `more` (the bodies' computed data includes, engine_bodies.rs
    /// `BodiesStage::data_files`), one leaf a cell; `reads(name)` says whether a row of the
    /// final answer reads the cell `name` (engine_check.rs hook H2, before the answer's rows are
    /// saved).
    #[expect(clippy::too_many_arguments, reason = "the tail's script-row merger takes its inputs by name")]
    pub(crate) fn script_rows<'r>(
        &'r self,
        followed: Option<&crate::sweep::Rows<'_>>,
        more: impl Iterator<Item = (crate::engine_script_reads::ReadKind, &'r str, ContentId)>,
        followed_all_kept: bool,
        reads: impl Fn(Name, bool) -> bool,
        is_direct: impl Fn(crate::engine_script_reads::ReadKind, &str) -> bool,
        stamp_of: impl Fn(crate::engine_script_reads::ReadKind, &str, ContentId) -> Option<crate::sweep::Stamp>,
        out: &mut crate::sweep::Rows<'_>,
    ) {
        let fresh = self.fresh.iter().map(|(_, read)| (read.kind, read.path.as_str(), read.answer));
        crate::engine_script_reads::keep_rows_with(followed, fresh, more, followed_all_kept, reads, is_direct, stamp_of, out);
    }

    /// The result of `name`, if this stage entered it.
    pub(crate) fn result(&self, name: Name) -> Option<&Published<'f>> {
        self.results.iter().find(|one| one.name == name)
    }

    /// Every producer whose pending entry could still change this script candidate. Given
    /// reads are known from the previous run. The engine looks up only these named tasks.
    pub(crate) fn producers(&self, name: Name) -> impl Iterator<Item = Name> + '_ {
        let planned = self.reads.binary_search_by_key(&name, |(name, _)| *name).ok()
            .and_then(|at| self.reads.get(at)).into_iter().flat_map(|row| row.1.iter().copied());
        let checkout = self.previous.get(&name).into_iter().flat_map(|row| row.reads.iter())
            .filter(|(cell, _)| cell.of.kind == Kind::Given).map(|(cell, _)| cell.of);
        planned.chain(checkout)
    }

    pub(crate) fn producers_ready(&self, name: Name, unsettled: &dyn Fn(Name) -> bool, scratch: &mut ScriptReady<'_>) -> bool {
        let generation = scratch.generation;
        scratch.stack.push((name, false));
        while let Some((at, expanded)) = scratch.stack.pop() {
            if scratch.visited.get(&at).map_or(false, |(stamp, _)| *stamp == generation) {
                continue;
            }
            if expanded {
                let ready = self.producers(at).all(|dep| !unsettled(dep)
                    && scratch.visited.get(&dep).is_some_and(|&(stamp, ready)| stamp == generation && ready));
                scratch.visited.insert(at, (generation, ready));
            } else {
                scratch.stack.push((at, true));
                scratch.stack.extend(self.producers(at).map(|dep| (dep, false)));
            }
        }
        scratch.visited.get(&name).is_some_and(|&(stamp, ready)| stamp == generation && ready)
    }

    /// The stage's tasks: the lookups in wave 0, each run after its `links` producers. Nothing
    /// when the graph was not made (no lock, or its task failed): no crate then has names.
    /// When `scoped` is `Some`, only the build scripts (and their transitive `links` producers),
    /// build-script modules, and proc-macro modules needed by crates in `scoped` are planned.
    pub(crate) fn plan<'h>(
        &mut self,
        names: &NamesStage<'_>,
        discovered: &Discovered<'_>,
        tools: Tools,
        env: &FetchEnv<'_>,
        script_parts: &[(Name, ContentId)],
        scoped: Option<&crate::engine_check::ScopedUnits>,
        planned_dep_probes: PlannedDepProbes<'f>,
        alloc: SharedAlloc<'h>,
        frame: &'f Frame,
    ) -> Result<SVec<'h, Planned>, CliError> {
        let mut planned = SVec::new_in(alloc);
        self.tools = Some(tools);
        self.planned_macro_probes = planned_dep_probes.proc_macro_units;
        self.identity_pack = planned_dep_probes.identity_pack;
        self.planned_script_probes = planned_dep_probes.script_modules;
        let (Some(names), Some(graph)) = (names.names.as_ref(), discovered.get(Name::unit_graph())) else { return Ok(planned) };
        let Ok(record) = &graph.made else { return Ok(planned) };
        let unit_graph = Name::unit_graph();
        self.mark(unit_graph, Some((tools.key(unit_graph, &graph.source), record.out)));
        let reads_only = |names: &[Name]| -> Vec<Name, &'f Frame> {
            let mut reads = Vec::with_capacity_in(names.len(), frame);
            reads.extend_from_slice(names);
            reads
        };
        let scoped_sets = scoped.map(|scoped| scoped_module_sets(names, scoped, frame));
        // Wave 0: the proc-macro crates' lookups (they read the graph) and the build scripts'
        // (they read nothing: their source holds the module store's listing).
        for part in record.parts.iter() {
            if let (Kind::MacroModule, Locate::Source(source)) = (part.name.kind, part.locate) {
                if scoped_sets.as_ref().map_or(false, |sets| sets.macro_modules.binary_search(&part.name.subject).is_err()) {
                    continue;
                }
                planned.push(Planned { name: part.name, phase: Phase::new(Stage::Scripts, 0), source, file: part.name });
                self.reads.push((part.name, reads_only(&[unit_graph])));
            }
        }
        for (subject, package, version) in names.script_module_packages() {
            if scoped_sets.as_ref().map_or(false, |sets| sets.script_modules.binary_search(&subject).is_err()) {
                continue;
            }
            let name = crate::script_modules::name(subject);
            let closure_source = names.script_module_source(graph.source, subject).map_err(EngineCheckError::ScriptClosure)?;
            // A changed local record can retain the same lock checksum. Bind
            // the verification result before restoring the module, and keep
            // the proof for both admission and every run of this module.
            let closure_source = if build_scripts::requires_archive(package) {
                let verified = build_scripts::audited_archive(package, version).map_or(false, |checksum| {
                    crate::scripts::audited_source_pack(env, package, version, checksum)
                        && (package != "encoding_rs"
                            || crate::scripts::audited_source_pack(env, "rustversion", "1.0.23", RUSTVERSION_ARCHIVE))
                });
                if verified {
                    self.verified_packs.push((subject, package, version));
                }
                let mut key = blaze_ids::Hasher::new("blaze-cli script package verification 1");
                key.id(&closure_source).update(&[u8::from(verified)]);
                key.finish()
            } else {
                closure_source
            };
            let source = script_module_task_source(
                closure_source,
                subject,
                self.planned_script_probes.as_slice(),
            );
            planned.push(Planned { name, phase: Phase::new(Stage::Scripts, 0), source, file: name });
            self.reads.push((name, reads_only(&[])));
        }
        // The runs: each one's unit, side, package and the `Script` runs its `links` closure
        // reads, from the crate list's runs table (names.rs `NamesWorld::script_runs` and its
        // `ListFacts` wrote it from the graph): the runs the world's crates read, never every
        // unit of the graph on both sides, and no graph decoded to plan them.
        for &(name, source) in script_parts {
            if scoped_sets.as_ref().map_or(false, |sets| sets.scripts.binary_search(&name).is_err()) {
                continue;
            }
            let mut reads = reads_only(&[unit_graph]);
            if let Some(run) = names.script_run(name.subject) {
                // Its module's lookup: the one its reading crate names (scripts.rs `job`).
                if let Some(module) = names.script_module_for_run(name) {
                    reads.push(crate::script_modules::name(module.subject));
                }
                for producer in run.producers() {
                    let producer = Name::new(Kind::Script, ContentId(producer));
                    #[cfg(test)]
                    if self.runner.and_then(|runner| runner.clock()).is_some_and(|clock| clock.omit_links_edge(producer, name)) {
                        continue;
                    }
                    reads.push(producer);
                }
            }
            // A run the graph does not name is the job's own refusal, said when it is entered.
            reads.sort_unstable();
            reads.dedup();
            self.reads.push((name, reads));
            planned.push(Planned { name, phase: Phase::new(Stage::Scripts, 1), source, file: name });
        }
        planned.sort_unstable_by_key(|one| one.name);
        planned.dedup_by_key(|one| one.name);
        self.reads.sort_unstable_by_key(|(name, _)| *name);
        self.reads.dedup_by_key(|(name, _)| *name);
        let mut native = Vec::new_in(frame);
        native.extend(names.script_keys().filter_map(|(subject, _, placement)|
            (placement == crate::scripts::RanAs::Native).then_some(subject)));
        native.sort_unstable();
        native.dedup();
        for &one in &planned {
            let script = if one.name.kind == Kind::Script {
                names.script_run(one.name.subject).map(|run| (UnitId(run.unit), run.name, run.version, run.side))
            } else {
                None
            };
            let is_native = one.name.kind == Kind::Script && native.binary_search(&one.name.subject).is_ok();
            self.runs.push(RunPlan { task: EngineTask { planned: one, key: tools.key(one.name, &one.source) }, script, native: is_native, inputs: 0, readers: Vec::new_in(frame) });
        }
        // Every run waits for its own lookup and the scripts whose bytes it receives.
        // The unit graph has already been committed by the Units stage.
        let missing_run = || CliError::Text { what: "build script reads and run plan disagree" };
        for (reader, (name, reads)) in self.reads.iter().enumerate() {
            if self.runs.get(reader).map(|run| run.task.planned.name) != Some(*name) {
                return Err(missing_run());
            }
            for producer in reads {
                if *producer == unit_graph {
                    continue;
                }
                let at = self.runs.binary_search_by_key(producer, |run| run.task.planned.name)
                    .map_err(|_| EngineCheckError::Unseen { task: *name, read: *producer })?;
                self.runs.get_mut(at).ok_or_else(missing_run)?.readers.push(reader);
                self.runs.get_mut(reader).ok_or_else(missing_run)?.inputs += 1;
            }
        }
        let mut ready = Ready::new(&self.runs, frame);
        while let Some(at) = ready.queue.pop() {
            let run = self.runs.get(at).ok_or_else(missing_run)?;
            let task = run.task.planned;
            *planned.get_mut(at).ok_or_else(missing_run)? = task;
            ready.finish(&run.readers)?;
            for i in 0..run.readers.len() {
                let reader = *self.runs.get(at).and_then(|run| run.readers.get(i)).ok_or_else(missing_run)?;
                let depth = task.phase.wave.checked_add(1).ok_or_else(|| CliError::Text { what: "build script links depth exceeds the engine wave limit (engine_scripts.rs)" })?;
                let wave = &mut self.runs.get_mut(reader).ok_or_else(missing_run)?.task.planned.phase.wave;
                *wave = (*wave).max(depth);
            }
        }
        if let Some(stuck) = ready.left.iter().position(|left| *left != 0) {
            return Err(EngineCheckError::Cycle { krate: self.runs.get(stuck).ok_or_else(missing_run)?.task.planned.name }.into());
        }
        Ok(planned)
    }

    /// Restore the producer reads the previous script run observed. A checkout cell
    /// still pending in this request can change the script even if the stored key stands.
    pub(crate) fn restore(&mut self, name: Name, made: Option<(Key, ContentId)>, row: &blaze_engine::Row<'_>, _owed: bool, frame: &'f Frame) {
        self.mark(name, made);
        if name.kind == Kind::Script {
            self.previous.insert(name, Previous { reads: frame.alloc_slice_copy(&row.reads), out: row.out });
        }
    }

    fn output(&self, name: Name) -> Option<Option<(Key, ContentId)>> {
        self.made.binary_search_by_key(&name, |(name, _)| *name).ok().and_then(|at| self.made.get(at)).map(|row| row.1)
    }

    fn drive(&self, task: &EngineTask, heap: blaze_own::Alloc<'static>) -> Result<blaze_drive::Task<'static>, CliError> {
        let name = task.planned.name;
        let at = self.reads.binary_search_by_key(&name, |(name, _)| *name).map_err(|_| EngineCheckError::MissingEntry { task: name, table: Table::ScriptReads, key: name })?;
        let mut inputs = Vec::new_in(heap);
        let mut failed = Vec::new_in(heap);
        for &read in &self.reads.get(at).ok_or_else(|| EngineCheckError::MissingEntry { task: name, table: Table::ScriptReads, key: name })?.1 {
            match self.output(read).ok_or_else(|| EngineCheckError::Unseen { task: name, read })? {
                Some((key, out)) => inputs.push(Input { name: read, at: key, out }),
                None => failed.push(read),
            }
        }
        Ok(drive_task(name, task.key, task.planned.source, inputs, failed, heap))
    }

    /// A restored synthetic module may now require a binary. Use the same
    /// dependency graph, live probe checks and identity as a fresh lookup.
    fn native_wanted<'j>(
        cx: &Cx, handles: &Handles<'_, '_>, name: Name, graph: &blaze_unit_graph::UnitGraph<'_>,
        module: &crate::script_modules::ScriptModule<'_>, script: UnitId,
        planned_entry: Option<&PlannedProbe>, jobs: &'j Frame, frame: &'f Frame,
    ) -> Result<crate::script_modules::Wanted<'j>, Did<'f>> {
        let (deps, expected_probes) = match (
            crate::native_module_compile::unit_has_dep_build_scripts(graph, script, false, handles.env.heap.shared()),
            planned_entry,
        ) {
            (_, Some(PlannedProbe::Failed(error))) => {
                let failed = TaskFailure { name, why: Why::Refused { what: "the build-script dependency probe pins could not be opened", rule: crate::script_modules::RULE } };
                let words = blaze_own::text::format(frame, core::format_args!("the build script of {} {}: {error}", module.package, module.version));
                return Err(Did::Hole(failed, work::held_str(words.as_str(), frame)));
            }
            (Ok(true), Some(PlannedProbe::Digest(planned_hex))) => match handles.probes.dep_probe_identity_hex(cx) {
                Ok(live_hex) if live_hex == *planned_hex => (
                    Some(crate::native_module_compile::fold_dep_probes_opt(module.deps, planned_hex.as_str(), jobs)),
                    Some(*planned_hex),
                ),
                Ok(live_hex) => {
                    let failed = TaskFailure { name, why: Why::Refused { what: "the live C-probe or derived-fact pin identity drifted after planning", rule: crate::script_modules::RULE } };
                    let words = blaze_own::text::format(
                        frame,
                        core::format_args!(
                            "the build script of {} {}: live probe identity drifted after planning (planned {}, now {}); refusing to file under planned task key",
                            module.package,
                            module.version,
                            planned_hex.as_str(),
                            live_hex.as_str()
                        ),
                    );
                    return Err(Did::Hole(failed, work::held_str(words.as_str(), frame)));
                }
                Err(error) => {
                    let failed = TaskFailure { name, why: Why::Refused { what: "the build-script dependency probe pins could not be opened", rule: crate::script_modules::RULE } };
                    let words = blaze_own::text::format(frame, core::format_args!("the build script of {} {}: {error}", module.package, module.version));
                    return Err(Did::Hole(failed, work::held_str(words.as_str(), frame)));
                }
            },
            (Ok(true), None) => {
                let failed = TaskFailure { name, why: Why::Refused { what: "the build-script dependency probe identity was not planned", rule: crate::script_modules::RULE } };
                let words = blaze_own::text::format(
                    frame,
                    core::format_args!(
                        "the build script of {} {}: dependency build scripts found at lookup without a planned probe identity",
                        module.package,
                        module.version
                    ),
                );
                return Err(Did::Hole(failed, work::held_str(words.as_str(), frame)));
            }
            (Ok(false), Some(PlannedProbe::Digest(_))) => {
                let failed = TaskFailure { name, why: Why::Refused { what: "the build-script dependency probe identity drifted after planning", rule: crate::script_modules::RULE } };
                let words = blaze_own::text::format(
                    frame,
                    core::format_args!(
                        "the build script of {} {}: planned with dependency-probe identity but has no dependency build scripts at lookup",
                        module.package,
                        module.version
                    ),
                );
                return Err(Did::Hole(failed, work::held_str(words.as_str(), frame)));
            }
            (Ok(false), None) => (module.deps, None),
            (Err(error), _) => {
                let failed = TaskFailure { name, why: Why::Refused { what: "the build-script dependency graph lookup failed", rule: crate::script_modules::RULE } };
                let words = blaze_own::text::format(frame, core::format_args!("the build script of {} {}: {error}", module.package, module.version));
                return Err(Did::Hole(failed, work::held_str(words.as_str(), frame)));
            }
        };
        let mut wanted = module.wanted(deps, expected_probes, jobs);
        wanted.script_unit = script;
        Ok(wanted)
    }

    /// Make the immutable worker input from the producer records the driver filed.
    fn prepare_run<'j>(
        &mut self, cx: &Cx, store: &mut dyn crate::store::Store<'_>, handles: &Handles<'j, 'f>,
        names: &mut NamesStage<'f>, task: EngineTask, frame: &'f Frame, jobs: &'j Frame,
    ) -> Result<Dispatch<'f, 'j>, CliError>
    where
        'f: 'j,
    {
        let name = task.planned.name;
        let drive = self.drive(&task, handles.env.heap.alloc())?;
        if let Some(&on) = drive.failed.first() {
            return Ok(Dispatch::Answered(Completed::answer(drive, Did::Failed(TaskFailure { name, why: Why::Waited { on } }))?));
        }
        #[cfg(test)]
        if let Some(runner) = self.runner {
            let mut given = Vec::new_in(jobs);
            for input in drive.inputs.iter().filter(|input| input.name.kind == Kind::Script) {
                let payload: &'j [u8] = jobs.alloc(work::payload(cx, store, input, jobs)?).payload();
                given.push((*input, payload));
            }
            return Ok(Dispatch::Run(ScriptWork::Double(runner, name, self.reads_planned.then_some((self.plant, self.status_view)), given.into_bump_slice()), drive));
        }
        if drive.inputs.iter().any(|input| {
            input.name.kind == Kind::MacroModule && input.out == patched_script_module(input.name.subject)
        }) {
            let Some(world) = names.names.as_ref() else {
                return Err(CliError::Text {
                    what: "the names world of a patched build script is missing",
                });
            };
            let Some(run) = world.script_run(name.subject) else {
                return Err(CliError::Text {
                    what: "the run row of a patched build script is missing",
                });
            };
            let made = world.made_or_make(cx, handles.root, store, handles.env, crate::names::NeededBy::ScriptJob)?
                .map_err(EngineCheckError::NamesWorld)?;
            let erased = blaze_own::Erased::new(jobs);
            let alloc = erased.handle();
            if let Some(PatchedScript { env, output: patched }) =
                try_patched_build_script(handles, world, made, run, self.verified_packs.as_slice(), alloc)
            {
                let Some(out_dir) = env.get("OUT_DIR") else {
                    return Err(CliError::Text {
                        what: "the environment of a patched build script is missing OUT_DIR",
                    });
                };
                let ran = patched_record(name, run.name, &patched, out_dir, alloc)?;
                let did = script_answer(name, ran, frame)?;
                return Ok(Dispatch::Answered(Completed::answer(drive, did)?));
            }
            // The stored module was synthetic. Re-admit it as a native
            // module below if the current package or environment differs.
        }
        // The `Script` kind's tool keys the library-features records the shared setup reads
        // (scripts.rs `CommandFeatures`); the plan handed the tools with the unit graph.
        let tool = self.tools.ok_or_else(|| EngineCheckError::Unseen { task: name, read: Name::unit_graph() })?.of(name);
        let scripts_producer = handles.producers.get::<blaze_ids::producer::Scripts>();
        let made = work::unwinding(|| {
            crate::scripts::job(
                cx, handles.root, store, &mut self.scripts, &mut names.names, handles.env, handles.probes,
                self.planned_script_probes.as_slice(), scripts_producer,
                handles.workers.get(), handles.lock, handles.members, &drive, frame, jobs,
            )
        });
        let did = match made {
            Err(work::Panicked) => {
                let mut done = Completed::answer(drive, Did::Failed(refusal(name, "a build script's job panicked while it was made (its words are on the error stream)").failure))?;
                done.owed = true;
                return Ok(Dispatch::Answered(done));
            }
            Ok(made) => match made? {
                Prepared::Ready(mut job) => {
                    // A restored Input.at can be the storage record key. Compare
                    // against the planned module key on both cold and warm runs.
                    if let Some(input) = drive.inputs.iter().find(|input| {
                        input.name.kind == Kind::MacroModule
                            && (input.out == patched_script_module(input.name.subject)
                                || self.runs.binary_search_by_key(&input.name, |run| run.task.planned.name)
                                    .is_ok_and(|at| self.runs.get(at).is_some_and(|run| input.out == source_module(run.task.key))))
                    }) {
                        let world = names.names.as_ref().ok_or_else(|| CliError::Text { what: "missing source script world" })?;
                        let made = world.made_or_make(cx, handles.root, store, handles.env, crate::names::NeededBy::ScriptJob)?
                            .map_err(EngineCheckError::NamesWorld)?;
                        let module = made.script_module(input.name.subject).ok_or_else(|| EngineCheckError::MissingEntry {
                            task: name, table: Table::WorldScriptModules, key: input.name,
                        })?;
                        let planned = self.planned_script_probes.binary_search_by_key(&input.name.subject, |(s, _)| *s)
                            .ok().and_then(|at| self.planned_script_probes.get(at)).map(|row| &row.1);
                        job.admission = if input.out != patched_script_module(input.name.subject)
                            && admits_source(handles, made.graph(), job.script, planned)?
                        {
                            let mut wanted = module.wanted(module.deps, None, jobs);
                            wanted.script_unit = job.script;
                            crate::scripts::Admission::Source(wanted)
                        } else {
                            match Self::native_wanted(cx, handles, name, made.graph(), module, job.script, planned, jobs, frame) {
                                Ok(wanted) => crate::scripts::Admission::NeedsNative(wanted),
                                Err(did) => return Ok(Dispatch::Answered(Completed::answer(drive, did)?)),
                            }
                        };
                    }
                    let Some(Ok(scripts)) = self.scripts.as_mut() else {
                        return Err(CliError::Text { what: "script has no setup" });
                    };
                    job.native_table = job.admission.native_probes(|| {
                        scripts.native_table(cx, names.names.as_ref(), store, tool, handles.env.heap.alloc(), frame)
                    });
                    if self.reads_planned {
                        job.checkout = crate::scripts::CheckoutReads::Kept { plant: self.plant, status: self.status_view };
                    }
                    return Ok(Dispatch::Run(ScriptWork::Script(job), drive));
                }
                Prepared::Need(wants) => return Err(EngineCheckError::Unseen { task: name, read: wants.first().map_or(name, |want| want.name) }.into()),
                Prepared::Waited(on) => Did::Failed(TaskFailure { name, why: Why::Waited { on } }),
                Prepared::Said { what, words, hole } => {
                    let failure = TaskFailure { name, why: Why::Refused { what, rule: crate::scripts::RULE } };
                    let words = work::held_str(words, frame);
                    if hole { Did::Hole(failure, words) } else { Did::FailedSaying(failure, words) }
                }
            },
        };
        Ok(Dispatch::Answered(Completed::answer(drive, did)?))
    }

    /// Admit every engine-selected task before the coordinator harvests either stage.
    fn submit(&self, names: &NamesStage<'f>, tasks: &[EngineTask], queue: &mut ScriptQueue<'_>) -> Result<(), CliError> {
        for task in tasks {
            let name = task.planned.name;
            let run = self.runs.binary_search_by_key(&name, |run| run.task.planned.name).ok().and_then(|at| self.runs.get(at));
            let leaf = name.kind == Kind::Script && run.map_or(false, |run| run.readers.is_empty());
            if queue.order.insert((leaf, name), *task).is_some() {
                return Err(EngineCheckError::Twice { task: name }.into());
            }
            let lane = if run.map_or(false, |run| run.native) {
                ScriptLane::Native
            } else if name.kind == Kind::MacroModule && names.names.as_ref().map_or(false, |world| world.script_module(name.subject).is_none()) {
                ScriptLane::ProcLookup
            } else {
                ScriptLane::Other
            };
            queue.waiting.insert((lane, leaf, name), *task);
        }
        Ok(())
    }

    /// Human-readable task label and [`blaze_screen::WorkKind`] for the live inline status UI.
    fn status_info(&self, name: Name, job: Option<&ScriptWork<'_>>) -> (blaze_screen::WorkKind, crate::engine_status::Label) {
        match name.kind {
            Kind::Given => (blaze_screen::WorkKind::BuildScript, crate::engine_status::Label::of("script inputs")),
            Kind::Script => {
                let run = self.runs.binary_search_by_key(&name, |run| run.task.planned.name).ok().and_then(|at| self.runs.get(at));
                let mut label = crate::engine_status::Label::EMPTY;
                match run.and_then(|run| run.script.map(|(_, package, _, _)| (package, run.native))) {
                    Some((package, true)) => {
                        let _ = write!(label, "{package} · cc/c++");
                    }
                    Some((package, false)) => {
                        let _ = label.write_str(package);
                    }
                    None => {
                        let _ = label.write_str("build.rs");
                    }
                }
                (blaze_screen::WorkKind::BuildScript, label)
            }
            Kind::MacroModule => {
                if let Some(ScriptWork::Module(ModuleJob::Build { wanted, .. })) = job {
                    (blaze_screen::WorkKind::BuildScript, crate::engine_status::Label::of(wanted.package))
                } else {
                    let label = self.macros.as_ref().and_then(|crates| {
                        let at = crates.binary_search_by_key(&name.subject, |(subject, _)| *subject).ok()?;
                        crates.get(at)?.1.as_ref().ok().map(|listed| crate::engine_status::Label::of(listed.identity.package.as_str()))
                    }).unwrap_or_else(|| crate::engine_status::Label::of("proc-macro"));
                    (blaze_screen::WorkKind::ProcMacro, label)
                }
            },
            Kind::Units | Kind::UnitGraph | Kind::Fetch | Kind::FileItems | Kind::ModuleScope | Kind::Group
            | Kind::Expansion | Kind::Signature | Kind::ImplBucket | Kind::BodyCheck | Kind::Code | Kind::Test
            | Kind::CrateScope | Kind::Surface | Kind::Owners | Kind::Links | Kind::Native | Kind::Lint => (blaze_screen::WorkKind::BuildScript, crate::engine_status::Label::debug(&name)),
        }
    }

    fn spawn_worker<'s>(
        &mut self,
        handles: &Handles<'s, 'f>,
        queue: &mut ScriptQueue<'s>,
        args: SpawnWorkerArgs<'s>,
    ) -> Result<(), CliError> where
        'f: 's,
    {
        let SpawnWorkerArgs {
            task,
            lane,
            name,
            job,
            drive,
            reservation,
        } = args;
        let blaze_own::btree::Entry::Vacant(slot) = queue.running.entry(name) else {
            return Err(CliError::Text { what: "Scripts dispatch selected an already running task" });
        };
        let reserved_slots = reservation.slots();
        let cold_mode = match reservation {
            Reservation::Run => None,
            Reservation::Cold { mode, .. } => Some(mode),
        };
        let (work_kind, label) = self.status_info(name, Some(&job));
        if !queue.slots.take_n(reserved_slots) {
            return Err(CliError::Text { what: "invalid Scripts worker reservation" });
        }
        let finished: &'s bstd::sync::Flag = queue.jobs.alloc(bstd::sync::Flag::new());
        let notice = Notice::One { finished, waiter: queue.waiter };
        let output: &'s blaze_core::lock::Lock<Option<(WorkerOutput, u64, u64)>> =
            queue.jobs.alloc(blaze_core::lock::Lock::new("scripts.completed-worker", None));
        let clock = &handles.env.clock;
        let board = handles.board;
        let heap = handles.env.heap;
        #[cfg(test)]
        let root = handles.root;
        #[cfg(test)]
        if let Some(sim) = runner_clock() {
            let now = self.tick.max(sim.now());
            let timed = name.kind == Kind::Script
                || (name.kind == Kind::MacroModule && sim.simulate_macro_modules());
            let due = if timed { sim.start(name, now) } else { now };
            queue.calendar.insert((due, name), ());
        }
        let source = match &job {
            ScriptWork::Script(script) => script.admission.pending_module().map(|_| *script),
            ScriptWork::Module(..) => None,
            #[cfg(test)]
            ScriptWork::Double(..) => None,
        };
        let scope: &'s bstd::task::Scope<'s> = queue.scope;
        let handle = scope.may_overlap("build script", crate::scripts::SCRIPT_FRAME, move |cx| {
            let _notice = notice;
            let began = crate::engine_times::ns(clock.now().since_start());
            let shown = board.show_kind(Stage::Scripts, work_kind, label, 0, board.now(clock));
            let slot = shown.handle();
            let result = match job {
                ScriptWork::Module(job) => match work::unwinding(|| job.run(cx, task, slot, heap, reservation, clock)) {
                    Ok(result) => result?,
                    Err(work::Panicked) => {
                        let why = Why::Panicked { used: cx.frame().committed().widen_to::<u64>(), limit: crate::scripts::SCRIPT_FRAME.widen_to::<u64>() };
                        WorkerOutput::Module(ModuleAnswer::Failed(TaskFailure { name, why }, None, false))
                    }
                },
                ScriptWork::Script(job) => WorkerOutput::Run(crate::scripts::pooled(&cx.span("Scripts: script execution"), &job, clock)),
                #[cfg(test)]
                ScriptWork::Double(runner, name, plant, producers) => WorkerOutput::Run(runner.run(cx, root, name, plant, producers)),
            };
            let end = crate::engine_times::ns(clock.now().since_start());
            shown.end(board.now(clock));
            *output.lock() = Some((result, began, end));
            Ok::<_, CliError>(())
        });
        queue.native_running += usize::from(lane == ScriptLane::Native);
        if let Some(mode) = cold_mode {
            queue.cold_running_by_mode[mode.index()] += 1;
        }
        slot.insert(Running { source, task, drive, finished, output, handle, lane, reserved_slots, cold_mode });
        Ok(())
    }

    fn dispatch<'s, 'a: 's>(
        &mut self, cx: &Cx, store: &mut dyn crate::store::Store<'_>, handles: &Handles<'s, 'f>,
        names: &mut NamesStage<'f>, queue: &mut ScriptQueue<'s>, frame: &'f Frame,
        mut names_queue: Option<&mut crate::engine_names::NamesQueue<'s, 'a>>,
    ) -> Result<(), CliError>
    where 'f: 's,
    {
        // Limit native roots admitted to the pool independently of the command's jobserver.
        // A worker waiting for its native child occupies a pool slot and takes no FIFO token.
        // Allow up to half the command's width (at least 4, capped by width) so independent
        // workspace build scripts run concurrently in one wave instead of serializing past 3.
        let max_native_roots = (queue.width / 2 + queue.width % 2).max(4).min(queue.width);

        // 1. Classify ALL queued `Kind::Given` and `Kind::MacroModule` tasks independent of
        //    `PoolSlots` fullness and independent of any `Kind::Script` queued ahead of them:
        //    - Warm `MacroModule` hits answer synchronously on the coordinator (0 pool slots).
        //    - Cold-missing `MacroModule` tasks enqueue into `queue.cold_waiting` ordered by
        //      LPT heaviest-first weight (`u32::MAX - weight`) so ALL wave-0 lookups classify
        //      before choosing the heaviest `syn`-bearing warmup leader at `t = 0`.
        //    - Keep ambiguous lookups for one-slot admission without preparing them twice.
        loop {
            let candidate = queue.waiting.keys()
                .find(|(_, _, name)| matches!(name.kind, Kind::Given | Kind::MacroModule))
                .copied();
            let Some((lane, leaf, name)) = candidate else { break };
            let task = queue.waiting.remove(&(lane, leaf, name)).ok_or_else(|| CliError::Text { what: "the selected task is missing from the Scripts queue" })?;
            let began = crate::engine_times::ns(handles.env.clock.now().since_start());
            if name.kind == Kind::Given {
                let board = handles.board;
                let clock = &handles.env.clock;
                let (kind, label) = self.status_info(name, None);
                board.show_kind(Stage::Scripts, kind, label, 0, board.now(clock)).end(board.now(clock));
                queue.answered.insert(name, (task, began, began));
                continue;
            }
            match self.prepare_lookup(cx, store, handles, names, task, queue, frame)? {
                Dispatch::Answered(done) => {
                    let board = handles.board;
                    let clock = &handles.env.clock;
                    let (kind, label) = self.status_info(name, None);
                    board.show_kind(Stage::Scripts, kind, label, 0, board.now(clock)).end(board.now(clock));
                    self.completed.insert(name, done);
                    queue.answered.insert(name, (task, began, crate::engine_times::ns(handles.env.clock.now().since_start())));
                }
                Dispatch::ColdCompile { job, drive, weight } => {
                    let inv_weight = u32::MAX.saturating_sub(weight);
                    let mode = job.compile_mode();
                    queue.cold_waiting.insert(
                        (inv_weight, leaf, name),
                        ColdCompileTask { task, lane, mode, job, drive },
                    );
                }
                Dispatch::Run(job, drive) => {
                    queue.lookups.insert((lane, name), SpawnWorkerArgs {
                        task, lane, name, job, drive, reservation: Reservation::Run,
                    });
                }
            }
        }

        // A synchronous module answer can release a script as soon as it is filed.
        // Protect its slot too, even before the engine can expose that reader.
        let pending_reader = !queue.cold_waiting.is_empty() && queue.answered.keys().any(|name| {
            matches!(name.kind, Kind::Script | Kind::MacroModule)
                && self.runs.binary_search_by_key(name, |run| run.task.planned.name)
                    .is_ok_and(|at| self.runs.get(at).is_some_and(|run| !run.readers.is_empty()))
        });
        let fast = FastWork {
            scripts_ready: queue.next_dispatchable(max_native_roots).is_some() || pending_reader,
            names_ready: names_queue.as_ref().map_or(false, |q| q.active_names() > q.running_len()),
            running: queue.running.len() - queue.cold_running_by_mode.iter().sum::<usize>()
                + names_queue.as_ref().map_or(0, |q| q.running_len()),
        };
        let headroom = loop {
            match queue.cold_admission(fast, max_native_roots) {
                Admission::Start(key, slots) => {
                    let cold = queue.cold_waiting.remove(&key).ok_or_else(|| CliError::Text { what: "the selected cold module is missing from the Scripts queue" })?;
                    self.spawn_worker(handles, queue, SpawnWorkerArgs {
                        task: cold.task,
                        lane: cold.lane,
                        name: key.2,
                        job: ScriptWork::Module(cold.job),
                        drive: cold.drive,
                        reservation: Reservation::Cold { mode: cold.mode, slots },
                    })?;
                }
                Admission::Fast(slots) => break slots,
            }
        };

        // Both queues use the same free-slot test. Hold back only the slots that
        // must drain for the next eligible compile, including during Names dispatch.
        let held = queue.slots.free_slots().checked_sub(headroom)
            .ok_or_else(|| CliError::Text { what: "Scripts headroom exceeds free worker slots" })?;
        if held != 0 && !queue.slots.take_n(held) {
            return Err(CliError::Text { what: "cannot reserve Scripts headroom" });
        }
        let result = (|| {
            while queue.slots.free() {
                let Some((lane, leaf, name)) = queue.next_dispatchable(max_native_roots) else { break };
                let task = queue.waiting.remove(&(lane, leaf, name)).ok_or_else(|| CliError::Text { what: "the selected script is missing from the Scripts queue" })?;
                let began = crate::engine_times::ns(handles.env.clock.now().since_start());
                match self.prepare_run(cx, store, handles, names, task, frame, queue.jobs)? {
                    Dispatch::Answered(done) => {
                        let board = handles.board;
                        let clock = &handles.env.clock;
                        let (kind, label) = self.status_info(name, None);
                        board.show_kind(Stage::Scripts, kind, label, 0, board.now(clock)).end(board.now(clock));
                        self.completed.insert(name, done);
                        queue.answered.insert(name, (task, began, crate::engine_times::ns(handles.env.clock.now().since_start())));
                    }
                    Dispatch::Run(job, drive) => {
                        self.spawn_worker(handles, queue, SpawnWorkerArgs {
                            task, lane, name, job, drive, reservation: Reservation::Run,
                        })?;
                    }
                    Dispatch::ColdCompile { .. } => return Err(CliError::Text { what: "only a module lookup can require a cold compile" }),
                }
            }
            // A queued lookup must not steal the slot set aside for Names.
            if fast.names_ready && queue.cold_running_by_mode.iter().any(|&n| n != 0) {
                if let Some(names) = names_queue.take() {
                    names.dispatch()?;
                }
            }
            while queue.slots.free() {
                let Some((_, lookup)) = queue.lookups.pop_first() else { break };
                self.spawn_worker(handles, queue, lookup)?;
            }
            if let Some(names) = names_queue {
                names.dispatch()?;
            }
            Ok(())
        })();
        if held != 0 && !queue.slots.release_n(held) {
            result?;
            return Err(CliError::Text { what: "cannot release Scripts headroom" });
        }
        result
    }

    /// Release the reservation and record the answer. Refill only after filing
    /// exposes its readers to the next joint Scripts and Names admission.
    fn observe_next<'s>(
        &mut self, cx: &Cx, handles: &Handles<'s, 'f>, queue: &mut ScriptQueue<'s>, frame: &'f Frame,
        store: &mut dyn crate::store::Store<'_>, names: &mut NamesStage<'f>,
    ) -> Result<(), CliError>
    where 'f: 's,
    {
        let next = || -> Result<Name, CliError> {
            if queue.running.is_empty() {
                return Err(CliError::Text { what: "the Scripts completion queue has no running worker (engine_scripts.rs)" });
            }
            wait_finished(cx, &handles.env.clock, queue.waiter,
                || queue.running.values().any(|run| run.finished.is_set()),
                "a ready build script to finish", queue.running.len())?;
            Ok(*queue.running.iter().find(|(_, run)| run.finished.is_set()).ok_or_else(|| CliError::Text { what: "no script is ready after a Scripts completion signal" })?.0)
        };
        #[cfg(test)]
        let name = match runner_clock() {
            Some(clock) => {
                let ((end, name), ()) = queue.calendar.pop_first().ok_or_else(|| CliError::Text { what: "no simulated script is running (engine_scripts.rs)" })?;
                self.tick = end;
                let timed = name.kind == Kind::Script
                    || (name.kind == Kind::MacroModule && clock.simulate_macro_modules());
                if timed { clock.end(name, end); }
                name
            }
            None => next()?,
        };
        #[cfg(not(test))]
        let name = next()?;
        let finished = queue.running.get(&name).ok_or_else(|| EngineCheckError::MissingEntry { task: name, table: Table::ScriptsRunning, key: name })?.finished;
        // A simulated completion still waits for the real worker to hand over its bytes.
        wait_finished(cx, queue.clock, queue.waiter, || finished.is_set(), "the selected Scripts worker to return", 1)?;
        let Running { source, task, drive, handle, output, lane, reserved_slots, cold_mode, .. } = queue.running.remove(&name)
            .ok_or_else(|| EngineCheckError::MissingEntry { task: name, table: Table::ScriptsRunning, key: name })?;
        let join_err = if cold_mode.is_some() || source.is_some() {
            // Join the finished cold-compile worker BEFORE releasing its reserved `PoolSlots` so
            // its physical `bstd::task::Pool` thread is genuinely idle before the next cold
            // compile calls `scope.must_overlap`.
            handle.join(cx).err()
        } else {
            queue.joined_later.push(handle);
            None
        };
        let taken = output.lock().take();
        let released = queue.slots.release_n(reserved_slots);
        // The task is no longer in queue.running. Retire its admission even on a join error.
        queue.native_running = queue.native_running.checked_sub(usize::from(lane == ScriptLane::Native))
            .ok_or_else(|| CliError::Text { what: "native worker finished without admission" })?;
        if let Some(mode) = cold_mode {
            let running = &mut queue.cold_running_by_mode[mode.index()];
            *running = running.checked_sub(1).ok_or_else(|| CliError::Text { what: "cold worker finished without admission" })?;
        }
        if let Some(err) = join_err {
            return Err(CliError::Pool(err));
        }
        if !released {
            return Err(CliError::Text { what: "invalid Scripts worker release" });
        }
        let (answer, start, end) = taken.ok_or_else(|| EngineCheckError::MissingEntry { task: name, table: Table::ScriptsOutput, key: name })?;
        if matches!(&answer, WorkerOutput::Run(run) if matches!(&run.did, Ok(Ran::NeedsModule))) {
            let mut resume = source.ok_or_else(|| CliError::Text { what: "a native script requested another compile" })?;
            let Some(wanted) = resume.admission.pending_module() else {
                return Err(CliError::Text { what: "missing source module identity" });
            };
            let Some(Ok(scripts)) = self.scripts.as_mut() else {
                return Err(CliError::Text { what: "resuming script has no setup" });
            };
            let tool = self.tools.ok_or_else(|| EngineCheckError::Unseen { task: name, read: Name::unit_graph() })?.of(name);
            resume.native_table = Some(scripts.native_table(cx, names.names.as_ref(), store, tool, handles.env.heap.alloc(), frame));
            let graph_key = self.output(Name::unit_graph()).flatten().map(|(key, _)| key);
            let compile = queue.ensure_compile_inputs(cx, store, graph_key, handles)?;
            let job = ModuleJob::Build {
                wanted, resume: Some(resume), compile, home_root: handles.env.home_root(),
                scripts_producer: handles.producers.get::<blaze_ids::producer::Scripts>(),
            };
            let leaf = queue.order.contains_key(&(true, name));
            let weight = queue.module_weight_for_unit(wanted.script_unit);
            if !queue.order.contains_key(&(leaf, name)) {
                return Err(EngineCheckError::MissingEntry { task: name, table: Table::ScriptsOrder, key: name }.into());
            }
            match queue.cold_waiting.entry((u32::MAX - weight, leaf, name)) {
                blaze_own::btree::Entry::Vacant(slot) => {
                    slot.insert(ColdCompileTask { task, lane, mode: job.compile_mode(), job, drive });
                }
                blaze_own::btree::Entry::Occupied(_) => return Err(EngineCheckError::Twice { task: name }.into()),
            }
            // No engine completion yet. Refill even if this was the only worker.
            return self.dispatch(cx, store, handles, names, queue, frame, None);
        }
        if let Some(mode) = cold_mode {
            if matches!(&answer, WorkerOutput::Module(ModuleAnswer::Found { .. }) | WorkerOutput::Run(..)) {
                queue.cold_warmed[mode.index()] = true;
            }
        }
        let done = match answer {
            WorkerOutput::Run(pooled) => Completed::pooled(drive, pooled, frame)?,
            WorkerOutput::Module(answer) => {
                let did = match answer {
                    ModuleAnswer::Found { out, payload } => {
                        let mut made = work::Made::new_in(name, frame);
                        made.out = out;
                        made.payload.extend_from_slice(&payload);
                        Did::Done(made)
                    }
                    ModuleAnswer::Failed(failed, Some(words), hole) => {
                        let words = work::held_str(&words, frame);
                        if hole { Did::Hole(failed, words) } else { Did::FailedSaying(failed, words) }
                    }
                    ModuleAnswer::Failed(failed, None, _) => Did::Failed(failed),
                };
                Completed::answer(drive, did)?
            }
        };
        self.completed.insert(name, done);
        queue.answered.insert(name, (task, start, end));
        Ok(())
    }

    /// File the logical frontier's chosen task, independent of worker delivery order.
    fn finish<'s, 'a>(
        &mut self, handles: &Handles<'s, 'f>,
        names: &mut NamesStage<'f>, queue: &mut ScriptQueue<'s>, name: Name,
        buffer: &mut Buffer<'a>, times: &mut crate::engine_times::Times, alloc: SharedAlloc<'a>, frame: &'f Frame,
    ) -> Result<EngineTask, CliError>
    where 'f: 's,
    {
        let (task, start, end) = queue.answered.remove(&name).ok_or_else(|| CliError::Text { what: "the selected script has no answer" })?;
        times.interval(name, start, end);
        if queue.order.remove(&(false, name)).is_none() && queue.order.remove(&(true, name)).is_none() {
            return Err(EngineCheckError::MissingEntry { task: name, table: Table::ScriptsOrder, key: name }.into());
        }
        if name.kind == Kind::Given {
            let at = self.given.binary_search_by_key(&name, |(name, _, _)| *name)
                .map_err(|_| EngineCheckError::MissingEntry { task: name, table: Table::ScriptsGiven, key: name })?;
            let given = self.given.get(at).ok_or_else(|| EngineCheckError::MissingEntry { task: name, table: Table::ScriptsGiven, key: name })?;
            buffer.done.push(crate::engine_script_reads::given_done(&task, given.1, alloc));
        } else {
            let task = &task;
            let done = self.completed.remove(&name).ok_or_else(|| EngineCheckError::MissingEntry { task: name, table: Table::ScriptsCompleted, key: name })?;
            let Completed { drive, mut made, mut owed, mut worker } = done;
            // Codex #4730283376: revalidate the pinned Linux host sysroot on the coordinator
            // right before filing and publishing a `Kind::Script` record so a sysroot mutation
            // between worker completion and coordinator publication can never publish stale outputs
            // under the earlier SDK key (Rule 21, Rule 25).
            let sysroot = self.scripts.as_ref().and_then(|opened| opened.as_ref().ok())
                .filter(|_| name.kind == Kind::Script && made.is_ok())
                .map(|scripts| scripts.verify_linux_sysroot_unchanged(crate::graph::TRIPLE, handles.env.heap.alloc()));
            if let Some(Err(why)) = sysroot {
                let mut text = blaze_own::String::new_in(frame);
                text.put_display(&why);
                let words: &str = text.into_bump_str();
                made = Err(Failure {
                    failure: TaskFailure {
                        name,
                        why: Why::Refused {
                            what: "the Linux host sysroot changed before publishing build-script outputs",
                            rule: crate::scripts::RULE,
                        },
                    },
                    words: Some(words),
                });
                owed = true;
                self.holes.0 += 1;
                self.holes.1.get_or_insert_with(|| words.into());
                worker = None;
            }
            let first_read = self.fresh.len();
            let used_unkept = worker.as_ref().map_or(false, |run| run.unkept.is_some());
            if let Some(run) = worker {
                if run.produced {
                    if let Some(why) = run.unkept {
                        let (unit, package, version, side) = self.runs.binary_search_by_key(&name, |run| run.task.planned.name)
                            .ok().and_then(|at| self.runs.get(at)).and_then(|run| run.script)
                            .ok_or_else(|| EngineCheckError::MissingEntry { task: name, table: Table::ScriptRuns, key: name })?;
                        self.unkept.push((name, unit, package, version, side, why));
                    } else {
                        self.fresh.extend(run.checkout.into_iter().map(|read| (name, read)));
                        self.kept_runs += u32::from(self.reads_planned);
                    }
                }
                if let (true, Err(Failure { words: Some(said), .. })) = (run.hole, &made) {
                    self.holes.0 += 1;
                    self.holes.1.get_or_insert_with(|| std::string::String::from(*said));
                }
            }
            let done = match &made {
                Ok(record) => {
                    let mut reads: SVec<'a, (CellId, ContentId)> = SVec::new_in(alloc);
                    reads.extend(record.reads.iter().map(|(read, digest)| (CellId { of: *read, cell: WHOLE }, *digest)));
                    reads.extend(drive.inputs.iter().map(|input| (CellId { of: input.name, cell: WHOLE }, input.out)));
                    reads.sort_unstable_by_key(|(id, _)| *id);
                    reads.dedup_by_key(|(id, _)| *id);
                    let mut defines = SVec::new_in(alloc);
                    defines.push((WHOLE, record.out));
                    self.mark(name, Some((task.key, record.out)));
                    if name.kind == Kind::MacroModule {
                        names.mark(name, Some((task.key, record.out)));
                    }
                    if name.kind == Kind::Script {
                        names.mark(name, Some((task.key, record.out)));
                        // Entered again with a stored row: counted, and when it made its stored
                        // bytes again, named with the cell that woke it (the profile's line).
                        let again = self.previous.get(&name).map(|previous| (previous.out == record.out).then(|| self.woke_by(previous)));
                        if let Some(same) = again {
                            self.reran = self.reran.saturating_add(1);
                            if let Some(woke) = same {
                                self.identical.push(IdenticalRun { script: name, woke });
                            }
                        }
                        // Each read no task of today's plan defines (new this request) is made by
                        // its reader, at wave 0, keyed as next request's planned task.
                        let tools = self.tools.ok_or_else(|| EngineCheckError::Unseen { task: name, read: Name::unit_graph() })?;
                        for (_, read) in self.fresh.iter().skip(first_read) {
                            let cell = read.name();
                            let diverged = match self.given.binary_search_by_key(&cell, |(cell, _, _)| *cell) {
                                Ok(at) => self.given.get(at).map_or(false, |g| g.1 != read.answer),
                                Err(_) => match self.made_given.get(&cell) {
                                    Some(answer) => *answer != read.answer,
                                    None => {
                                        self.made_given.insert(cell, read.answer);
                                        buffer.made.push(crate::engine_script_reads::made(read, name, &tools, alloc));
                                        false
                                    }
                                },
                            };
                            match diverged {
                                true => {
                                    // Named by its package (rule 19); the task name follows for
                                    // the profile's rows.
                                    let script = self.runs.binary_search_by_key(&name, |run| run.task.planned.name).ok().and_then(|at| self.runs.get(at)?.script);
                                    let subject = match script {
                                        Some((_, package, version, side)) => blaze_own::text::format(
                                            frame,
                                            core::format_args!(
                                                "the build script of {package} {version} ({side:?} side, {name}) read {:?} {:?}, which changed while it ran",
                                                read.kind,
                                                read.path
                                            ),
                                        ),
                                        None => blaze_own::text::format(frame, core::format_args!("script {name} {:?} {:?}", read.kind, read.path)),
                                    };
                                    return Err(CliError::Changed { paths: subject.as_str().to_owned() });
                                }
                                false => {}
                            }
                        }
                    }
                    // Right for this command only: its row is kept and owed (blaze-engine
                    // `Buffer::owed`), so the next request enters it again whatever moved and no
                    // certificate stands on it (the answer's owed count). Its record is put this
                    // command under its bytes' key (engine_store.rs `record_key`), which a reader
                    // finds only by this row's out: no later command reads it but through a
                    // rerun that made the same bytes.
                    if used_unkept {
                        buffer.owed.push(name);
                    }
                    Done { name, key: task.key, out: record.out, defines, reads, findings: u32::try_from(record.findings.len()).unwrap_or(u32::MAX), failed: false }
                }
                Err(_) => {
                    self.mark(name, None);
                    if name.kind == Kind::Script || name.kind == Kind::MacroModule {
                        names.mark(name, None);
                    }
                    if owed {
                        buffer.owed.push(name);
                        crate::engine_tasks::failed(task, alloc)
                    } else {
                        // What its failure saw (plan row A8): every record its plan handed it,
                        // with the out it had, and each of its plan's reads that failed this
                        // command, read ABSENT (a failed task defines no cell), so that task's
                        // fix moves this row. Its script's sources, its placement and the SDK
                        // are in its key (scripts.rs `parts`: the subject, its crate's world key,
                        // the run's mode); its environment is the world row's cfg, the graph's
                        // record, which every run reads; a module the store lacks is in its
                        // lookup's key (the store's listing) and read here as that lookup's cell.
                        let mut reads: SVec<'a, (CellId, ContentId)> = SVec::with_capacity_in(drive.inputs.len() + drive.failed.len(), alloc);
                        reads.extend(drive.inputs.iter().map(|input| (CellId { of: input.name, cell: WHOLE }, input.out)));
                        reads.extend(drive.failed.iter().map(|read| (CellId { of: *read, cell: WHOLE }, blaze_drive::key::ABSENT)));
                        crate::engine_tasks::failed_with(task, reads, alloc)
                    }
                }
            };
            buffer.done.push(done);
            self.results.push(Published { name, source: task.planned.source, wave: task.planned.phase.wave, made });
        }
        Ok(task)
    }

    /// Freeze all borrowed inputs before giving the lookup to a worker. Build-script
    /// module metadata already belongs to the plan. Proc-macro lookups share a single
    /// immutable identity table (`Arc<MacroCrates>`) populated once on the coordinator
    /// so every lookup and native proc-macro self-compilation runs concurrently.
    #[expect(clippy::too_many_arguments, reason = "coordinator preparation takes stage, store, handles, names, task, queue, and request frame")]
    fn prepare_lookup<'s>(
        &mut self, cx: &Cx, store: &mut dyn crate::store::Store<'_>, handles: &Handles<'s, 'f>,
        names: &NamesStage<'f>, task: EngineTask, queue: &mut ScriptQueue<'s>, frame: &'f Frame,
    ) -> Result<Dispatch<'f, 's>, CliError>
    where 'f: 's,
    {
        let lookup = cx.span("Scripts: prepare module lookup");
        let cx = &lookup;
        let drive = self.drive(&task, handles.env.heap.alloc())?;
        let name = drive.name;
        let unread = |rule: &'static str, message: core::fmt::Arguments<'_>| {
            let failed = TaskFailure { name, why: Why::Refused { what: "the module store could not be read", rule } };
            let words = blaze_own::text::format(frame, core::format_args!("{message}"));
            Did::Hole(failed, work::held_str(words.as_str(), frame))
        };
        let world = names.names.as_ref().ok_or_else(|| CliError::Text { what: "the names world, made by the planner, is gone (engine_scripts.rs `prepare_lookup`)" })?;
        let graph_key = self.output(Name::unit_graph()).flatten().map(|(key, _)| key);
        if world.script_module(name.subject).is_some() {
            #[cfg(test)]
            if self.runner.is_some() { return Ok(Dispatch::Run(ScriptWork::Module(ModuleJob::Fixture), drive)); }
            // The lookup's package, version and features are the world's: made now if no task
            // made it yet (names.rs `made_or_make`), a world that cannot be made a typed stop.
            let made = match world.made_or_make(cx, handles.root, store, handles.env, crate::names::NeededBy::ModuleLookup)? {
                Ok(made) => made,
                Err(why) => return Err(EngineCheckError::NamesWorld(why).into()),
            };
            let module = made.script_module(name.subject).ok_or_else(|| EngineCheckError::MissingEntry { task: name, table: Table::WorldScriptModules, key: name })?;
            let planned_entry = self
                .planned_script_probes
                .binary_search_by_key(&name.subject, |(s, _)| *s)
                .ok()
                .and_then(|at| self.planned_script_probes.get(at))
                .map(|(_, entry)| entry);
            if script_patches_enabled(handles) && is_registered_build_script(module.package)
                && (planned_entry.is_none() || module.package == "encoding_rs")
            {
                let erased = blaze_own::Erased::new(queue.jobs);
                // Scoped commands share module records. Check the full list too, so another scope
                // cannot read a synthetic module for a run that still needs a compiled script.
                let mut runs = world.list().runs().filter(|run| {
                    if run.name != module.package || run.version != module.version {
                        return false;
                    }
                    let script = Name::new(Kind::Script, ContentId(run.subject));
                    world.script_module_for_run(script).map_or(false, |row| row.subject == name.subject)
                }).peekable();
                if runs.peek().is_some() && runs.all(|run| {
                    try_patched_build_script(handles, world, made, run, self.verified_packs.as_slice(), erased.handle()).is_some()
                })
                {
                    let mut record = work::Made::new_in(name, frame);
                    record.out = patched_script_module(name.subject);
                    return Ok(Dispatch::Answered(Completed::answer(drive, Did::Done(record))?));
                }
            }
            if admits_source(handles, made.graph(), module.script_unit, planned_entry)? {
                // Each side runs source_outputs with its own actual cfg and mounts.
                // Only a refusal can request native compilation from this point.
                let mut record = work::Made::new_in(name, frame);
                record.out = source_module(task.key);
                return Ok(Dispatch::Answered(Completed::answer(drive, Did::Done(record))?));
            }
            let wanted = match Self::native_wanted(cx, handles, name, made.graph(), module, module.script_unit, planned_entry, queue.jobs, frame) {
                Ok(wanted) => wanted,
                Err(did) => return Ok(Dispatch::Answered(Completed::answer(drive, did)?)),
            };
            let compile = queue.ensure_compile_inputs(
                cx,
                store,
                graph_key,
                handles,
            )?;
            let scripts_producer = handles.producers.get::<blaze_ids::producer::Scripts>();
            let home_root = handles.env.home_root();
            if let (true, Some(_), Some(root)) = (wanted.allows_files_lookup(), compile, home_root) {
                let store_dir = root.store_dir();
                let producer_id = crate::producers::proc_macro_compiler_id(scripts_producer);
                match crate::script_modules::lookup_digest(&store_dir, &wanted, producer_id.as_str()) {
                    Ok(Some(digest)) => {
                        let mut made = work::Made::new_in(name, frame);
                        made.out = crate::script_modules::module_out(&digest);
                        return Ok(Dispatch::Answered(Completed::answer(drive, Did::Done(made))?));
                    }
                    Ok(None) => {
                        let weight = queue.module_weight_for_unit(wanted.script_unit);
                        return Ok(Dispatch::ColdCompile {
                            job: ModuleJob::Build { resume: None, wanted, home_root, scripts_producer, compile },
                            drive,
                            weight,
                        });
                    }
                    Err(error) => {
                        let answer = unread(crate::script_modules::RULE, format_args!(
                            "the build script of {} {}: {error}", wanted.package, wanted.version
                        ));
                        return Ok(Dispatch::Answered(Completed::answer(drive, answer)?));
                    }
                }
            }
            return Ok(Dispatch::Run(ScriptWork::Module(ModuleJob::Build { resume: None, wanted, home_root, scripts_producer, compile }), drive));
        }
        #[cfg(test)]
        if self.runner.is_some() && runner_clock().is_some_and(|clock| clock.simulate_macro_modules()) {
            return Ok(Dispatch::Run(ScriptWork::Module(ModuleJob::Fixture), drive));
        }
        let Some(side) = handles.side else {
            let failure = TaskFailure { name, why: Why::Refused { what: "a proc-macro module's lookup with no lock read this command", rule: RULE } };
            return Ok(Dispatch::Answered(Completed::answer(drive, Did::FailedSaying(failure, "a proc-macro crate's module is looked up by its lock entry, and this command read no lock"))?));
        };
        let graph = drive.inputs.iter().find(|input| input.name == Name::unit_graph()).copied();
        let elided_macros = queue.elided_macros.unwrap_or(handles.elided_macros);
        let elided = elided_macros.binary_search(&name.subject).is_ok();
        if let Some(home_root) = side.place.home_root.filter(|_| !elided && self.macros.is_none()) {
            let graph = graph.ok_or_else(|| EngineCheckError::Unseen { task: name, read: Name::unit_graph() })?;
            let scratch = Frame::with_reserve(crate::scripts::SCRIPT_FRAME, bstd::mem::Tag::Other)
                .map_err(|_| CliError::Text { what: "a proc-macro lookup scratch frame could not be reserved" })?;
            let read = work::payload(cx, store, &graph, &scratch)?;
            let modules = home_root.store_dir();
            let erased = blaze_own::Erased::new(&scratch);
            let scripts_producer = handles.producers.get::<blaze_ids::producer::Scripts>();
            match crate::macros::list(
                cx,
                read.unit_graph(graph.name)?,
                &side.lock,
                &modules,
                &side.place,
                scripts_producer,
                Some(handles.probes),
                Some(self.planned_macro_probes.as_slice()),
                elided_macros,
                erased.handle(),
            ) {
                Ok(listed) => self.macros = Some(std::sync::Arc::new(listed)),
                Err(error) => {
                    let failed = TaskFailure { name, why: Why::Refused { what: "the macro crates could not be listed", rule: "macros.rs" } };
                    let words = blaze_own::text::format(frame, core::format_args!("the proc-macro crates of the graph could not be listed: {error}"));
                    return Ok(Dispatch::Answered(Completed::answer(drive, Did::Hole(failed, work::held_str(words.as_str(), frame)))?));
                }
            }
        }
        let compile = if elided { None } else {
            queue.ensure_compile_inputs(cx, store, graph_key, handles)?
        };
        let scripts_producer = handles.producers.get::<blaze_ids::producer::Scripts>();
        if let (true, Some(home_root), Some(crates)) =
            (!elided && compile.is_some(), side.place.home_root, self.macros.as_ref())
        {
            let at = crates.partition_point(|(subject, _)| *subject < name.subject);
            if let Some((_, Ok(listed))) = crates.get(at).filter(|(subject, _)| *subject == name.subject) {
                let modules = home_root.store_dir();
                match crate::macros::find_module(&modules, &listed.identity) {
                    Ok((_key, module_sha256)) => {
                        let mut made = work::Made::new_in(name, frame);
                        made.out = crate::macros::module_out(&module_sha256);
                        if let Some(dep_probes) = listed.dep_probes {
                            made.payload.extend_from_slice(dep_probes.as_str().as_bytes());
                        }
                        return Ok(Dispatch::Answered(Completed::answer(drive, Did::Done(made))?));
                    }
                    Err(blaze_proc_macro::module::ModuleError::Missing { .. }) => {
                        let weight = queue.module_weight_for_macro(name.subject);
                        let lookup = ModuleJob::Proc {
                            elided,
                            crates: self.macros.as_ref().map(std::sync::Arc::clone),
                            home_root: side.place.home_root,
                            checkout: side.place.checkout,
                            graph,
                            scripts_producer,
                            compile,
                        };
                        return Ok(Dispatch::ColdCompile { job: lookup, drive, weight });
                    }
                    Err(error) => {
                        let answer = unread("macros.rs", format_args!("the proc-macro module store: {error}"));
                        return Ok(Dispatch::Answered(Completed::answer(drive, answer)?));
                    }
                }
            }
        }
        let lookup = ModuleJob::Proc {
            elided,
            crates: self.macros.as_ref().map(std::sync::Arc::clone),
            home_root: side.place.home_root,
            checkout: side.place.checkout,
            graph,
            scripts_producer,
            compile,
        };
        Ok(Dispatch::Run(ScriptWork::Module(lookup), drive))
    }

    pub(crate) fn mark(&mut self, name: Name, made: Option<(Key, ContentId)>) {
        match self.made.binary_search_by_key(&name, |(name, _)| *name) {
            Ok(at) => self.made[at].1 = made,
            Err(at) => self.made.insert_shift(at, (name, made)),
        }
    }
}

/// Whether a lookup's or a run's result is a function of its key and what it was handed, so a
/// failure stands on its reads (work.rs `filed`, the old path's rule): not a hole (a fact outside
/// the key and the reads, `Did::Hole`), a panic (a bug or a frame too small), or a file that
/// changed while the command ran.
fn stands_on_reads(did: &Did<'_>) -> bool {
    match did {
        Did::Done(_) | Did::FailedSaying(..) => true,
        Did::Failed(failure) => match failure.why {
            Why::Panicked { .. } | Why::Changed => false,
            Why::Waited { .. } | Why::Refused { .. } | Why::NotBuilt => true,
        },
        Did::Hole(..) | Did::Need(_) => false,
    }
}

/// A task refused on this path, naming why.
fn refusal(name: Name, what: &'static str) -> Failure<'static> {
    Failure { failure: TaskFailure { name, why: Why::Refused { what, rule: RULE } }, words: None }
}

const NR_SELF_UNSETTLED: u8 = 1 << 0;
const NR_IN_FLIGHT: u8 = 1 << 1;
const NR_UNSETTLED: u8 = 1 << 2;

/// O(out_degree) incremental readiness tracker for `Stage::Names` backed by
/// [`crate::engine_names::NamesDag`]: tracks each crate's remaining unsettled producer count
/// (`deps_left`) and cascades finished crates/scripts through reverse CSR `dependents` so
/// `Pipeline::admit` avoids `O(N^2 * W)` transitive `producers_ready`/`unsettled` scans.
struct NamesReadiness<'s> {
    frame: &'s Frame,
    initialized: bool,
    /// Per-crate `(deps_left, flags)` in one SoA slab (`NR_SELF_UNSETTLED | NR_IN_FLIGHT | NR_UNSETTLED`).
    states: cap::Soa<(u32, u8)>,
    /// Each `(crate_idx, producer_name)` where `producer_name` is `Kind::Script` or `Kind::MacroModule`.
    script_blocked: cap::Vec<(usize, Name)>,
    just_finished: cap::Vec<usize>,
    need_check: cap::Vec<usize>,
    ready_pending: usize,
    scripts_moved: bool,
    cascade: cap::Vec<usize>,
    asked_ready: cap::Vec<usize>,
}

impl Drop for NamesReadiness<'_> {
    fn drop(&mut self) {
        // All six buffers grow in the jobs frame, which reclaims their storage together.
        replace_linear(&mut self.states, cap::Soa::new()).drop_in_bump();
        replace_linear(&mut self.script_blocked, cap::Vec::new()).drop_in_bump();
        replace_linear(&mut self.just_finished, cap::Vec::new()).drop_in_bump();
        replace_linear(&mut self.need_check, cap::Vec::new()).drop_in_bump();
        replace_linear(&mut self.cascade, cap::Vec::new()).drop_in_bump();
        replace_linear(&mut self.asked_ready, cap::Vec::new()).drop_in_bump();
    }
}

impl<'s> NamesReadiness<'s> {
    fn new(frame: &'s Frame) -> Self {
        Self {
            frame,
            initialized: false,
            states: cap::Soa::new(),
            script_blocked: cap::Vec::new(),
            just_finished: cap::Vec::new(),
            need_check: cap::Vec::new(),
            ready_pending: 0,
            scripts_moved: false,
            cascade: cap::Vec::new(),
            asked_ready: cap::Vec::new(),
        }
    }

    fn note_crate_finished(&mut self, at: usize) {
        with alloc = self.frame.arena().alloc() { self.just_finished.push(at); }
    }

    fn note_script_finished(&mut self) {
        self.scripts_moved = true;
    }

    fn is_ready(&self, at: usize) -> bool {
        self.states.get(at).map_or(0, |(&left, _)| left) == 0
    }

    fn needs_engine_scan(&self) -> bool {
        !self.initialized
            || self.ready_pending > 0
            || !self.need_check.is_empty()
            || (self.scripts_moved && !self.script_blocked.is_empty())
    }

    /// Decrements `deps_left` of direct dependents of every crate finished since the last admit,
    /// in O(out_degree). Returns immediately with zero engine scans when no dependent reaches 0.
    fn pre_cascade(&mut self, dag: &crate::engine_names::NamesDag) {
        if !self.initialized || self.just_finished.is_empty() {
            return;
        }
        self.cascade.clear();
        let alloc = self.frame.arena().alloc();
        for &u in self.just_finished.as_slice() {
            if let Some((left, flags)) = self.states.get_mut(u) {
                *flags &= !(NR_IN_FLIGHT | NR_SELF_UNSETTLED);
                if (*flags & NR_UNSETTLED) != 0 && *left == 0 {
                    *flags &= !NR_UNSETTLED;
                    with alloc = alloc { self.cascade.push(u); }
                }
            }
        }
        self.just_finished.clear();
        while let Some(u) = self.cascade.pop() {
            for &v_u32 in dag.dependents_of(u) {
                let Ok(v) = usize::try_from(v_u32) else { continue };
                if let Some((left, flags)) = self.states.get_mut(v).filter(|(left, _)| **left > 0) {
                    *left -= 1;
                    if *left == 0 && (*flags & NR_UNSETTLED) != 0 {
                        if (*flags & NR_SELF_UNSETTLED) != 0 {
                            if (*flags & NR_IN_FLIGHT) == 0 {
                                self.ready_pending = self.ready_pending.saturating_add(1);
                            }
                        } else {
                            with alloc = alloc { self.need_check.push(v); }
                        }
                    }
                }
            }
        }
    }

    /// Initializes once in O(V + E) or resolves script/early-cutoff checks using `unsettled_fn`.
    fn sync_with_engine(
        &mut self,
        names: &NamesStage<'_>,
        scripts: &ScriptsStage<'_>,
        dag: &crate::engine_names::NamesDag,
        unsettled_fn: &dyn Fn(Name) -> bool,
        script_reads: &mut ScriptReady<'_>,
    ) {
        #[cfg(test)]
        let drop_scripts = runner_clock().is_some_and(|clock| clock.drop_names_producer());
        #[cfg(not(test))]
        let drop_scripts = false;

        let alloc = self.frame.arena().alloc();
        if !self.initialized {
            let count = dag.len();
            with alloc = alloc { self.states.resize(count, (0, 0)); }
            self.script_blocked.clear();
            self.ready_pending = 0;
            for u in 0..count {
                if let (Some(name), Some((_, flags))) = (names.crate_name(u), self.states.get_mut(u)) {
                    if unsettled_fn(name) {
                        *flags |= NR_SELF_UNSETTLED;
                    } else {
                        *flags &= !NR_SELF_UNSETTLED;
                    }
                }
                if let Some(world) = names.names.as_ref().filter(|_| !drop_scripts) {
                    let producers = [world.script_of(u), crate::engine_names::macro_module_of(world.list(), u)];
                    for producer in producers.into_iter().flatten() {
                        if !unsettled_fn(producer) && scripts.producers_ready(producer, unsettled_fn, script_reads) {
                            continue;
                        }
                        if let Some((left, _)) = self.states.get_mut(u) {
                            *left = left.saturating_add(1);
                        }
                        with alloc = alloc { self.script_blocked.push((u, producer)); }
                    }
                }
            }
            for &u_u32 in dag.topo() {
                let Ok(u) = usize::try_from(u_u32) else { continue };
                let mut left = self.states.get(u).map_or(0, |(&l, _)| l);
                for &g_u32 in dag.deps_of(u) {
                    let Ok(g) = usize::try_from(g_u32) else { continue };
                    if self.states.get(g).map_or(false, |(_, &f)| (f & NR_UNSETTLED) != 0) {
                        left = left.saturating_add(1);
                    }
                }
                if let Some((slot_left, flags)) = self.states.get_mut(u) {
                    *slot_left = left;
                    let self_u = (*flags & NR_SELF_UNSETTLED) != 0;
                    if self_u || left > 0 {
                        *flags |= NR_UNSETTLED;
                    } else {
                        *flags &= !NR_UNSETTLED;
                    }
                    if self_u && left == 0 {
                        self.ready_pending = self.ready_pending.saturating_add(1);
                    }
                }
            }
            self.initialized = true;
            self.scripts_moved = false;
            self.just_finished.clear();
            self.need_check.clear();
            return;
        }

        if self.scripts_moved && !self.script_blocked.is_empty() {
            self.recheck_producers(scripts, unsettled_fn, script_reads, drop_scripts);
        }

        while let Some(v) = self.need_check.pop() {
            let Some((&left, &flags)) = self.states.get(v) else { continue };
            if (flags & NR_UNSETTLED) == 0 || left != 0 {
                continue;
            }
            let is_pending = names.crate_name(v).map_or(false, unsettled_fn);
            if is_pending {
                if let Some((_, flags)) = self.states.get_mut(v) {
                    *flags |= NR_SELF_UNSETTLED;
                    if (*flags & NR_IN_FLIGHT) == 0 {
                        self.ready_pending = self.ready_pending.saturating_add(1);
                    }
                }
            } else {
                // Early cutoff: `v` stood unrun and all its producers settled; cascade to its dependents.
                if let Some((_, flags)) = self.states.get_mut(v) {
                    *flags &= !NR_UNSETTLED;
                }
                for &w_u32 in dag.dependents_of(v) {
                    let Ok(w) = usize::try_from(w_u32) else { continue };
                    if let Some((left, flags)) = self.states.get_mut(w).filter(|(left, _)| **left > 0) {
                        *left -= 1;
                        if *left == 0 && (*flags & NR_UNSETTLED) != 0 {
                            if (*flags & NR_SELF_UNSETTLED) != 0 {
                                if (*flags & NR_IN_FLIGHT) == 0 {
                                    self.ready_pending = self.ready_pending.saturating_add(1);
                                }
                            } else {
                                with alloc = alloc { self.need_check.push(w); }
                            }
                        }
                    }
                }
            }
        }
    }

    /// Rechecks every blocked `(crate_idx, producer)` entry (`Kind::Script` or `Kind::MacroModule`),
    /// decrementing `deps_left[u]` for each settled producer and unblocking `u` once `deps_left[u] == 0`.
    fn recheck_producers(
        &mut self,
        scripts: &ScriptsStage<'_>,
        unsettled_fn: &dyn Fn(Name) -> bool,
        script_reads: &mut ScriptReady<'_>,
        drop_producers: bool,
    ) {
        self.scripts_moved = false;
        let mut kept = 0usize;
        for i in 0..self.script_blocked.len() {
            let Some(&(u, producer)) = self.script_blocked.as_slice().get(i) else { continue };
            let still_blocked = !drop_producers
                && (unsettled_fn(producer) || !scripts.producers_ready(producer, unsettled_fn, script_reads));
            if still_blocked {
                if let Some(dst) = self.script_blocked.get_mut_at(kept) {
                    *dst = (u, producer);
                }
                kept = kept.saturating_add(1);
            } else if let Some((left, flags)) = self.states.get_mut(u).filter(|(left, _)| **left > 0) {
                *left -= 1;
                if *left == 0 && (*flags & NR_UNSETTLED) != 0 {
                    if (*flags & NR_SELF_UNSETTLED) != 0 {
                        if (*flags & NR_IN_FLIGHT) == 0 {
                            self.ready_pending = self.ready_pending.saturating_add(1);
                        }
                    } else {
                        with alloc = self.frame.arena().alloc() { self.need_check.push(u); }
                    }
                }
            }
        }
        self.script_blocked.truncate(kept);
    }

    /// Marks admitted tasks as `in_flight` and queues any `asked_ready` tasks that `engine.enter`
    /// decided stood without running into `just_finished` so their dependents unblock immediately.
    fn settle_admitted(&mut self, entered: &[EngineTask], names: &NamesStage<'_>) -> bool {
        if !self.initialized {
            self.asked_ready.clear();
            return false;
        }
        for task in entered {
            let Some(at) = names.names.as_ref().and_then(|world| world.crate_at(task.planned.name.subject)) else { continue };
            let Some((_, flags)) = self.states.get_mut(at) else { continue };
            if (*flags & NR_IN_FLIGHT) == 0 {
                *flags |= NR_IN_FLIGHT;
                self.ready_pending = self.ready_pending.saturating_sub(1);
            }
        }
        let mut stood_any = false;
        for &at in self.asked_ready.as_slice() {
            if !self.states.get(at).map_or(false, |(_, &f)| (f & NR_IN_FLIGHT) != 0) {
                self.ready_pending = self.ready_pending.saturating_sub(1);
                with alloc = self.frame.arena().alloc() { self.just_finished.push(at); }
                stood_any = true;
            }
        }
        self.asked_ready.clear();
        stood_any
    }
}

/// An identity attribute handles even calls generated by include! and macro_rules!.
/// The ordinary source scan must decline those for partial patches. Verify all
/// units sharing the subject before extending the plan used by both queues.
fn complete_macro_elisions<'s>(
    handles: &Handles<'s, '_>, names: &NamesStage<'_>, identity_pack: Option<ContentId>, jobs: &'s Frame,
) -> &'s [ContentId] {
    let prior = handles.elided_macros;
    if handles.reflect_patches != blaze_proc_macro::hook::ComptimePatch::On {
        return prior;
    }
    let Some(lock) = handles.lock else { return prior };
    let Some(world) = names.names.as_ref() else { return prior };
    // A runner already registered against the original plan cannot acquire
    // new synthetic exports after the fact.
    if world.procs().is_some() {
        return prior;
    }
    let Some(made) = world.made() else { return prior };
    let mut candidates = made.graph().units.iter().filter(|unit| {
        unit.kind == blaze_unit_graph::UnitKind::ProcMacro
            && blaze_proc_macro::comptime_patch::total_macro_release(unit.name.as_str(), unit.version.as_str())
    }).peekable();
    let Some(first) = candidates.peek() else { return prior };
    let subject = crate::macros::subject(first);
    let already_elided = prior.binary_search(&subject).is_ok();
    let corrections = blaze_fetch::correct::Table::checked_in(handles.env.heap.alloc());
    // The planner verified the entire pack once. Every duplicate unit must
    // resolve to exactly that archive and the same unmodified host target.
    let verified = identity_pack == Some(subject) && candidates.all(|unit| {
        let Some(package) = lock.packages.get(unit.package.index()) else { return false };
        let blaze_manifest::lock::Checksum::Sha256(sum) = &package.checksum else { return false };
        package.source.is_crates_io() && package.deps.is_empty()
            && lock.entry("multiversion_no_op 1.0.0") == Some(unit.package)
            && blaze_proc_macro::comptime_patch::total_macro_archive(unit.name.as_str(), unit.version.as_str(), sum.as_str())
            && unit.for_host && unit.links.is_none() && unit.crate_name == unit.name
            && unit.edition.syntax == edition::Edition::Edition2021 && !unit.edition.is_blaze()
            && unit.features.is_empty() && unit.deps.is_empty() && unit.build_script.is_none()
            && unit.root.as_str() == "src/lib.rs"
            && !handles.members.map_or(false, |members| members.iter().any(|entry| entry.id == unit.package))
            && corrections.find(unit.name.as_str(), &package.version).is_none()
            && !made.world().corrections.iter().any(|row| row.package == unit.name.as_str() && row.version == unit.version.as_str())
    });
    if already_elided == verified {
        return prior;
    }
    let mut all = Vec::with_capacity_in(prior.len() + 1, jobs);
    all.extend(prior.iter().copied().filter(|key| *key != subject));
    if verified {
        all.push(subject);
        all.sort_unstable();
    }
    all.into_bump_slice()
}

/// The coordinator owns the mutable engine and store. Both kinds of jobs borrow
/// frozen inputs and return their answers through the same foreground pool.
pub(crate) struct Pipeline<'s, 'a> {
    scripts: ScriptQueue<'s>,
    names: crate::engine_names::NamesQueue<'s, 'a>,
    script_reads: ScriptReady<'s>,
    name_reads: crate::engine_names::ProducerWalk<'s>,
    names_readiness: NamesReadiness<'s>,
}

impl<'s, 'a: 's> Pipeline<'s, 'a> {
    pub(crate) fn new(scope: &'s bstd::task::Scope<'s>, jobs: &'s Frame, local: blaze_own::Alloc<'s>, handles: &Handles<'s, '_>) -> Self {
        let scripts = ScriptQueue::new(scope, jobs, handles);
        let names = crate::engine_names::NamesQueue::new(jobs, local, scripts.slots());
        Self {
            scripts,
            names,
            script_reads: ScriptReady::new(jobs),
            name_reads: crate::engine_names::ProducerWalk::new(jobs),
            names_readiness: NamesReadiness::new(jobs),
        }
    }

    /// A publication can expose any of its readers. Submit every newly ready
    /// batch before choosing a result to file. An unsettled candidate stays in
    /// the engine and consumes neither a pool slot nor a job frame.
    pub(crate) fn admit<'r: 's, 'f: 's>(
        &mut self, cx: &Cx, engine: &mut blaze_engine::Engine<'a, blaze_engine::Everything>,
        scripts: &mut ScriptsStage<'f>, names: &mut NamesStage<'f>, store: &mut dyn crate::store::Store<'r>,
        read: &mut crate::engine_records::EngineRecords<'r>, handles: &Handles<'s, 'f>, alloc: SharedAlloc<'a>, frame: &'f Frame,
    ) -> Result<(), CliError> {
        let jobs = self.scripts.jobs;
        let elided = *self.scripts.elided_macros.get_or_insert_with(|| {
            if cfg!(feature = "sandbox") && !scripts.has_runner() && handles.side.is_some() {
                complete_macro_elisions(handles, names, scripts.identity_pack, jobs)
            } else {
                handles.elided_macros
            }
        });
        // Names registers synthetic exports from MacroSide, while lookup uses
        // the queue's copy. Keep both views identical even on restored tasks.
        let expanded;
        let handles = if elided.len() != handles.elided_macros.len() && names.names.as_ref().map_or(false, |n| n.procs().is_none()) {
            let side = handles.side.ok_or_else(|| CliError::Text { what: "missing macro side for audited exports" })?;
            let side = self.scripts.jobs.alloc(crate::proc_runner::MacroSide {
                elided_macros: elided,
                place: crate::macros::Place { ..side.place },
                ..*side
            });
            expanded = Handles { side: Some(side), elided_macros: elided, ..*handles };
            &expanded
        } else {
            handles
        };
        self.script_reads.clear();
        while engine.next_phase_in(Stage::Scripts, &mut |name, pending| scripts.producers_ready(name, pending, &mut self.script_reads))?.is_some() {
            let mark = handles.board.phase_began(Stage::Scripts, engine.tasks().len().widen_to::<u64>(), handles.board.now(&handles.env.clock));
            scripts.submit(names, engine.tasks(), &mut self.scripts)?;
            handles.board.phase_ended(mark, 0, handles.board.now(&handles.env.clock));
            self.script_reads.clear();
        }
        // When only `Given` cells are queued in `Stage::Scripts` (no `Script` or `MacroModule`
        // task queued), finish and merge that instant batch before admitting `Stage::Names`
        // (which opens dependency crate records via `EngineRecords`). That is worker-count
        // invariant, keeps `Scripts` at 0 crate records read when no script runs, and lets
        // `Names` run at full unthrottled width once it is known whether any `Script` woke up.
        if self.scripts.only_given() {
            return scripts.dispatch(cx, store, handles, names, &mut self.scripts, frame, None);
        }
        #[cfg(test)]
        if runner_clock().is_some_and(|clock| clock.global_names_barrier()) && (!self.scripts.is_empty() || engine.has_pending_stage(Stage::Scripts)) {
            return scripts.dispatch(cx, store, handles, names, &mut self.scripts, frame, None);
        }
        let runnable_scripts = self.scripts.active_scripts()
            + usize::from(engine.has_pending_stage(Stage::Scripts) && self.scripts.active_scripts() == 0);
        self.names.set_width(self.scripts.scope, handles, runnable_scripts);
        while engine.has_pending_stage(Stage::Names) {
            if let Some(dag) = names.dag() {
                self.names_readiness.pre_cascade(dag);
                if !self.names_readiness.needs_engine_scan() {
                    if self.names.is_empty() && self.scripts.is_empty() {
                        // A scoped check can forward-wake a stored reader outside `dag`'s
                        // `allowed` closure (an unscoped crate skipped in `build_names_dag`);
                        // resync once while idle so `engine.enter` retires or admits it.
                        // If nothing is ready, `phase.is_none()` breaks immediately below.
                        self.names_readiness.initialized = false;
                    } else {
                        break;
                    }
                }
            }
            self.name_reads.clear();
            self.script_reads.clear();
            self.names_readiness.asked_ready.clear();
            let mut synced = false;
            let phase = engine.next_phase_in(Stage::Names, &mut |name, pending| {
                if let Some(dag) = names.dag() {
                    if !synced {
                        self.names_readiness.sync_with_engine(names, scripts, dag, pending, &mut self.script_reads);
                        synced = true;
                    }
                    let Some(at) = names.names.as_ref().and_then(|world| world.crate_at(name.subject)) else {
                        return true;
                    };
                    let ready = self.names_readiness.is_ready(at);
                    if ready {
                        with alloc = self.names_readiness.frame.arena().alloc() { self.names_readiness.asked_ready.push(at); }
                    }
                    ready
                } else {
                    names.producers_ready(name, &mut |producer| {
                        #[cfg(test)]
                        if matches!(producer.kind, Kind::Script | Kind::MacroModule)
                            && runner_clock().is_some_and(|clock| clock.drop_names_producer())
                        {
                            return false;
                        }
                        pending(producer)
                            || (matches!(producer.kind, Kind::Script | Kind::MacroModule)
                                && !scripts.producers_ready(producer, pending, &mut self.script_reads))
                    }, &mut self.name_reads)
                }
            })?;
            if phase.is_none() {
                if !self.names_readiness.settle_admitted(&[], names) {
                    break;
                }
                continue;
            }
            let mark = handles.board.phase_began(Stage::Names, engine.tasks().len().widen_to::<u64>(), handles.board.now(&handles.env.clock));
            let view = engine.view();
            self.names_readiness.settle_admitted(engine.tasks(), names);
            for &task in engine.tasks() {
                self.names.submit(self.scripts.scope, cx, names, store, read, view, handles, task, alloc, frame, self.scripts.waiter(), runnable_scripts)?;
            }
            handles.board.phase_ended(mark, 0, handles.board.now(&handles.env.clock));
        }
        // The engine has selected both frontiers. A blocked Names task still in
        // the engine cannot take a slot away from the cold leader.
        scripts.dispatch(cx, store, handles, names, &mut self.scripts, frame, Some(&mut self.names))
    }

    /// Release links readers first, then downstream crate scopes. Once the
    /// remaining Names jobs are leaves they can finish beside the script being
    /// filed. Ties in both queues are by task name, including unstarted jobs.
    pub(crate) fn first(&self, names: &NamesStage<'_>) -> Option<EngineTask> {
        let script = self.scripts.first();
        let scope = self.names.first();
        if self.scripts.urgent() || !scope.map_or(false, |task| names.feeds_names(task.planned.name)) {
            script.or(scope)
        } else {
            scope
        }
    }

    /// Slot demand for `engine_check::consumer_slot`. A single running module can
    /// reserve the full pool, leaving no room for Heads or Bodies.
    pub(crate) fn runnable_upstream(&self) -> usize {
        let waiting_scripts = self.scripts.active_scripts() - self.scripts.running.len();
        let waiting_names = self.names.active_names() - self.names.running_len();
        self.scripts.slots.used() + waiting_scripts + waiting_names
    }

    /// Highest-priority ALREADY-FINISHED task across Scripts and Names.
    fn first_ready(&self, names: &NamesStage<'_>) -> Option<EngineTask> {
        let script = self.scripts.first_ready();
        let scope = self.names.first_ready();
        if self.scripts.urgent_ready() || !scope.map_or(false, |task| names.feeds_names(task.planned.name)) {
            script.or(scope)
        } else {
            scope
        }
    }

    /// Waits for ANY ready completion (never head-of-line blocking on a hash-first or wave-wide
    /// straggler), drains all currently finished workers without refilling ahead of readers,
    /// files the highest-priority ready task along with any other ALREADY-FINISHED siblings in its
    /// `Phase`, and returns that `Phase` so downstream dependents admit immediately.
    pub(crate) fn collect<'f: 's>(
        &mut self, cx: &Cx, scripts: &mut ScriptsStage<'f>, names: &mut NamesStage<'f>,
        store: &mut dyn crate::store::Store<'_>, handles: &Handles<'s, 'f>,
        entered: &mut SVec<'_, EngineTask>, buffer: &mut Buffer<'a>, times: &mut crate::engine_times::Times,
        alloc: SharedAlloc<'a>, frame: &'f Frame,
    ) -> Result<blaze_engine::Phase, CliError> {
        let board = handles.board;
        let clock = &handles.env.clock;
        while self.first_ready(names).is_none() {
            // Both queues have just dispatched all work that can use a free slot.
            // Only submitted workers can signal the shared completion parker.
            let running = check_pipeline_stall(self.scripts.running.len() + self.names.running_len(), || {
                let scripts = self.scripts.queued_len();
                if scripts > 0 {
                    (Stage::Scripts, scripts, self.scripts.first().map(|task| task.planned.name))
                } else {
                    (Stage::Names, self.names.queued_len(), self.names.first().map(|task| task.planned.name))
                }
            })?;
            let observed_name = || self.names.has_completion();
            #[cfg(test)]
            let virtual_order = match (self.names.next_tick(), self.scripts.next_tick()) {
                (Some(n), Some(s)) => Some(n < s),
                (Some(_), None) => Some(true),
                (None, Some(_)) if !self.names.has_completion() => Some(false),
                (None, Some(_)) | (None, None) => None,
            };
            #[cfg(not(test))]
            let virtual_order: Option<bool> = None;
            let wait = board.enter_coordinator(CoordinatorOp::CollectWait, board.now(clock));
            let take_name = if let Some(take_name) = virtual_order {
                take_name
            } else {
                wait_finished(
                    cx,
                    clock,
                    self.scripts.waiter(),
                    || observed_name() || self.scripts.has_completion(),
                    "a Names or Scripts worker to finish",
                    running.get(),
                )?;
                observed_name()
            };
            if take_name {
                self.names.observe_next(cx)?;
            } else {
                scripts.observe_next(cx, handles, &mut self.scripts, frame, store, names)?;
            }
            drop(wait);
        }
        // Drain any other already-finished workers (real clock only; simulated tests advance
        // one virtual tick at a time via `virtual_order`) before selecting the next reader frontier.
        #[cfg(test)]
        let simulated = runner_clock().is_some();
        #[cfg(not(test))]
        let simulated = false;
        if !simulated {
            while self.names.has_completion() {
                self.names.observe_next(cx)?;
            }
            while self.scripts.has_completion() {
                scripts.observe_next(cx, handles, &mut self.scripts, frame, store, names)?;
            }
        }
        let chosen = self.first_ready(names).ok_or_else(|| CliError::Text {
            what: "the pipeline observed a completion yet no task is ready to file (engine_scripts.rs)",
        })?;
        let phase = chosen.planned.phase;
        let is_script_phase = phase.stage == Stage::Scripts;
        let mut task = chosen;
        loop {
            let name = task.planned.name;
            debug_assert!(
                if is_script_phase { self.scripts.is_finished(name) } else { self.names.is_finished(name) },
                "the pipeline selected {name:?} for filing before observing its answer",
            );
            let feeds = !is_script_phase && names.feeds_names(name);
            if is_script_phase {
                scripts.finish(handles, names, &mut self.scripts, name, buffer, times, alloc, frame)?;
                self.names_readiness.note_script_finished();
            } else {
                self.names.finish(cx, name, names, buffer, times, frame)?;
                if let Some(at) = names.names.as_ref().and_then(|world| world.crate_at(name.subject)) {
                    self.names_readiness.note_crate_finished(at);
                }
            }
            entered.push(task);
            // A script or proc-macro module may immediately release a reader, including one in the same Names wave.
            if matches!(name.kind, Kind::Script | Kind::MacroModule) {
                break;
            }
            let next = if is_script_phase {
                self.scripts.next_ready_in_phase(phase)
            } else {
                self.names.next_ready_in_phase(phase, feeds)
            };
            let Some(next) = next else { break };
            task = next;
        }
        Ok(phase)
    }

    pub(crate) fn drain(&mut self, cx: &Cx) -> Result<(), CliError> {
        let names_waited = self.names.wait_running(cx);
        let scripts_waited = self.scripts.wait_running(cx);
        let names_joined = self.names.drain(cx);
        let scripts_joined = self.scripts.drain(cx);
        // A join's stop first, then a wait's, each stage Names first (as `joined.and(stopped)`
        // ranked them); the later ones ignored by name, never dropped unread.
        crate::engine_names::first_stop4(names_joined, scripts_joined, names_waited, scripts_waited)
    }
}

/// After dispatch, a collect with no ready result can only wait on submitted workers.
fn check_pipeline_stall(
    running: usize,
    pending: impl FnOnce() -> (Stage, usize, Option<Name>),
) -> Result<NonZeroUsize, EngineCheckError> {
    if let Some(running) = NonZeroUsize::new(running) {
        return Ok(running);
    }
    let (stage, pending, first) = pending();
    Err(EngineCheckError::Stalled { stage, pending, first })
}

/// Computes deterministic LPT heaviest-first priority weights for every `ProcMacro` and
/// `BuildScript` unit in `graph`: prioritizes `syn`-bearing and high-closure / high-fanout
/// proc-macros (e.g. `serde_derive`) so they lead warmup at `t = 0` on all cores and populate
/// `SharedNativeCodeCache` + `WaveDepScopeCache` for the remaining proc-macros in the wave.
fn compute_module_weights<'s>(
    graph: &blaze_unit_graph::UnitGraph<'_>,
    out_frame: &'s Frame,
    scratch: &Frame,
) -> (Vec<u32, &'s Frame>, Vec<(ContentId, u32), &'s Frame>) {
    let n = graph.units.len();
    let mut rev_degree = Vec::with_capacity_in(n, scratch);
    rev_degree.resize(n, 0u32);
    for u in graph.units.iter() {
        for dep in u.deps.iter() {
            if let Some(slot) = rev_degree.get_mut(dep.unit.index()) {
                *slot = slot.saturating_add(1);
            }
        }
    }
    let mut unit_weights = Vec::with_capacity_in(n, out_frame);
    unit_weights.resize(n, 0u32);
    let mut macro_weights: Vec<(ContentId, u32), &'s Frame> = Vec::new_in(out_frame);
    let mut seen_epoch = Vec::with_capacity_in(n, scratch);
    seen_epoch.resize(n, 0u32);
    let mut stack: Vec<usize, &Frame> = Vec::new_in(scratch);
    let mut epoch = 0u32;

    for (idx, u) in graph.units.iter().enumerate() {
        if !matches!(
            u.kind,
            blaze_unit_graph::UnitKind::ProcMacro | blaze_unit_graph::UnitKind::BuildScript
        ) {
            continue;
        }
        epoch = epoch.wrapping_add(1);
        if epoch == 0 {
            seen_epoch.fill(0);
            epoch = 1;
        }
        stack.clear();
        stack.push(idx);
        if let Some(slot) = seen_epoch.get_mut(idx) {
            *slot = epoch;
        }
        let mut closure_count = 0u32;
        let mut uses_syn = false;
        while let Some(cur) = stack.pop() {
            closure_count = closure_count.saturating_add(1);
            let Some(cu) = graph.units.get(cur) else { continue };
            if cu.name.as_str() == "syn" {
                uses_syn = true;
            }
            for dep in cu.deps.iter() {
                let di = dep.unit.index();
                let Some(du) = graph.units.get(di) else { continue };
                if matches!(
                    du.kind,
                    blaze_unit_graph::UnitKind::Lib | blaze_unit_graph::UnitKind::ProcMacro
                ) && seen_epoch.get(di).copied() != Some(epoch)
                {
                    if let Some(slot) = seen_epoch.get_mut(di) {
                        *slot = epoch;
                    }
                    stack.push(di);
                }
            }
        }
        let rev = rev_degree.get(idx).copied().unwrap_or(0);
        let mut weight = closure_count.saturating_mul(64).saturating_add(rev);
        if uses_syn {
            weight = weight.saturating_add(4096);
        }
        if matches!(u.kind, blaze_unit_graph::UnitKind::ProcMacro) {
            weight = weight.saturating_add(1024);
            macro_weights.push((crate::macros::subject(u), weight));
        }
        if let Some(slot) = unit_weights.get_mut(idx) {
            *slot = weight;
        }
    }
    // Keep the heaviest weight when multiple proc-macro units share one subject.
    macro_weights.sort_unstable_by(|(sa, wa), (sb, wb)| sa.cmp(sb).then_with(|| wb.cmp(wa)));
    macro_weights.dedup_by_key(|(s, _)| *s);
    (unit_weights, macro_weights)
}

fn next_dispatchable_from(
    waiting: &BTreeMap<(ScriptLane, bool, Name), EngineTask, &Frame>,
    native_running: usize,
    max_native_roots: usize,
) -> Option<(ScriptLane, bool, Name)> {
    waiting
        .keys()
        .find(|(lane, _, _)| lane.can_dispatch(native_running, max_native_roots))
        .copied()
}

#[derive(Clone, Copy, Default)]
struct FastWork {
    scripts_ready: bool,
    names_ready: bool,
    running: usize,
}

#[derive(Debug, PartialEq, Eq)]
enum Admission<K> {
    Start(K, usize),
    /// Maximum number of additional one-slot jobs safe to admit now.
    Fast(usize),
}

/// Pick the heaviest eligible compile. An existing fast worker already occupies
/// the overlap slot. When draining, count only fast workers against headroom:
/// running compiles will release their reservations without any fast admission.
fn cold_admission<K: Copy, V>(
    waiting: &BTreeMap<K, V, &Frame>,
    eligible_mode: impl Fn(&V) -> Option<crate::native_module_compile::CompileMode>,
    pool: &PoolSlots,
    running_by_mode: &[usize; 2],
    warmed: &[bool; 2],
    fast: FastWork,
) -> Admission<K> {
    let width = pool.width;
    let free = pool.free_slots();
    let overlap = width > 1 && (fast.scripts_ready || fast.names_ready);
    let available = free.saturating_sub(usize::from(overlap && fast.running == 0));
    let target = width - usize::from(overlap);
    let running = running_by_mode.iter().sum::<usize>();
    let steady_max = crate::native_module_compile::steady_max_compiles(width);
    let steady = crate::native_module_compile::steady_worker_budget(width).min(target);
    let mut headroom = free;
    for (&key, job) in waiting.iter() {
        // A source retry occupies a native root as well as compiler slots.
        // A blocked retry must not withhold headroom from other lanes.
        let Some(mode) = eligible_mode(job) else { continue };
        let mode = mode.index();
        let desired = if warmed[mode] {
            if running >= steady_max {
                continue;
            }
            steady
        } else {
            if running_by_mode[mode] != 0 {
                continue;
            }
            target
        };
        if available >= desired || pool.used() == 0 {
            let slots = if !warmed[mode] || (running == 0 && waiting.len() == 1) {
                available
            } else {
                desired
            };
            return Admission::Start(key, slots);
        }
        headroom = headroom.min((width - desired).saturating_sub(fast.running));
    }
    Admission::Fast(headroom)
}

#[cfg(test)]
mod readiness_tests {
    use super::{
        Admission, BTreeMap, ContentId, EngineCheckError, EngineTask, FastWork, FetchEnv, Frame,
        Key, Kind, LookupPlan, ModuleJob, NR_IN_FLIGHT, NR_SELF_UNSETTLED, NR_UNSETTLED, Name,
        NamesReadiness, Notice, Phase, Planned, PoolSlots, Ran, Reservation, ScopedModuleSets,
        ScriptLane, ScriptReady, ScriptsStage, Stage, UnitId, build_scripts, check_pipeline_stall,
        classify_dep_probe_tags, cold_admission, compute_module_weights, has_unscoped_proc_macros,
        next_dispatchable_from, patched_record,
    };

    #[test]
    fn wave_notices_count_coalesced_completions_and_rejected_jobs() {
        let waiter = blaze_core::wait::Parker::new();
        let completed = bstd::sync::Seq::new();
        let accepted = Notice::Wave { completed: &completed, waiter: &waiter };
        let rejected = Notice::Wave { completed: &completed, waiter: &waiter };
        let pending = Notice::Wave { completed: &completed, waiter: &waiter };
        drop(rejected);
        drop(accepted);
        // Both notifications can arrive before the coordinator consumes the first wake.
        assert_eq!(completed.now(), 2);
        drop(pending);
        assert_eq!(completed.now(), 3);
    }

    #[test]
    fn ripgrep_registry_scripts_publish_fast_path_records() {
        // rg 16.0.0 on arm64 macOS. The encoding_rs recipe consumes rustversion.
        let alloc = blaze_own::testing::heap().alloc();
        let (rustc_minor, is_nightly) = build_scripts::pinned_rustc_info().unwrap();
        for (crate_name, version, checksum) in [
            ("anyhow", "1.0.104", "330a5ed07fa54e4702c9d6c4174f74427fc0ef6e214bbd677ae50a5099946470"),
            ("crossbeam-deque", "0.8.8", "622f3fc73690be383c7214310406f28a90e6edeadc3cea882f9d71e495b9711a"),
            ("crossbeam-epoch", "0.9.21", "dc74980687109a3b14c72fd458107bf0baa1da1a1a805e178d15501ba9b86d9d"),
            ("crossbeam-utils", "0.8.23", "a31eee39dddec8330830986fcd7625edb5a24ec90ea038215273bbc3adb08ac6"),
            ("encoding_rs", "0.8.44", "89253175e704ab869b04f9db224d38630e0211a53841a79181deae0889e169f5"),
            ("libc", "0.2.191", "65cd87c9a6d60536580b316ad985726104730a5151c99845f2490428ef91240a"),
            ("serde", "1.0.229", "4148590afebada386688f18773da617792bf2ef03ffc1e4cbd2b1d45b023e0ba"),
            ("serde_core", "1.0.229", "67dca2c9c51e58a4791a4b1ed58308b39c64224d349a935ab5039aa360942a48"),
            ("serde_json", "1.0.154", "e7e9cc8b1b85264074fbcc02a88680c4096b1e47df8f739dceb03bf482f04bd6"),
            ("zmij", "1.0.23", "29666d0abbfad1e3dc4dcf6144730dd3a3ab225bbbdac83319345b1b44ccfc1b"),
        ] {
            let name = Name::new(Kind::Script, ContentId::of("script fixture", crate_name.as_bytes()));
            let features: &[&str] = match crate_name {
                "encoding_rs" => &["alloc", "default"],
                "crossbeam-epoch" => &["alloc", "std"],
                "zmij" => &[],
                _other => &["default", "std"],
            };
            let input = build_scripts::BuildScriptPatchInput {
                crate_name, version, features, target: "aarch64-apple-darwin",
                rustc_minor, is_nightly, has_custom_env_override: false,
            };
            assert!(build_scripts::matches_audited_archive(crate_name, version, checksum), "{crate_name}");
            assert!(!build_scripts::matches_audited_archive(crate_name, version, "edited"));
            let mut samples = [std::time::Duration::ZERO; 7];
            for sample in &mut samples {
                let start = std::time::Instant::now();
                let patched = build_scripts::try_patch_build_script(&input).expect("audited script");
                let ran = patched_record(name, crate_name, &patched, "/out", alloc).expect("valid Cargo directives");
                *sample = start.elapsed();
                assert!(matches!(ran, Ran::FastPath(_)), "{crate_name} requested a native module");
            }
            samples.sort_unstable();
            if !cfg!(debug_assertions) {
                assert!(samples[3].as_micros() < 1000, "{crate_name} median {:?}", samples[3]);
            }
        }
    }

    #[test]
    fn names_readiness_countdown_skips_scans_for_leaves_and_unblocks_dependents_in_o_out_degree() {
        // Diamond DAG + unrelated leaf:
        //   0 (root_a) -> 2 (mid) -> 3 (top)
        //   1 (root_b) -> 2 (mid)
        //   4 (leaf_free): no deps, no dependents
        let edges: [&[usize]; 5] = [&[], &[], &[0, 1], &[2], &[]];
        let frame = Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("readiness test frame");
        let dag = crate::engine_names::build_names_dag(edges.len(), |_| true, |at| edges[at].iter().copied(), |_| false, &frame).expect("acyclic");

        // Cold build: all 5 crates initially pending.
        let mut r = NamesReadiness::new(&frame);
        with alloc = frame.arena().alloc() { r.states.resize(5, (0, NR_SELF_UNSETTLED)); }
        for &u_u32 in dag.topo() {
            let u = usize::try_from(u_u32).expect("small");
            let mut left = 0u32;
            for &g_u32 in dag.deps_of(u) {
                let g = usize::try_from(g_u32).expect("small");
                if (r.states.column::<1>()[g] & NR_UNSETTLED) != 0 {
                    left += 1;
                }
            }
            let (slot_left, flags) = r.states.get_mut(u).expect("valid crate index");
            *slot_left = left;
            let self_u = (*flags & NR_SELF_UNSETTLED) != 0;
            if self_u || left > 0 {
                *flags |= NR_UNSETTLED;
            } else {
                *flags &= !NR_UNSETTLED;
            }
            if self_u && left == 0 {
                r.ready_pending += 1;
            }
        }
        r.initialized = true;

        assert_eq!(r.states.column::<0>(), &[0, 0, 2, 1, 0]);
        assert_eq!(r.ready_pending, 3);
        assert!(r.is_ready(0) && r.is_ready(1) && r.is_ready(4));
        assert!(!r.is_ready(2) && !r.is_ready(3));

        // Admit roots 0, 1, 4.
        for at in [0usize, 1, 4] {
            r.states.column_mut::<1>()[at] |= NR_IN_FLIGHT;
            r.ready_pending -= 1;
        }
        assert!(!r.needs_engine_scan());

        // Finishing pure leaf 4 triggers ZERO engine scans.
        r.note_crate_finished(4);
        r.pre_cascade(&dag);
        assert!(!r.needs_engine_scan(), "pure leaf completion must not trigger an engine scan");
        assert_eq!(r.states.column::<0>(), &[0, 0, 2, 1, 0]);

        // Finishing root 0 decrements mid(2) from 2 -> 1 (still blocked): ZERO engine scans.
        r.note_crate_finished(0);
        r.pre_cascade(&dag);
        assert!(!r.needs_engine_scan(), "partial dep completion (deps_left 2 -> 1) must not trigger a scan");
        assert_eq!(r.states.column::<0>()[2], 1);
        assert!(!r.is_ready(2));

        // Finishing root 1 decrements mid(2) from 1 -> 0: immediately unblocks mid(2)!
        r.note_crate_finished(1);
        r.pre_cascade(&dag);
        assert!(r.needs_engine_scan());
        assert_eq!(r.ready_pending, 1);
        assert!(r.is_ready(2));
        assert!(!r.is_ready(3));

        // Admit mid(2), then finish it -> unblocks top(3).
        r.states.column_mut::<1>()[2] |= NR_IN_FLIGHT;
        r.ready_pending -= 1;
        r.note_crate_finished(2);
        r.pre_cascade(&dag);
        assert!(r.needs_engine_scan());
        assert_eq!(r.ready_pending, 1);
        assert!(r.is_ready(3));
    }

    #[test]
    fn proc_lookup_lane_dispatches_concurrently_and_blocks_names_until_settled() {
        let frame = Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("queue test frame");
        let mut waiting = BTreeMap::new_in(&frame);

        for i in 0u8..4 {
            let id = ContentId::of("proc-lookup-test", &[i]);
            let name = Name::new(Kind::MacroModule, id);
            let task = EngineTask {
                planned: Planned { name, phase: Phase::new(Stage::Scripts, 0), source: id, file: name },
                key: Key(id),
            };
            waiting.insert((ScriptLane::ProcLookup, false, name), task);
        }
        // Also queue an `Other` build-script task to verify `ProcLookup` schedules ahead of it.
        let other_id = ContentId::of("proc-lookup-test", &[99]);
        let other_name = Name::new(Kind::MacroModule, other_id);
        waiting.insert(
            (ScriptLane::Other, false, other_name),
            EngineTask {
                planned: Planned { name: other_name, phase: Phase::new(Stage::Scripts, 0), source: other_id, file: other_name },
                key: Key(other_id),
            },
        );

        // All 4 proc-macro lookups must be dispatchable concurrently (never serialized at 1).
        for _ in 0..4usize {
            let next = next_dispatchable_from(&waiting, 0, 4).expect("another ProcLookup must be dispatchable concurrently");
            assert_eq!(next.0, ScriptLane::ProcLookup);
            waiting.remove(&next);
        }
        assert_eq!(next_dispatchable_from(&waiting, 0, 4).map(|k| k.0), Some(ScriptLane::Other));

        // Per-crate `NamesReadiness` blocking:
        //   0 (free):           unrelated crate -> ready immediately while MacroModules are pending
        //   1 (pm):             proc-macro crate blocked by `mm_pm`
        //   2 (app):            depends on `pm` -> blocked until `mm_pm` AND `pm` settle
        //   3 (pm_with_script): proc-macro crate with build.rs -> blocked by BOTH `mm_both` and `script_both`
        //   4 (app2):           depends on `pm_with_script`
        let edges: [&[usize]; 5] = [&[], &[], &[1], &[], &[3]];
        let dag = crate::engine_names::build_names_dag(
            edges.len(),
            |_| true,
            |at| edges[at].iter().copied(),
            |at| at == 1 || at == 3,
            &frame,
        )
        .expect("acyclic");
        assert!(!dag.uses_proc_macro(0));
        assert!(dag.uses_proc_macro(1) && dag.uses_proc_macro(2));
        assert!(dag.uses_proc_macro(3) && dag.uses_proc_macro(4));

        let mm_pm = Name::new(Kind::MacroModule, ContentId::of("readiness-mm", b"pm"));
        let mm_both = Name::new(Kind::MacroModule, ContentId::of("readiness-mm", b"pm_with_script"));
        let script_both = Name::new(Kind::Script, ContentId::of("readiness-script", b"pm_with_script"));

        let mut r = NamesReadiness::new(&frame);
        with alloc = frame.arena().alloc() {
            r.states.resize(5, (0, NR_SELF_UNSETTLED));
            r.states.column_mut::<0>()[1] = 1;
            r.script_blocked.push((1, mm_pm));
            r.states.column_mut::<0>()[3] = 2;
            r.script_blocked.push((3, script_both));
            r.script_blocked.push((3, mm_both));
        }
        for &u_u32 in dag.topo() {
            let u = usize::try_from(u_u32).expect("small");
            let mut left = r.states.column::<0>()[u];
            for &g_u32 in dag.deps_of(u) {
                let g = usize::try_from(g_u32).expect("small");
                if (r.states.column::<1>()[g] & NR_UNSETTLED) != 0 {
                    left = left.saturating_add(1);
                }
            }
            let (slot_left, flags) = r.states.get_mut(u).expect("valid crate index");
            *slot_left = left;
            let self_u = (*flags & NR_SELF_UNSETTLED) != 0;
            if self_u || left > 0 {
                *flags |= NR_UNSETTLED;
            } else {
                *flags &= !NR_UNSETTLED;
            }
            if self_u && left == 0 {
                r.ready_pending += 1;
            }
        }
        r.initialized = true;

        // Unrelated crate 0 is ready immediately; proc-macro crates and their dependents stay blocked.
        assert_eq!(r.states.column::<0>(), &[0, 1, 1, 2, 1]);
        assert!(r.is_ready(0), "unrelated crate must not wait on pending MacroModules");
        assert!(!r.is_ready(1) && !r.is_ready(2) && !r.is_ready(3) && !r.is_ready(4));
        assert_eq!(r.ready_pending, 1);

        let scripts = ScriptsStage::new(&frame);
        let mut script_reads = ScriptReady::new(&frame);

        // Settle `mm_pm`: unblocks `pm` (1), keeps `app` (2) blocked until `pm` finishes.
        r.note_script_finished();
        script_reads.clear();
        r.recheck_producers(&scripts, &|n| n == mm_both || n == script_both, &mut script_reads, false);
        assert!(r.is_ready(1), "pm unblocks as soon as its MacroModule settles");
        assert!(!r.is_ready(2), "app still waits for pm's CrateScope");
        assert!(!r.is_ready(3), "pm_with_script still waits for both producers");

        // Admit and finish `pm` (1): cascades to unblock `app` (2).
        r.states.column_mut::<1>()[1] |= NR_IN_FLIGHT;
        r.ready_pending -= 1;
        r.note_crate_finished(1);
        r.pre_cascade(&dag);
        assert!(r.is_ready(2), "app unblocks once pm finishes");

        // Settle only `mm_both`: `pm_with_script` (3) drops from 2 -> 1 and stays blocked on `script_both`.
        r.note_script_finished();
        script_reads.clear();
        r.recheck_producers(&scripts, &|n| n == script_both, &mut script_reads, false);
        assert_eq!(r.states.column::<0>()[3], 1);
        assert!(!r.is_ready(3), "proc-macro crate with build.rs must wait until BOTH MacroModule and Script settle");

        // Settle `script_both`: `pm_with_script` (3) drops from 1 -> 0 and unblocks.
        r.note_script_finished();
        script_reads.clear();
        r.recheck_producers(&scripts, &|_| false, &mut script_reads, false);
        assert_eq!(r.states.column::<0>()[3], 0);
        assert!(r.is_ready(3), "pm_with_script unblocks once both MacroModule and Script settle");
        assert!(!r.is_ready(4), "app2 still waits for pm_with_script's CrateScope");

        // Finish `pm_with_script` (3): cascades to unblock `app2` (4).
        r.states.column_mut::<1>()[3] |= NR_IN_FLIGHT;
        r.ready_pending -= 1;
        r.note_crate_finished(3);
        r.pre_cascade(&dag);
        assert!(r.is_ready(4));
    }

    #[test]
    fn pipeline_refuses_to_wait_when_pending_tasks_have_no_producer() {
        let subject = Name::units().subject;
        for (stage, pending, kind) in [(Stage::Names, 7, Kind::CrateScope), (Stage::Scripts, 4, Kind::Script)] {
            let task = Name::new(kind, subject);
            let queued = || (stage, pending, Some(task));
            assert!(check_pipeline_stall(1, queued).is_ok());
            let error = check_pipeline_stall(0, queued).expect_err("zero producers must fail before parking");
            assert!(matches!(
                &error,
                EngineCheckError::Stalled { stage: got_stage, pending: got_pending, first: Some(first) }
                    if *got_stage == stage && *got_pending == pending && *first == task
            ));
            let rendered = std::format!("{error}");
            assert_eq!(rendered, std::format!(
                "stage {stage:?} stalled with {pending} pending task(s) and no runnable producer. First stuck task {task:?}"
            ));
        }
    }

    #[test]
    fn standalone_proc_macro_in_list_macros_enables_dep_probe_planning() {
        fn encode_empty_with_macros<'a>(
            macros: &[[u8; 32]],
        ) -> crate::guarded::Scratch<'a, u8> using alloc: blaze_own::Alloc<'a> {
            let mut out = crate::guarded::Scratch::new();
            out.extend_from_slice(b"BZCL");
            out.extend_from_slice(&blaze_world::crate_list::VERSION.to_le_bytes());
            out.extend_from_slice(&[0, 0]);
            out.extend_from_slice(&0u32.to_le_bytes()); // n (crate rows)
            out.extend_from_slice(&0u32.to_le_bytes()); // d (deps)
            out.extend_from_slice(&0u32.to_le_bytes()); // h (string heap)
            for _ in 0..5 {
                out.extend_from_slice(&blaze_world::crate_list::NONE.to_le_bytes());
            }
            for _ in 0..5 {
                out.extend_from_slice(&0u32.to_le_bytes()); // t, c, m, u, q
            }
            let p = u32::try_from(macros.len()).expect("macro count fits u32");
            out.extend_from_slice(&p.to_le_bytes()); // p (macros)
            for subject in macros {
                out.extend_from_slice(subject);
            }
            out
        }

        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let standalone_subject = crate::macros::subject_of("thiserror-impl", "2.0.21");
        let bytes_with = with alloc = alloc { encode_empty_with_macros(&[standalone_subject.0]) };
        let list_with = blaze_world::crate_list::CrateList::open(&bytes_with).expect("open list_with");
        bstd::test::assert_eq!(
            blaze_world::crate_list::CrateGraph::len(&list_with), 0,
            "standalone proc-macro has no target row in CrateList"
        );
        assert!(
            has_unscoped_proc_macros(&list_with, &[]),
            "standalone proc-macro in list.macros() must trigger dep-probe planning"
        );
        assert!(
            !has_unscoped_proc_macros(&list_with, &[standalone_subject]),
            "an elided standalone proc-macro must skip dep-probe planning"
        );

        let bytes_empty = with alloc = alloc { encode_empty_with_macros(&[]) };
        let list_empty = blaze_world::crate_list::CrateList::open(&bytes_empty).expect("open list_empty");
        assert!(
            !has_unscoped_proc_macros(&list_empty, &[]),
            "workspace with no proc-macros must skip dep-probe planning"
        );
    }

    #[test]
    fn classify_dep_probe_tags_skips_pruned_dev_and_opt_build_scripts() {
        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(79, bstd::io::Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("sim cx");
        let env = FetchEnv {
            clock: io.need_clock().expect("sim clock"),
            checkout: "",
            served: crate::engine_script_reads::Served::Simulated,
            cert_file: None,
            cert_dir: None,
            rustflags: blaze_manifest::rustflags::RustflagsEnv::default(),
            home: Some("/h"),
            blaze_home: None,
            cargo_home: None,
            start: None,
            toolchain: blaze_toolchain::PINNED,
            fs: io.need_fs().expect("sim fs"),
            sdk: crate::sdk::NONE_IN_TESTS,
            linux_sysroot: Ok(None),
            linux_sysroot_env: crate::sdk::LinuxSysrootEnv::default(),
            exe_dir: Err(crate::fetch::ExeDirWhy::NotRead),
            lan_peer: crate::fetch::LanPeerConfig::DISABLED,
            shelf_mode: blaze_proc_macro::clang_shelf::ShelfMode::Offline,
            target: crate::graph::TargetTriple::host().unwrap_or(crate::graph::TargetTriple::Aarch64AppleDarwin),
            target_given: false,
            target_sysroot_env: None,
            heap: blaze_own::testing::heap(),
        };
        let frame = Frame::with_reserve(2 << 20, bstd::mem::Tag::Other).expect("frame");
        let erased = blaze_own::Erased::new(&frame);
        let a = erased.handle();
        fn make_unit<'a>(
            a: blaze_own::Alloc<'a>,
            pkg: u32,
            name: &str,
            kind: blaze_unit_graph::UnitKind<'a>,
            deps: &[u32],
            bs: Option<u32>,
        ) -> blaze_unit_graph::Unit<'a> {
            let mut dep_vec = blaze_unit_graph::scratch(a);
            for &d in deps {
                dep_vec.push(blaze_unit_graph::UnitDep {
                    name: blaze_own::String::from_str_in("dep_lib", a),
                    unit: UnitId(d),
                });
            }
            blaze_unit_graph::Unit {
                package: blaze_manifest::lock::LockId(pkg),
                name: blaze_own::String::from_str_in(name, a),
                version: blaze_own::String::from_str_in("0.1.0", a),
                kind,
                for_host: true,
                feature_side: blaze_unit_graph::HostFeatureSide::Target,
                edition: edition::PackageEdition::of_manifest("2024").expect("edition"),
                crate_name: blaze_own::String::from_str_in(name, a),
                root: blaze_own::String::from_str_in("build.rs", a),
                features: blaze_unit_graph::scratch(a),
                cfg: blaze_unit_graph::scratch(a),
                deps: dep_vec,
                build_script: bs.map(UnitId),
                links: None,
            }
        }
        let mut units = blaze_unit_graph::scratch(a);
        units.push(make_unit(a, 0, "dep_lib", blaze_unit_graph::UnitKind::BuildScript, &[], None));
        units.push(make_unit(a, 0, "dep_lib", blaze_unit_graph::UnitKind::Lib, &[], Some(0)));
        units.push(make_unit(a, 1, "broken_dev", blaze_unit_graph::UnitKind::BuildScript, &[1], None));
        units.push(make_unit(a, 2, "opt_dep", blaze_unit_graph::UnitKind::BuildScript, &[1], None));
        let graph = blaze_unit_graph::UnitGraph {
            resolver: blaze_unit_graph::Resolver::V2,
            units,
            meta: blaze_unit_graph::scratch(a),
            left_out: blaze_unit_graph::scratch(a),
        };
        let broken_subj = ContentId::of("test-script-module", b"broken_dev");
        let opt_subj = ContentId::of("test-script-module", b"opt_dep");
        let script_units = [(broken_subj, UnitId(2)), (opt_subj, UnitId(3))];

        // 1. Pruned scope (`ScopedModuleSets` empty): 0 script modules classified and 0 probe init.
        let holder = crate::scripts::SharedCommandProbes::new();
        let empty_sets = ScopedModuleSets { scripts: &[], script_modules: &[], macro_modules: &[] };
        let pruned = classify_dep_probe_tags(
            &cx,
            &graph,
            false,
            &[],
            &script_units,
            Some(&empty_sets),
            holder.with_env(&env),
            &frame,
        );
        assert!(pruned.script_modules.is_empty(), "pruned dev/opt build scripts must not be classified");
        assert!(pruned.proc_macros.is_empty());
        assert!(!holder.c_probes_initialized(), "pruned build scripts must not initialize probes");

        // 2. Negative control: when ONLY `broken_subj` is in `ScopedModuleSets`, only `broken_subj`
        //    is classified and `opt_subj` stays excluded.
        let holder_ctrl = crate::scripts::SharedCommandProbes::new();
        let ctrl_sets = ScopedModuleSets { scripts: &[], script_modules: &[broken_subj], macro_modules: &[] };
        let ctrl = classify_dep_probe_tags(
            &cx,
            &graph,
            false,
            &[],
            &script_units,
            Some(&ctrl_sets),
            holder_ctrl.with_env(&env),
            &frame,
        );
        bstd::test::assert_eq!(ctrl.script_modules.len(), 1);
        bstd::test::assert_eq!(ctrl.script_modules[0].0, broken_subj);
    }

    #[test]
    fn pool_slots_multi_slot_reservation_and_release() {
        let slots = PoolSlots { width: 14, used: core::cell::Cell::new(0) };
        assert!(slots.free());
        assert_eq!(slots.free_slots(), 14);
        assert_eq!(slots.used(), 0);

        // Warmup leader reserves all 14 slots so 13 bstd::task::Pool threads stay genuinely idle
        // for `BatchWalkDriver`'s `scope.must_overlap` without Names/Scripts oversubscription.
        assert!(slots.take_n(14));
        assert!(!slots.free());
        assert_eq!(slots.free_slots(), 0);
        assert_eq!(slots.used(), 14);
        assert!(slots.release_n(14));
        assert_eq!(slots.free_slots(), 14);

        // Steady state on 14 workers: 6 concurrent compiles reserve `steady_worker_budget(14) == 2` each.
        let steady = crate::native_module_compile::steady_worker_budget(14);
        assert_eq!(steady, 2);
        assert!(slots.take_n(steady));
        assert_eq!(slots.free_slots(), 12);
        assert!(slots.take_n(steady));
        assert_eq!(slots.free_slots(), 10);
        assert!(slots.release_n(steady));
        assert_eq!(slots.free_slots(), 12);
        assert!(slots.release_n(steady));
        assert_eq!(slots.free_slots(), 14);
    }

    #[test]
    fn cold_leader_overlaps_fast_work_and_seven_modules_refill_without_a_barrier() -> Result<(), crate::CliError> {
        use crate::native_module_compile::{CompileMode, steady_max_compiles};
        let frame = Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("frame");
        let mode = CompileMode::BuildScript;
        let m = mode.index();
        for width in [1, 2, 3, 4, 8, 12, 18] {
            for fast in [
                FastWork::default(),
                FastWork { scripts_ready: true, ..FastWork::default() },
                FastWork { names_ready: true, ..FastWork::default() },
            ] {
                let pool = PoolSlots { width, used: core::cell::Cell::new(0) };
                let mut waiting = BTreeMap::new_in(&frame);
                for key in 0usize..7 {
                    waiting.insert(key, mode);
                }
                let mut running = [0; 2];
                let mut warmed = [false; 2];
                let overlap = usize::from(width > 1 && (fast.scripts_ready || fast.names_ready));
                let leader = width - overlap;
                if width > 1 {
                    // Stop replacing fast workers once only the overlap slot may stay occupied.
                    assert!(pool.take_n(width));
                    for used in (1..=width).rev() {
                        let busy = FastWork { running: used, ..fast };
                        let choice = cold_admission(&waiting, |&m| Some(m), &pool, &running, &warmed, busy);
                        if used == overlap {
                            assert_eq!(choice, Admission::Start(0, leader));
                        } else {
                            assert_eq!(choice, Admission::Fast(0));
                        }
                        pool.release()?;
                    }
                }
                assert_eq!(cold_admission(&waiting, |&m| Some(m), &pool, &running, &warmed, fast), Admission::Start(0, leader));
                waiting.remove(&0);
                assert!(pool.take_n(leader));
                running[m] = 1;
                assert_eq!(cold_admission(&waiting, |&m| Some(m), &pool, &running, &warmed, fast), Admission::Fast(overlap));
                if overlap != 0 {
                    pool.take()?;
                }
                assert_eq!(pool.used(), width);
                assert!(pool.release_n(leader));
                running[m] = 0;
                warmed[m] = true;
                if overlap != 0 {
                    pool.release()?;
                }

                // Complete one job per step. Refill before the other workers finish.
                let mut active = BTreeMap::new_in(&frame);
                for finished in 1usize..7 {
                    while let Admission::Start(key, slots) = cold_admission(
                        &waiting, |&m| Some(m), &pool, &running, &warmed, FastWork::default(),
                    ) {
                        assert!(slots > 0 && slots <= pool.free_slots());
                        assert_eq!(waiting.remove(&key), Some(mode));
                        assert!(pool.take_n(slots));
                        running[m] += 1;
                        active.insert(key, slots);
                    }
                    assert_eq!(active.len(), steady_max_compiles(width).min(7 - finished));
                    let (key, slots) = active.pop_first().expect("a worker can always complete");
                    assert_eq!(key, finished);
                    assert!(pool.release_n(slots));
                    running[m] -= 1;
                }
                assert!(waiting.is_empty() && active.is_empty());
                assert_eq!(pool.used(), 0);
            }
        }
        Ok(())
    }

    #[test]
    fn warmed_tail_boosts_and_another_mode_can_use_slots_while_the_leader_drains() -> Result<(), crate::CliError> {
        use crate::native_module_compile::CompileMode;
        let frame = Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("frame");
        let pool = PoolSlots { width: 8, used: core::cell::Cell::new(0) };
        let mut waiting = BTreeMap::new_in(&frame);
        let mut warmed = [false; 2];
        let mut running = [0; 2];
        let pm = CompileMode::ProcMacro;
        warmed[pm.index()] = true;
        waiting.insert(2, pm);
        let fast = FastWork::default();
        assert_eq!(cold_admission(&waiting, |&m| Some(m), &pool, &running, &warmed, fast), Admission::Start(2, 8));
        waiting.insert(1, CompileMode::BuildScript);
        assert!(pool.take_n(2));
        running[pm.index()] = 1;
        assert_eq!(cold_admission(&waiting, |&m| Some(m), &pool, &running, &warmed, fast), Admission::Start(2, 2));
        waiting.remove(&2);
        let names = FastWork { names_ready: true, ..fast };
        assert_eq!(cold_admission(&waiting, |&m| Some(m), &pool, &running, &warmed, names), Admission::Fast(1));
        pool.take()?;
        let busy = FastWork { running: 1, ..names };
        assert_eq!(cold_admission(&waiting, |&m| Some(m), &pool, &running, &warmed, busy), Admission::Fast(0));
        assert!(pool.release_n(2));
        running[pm.index()] = 0;
        assert_eq!(cold_admission(&waiting, |&m| Some(m), &pool, &running, &warmed, busy), Admission::Start(1, 7));
        Ok(())
    }

    #[test]
    fn blocked_native_retry_leaves_other_lanes_and_free_slots_available() {
        use crate::native_module_compile::CompileMode;
        let frame = Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("frame");
        let pool = PoolSlots { width: 8, used: core::cell::Cell::new(4) };
        let mut waiting = BTreeMap::new_in(&frame);
        waiting.insert(0, (ScriptLane::Native, CompileMode::BuildScript));
        let eligible = |&(lane, mode): &(ScriptLane, CompileMode)| lane.can_dispatch(4, 4).then_some(mode);
        let fast = FastWork { running: 4, ..FastWork::default() };
        let warmed = [true; 2];
        assert_eq!(cold_admission(&waiting, eligible, &pool, &[0; 2], &warmed, fast), Admission::Fast(4));
        waiting.insert(1, (ScriptLane::ProcLookup, CompileMode::ProcMacro));
        assert!(matches!(cold_admission(&waiting, eligible, &pool, &[0; 2], &warmed, fast), Admission::Start(1, 1..=4)));
    }

    #[test]
    fn ambiguous_module_lookups_cannot_escape_their_single_slot() {
        use crate::native_module_compile::{CompileInputs, NativeHostEnv};
        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(79, bstd::io::Limits::USUAL));
        let clock = io.need_clock().expect("sim clock");
        let producers = blaze_ids::producer::Producers::for_tests(b"script-worker-budget");
        let scripts_producer = producers.get::<blaze_ids::producer::Scripts>();
        let compile = Some(CompileInputs {
            graph: &[], lock: &[], checkout: None, members: &[], producers, clock: &clock,
            heap: blaze_own::testing::heap(), probes: None,
            reflect_patches: blaze_proc_macro::hook::ComptimePatch::Off,
            host_env: NativeHostEnv::default(), worker_budget: None,
        });
        let wanted = crate::script_modules::Wanted {
            script_unit: UnitId(0), ran_as: crate::scripts::RanAs::Native, package: "test",
            version: "1", features: &[], files: None, deps: None, expected_probes: None,
        };
        for mut job in [
            ModuleJob::Build { resume: None, wanted, home_root: None, scripts_producer, compile },
            ModuleJob::Proc {
                elided: false, crates: None, home_root: None, checkout: "", graph: None, scripts_producer, compile,
            },
        ] {
            let mode = job.compile_mode();
            for (reservation, plan, budget) in [
                (Reservation::Cold { mode, slots: 8 }, LookupPlan::ConfirmedMiss, 8),
                (Reservation::Run, LookupPlan::CheckStore, 1),
            ] {
                assert_eq!(job.reserve(reservation), plan);
                let inputs = match &job {
                    ModuleJob::Build { compile, .. } | ModuleJob::Proc { compile, .. } => compile,
                    ModuleJob::Fixture => unreachable!("the test uses native modules"),
                };
                assert_eq!(inputs.as_ref().expect("compile inputs").worker_budget, Some(budget));
            }
        }
    }

    #[test]
    fn compute_module_weights_prioritizes_syn_proc_macros_heaviest_first() {
        let frame = Frame::with_reserve(2 << 20, bstd::mem::Tag::Other).expect("frame");
        let erased = blaze_own::Erased::new(&frame);
        let a = erased.handle();
        let mk = |pkg: u32, name: &str, kind: blaze_unit_graph::UnitKind<'static>, deps: &[u32]| {
            let mut dep_vec = blaze_unit_graph::scratch(a);
            for &d in deps {
                dep_vec.push(blaze_unit_graph::UnitDep {
                    name: blaze_own::String::from_str_in("dep", a),
                    unit: UnitId(d),
                });
            }
            blaze_unit_graph::Unit {
                package: blaze_manifest::lock::LockId(pkg),
                name: blaze_own::String::from_str_in(name, a),
                version: blaze_own::String::from_str_in("1.0.0", a),
                kind,
                for_host: true,
                feature_side: blaze_unit_graph::HostFeatureSide::Host,
                edition: edition::PackageEdition::of_manifest("2021").expect("2021"),
                crate_name: blaze_own::String::from_str_in(&name.replace('-', "_"), a),
                root: blaze_own::String::from_str_in("src/lib.rs", a),
                features: blaze_unit_graph::scratch(a),
                cfg: blaze_unit_graph::scratch(a),
                deps: dep_vec,
                build_script: None,
                links: None,
            }
        };
        // 0: paste (leaf proc-macro, no syn)
        // 1: serde_derive (proc-macro -> syn -> quote -> proc-macro2)
        // 2: syn (lib -> quote, proc-macro2)
        // 3: quote (lib -> proc-macro2)
        // 4: proc-macro2 (lib)
        // 5: tiny_bs (build script)
        // 6..10: downstream crates depending on serde_derive
        let mut units = blaze_unit_graph::scratch(a);
        units.push(mk(0, "paste", blaze_unit_graph::UnitKind::ProcMacro, &[]));
        units.push(mk(1, "serde_derive", blaze_unit_graph::UnitKind::ProcMacro, &[2, 3, 4]));
        units.push(mk(2, "syn", blaze_unit_graph::UnitKind::Lib, &[3, 4]));
        units.push(mk(3, "quote", blaze_unit_graph::UnitKind::Lib, &[4]));
        units.push(mk(4, "proc-macro2", blaze_unit_graph::UnitKind::Lib, &[]));
        units.push(mk(5, "tiny_bs", blaze_unit_graph::UnitKind::BuildScript, &[]));
        for k in 6..11u32 {
            units.push(mk(k, "consumer", blaze_unit_graph::UnitKind::Lib, &[1]));
        }
        let graph = blaze_unit_graph::UnitGraph {
            resolver: blaze_unit_graph::Resolver::V2,
            units,
            meta: blaze_unit_graph::scratch(a),
            left_out: blaze_unit_graph::scratch(a),
        };
        let (unit_weights, macro_weights) = compute_module_weights(&graph, &frame, &frame);
        let paste_subj = crate::macros::subject_of("paste", "1.0.0");
        let serde_subj = crate::macros::subject_of("serde_derive", "1.0.0");
        let weight_of = |subj: ContentId| {
            macro_weights
                .binary_search_by_key(&subj, |(s, _)| *s)
                .ok()
                .map(|at| macro_weights[at].1)
                .expect("macro subject present")
        };
        let w_serde = weight_of(serde_subj);
        let w_paste = weight_of(paste_subj);
        let w_bs = unit_weights[5];
        assert!(w_serde > w_paste, "syn-bearing serde_derive ({w_serde}) must outrank leaf paste ({w_paste})");
        assert!(w_paste > w_bs, "proc-macro paste ({w_paste}) must outrank leaf build script ({w_bs})");
    }
}
