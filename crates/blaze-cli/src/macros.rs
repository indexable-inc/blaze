//! The `MacroModule` task: resolves and self-compiles a proc-macro crate's native shared-library
//! module (`.dylib`/`.so`, docs/plan/design/proc-macros.md).
//!
//! The store is the user's shared store, `<home>/.blaze/proc-macro/modules/<key>/`: a
//! module is keyed by its crate's identity alone (the lock's pin of its sources, its dependency
//! closure including path-dependency file digests, its features, and the toolchain), the same for
//! every project, so it lives beside the toolchain shelf, never under a project. On a cache miss,
//! `native_module_compile::compile_proc_macro` self-compiles the proc-macro crate directly to a
//! signed native host shared library via `blaze-ladder -> blaze-emit -> blaze-export` (zero
//! `rustc`) and atomically publishes the record before `Stage::Names` invokes `ProcRunner`.
//!
//! The `UnitGraph` job names one `MacroModule` part per proc-macro unit ([`parts`]); its
//! source is the graph's source with the crate's name and version, so a lock or member edit
//! asks again and nothing else does. Present (or freshly self-compiled): a record whose out is
//! the module's digest. Failed: a typed failure naming the crate and cause; the store's
//! listing is in the part's key ([`MODULE_LISTING`]), so the next command asks again once the
//! store moves.

use std::alloc::Global;

use blaze_drive::{Input, Kind, Name, Task, TaskFailure, Want, Why};
use blaze_expand::{Delim, Edition, TokenKind};
use blaze_ids::ContentId;
use blaze_keyed::proof::{Snapshot, scope};
use blaze_keyed::tracked::{CoarseDigest, KeyProof, MacroGrain, Tracked};
use blaze_manifest::lock::{Checksum, Lock, LockId};
use blaze_own::Alloc;
use blaze_proc_macro::comptime_patch::{COMPTIME_PATCH_VERSION, ElisionVerdict, check_sources_elision, is_patched_crate, normalize_crate_name};
use blaze_proc_macro::hook::ComptimePatch;
use blaze_proc_macro::module::{LockedPackages, ModuleError};
use blaze_unit_graph::{Unit, UnitKind};
use blaze_world::procs::{MacroIdentity, Unidentified, git_folders, identify};
use bstd::cx::Cx;
use bstd::mem::Frame;

use crate::CliError;
use crate::store::Store;
use crate::work::{Did, Made, held_str};

const SUBJECT_DOMAIN: &str = "blaze-cli macro crate 1";
// "10": proc-macro module identity moved to direct native ARM64 shared library
// (`blaze proc-macro module native 1`), invalidating all legacy pre-native cached `MacroModule`
// task records (Rule 21).
const SOURCE_DOMAIN: &str = "blaze-cli macro crate source 10";
const OUT_DOMAIN: &str = "blaze-cli macro module out 1";
const ELIDED_OUT_DOMAIN: &str = "blaze-cli macro module elided 1";
/// The rule a refusal of this task names.
const RULE: &str = "macros.rs";

/// Registration retains a Missing key for the hook to reload after self-compilation.
/// Only stale inputs take that route. Damaged records remain store failures.
pub(crate) fn module_lookup_error(store: &std::path::Path, identity: &MacroIdentity, failure: ModuleError) -> ModuleError {
    // read_module_by_key checks for a digest before verifying includes.
    // A damaged sidecar still matters when all digests are absent.
    if let ModuleError::Missing { key, .. } = &failure {
        let dir = store.join("proc-macro/modules").join(key);
        match blaze_proc_macro::include_reads::verify_sidecar(&dir) {
            Ok(()) => return failure,
            Err(error) if crate::native_module_compile::stale_include(&error) => return failure,
            Err(error) => return ModuleError::Io { path: dir.join(blaze_proc_macro::include_reads::SIDECAR), error },
        }
    }
    let ModuleError::Io { path, error } = &failure else { return failure };
    if path.ends_with(blaze_proc_macro::include_reads::SIDECAR) && crate::native_module_compile::stale_include(error) {
        return ModuleError::Missing {
            name: identity.package.clone(),
            version: identity.version.clone(),
            key: identity.with_id(blaze_proc_macro::module::module_key),
        };
    }
    failure
}

pub(crate) fn find_module(
    modules: &std::path::Path,
    identity: &MacroIdentity,
) -> Result<(std::string::String, std::string::String), ModuleError> {
    identity.with_id(|id| blaze_proc_macro::module::find_module(modules, id))
        // find_module already verified the sidecar before returning Missing.
        .map_err(|error| match error {
            ModuleError::Missing { .. } => error,
            ModuleError::Io { .. } | ModuleError::Digest { .. } | ModuleError::Macros { .. } => module_lookup_error(modules, identity, error),
        })
}

/// The module store's folder under blaze's folder in the home (`<home>/.blaze`): its listing
/// (one folder a module, named by the module's key, renamed into place whole by the bootstrap
/// tool) is a `HomeListing` row of the leaf table, read with the layout (main.rs). It is in the
/// units' source, so in the dependency graph's source and in each `MacroModule` part's: a part's
/// key covers which modules exist, and a module the store lacks is a filed failure, asked again
/// when the listing moves and never before.
pub(crate) const MODULE_LISTING: &str = "proc-macro/modules";

/// One resolved proc-macro crate identity plus the frozen dependency-probe identity digest
/// folded into it (when its host-unit closure runs dependency build scripts), so on-miss
/// self-compilation can revalidate the live answerer before publishing.
pub struct ListedMacro {
    pub(crate) identity: MacroIdentity,
    pub(crate) dep_probes: Option<crate::native_module_compile::Hex64>,
}

/// Per-macro identity or probe-setup refusal kept on that crate alone so one dependent
/// proc-macro's probe failure never aborts unrelated proc-macros in `macros::list` (Rule 20).
pub enum MacroListFailure {
    Unidentified(Unidentified),
    Probes(crate::scripts::ProbeSetupError),
}

/// The macro crates of this command's graph, each with its module identity or why it has
/// none: made once a command, at the first `MacroModule` task that runs.
pub type MacroCrates = std::vec::Vec<(ContentId, Result<ListedMacro, MacroListFailure>), Global>;

/// Where a command's macro crates are: the home (the module store is under it), the checkout
/// relative to where blaze was started ("" for there: `FetchEnv::checkout`), each workspace
/// member's lock entry and folder, relative to the checkout (`names::member_dirs`; `None` when
/// the members were not matched to the lock this command), and the command's leaf rows, which
/// hold each member macro crate's files digest (macro_files.rs).
pub(crate) struct Place<'p, 'r> {
    pub home_root: Option<crate::store::HomeRoot<'p>>,
    pub checkout: &'p str,
    pub members: Option<&'p [crate::graph::CheckoutDir]>,
    pub rows: &'p crate::sweep::Rows<'r>,
}

impl Place<'_, '_> {
    /// The files digest of the checkout path package `id` (hex, `blaze_proc_macro::module::files_digest`)
    /// as its `MacroFiles` row holds it: what a path macro crate's module key holds, by
    /// package-relative paths and bytes (rule 25), and what the lookup's own key holds through
    /// the units' source (rule 21); `None` for a package with no checkout folder or no row
    /// read (then `PathWithoutFolder`, by name).
    pub(crate) fn member_files(&self, id: LockId) -> Option<std::string::String> {
        let entry = self.members?.iter().find(|entry| entry.id == id)?;
        crate::macro_files::member_hex(self.rows, entry.dir.as_str())
    }

    /// The checkout as the bootstrap tool's `checkout` input takes it.
    fn checkout_shown(&self) -> &str {
        if self.checkout.is_empty() { "." } else { self.checkout }
    }
}

/// A macro crate's subject: its name and version.
pub(crate) fn subject_of(name: &str, version: &str) -> ContentId {
    let mut text = std::vec::Vec::new_in(Global);
    text.extend_from_slice(name.as_bytes());
    text.push(b' ');
    text.extend_from_slice(version.as_bytes());
    ContentId::of(SUBJECT_DOMAIN, &text)
}

/// A macro crate's subject: its name and version.
pub(crate) fn subject(unit: &Unit<'_>) -> ContentId {
    subject_of(unit.name.as_str(), unit.version.as_str())
}

pub(crate) fn elided_module_out(name: &str, version: &str) -> ContentId {
    elided_subject_out(subject_of(name, version))
}

/// Canonical `MacroModule` output digest for a compiled proc-macro module's `module-sha256`
/// (shared between `macros::run` and `engine_scripts::prepare_lookup`, Rule 30).
pub(crate) fn module_out(module_sha256: &str) -> ContentId {
    ContentId::of(OUT_DOMAIN, module_sha256.as_bytes())
}

fn elided_subject_out(subject: ContentId) -> ContentId {
    let mut hash = blaze_ids::Hasher::new(ELIDED_OUT_DOMAIN);
    hash.part(COMPTIME_PATCH_VERSION).id(&subject);
    hash.finish()
}

pub(crate) fn elided_crate_key(name: &str, version: &str) -> blaze_id::CrateItemKey {
    blaze_proc_macro::hook::crate_key(&std::format!("{:x}", elided_module_out(name, version)))
}

pub(crate) fn is_elision_candidate(unit: &Unit<'_>, lock: &Lock<'_>) -> bool {
    let name = unit.name.as_str();
    matches!(unit.kind, UnitKind::ProcMacro)
        && is_patched_crate(name)
        && blaze_proc_macro::patches::supports_proc_macro_version(name, unit.version.as_str())
        // The catalog cannot tell which derive_more exports the unit's features enable.
        && !matches!(normalize_crate_name(name).as_str(), "derive_more" | "derive_more_impl")
        && lock.packages.get(unit.package.index()).map_or(false, |package| {
            package.source.is_crates_io() && matches!(package.checksum, Checksum::Sha256(_))
        })
}

/// Every unit sharing a module subject must have covered consumers, including through re-exports.
pub(crate) fn compute_elided_proc_macros(
    reflect_patches: ComptimePatch,
    graph: &blaze_unit_graph::UnitGraph<'_>,
    lock: &Lock<'_>,
    mut check_unit_sources: impl FnMut(usize, &Unit<'_>, &mut dyn FnMut(&str, Edition) -> bool) -> bool,
    scratch: Alloc<'_>,
) -> std::vec::Vec<ContentId, Global> {
    let mut elided = std::vec::Vec::new_in(Global);
    if reflect_patches == ComptimePatch::Off {
        return elided;
    }
    let patched = graph.units.iter().enumerate().filter(|(_, unit)| {
        matches!(unit.kind, UnitKind::ProcMacro) && is_patched_crate(unit.name.as_str())
    });
    if !patched.clone().any(|(_, unit)| is_elision_candidate(unit, lock)) {
        return elided;
    }
    use blaze_run::guarded::GuardedVec;
    let mut reverse = GuardedVec::with_capacity_in(graph.units.len(), scratch);
    reverse.extend((0..graph.units.len()).map(|_| GuardedVec::new_in(scratch)));
    for (at, unit) in graph.units.iter().enumerate() {
        for dep in unit.deps.iter() {
            // A missing dependency prevents proving coverage for any candidate.
            let Some(consumers) = reverse.get_mut(dep.unit.index()) else { return elided };
            consumers.push(at);
        }
    }
    let mut declined = GuardedVec::new_in(scratch);
    let mut visited = GuardedVec::with_capacity_in(graph.units.len(), scratch);
    visited.resize(graph.units.len(), false);
    let mut pending = GuardedVec::new_in(scratch);
    for (at, unit) in patched {
        let subject = subject(unit);
        if !is_elision_candidate(unit, lock) {
            declined.push(subject);
            continue;
        }
        visited.fill(false);
        let (Some(mark), Some(consumers)) = (visited.get_mut(at), reverse.get(at)) else {
            elided.clear();
            return elided;
        };
        *mark = true;
        pending.clear();
        pending.extend_from_slice(consumers);
        let mut covered = true;
        let label = std::format!("{} {}", unit.name.as_str(), unit.version.as_str());
        let mut check_source = |text: &str, edition: Edition| {
            !has_source_indirection(text, edition, scratch)
                && matches!(check_sources_elision(&label, &[(text, edition)], scratch), ElisionVerdict::Elided { .. })
        };
        while let Some(consumer) = pending.pop() {
            let (Some(mark), Some(unit), Some(next)) = (visited.get_mut(consumer), graph.units.get(consumer), reverse.get(consumer)) else {
                covered = false;
                break;
            };
            if core::mem::replace(mark, true) {
                continue;
            }
            if !check_unit_sources(consumer, unit, &mut check_source) {
                covered = false;
                break;
            }
            pending.extend_from_slice(next);
        }
        if covered {
            elided.push(subject);
        } else {
            declined.push(subject);
        }
    }
    declined.sort_unstable();
    elided.retain(|subject| declined.binary_search(subject).is_err());
    elided.sort_unstable();
    elided.dedup();
    elided
}

/// A custom module path or include can load sources outside the files this plan can check.
fn has_source_indirection(text: &str, edition: Edition, scratch: Alloc<'_>) -> bool {
    if !(text.contains("include") || (text.contains('#') && text.contains("path"))) {
        return false;
    }
    let Ok(stream) = blaze_expand::lex(text, edition, scratch) else { return true };
    stream.tokens().windows(2).enumerate().any(|(at, pair)| {
        let (TokenKind::Ident { .. }, TokenKind::Punct { char, .. }) = (pair[0].kind, pair[1].kind) else {
            return false;
        };
        matches!((stream.text_at(at), char), ("path", '=') | ("include", '!'))
    })
}

/// Read only sources available to this plan. A native host consumer or an unopened pack
/// requires the real module. The checkout outlines bind the bytes to the current sweep.
pub(crate) fn plan_elision(
    cx: &Cx,
    root: &bstd::fs::Dir<bstd::fs::ReadWrite>,
    names: &crate::names::NamesWorld<'_>,
    outlined: &[crate::engine_tasks::Outlined<'_>],
    lock: &Lock<'_>,
    mode: ComptimePatch,
    scratch: Alloc<'_>,
) -> std::vec::Vec<ContentId, Global> {
    let world = names.world();
    let frame = cx.frame();
    let mut bytes = bstd::mem::Bytes::new_in(frame, "reflect patch consumer source");
    compute_elided_proc_macros(mode, names.graph(), lock, |at, unit, check_source| {
        let Some(Some(krate)) = world.crate_of_unit.get(at) else { return false };
        let Some(krate) = world.crates.get(blaze_own::Int::widen_to::<usize>(*krate)) else { return false };
        if unit.for_host || world.corrections.iter().any(|correction| {
            correction.package == unit.name.as_str() && correction.version == unit.version.as_str()
        }) {
            return false;
        }
        let input = &krate.input;
        let prefix = |path: &str, dir: &str| {
            dir.is_empty() || path.strip_prefix(dir).map_or(false, |tail| tail.starts_with('/'))
        };
        if let Some(root_path) = input.root.strip_prefix("/0/") {
            let Some(dir) = input.shown_from.strip_prefix("/0/") else { return false };
            let mut saw_root = false;
            for file in outlined {
                if crate::data_include::is_data(file.edition) {
                    continue;
                }
                let Ok(path) = core::str::from_utf8(&file.path) else { return false };
                if !prefix(path, dir.trim_end_matches('/')) {
                    continue;
                }
                let Ok(record) = &file.made else { return false };
                if record.out == crate::engine_check::absent_module_out() {
                    continue;
                }
                bytes.truncate(0);
                if crate::sweep::read_checkout_file(cx, root, path, &mut bytes).is_err() {
                    return false;
                }
                let digest = ContentId::of(crate::sweep::FILE_DOMAIN, bytes.as_slice());
                if crate::engine_tasks::edition_source(digest, file.edition) != file.source {
                    return false;
                }
                let Ok(text) = core::str::from_utf8(bytes.as_slice()) else { return false };
                if !check_source(text, input.edition) {
                    return false;
                }
                saw_root |= path == root_path;
            }
            return saw_root;
        }
        let Some((tree, root_path)) = input.root.strip_prefix('/').and_then(|path| path.split_once('/')) else {
            return false;
        };
        let Some((shown_tree, dir)) = input.shown_from.strip_prefix('/').and_then(|path| path.split_once('/')) else {
            return false;
        };
        if tree != shown_tree || !names.has_open_packs() {
            return false;
        }
        let Some(pack_index) = tree.parse::<usize>().ok().and_then(|tree| tree.checked_sub(1)) else {
            return false;
        };
        let Some(view) = world.texts.packs().get(pack_index) else {
            return false;
        };
        let dir = dir.trim_end_matches('/');
        let mut saw_root = false;
        for entry in view.entries().filter(|entry| prefix(entry.path, dir)) {
            if matches!(entry.mode, blaze_fetch::Mode::Link | blaze_fetch::Mode::Submodule) {
                return false;
            }
            if !edition::is_source_path(entry.path) && entry.path != root_path {
                continue;
            }
            let Ok(bytes) = entry.read_in(scratch) else { return false };
            let Ok(text) = core::str::from_utf8(bytes.as_slice()) else { return false };
            if !check_source(text, input.edition) {
                return false;
            }
            saw_root |= entry.path == root_path;
        }
        saw_root
    }, scratch)
}

/// The `MacroModule` parts of a graph record `graph_record` made over the graph source
/// `graph_source`: one per proc-macro unit, by subject, sorted and without repeats. The decoded
/// graph is scratch, made over `scratch` and dropped here.
pub(crate) fn parts(graph_source: ContentId, graph_record: &[u8], scratch: Alloc<'_>) -> Result<std::vec::Vec<(Name, ContentId), Global>, blaze_unit_graph::record::RecordRefused> {
    let decoded = blaze_unit_graph::record::decode(graph_record, scratch)?;
    let made = parts_of_subjects(graph_source, macro_subjects(&decoded.graph), scratch);
    let mut parts = std::vec::Vec::with_capacity_in(made.len(), Global);
    parts.extend_from_slice(&made);
    Ok(parts)
}

/// Each proc-macro unit's subject ([`subject`]), in the graph's order (repeats kept).
pub(crate) fn macro_subjects<'g>(graph: &'g blaze_unit_graph::UnitGraph<'_>) -> impl Iterator<Item = ContentId> + 'g {
    graph.units.iter().filter(|unit| matches!(unit.kind, UnitKind::ProcMacro)).map(subject)
}

/// Stable tags shared by the two MacroModule producers, separated by domain.
const GRAPH_SOURCE_FACT_TAG: u16 = 1;
const FILES_FACT_TAG: u16 = 2;
const DEP_PROBES_FACT_TAG: u16 = 3;
const ELISION_FACT_TAG: u16 = 4;

pub(crate) fn seal_part_source_with_elision<'s>(
    snap: Snapshot<'s>,
    base_source: ContentId,
    reflect_patches: ComptimePatch,
    elided: bool,
) -> KeyProof<'s, MacroGrain> {
    let mut hash = blaze_ids::Hasher::new(ELIDED_OUT_DOMAIN);
    hash.part(COMPTIME_PATCH_VERSION)
        .part(&[u8::from(reflect_patches == ComptimePatch::On), u8::from(elided)]);
    let digest = hash.finish();
    let mut tracked = Tracked::<'s, '_, MacroGrain, ()>::new(snap, &(), base_source);
    let _ = tracked.read(ELISION_FACT_TAG, base_source, |_| ((), digest));
    tracked.seal(base_source)
}

pub(crate) fn part_source_with_elision(base_source: ContentId, reflect_patches: ComptimePatch, elided: bool) -> ContentId {
    scope(|snap| {
        let proof = seal_part_source_with_elision(snap, base_source, reflect_patches, elided);
        let key = proof.key();
        proof.discard();
        key
    })
}

/// A macro subject can start with the graph alone. A build script must
/// always carry either its checkout closure or its probe identity.
pub(crate) enum ModuleSource<'a> {
    Macro,
    MacroFiles(ContentId),
    ScriptClosure(ContentId),
    ScriptProbes(&'a str),
}

impl ModuleSource<'_> {
    pub(crate) fn seal<'s>(self, snap: Snapshot<'s>, graph: CoarseDigest, subject: ContentId) -> KeyProof<'s, MacroGrain> {
        use crate::script_modules::SOURCE_DOMAIN as SCRIPT_DOMAIN;
        let (domain, extra) = match self {
            Self::Macro => (SOURCE_DOMAIN, None),
            Self::MacroFiles(files) => (SOURCE_DOMAIN, Some((FILES_FACT_TAG, files))),
            Self::ScriptClosure(files) => (SCRIPT_DOMAIN, Some((FILES_FACT_TAG, files))),
            Self::ScriptProbes(hex) => (SCRIPT_DOMAIN, Some((DEP_PROBES_FACT_TAG, ContentId::of(SCRIPT_DOMAIN, hex.as_bytes())))),
        };
        let domain_subject = ContentId::of(domain, &subject.0);
        let mut tracked = Tracked::<'s, '_, MacroGrain, ()>::new(snap, &(), domain_subject);
        let _ = tracked.read(GRAPH_SOURCE_FACT_TAG, subject, |_| ((), graph.as_content_id()));
        if let Some((tag, digest)) = extra {
            let _ = tracked.read(tag, subject, |_| ((), digest));
        }
        tracked.seal(domain_subject)
    }

    pub(crate) fn key(self, graph: ContentId, subject: ContentId) -> ContentId {
        scope(|snap| {
            let proof = self.seal(snap, CoarseDigest::new(graph), subject);
            let key = proof.key();
            proof.discard();
            key
        })
    }
}

/// Seals a proc-macro `MacroModule` task key proof under [`MacroGrain`] mixing in the dependency
/// build-script probe/pin digest (`probes_hex`) over an existing `base_source` (rules 21 and 60).
pub(crate) fn seal_part_source_with_dep_probes<'s>(
    snap: Snapshot<'s>,
    base_source: ContentId,
    probes_hex: &str,
) -> KeyProof<'s, MacroGrain> {
    let probes_digest = ContentId::of(SOURCE_DOMAIN, probes_hex.as_bytes());
    let mut tracked = Tracked::<'s, '_, MacroGrain, ()>::new(snap, &(), base_source);
    let _ = tracked.read(DEP_PROBES_FACT_TAG, base_source, |_| ((), probes_digest));
    tracked.seal(base_source)
}

/// The `MacroModule` parts of the proc-macro crates `subjects` over the graph source
/// `graph_source`: [`parts`] without the graph, for a reader of the crate list's macro table
/// (crate_list.rs version 6, engine_units.rs `read_back`: no graph decoded under a standing
/// graph). Sorted by subject, each once.
pub(crate) fn parts_of_subjects<'s>(graph_source: ContentId, subjects: impl Iterator<Item = ContentId>, alloc: Alloc<'s>) -> crate::guarded::Scratch<'s, (Name, ContentId)> {
    let coarse_graph = CoarseDigest::new(graph_source);
    let mut parts = with alloc = alloc { crate::guarded::Scratch::new() };
    scope(|snap| {
        for subject in subjects {
            let proof = ModuleSource::Macro.seal(snap, coarse_graph, subject);
            let source = proof.key();
            proof.discard();
            with alloc = alloc { parts.push((Name::new(Kind::MacroModule, subject), source)); }
        }
    });
    parts.sort_unstable_by_key(|(name, _)| name.subject);
    crate::guarded::dedup_sorted_by_key(&mut parts, |(name, _)| name.subject);
    parts
}

/// The `MacroModule` task source for `subject` over `graph_source` and `macro_files_digest`
/// (`macro_files::rows_digest`): covers both the unit graph and the post-graph `MacroFiles`
/// rows of `[patch.*]` path deps reached by actual proc-macro crates (rules 21 and 60).
pub(crate) fn part_source_with_files(graph_source: ContentId, macro_files_digest: ContentId, subject: ContentId) -> ContentId {
    ModuleSource::MacroFiles(macro_files_digest).key(graph_source, subject)
}

/// Mixes the dependency build-script probe/pin digest (`probes_hex`) into a proc-macro
/// `MacroModule` task source so derived-fact pin or live C-probe answerer changes invalidate
/// the `MacroModule` task itself (rules 21 and 60).
pub(crate) fn part_source_with_dep_probes(source: ContentId, probes_hex: &str) -> ContentId {
    scope(|snap| {
        let proof = seal_part_source_with_dep_probes(snap, source, probes_hex);
        let key = proof.key();
        proof.discard();
        key
    })
}

/// Why the macro crates of a command could not be listed.
#[derive(Debug)]
pub enum MacrosError {
    /// The graph record the task was handed does not decode.
    Graph(blaze_unit_graph::record::RecordRefused),
    /// No lock was read this command (a graph needs one, so the layout is the tool's fault).
    NoLock,
    /// The module store could not be listed, or a path crate's files read.
    Procs(blaze_world::procs::ProcsError),
    /// The command's derived-fact pin setting for dependency build scripts could not be opened.
    Probes(crate::scripts::ProbeSetupError),
}

impl core::fmt::Display for MacrosError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            MacrosError::Graph(refused) => write!(f, "the unit graph record at byte {}: {}", refused.at, refused.why),
            MacrosError::NoLock => f.write_str("no lock was read this command"),
            MacrosError::Procs(error) => write!(f, "{error}"),
            MacrosError::Probes(error) => write!(f, "{error}"),
        }
    }
}

/// Every macro crate of the graph `sections` with its identity, over `lock`, the module
/// store `modules` (its git folders) and `place` (a member's folder). Folds each proc-macro's
/// resolved host-unit dependency closure features into its module identity (rule 21), and when
/// its closure runs dependency build scripts folds `probes`'s deterministic probe/pin identity
/// digest as well. The decoded graph is the task's scratch, made over `scratch`.
pub(crate) fn list(
    cx: &Cx,
    sections: crate::graph_payload::Sections<'_>,
    lock: &crate::fetch::Lockfile<'_>,
    modules: &std::path::Path,
    place: &Place<'_, '_>,
    scripts_producer: blaze_ids::producer::ProducerId<blaze_ids::producer::Scripts>,
    probes: Option<crate::scripts::CommandProbes<'_>>,
    planned_probes: Option<&[(blaze_unit_graph::UnitId, crate::engine_scripts::PlannedProbe)]>,
    elided_macros: &[ContentId],
    scratch: Alloc<'_>,
) -> Result<MacroCrates, MacrosError> {
    let decoded = blaze_unit_graph::record::decode(sections.graph, scratch).map_err(MacrosError::Graph)?;
    let locked = LockedPackages::of(lock.lock);
    let folders = git_folders(modules).map_err(MacrosError::Procs)?;
    let compiler_id = crate::producers::proc_macro_compiler_id(scripts_producer);
    let mut crates = std::vec::Vec::new_in(Global);
    for (idx, unit) in decoded.graph.units.iter().enumerate() {
        if !matches!(unit.kind, UnitKind::ProcMacro) {
            continue;
        }
        let subj = subject(unit);
        if elided_macros.binary_search(&subj).is_ok() {
            continue;
        }
        // A member macro crate's identity is its files' digest, read from its folder; a path
        // package that is no member has no folder here and is named as not identified.
        let identity = identify(lock.lock, &locked, &folders, &decoded.graph, unit, compiler_id.as_str(), |id| Ok(place.member_files(id)), scratch).map_err(MacrosError::Procs)?;
        let identity = match identity {
            Ok(id) => id.with_unit_features(lock.lock, &decoded.graph, unit.package, |dep_id| place.member_files(dep_id), scratch),
            other => other,
        };
        let planned_entry = u32::try_from(idx).ok().and_then(|uid| {
            let table = planned_probes?;
            let at = table.binary_search_by_key(&blaze_unit_graph::UnitId(uid), |(u, _)| *u).ok()?;
            table.get(at).map(|(_, entry)| entry)
        });
        let listed = match (identity, u32::try_from(idx).ok(), probes) {
            (Ok(id), Some(uid), Some(probes)) => {
                match crate::native_module_compile::unit_has_dep_build_scripts(
                    &decoded.graph,
                    blaze_unit_graph::UnitId(uid),
                    true,
                    probes.shared(),
                ) {
                    Ok(true) => match planned_entry {
                        Some(crate::engine_scripts::PlannedProbe::Failed(err)) => {
                            Err(MacroListFailure::Probes(err.duplicate()))
                        }
                        Some(crate::engine_scripts::PlannedProbe::Digest(planned_hex)) => {
                            match probes.dep_probe_identity_hex(cx) {
                                Ok(live_hex) if live_hex == *planned_hex => Ok(ListedMacro {
                                    identity: id.with_dep_probes(planned_hex.as_str()),
                                    dep_probes: Some(*planned_hex),
                                }),
                                Ok(live_hex) => Err(MacroListFailure::Probes(
                                    crate::scripts::ProbeSetupError::from_str(
                                        crate::scripts::ProbeErrorKind::PlannedDrift,
                                        blaze_own::text::format(
                                            cx.frame(),
                                            core::format_args!(
                                                "live C-probe or derived-fact pin identity changed after planning {} (planned {}, now {}); refusing to file drifted result under planned task key",
                                                unit.name.as_str(),
                                                planned_hex.as_str(),
                                                live_hex.as_str()
                                            ),
                                        )
                                        .as_str(),
                                        probes.shared(),
                                    ),
                                )),
                                Err(err) => Err(MacroListFailure::Probes(err)),
                            }
                        }
                        None if planned_probes.is_some() => Err(MacroListFailure::Probes(
                            crate::scripts::ProbeSetupError::from_str(
                                crate::scripts::ProbeErrorKind::PlannedDrift,
                                "proc-macro has dependency build scripts at lookup time without a planned probe identity",
                                probes.shared(),
                            ),
                        )),
                        None => match probes.dep_probe_identity_hex(cx) {
                            Ok(hex) => Ok(ListedMacro {
                                identity: id.with_dep_probes(hex.as_str()),
                                dep_probes: Some(hex),
                            }),
                            Err(err) => Err(MacroListFailure::Probes(err)),
                        },
                    },
                    Ok(false) => match planned_entry {
                        Some(crate::engine_scripts::PlannedProbe::Failed(err)) => {
                            Err(MacroListFailure::Probes(err.duplicate()))
                        }
                        Some(crate::engine_scripts::PlannedProbe::Digest(_)) => Err(MacroListFailure::Probes(
                            crate::scripts::ProbeSetupError::from_str(
                                crate::scripts::ProbeErrorKind::PlannedDrift,
                                "proc-macro was planned with a dependency-probe identity but has no dependency build scripts at lookup time",
                                probes.shared(),
                            ),
                        )),
                        None => Ok(ListedMacro { identity: id, dep_probes: None }),
                    },
                    Err(err) => Err(MacroListFailure::Probes(err)),
                }
            }
            (Ok(id), _, _) => Ok(ListedMacro { identity: id, dep_probes: None }),
            (Err(why), _, _) => Err(MacroListFailure::Unidentified(why)),
        };
        crates.push((subj, listed));
    }
    // Sort deterministically by `(subject, rank)` so duplicate proc-macro subjects never hide a
    // probe error or probe-dependent entry behind an unrelated feature-set duplicate when
    // `macros::run` looks up `name.subject` via `partition_point`.
    crates.sort_by_key(|(subject, res)| {
        let rank: u8 = match res {
            Err(MacroListFailure::Probes(_)) => 0,
            Ok(listed) if listed.dep_probes.is_some() => 1,
            Ok(_) => 2,
            Err(MacroListFailure::Unidentified(_)) => 3,
        };
        (*subject, rank)
    });
    Ok(crates)
}

/// Maps a proc-macro self-compilation failure into a drive outcome: store or missing-host-tool
/// errors (`why.is_hole()`) return [`Did::Hole`] so they are NEVER persisted as reusable cached
/// refusal records (Issue #3075, Rule 21); deterministic crate/compiler failures return
/// [`Did::FailedSaying`].
pub(crate) fn classify_self_compile_error<'b>(
    name: Name,
    package: &str,
    version: &str,
    key: &str,
    why: &crate::native_module_compile::SelfCompileError,
    held: &'b Frame,
) -> Did<'b> {
    let refused = |what: &'static str| TaskFailure { name, why: Why::Refused { what, rule: RULE } };
    let words = blaze_own::text::format(
        held,
        core::format_args!(
            "{package} {version}: native proc-macro self-compilation failed (key {key}): {why}"
        ),
    );
    if why.is_timed_out() {
        return Did::Hole(
            refused("native proc-macro self-compilation timed out waiting for a concurrency gate"),
            held_str(words.as_str(), held),
        );
    }
    if why.is_hole() {
        return Did::Hole(
            refused("a required host tool, sysroot, or module store could not be read"),
            held_str(words.as_str(), held),
        );
    }
    let what = if why.is_tier2() {
        "proc-macro requires unsupported native/host build features"
    } else {
        "proc-macro native self-compilation failed"
    };
    Did::FailedSaying(refused(what), held_str(words.as_str(), held))
}

/// One `MacroModule` task: asks for the graph's record, then looks its crate's module up.
#[expect(clippy::too_many_arguments, reason = "a task's edge: each argument one handle or frame of it")]
pub(crate) fn run<'b>(
    cx: &Cx,
    store: &mut dyn Store<'_>,
    lock: Option<&crate::fetch::Lockfile<'_>>,
    crates: &mut Option<std::sync::Arc<MacroCrates>>,
    place: Place<'_, '_>,
    scripts_producer: blaze_ids::producer::ProducerId<blaze_ids::producer::Scripts>,
    compile: Option<crate::native_module_compile::CompileInputs<'_>>,
    elided: bool,
    slot: crate::engine_status::SlotHandle<'_>,
    task: &Task<'_>,
    frame: &Frame,
    held: &'b Frame,
) -> Result<Did<'b>, CliError> {
    let cx = cx.span("macro module: look the module up");
    let name = task.name;
    if elided {
        let mut made = Made::new_in(name, held);
        made.out = elided_subject_out(name.subject);
        return Ok(Did::Done(made));
    }
    let refused = |what: &'static str| TaskFailure { name, why: Why::Refused { what, rule: RULE } };
    let Some(home_root) = place.home_root else {
        return Ok(Did::Hole(refused("no home: the module store is under it"), "the proc-macro module store is under BLAZE_HOME or HOME, and neither is set"));
    };
    let modules = home_root.store_dir();
    let crates = match crates {
        Some(listed) => listed,
        None => {
            let Some(graph) = task.inputs.iter().find(|input: &&Input| input.name == Name::unit_graph()) else {
                let mut wants = blaze_own::Vec::with_capacity_in(1, held);
                wants.push(Want { name: Name::unit_graph(), home: Name::unit_graph() });
                return Ok(Did::Need(wants));
            };
            let read = crate::work::payload(&cx, store, graph, frame)?;
            // The task's frame carries no header: erased here, for this task's scratch.
            let scratch = blaze_own::Erased::new(frame);
            let listed = match lock {
                Some(lock) => list(&cx, read.unit_graph(graph.name)?, lock, &modules, &place, scripts_producer, compile.and_then(|c| c.probes), None, &[], scratch.handle()),
                None => Err(MacrosError::NoLock),
            };
            match listed {
                Ok(listed) => crates.insert(std::sync::Arc::new(listed)),
                Err(error) => {
                    let words = blaze_own::text::format(held, core::format_args!("the proc-macro crates of the graph could not be listed: {error}"));
                    return Ok(Did::Hole(refused("the macro crates could not be listed"), held_str(words.as_str(), held)));
                }
            }
        }
    };
    let at = crates.partition_point(|(subject, _)| *subject < name.subject);
    let Some(entry) = crates.get(at).filter(|(subject, _)| *subject == name.subject) else {
        return Ok(Did::FailedSaying(refused("a macro crate the graph does not name"), "a `MacroModule` part names a crate this command's graph does not hold"));
    };
    let listed = match &entry.1 {
        Ok(listed) => listed,
        Err(MacroListFailure::Unidentified(why)) => {
            let words = blaze_own::text::format(held, core::format_args!("proc-macro module not looked up: {why}"));
            return Ok(Did::FailedSaying(refused("a macro crate without a module identity"), held_str(words.as_str(), held)));
        }
        Err(MacroListFailure::Probes(why)) => {
            let words = blaze_own::text::format(held, core::format_args!("proc-macro dependency probe identity refused: {why}"));
            return Ok(Did::Hole(refused("the proc-macro's dependency probe identity could not be verified"), held_str(words.as_str(), held)));
        }
    };
    let identity = &listed.identity;
    let found = find_module(&modules, identity);
    match found {
        Ok((_key, module_sha256)) => {
            let mut made = Made::new_in(name, held);
            made.out = module_out(&module_sha256);
            if let Some(dep_probes) = listed.dep_probes {
                made.payload.extend_from_slice(dep_probes.as_str().as_bytes());
            }
            Ok(Did::Done(made))
        }
        Err(ModuleError::Missing { name: package, version, key }) => {
            if let Some(inputs) = compile {
                let _compile_cx = cx.span("macro module: self-compile proc-macro to native shared library");
                match crate::native_module_compile::single_flight_proc_macro(
                    &modules,
                    &key,
                    || match find_module(&modules, identity) {
                        Ok((_, digest)) => Ok(Some(digest)),
                        Err(ModuleError::Missing { .. }) => Ok(None),
                        Err(error) => Err(crate::native_module_compile::SelfCompileError::StoreError(error.to_string())),
                    },
                    || crate::native_module_compile::compile_proc_macro(&cx, &modules, inputs, identity, listed.dep_probes, slot),
                ) {
                    Ok(module_sha256) => {
                        let mut made = Made::new_in(name, held);
                        made.out = module_out(&module_sha256);
                        if let Some(dep_probes) = listed.dep_probes {
                            made.payload.extend_from_slice(dep_probes.as_str().as_bytes());
                        }
                        return Ok(Did::Done(made));
                    }
                    Err(why) => {
                        return Ok(classify_self_compile_error(name, &package, &version, &key, &why, held));
                    }
                }
            }
            let words = blaze_own::text::format(
                held,
                core::format_args!(
                    "{package} {version}: no compiled proc-macro module in {} (key {key}) and no on-disk checkout ({}) was available for native self-compilation (no rustc fallback, rules 1 & 3)",
                    modules.join("proc-macro/modules").display(),
                    place.checkout_shown(),
                ),
            );
            // Filed: the store's listing is in this part's key ([`MODULE_LISTING`]), and a
            // member's files are too (its `MacroFiles` row), so the failure stands until a
            // module comes or goes, or the member's files move.
            Ok(Did::FailedSaying(refused("a proc-macro module the store lacks"), held_str(words.as_str(), held)))
        }
        Err(error) => {
            let words = blaze_own::text::format(held, core::format_args!("the proc-macro module store: {error}"));
            Ok(Did::Hole(refused("the module store could not be read"), held_str(words.as_str(), held)))
        }
    }
}

#[cfg(test)]
mod tracked_key_tests {
    use super::{
        ModuleSource, part_source_with_dep_probes, part_source_with_files, parts_of_subjects, subject_of,
    };
    use blaze_ids::ContentId;
    use blaze_keyed::proof::scope;
    use blaze_keyed::tracked::CoarseDigest;

    #[test]
    fn module_sources_separate_producers_and_probe_facts() {
        let graph = ContentId::of("test graph", b"graph");
        let subject = ContentId::of("test subject", b"shared");
        let files = ContentId::of(crate::script_modules::SOURCE_DOMAIN, b"probe");
        let closure = crate::script_modules::part_source(graph, subject, files);
        let probes = crate::script_modules::part_source_with_dep_probes(graph, subject, "probe");
        // Same graph, subject and file digest. Only the producer domain differs.
        assert_ne!(part_source_with_files(graph, files, subject), closure);
        // Same producer and answer digest. Only the fact tag differs.
        assert_ne!(closure, probes);
        scope(|snap| {
            let proof = ModuleSource::ScriptProbes("probe").seal(snap, CoarseDigest::new(graph), subject);
            assert_eq!(proof.read_count(), 2);
            assert_eq!(proof.key(), probes);
            proof.discard();
        });
    }

    #[test]
    fn macro_part_sources_seal_macro_grain_proofs_with_coarse_graph() {
        let graph_a = ContentId::of("test macro graph", b"graph-a");
        let graph_b = ContentId::of("test macro graph", b"graph-b");
        let files_a = ContentId::of("test macro files", b"files-a");
        let files_b = ContentId::of("test macro files", b"files-b");
        let sub = subject_of("my_derive", "0.1.0");

        let parts_a = parts_of_subjects(graph_a, core::iter::once(sub), blaze_own::testing::heap().alloc());
        let parts_b = parts_of_subjects(graph_b, core::iter::once(sub), blaze_own::testing::heap().alloc());
        assert_eq!(parts_a.len(), 1);
        assert_ne!(parts_a[0].1, parts_b[0].1);

        let wf_a = part_source_with_files(graph_a, files_a, sub);
        let wf_b = part_source_with_files(graph_a, files_b, sub);
        assert_ne!(wf_a, wf_b);
        assert_ne!(part_source_with_dep_probes(wf_a, "p1"), part_source_with_dep_probes(wf_a, "p2"));

        scope(|snap| {
            let p1 = ModuleSource::Macro.seal(snap, CoarseDigest::new(graph_a), sub);
            assert_eq!(p1.read_count(), 1);
            assert_eq!(p1.key(), parts_a[0].1);
            p1.discard();

            let p2 = ModuleSource::MacroFiles(files_a).seal(snap, CoarseDigest::new(graph_a), sub);
            assert_eq!(p2.read_count(), 2);
            assert_eq!(p2.key(), wf_a);
            p2.discard();
        });
    }

    /// Regression for indexable-inc/blaze#3075 (Rule 21):
    /// (a) changing the `Scripts` compiler/producer identity moves `proc_macro_compiler_id` and
    ///     `blaze_proc_macro::module::module_key`, so upgrading `blaze` never reuses an older
    ///     `blaze`'s compiled proc-macro shared library;
    /// (b) a missing host tool (`blaze-fact-shim` / `HostToolUnavailable`) maps to `Did::Hole`,
    ///     never `Did::FailedSaying`, so it is never persisted as a cached refusal record;
    ///     deterministic compile failures still map to `Did::FailedSaying`.
    #[test]
    fn compiler_identity_moves_module_key_and_missing_host_tool_is_never_cached_refusal() -> Result<(), bstd::mem::MemError> {
        use blaze_drive::{Kind, Name};
        use blaze_ids::producer::{Producers, Scripts};
        use blaze_proc_macro::module::{CrateId, Source, module_key};
        use blaze_proc_macro::native_unit::NativeUnitError;
        use blaze_proc_macro::script_unit::UnitScriptError;
        use bstd::mem::Frame;

        use crate::native_module_compile::SelfCompileError;
        use crate::work::Did;

        // (a) Changing compiler/producer identity moves the proc-macro module key.
        let prod_a = Producers::for_tests(b"blaze-old").get::<Scripts>();
        let prod_b = Producers::for_tests(b"blaze-new").get::<Scripts>();
        let comp_a = crate::producers::proc_macro_compiler_id(prod_a);
        let comp_b = crate::producers::proc_macro_compiler_id(prod_b);
        assert_ne!(comp_a, comp_b, "distinct compiler producers must yield distinct compiler IDs");
        let base = CrateId {
            name: "variadics_please",
            version: "1.1.0",
            source: Source::Registry { checksum: "a0" },
            deps: "deps-hash",
            features: &["default"],
            compiler: comp_a.as_str(),
        };
        let upgraded = CrateId { compiler: comp_b.as_str(), ..base.clone() };
        assert_ne!(
            module_key(&base),
            module_key(&upgraded),
            "upgrading blaze compiler identity must change proc-macro module key (Rule 21)",
        );

        // (b) Missing host tool (`blaze-fact-shim` / probe open / MissingHostTool) must return
        // `Did::Hole` (never persisted as a cached refusal), while deterministic compile errors
        // still return `Did::FailedSaying`.
        let frame = Frame::with_reserve(1 << 20, bstd::mem::Tag::Other)?;
        let task_name = Name::new(Kind::MacroModule, subject_of("variadics_please", "1.1.0"));

        let missing_shim = UnitScriptError::Native(NativeUnitError::Facts {
            package: "proc-macro2 1.0.0".to_owned(),
            why: "no blaze-fact-shim beside blaze".to_owned(),
        });
        assert!(
            missing_shim.is_host_environment_failure(),
            "missing blaze-fact-shim must classify as a host environment failure",
        );
        let missing_tool = UnitScriptError::Native(NativeUnitError::MissingHostTool {
            package: "cc 1.0.0".to_owned(),
            tool: "cmake",
        });
        assert!(
            missing_tool.is_host_environment_failure(),
            "missing host tool must classify as a host environment failure",
        );

        let hole_err = SelfCompileError::HostToolUnavailable(
            "dep build-script native setting for proc-macro2: missing blaze-fact-shim".to_owned(),
        );
        assert!(hole_err.is_hole());
        let did_hole = super::classify_self_compile_error(
            task_name,
            "variadics_please",
            "1.1.0",
            "deadbeef",
            &hole_err,
            &frame,
        );
        assert!(
            matches!(did_hole, Did::Hole(_, words) if words.contains("blaze-fact-shim")),
            "missing-host-tool failure must return Did::Hole (never cached as a refusal)",
        );

        let crate_err = SelfCompileError::Failed("front2: type mismatch in crate body".to_owned());
        assert!(!crate_err.is_hole());
        let did_failed = super::classify_self_compile_error(
            task_name,
            "variadics_please",
            "1.1.0",
            "deadbeef",
            &crate_err,
            &frame,
        );
        assert!(
            matches!(did_failed, Did::FailedSaying(_, words) if words.contains("type mismatch")),
            "deterministic crate compile failure must still return Did::FailedSaying",
        );

        // (c) Regression for indexable-inc/blaze#3379: cold-store concurrency-gate or singleflight
        // timeouts are transient scheduling/load failures (not properties of crate inputs) and MUST
        // return `Did::Hole` so they are never persisted as cached refusal records.
        let timed_out_err = SelfCompileError::TimedOut(blaze_own::String::from_str_in(
            "timed out after 1800s waiting for native compile concurrency gate",
            blaze_own::testing::heap().shared(),
        ));
        assert!(timed_out_err.is_hole());
        assert!(timed_out_err.is_timed_out());
        let did_timeout = super::classify_self_compile_error(
            task_name,
            "serde_derive",
            "1.0.228",
            "5e52bbc7",
            &timed_out_err,
            &frame,
        );
        assert!(
            matches!(
                did_timeout,
                Did::Hole(
                    blaze_drive::TaskFailure {
                        why: blaze_drive::Why::Refused { what, .. },
                        ..
                    },
                    words,
                ) if what.contains("timed out") && words.contains("concurrency gate")
            ),
            "concurrency gate timeout must return Did::Hole (never cached as a refusal)",
        );
        Ok(())
    }
}

#[cfg(test)]
mod elision_tests {
    use super::{ComptimePatch, Edition, Lock, LockId, compute_elided_proc_macros, has_source_indirection};
    use blaze_own::{Alloc, String};
    use blaze_unit_graph::{HostFeatureSide, Resolver, Unit, UnitDep, UnitGraph, UnitId, UnitKind};

    fn unit<'a>(at: u32, name: &str, kind: UnitKind<'a>, alloc: Alloc<'a>) -> Unit<'a> {
        let for_host = matches!(kind, UnitKind::ProcMacro);
        Unit {
            package: LockId(at),
            name: String::from_str_in(name, alloc),
            version: String::from_str_in("1.0.219", alloc),
            kind,
            for_host,
            feature_side: if for_host { HostFeatureSide::Host } else { HostFeatureSide::Target },
            edition: edition::PackageEdition { syntax: edition::Edition::Edition2024, blaze: None },
            crate_name: String::from_str_in(name, alloc),
            root: String::from_str_in("src/lib.rs", alloc),
            features: blaze_unit_graph::scratch(alloc),
            cfg: blaze_unit_graph::scratch(alloc),
            deps: blaze_unit_graph::scratch(alloc),
            build_script: None,
            links: None,
        }
    }

    #[test]
    fn scans_transitive_consumers_and_declines_mixed_package_origins() -> Result<(), blaze_manifest::lock::LockRefused<'static>> {
        let alloc = blaze_own::testing::heap().alloc();
        let lock = Lock::read(br#"
version = 4
[[package]]
name = "serde_derive"
version = "1.0.219"
source = "registry+https://github.com/rust-lang/crates.io-index"
checksum = "0000000000000000000000000000000000000000000000000000000000000000"
[[package]]
name = "serde_derive"
version = "1.0.219"
[[package]]
name = "bridge"
version = "1.0.219"
[[package]]
name = "consumer"
version = "1.0.219"
"#, alloc)?;
        let mut graph = UnitGraph { units: blaze_unit_graph::scratch(alloc), resolver: Resolver::V2, meta: blaze_unit_graph::scratch(alloc), left_out: blaze_unit_graph::scratch(alloc) };
        graph.units.push(unit(0, "serde_derive", UnitKind::ProcMacro, alloc));
        let mut bridge = unit(2, "bridge", UnitKind::Lib, alloc);
        bridge.deps.push(UnitDep { name: String::from_str_in("serde_derive", alloc), unit: UnitId(0) });
        graph.units.push(bridge);
        let mut consumer = unit(3, "consumer", UnitKind::Lib, alloc);
        consumer.deps.push(UnitDep { name: String::from_str_in("bridge", alloc), unit: UnitId(1) });
        graph.units.push(consumer);

        let covered = "#[derive(bridge::Serialize)] struct S(u8);";
        let unsupported = "#[derive(bridge::Serialize)] #[serde(tag = \"kind\")] enum E { A }";
        let scan = |graph: &UnitGraph<'_>, consumer: &str| {
            compute_elided_proc_macros(ComptimePatch::On, graph, &lock, |at, _, check| {
                let source = match at {
                    1 => "pub use serde_derive::Serialize;",
                    2 => consumer,
                    _ => panic!("unexpected consumer unit {at}"),
                };
                check(source, Edition::E2024)
            }, alloc)
        };
        assert_eq!(scan(&graph, covered), [super::subject(&graph.units[0])]);
        assert!(scan(&graph, unsupported).is_empty());
        assert!(compute_elided_proc_macros(ComptimePatch::Off, &graph, &lock, |_, _, _| panic!("disabled plan read sources"), alloc).is_empty());

        graph.units.push(unit(1, "serde_derive", UnitKind::ProcMacro, alloc));
        assert!(scan(&graph, covered).is_empty());
        Ok(())
    }

    #[test]
    fn source_indirections_decline_through_comments_and_nested_tokens() {
        let alloc = blaze_own::testing::heap().alloc();
        for source in [
            r#"#[path /* comment */ = "../outside.rs"] mod child;"#,
            r#"#[cfg_attr(unix, r#path = "child.data")] mod child;"#,
            r#"outer! { include!("generated.rs"); }"#,
        ] {
            assert!(has_source_indirection(source, Edition::E2024, alloc));
        }
        let source = "let text = \"#[path=...]\";";
        assert!(!has_source_indirection(source, Edition::E2024, alloc));
    }
}
