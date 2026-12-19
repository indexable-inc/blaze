//! The `Script` task: one build script's run, one a (script unit, target) (decision D115;
//! docs/plan/design/drive.md, "Build scripts in the command").
//!
//! - NAMED by the `UnitGraph` record: one `Locate::Source` part per build-script unit
//!   ([`parts`]), its subject the unit's package, version, the side of the unit it serves and
//!   its features ([`subject`]), its source that subject over the graph's source (the lock's
//!   pins, the manifests, the target, the ask and the home's module listings, among them
//!   [`MODULE_LISTING`]) and the command's [`MODE`]. Nothing of the machine is in it: the roots a
//!   script sees are `/package`, `/repo/<dir>` (a git dependency, D230) or `/workspace/<dir>`
//!   (D96).
//! - READS: the `UnitGraph` record (its graph); the `Script` record of each script whose
//!   `links` metadata it is given (`DEP_<LINKS>_*`: the links graph) AND of every script
//!   upstream of those (their `links_inputs` closure: a producer may forward an upstream
//!   script's path, brief S1b), each listed in the record's reads with the out it had, so an
//!   equal output moves no reader and another output reruns it. A path in a value is served
//!   through the producers' views (`script_unit::outputs_viewing`, blaze-build-script
//!   `dep_paths`): under a producer's `OUT_DIR` its record's files, under its served tree that
//!   tree at `/deps/<links>`; a machine path is refused by name. The engine records a member's
//!   own and mounted workspace reads as checkout cells; a request that planned no such cells
//!   ([`CheckoutReads::Hole`]) treats them as holes.
//! - OUT: the outputs record (`blaze_build_script::Outputs::encode`: the `cargo:` lines in
//!   order and `OUT_DIR`'s files), its digest the out. Its readers (the unit's `CrateScope`)
//!   read it as a read (decision D115 (B)).
//! - RUNS on the pool, in its worker's task frame ([`pooled`]): the graph decoded there from
//!   the record's bytes, the package's files served from its fetched record or the member's
//!   folder, the run `script_unit::outputs` (wasm, or the D112 native runner where
//!   `native_unit::placed` says so: one choice point, before anything runs). The run's limits
//!   (fuel, memory, `OUT_DIR` size; the native runner's deadline) end it; an expiry is the
//!   run's own typed error, a finding by the script's name.
//! - SETTING: made once a command, at the first `Script` task, from what `main` read at the
//!   edge (rule 75: the home, the SDK folder): the facts table, the spawn setting
//!   (`fact_pins::command_spawn_setting`) and the native setting
//!   (`native_setting::command_native_setting`). A missing home, shelf or SDK is a typed error
//!   naming the path: the scripts that need it fail by name (a native one), or every script
//!   does (the runtime, the spawn setting); none is run without it, none is skipped.
//!
//! [`command_parts`] binds native runs to the macOS SDK version, build and tree content.
//! Its installation folder stays out of the source key.
//!
//! Owed (said in the closing note's words of each refusal): the setting's other machine facts
//! (the OS pins) become a fact the record reads when the drive takes command
//! facts (`Ask::facts`, DRIVER runner 17); a checkout file read becomes a read when
//! `key::content_of` exists; `cargo:warning` lines are not printed yet.

use std::alloc::Global;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use blaze_build_script::key::CMode;
use blaze_build_script::native::Runner;
use blaze_build_script::outputs::OutputsRef;
use blaze_build_script::probe::Row;
use blaze_build_script::toolchain::Mode;
use blaze_drive::{Input, Kind, Name, Task, Want};
use blaze_ids::ContentId;
use blaze_manifest::lock::{Lock, LockId, LockSource};
use blaze_own::{Alloc, Erased};
use blaze_proc_macro::native_unit::{NativeSetting, placed};
use blaze_proc_macro::script::ScriptRuntime;
use blaze_proc_macro::script_sandbox::{ScriptRoot, Tree, dir_tree, fetched_tree};
use blaze_proc_macro::script_unit::{self, Setting, links_closure};
use blaze_proc_macro::spawn_route::SpawnSetting;
use blaze_unit_graph::{CfgAtom, Records, StoreSources, Unit, UnitGraph, UnitId, UnitKind};
use blaze_world::Side;
use bstd::cx::Cx;
use bstd::fs::{Dir, ReadWrite};
use bstd::mem::Frame;

use crate::CliError;
use crate::engine_script_reads::{self as reads, NoCell, READS_CAP, Subject};
use crate::fetch::FetchEnv;
use crate::store::Store;
use crate::work::Record;

#[cfg(test)]
#[path = "scripts_tests.rs"]
mod tests;
const SOURCE_DOMAIN: &str = "blaze-cli script unit source 2";
/// The out: the outputs record's bytes ("1": `bzbsout4`, blaze-build-script's form).
const OUT_DOMAIN: &str = "blaze-cli script outputs out 1";
/// The rule a refusal of this task names.
pub(crate) const RULE: &str = "scripts.rs (D115)";

/// How a `Script` record's run was made: its payload's first byte, a field of the record's own
/// bytes (decision D71 as ruled for D115: the store's sharing seam keeps a natively run
/// record, and so every record that reads it, off the public namespace).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub(crate) enum RanAs {
    /// Through the D112/D175 native runner: the host binary ran confined.
    Native = 2,
}

impl RanAs {
    #[blaze::pure]
    pub(crate) const fn wire_byte(self) -> u8 {
        match self {
            Self::Native => 2,
        }
    }

    /// How a script placed on `runner` runs: the one map from D112's choice point.
    pub(crate) fn of(runner: &Runner) -> RanAs {
        match runner {
            Runner::Native { .. } => RanAs::Native,
        }
    }
}

/// Whether the run of a crate's build script may be shared (ruling D115 sharing (i)): a native
/// run is never shared on the public namespace, so its record — and by the store's public-reads
/// rule every record reading it — stays this machine's (D112's "local records only").
pub(crate) fn run_is_public(_crate_public: bool, ran_as: RanAs) -> bool {
    match ran_as {
        RanAs::Native => false,
    }
}

/// How the run of build-script unit `script` is placed: D112 / D175 zero-Wasm choice point,
/// made before anything runs; the same function the job asks (`job`), so the key and the run agree.
pub(crate) fn placement(home_root: Option<crate::store::HomeRoot<'_>>, graph: &UnitGraph<'_>, script: UnitId, alloc: Alloc<'_>) -> RanAs {
    match home_root {
        Some(home_root) => {
            let store = home_root.store_dir();
            RanAs::of(&blaze_proc_macro::native_unit::placed_in_store(&store, graph, script, MODE, crate::graph::TRIPLE, alloc))
        }
        None => RanAs::of(&placed(graph, script, MODE, alloc)),
    }
}

/// A `Script` record's payload split into how it ran and its outputs record (`bzbsout`, read
/// in place with `OutputsRef::open`). `None`: not a `Script` payload (empty, legacy wasm tag
/// byte `1`, or another first byte), so stale wasm script records cleanly recompute.
pub(crate) fn payload_parts(payload: &[u8]) -> Option<(RanAs, &[u8])> {
    let (&first, record) = payload.split_first()?;
    (first == RanAs::Native.wire_byte()).then_some((RanAs::Native, record))
}

/// The stored files of `outputs` as this command reads them: from the canonical home root's
/// file area (`<home_root>/build-script/files/<sha256 hex>`, honoring `BLAZE_HOME` over `HOME`),
/// each mapped on its first ask ([`blaze_world::StoredFiles`]); no home root, no area (each ask
/// refused).
pub(crate) fn file_area(home_root: Option<crate::store::HomeRoot<'_>>, outputs: &OutputsRef<'_>) -> blaze_world::StoredFiles {
    let folder = home_root.map(|root| root.store_dir().join(blaze_build_script::outputs::FILE_AREA));
    blaze_world::StoredFiles::new(folder, outputs.stored().map(|file| *file.sha256))
}

/// The build-script module store's folder under blaze's folder in the home (`<home>/.blaze`):
/// `build-script/modules/<key>/{identity,module.wasm,wasm-sha256}`, filled by the bootstrap
/// builder (`toolrun.sh proc_macro_modules`, build-script mode). Its listing is a
/// `HomeListing` row read with the layout (main.rs), so it is in the units' source, the
/// graph's source and every `Script` part's: a module that comes or goes asks again.
pub(crate) const MODULE_LISTING: &str = "build-script/modules";

/// The store `script_unit::Setting::store` names: `<home>/.blaze` (its `build-script/`).
#[cfg(test)]
pub(crate) const STORE_UNDER_HOME: &str = blaze_paths::home::ROOT;

/// What every command asks of a script today: `check`'s placement and C mode (C requests kept,
/// nothing compiled; `NATIVE_EVERY_MODE` native). `run` and `build` take the same records
/// until the command links C: then the mode joins [`subject`] (rule 21), and a deferred record
/// is never what a build takes (`CMode::Deferred`'s contract).
pub(crate) const MODE: Mode = Mode::Check;
const C_MODE: CMode = CMode::Deferred;

/// The reserve of one script's task frame on the pool: the graph decoded again, the package's
/// files, the outputs (`OUT_DIR` holds up to 1 GiB, `FileLimits`) and their encoding. Virtual
/// until touched; a full frame fails that script alone (rule 20).
pub(crate) const SCRIPT_FRAME: usize = 4 << 30;

/// The native work folder's command name (`<home>/.blaze/native-work/<this>`).
const NATIVE_WORK: &str = "blaze";

#[cfg(test)]
const MACRO_TARGET: &str = "wasm32-wasip1";

/// The subject of the run of build-script unit `script` for `side`: the one function,
/// `blaze_world::script_subject`, over the unit it serves (package, version, features) and the
/// world's side, never `for_host` (ruling D115 (2)). `None`: no build-script unit, or one that
/// serves no unit.
pub(crate) fn subject(graph: &UnitGraph<'_>, script: UnitId, side: Side, alloc: Alloc<'_>) -> Option<ContentId> {
    let unit = graph.units.get(script.index())?;
    if unit.kind != UnitKind::BuildScript {
        return None;
    }
    let serves = graph.units.get(script_unit::served(graph, script)?.index())?;
    with alloc = alloc {
        let mut features = crate::guarded::Scratch::with_capacity(serves.features.len());
        features.extend_from_iter(serves.features.iter().map(|f| f.as_str()));
        Some(blaze_world::script_subject(serves.name.as_str(), serves.version.as_str(), side, features.as_slice(), alloc))
    }
}

/// The `Script` name of the run of build-script unit `script` for `side`.
pub(crate) fn name_of(graph: &UnitGraph<'_>, script: UnitId, side: Side, alloc: Alloc<'_>) -> Option<Name> {
    subject(graph, script, side, alloc).map(|subject| Name::new(Kind::Script, subject))
}

/// Platform-neutral target C library sysroot identity hashed into a native `Script` task's
/// source key (Rule 21): never a host folder path (Rule 25).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum NativeSysrootId {
    /// macOS SDK version + build identity (`blaze-apple-sdk`).
    Macos(blaze_apple_sdk::SdkId),
    /// Linux host sysroot content SHA-256 (all granted headers, libraries, GCC runtime,
    /// external symlinks, and NixOS link inputs).
    LinuxHost([u8; 32]),
    /// Verified pinned sysroot content SHA-256 (`Sysroot::Pinned`).
    Pinned([u8; 32]),
}

/// Target C library sysroot model selected strictly from `(host, target)`:
/// - host builds (`target == host`) follow `pins/clang.json` (`host_sysroot(host)`),
/// - cross-target builds (`target != host`) ALWAYS require `Sysroot::Pinned` for `target`
///   so a cross-compiled build script can never silently compile against the host's `/usr`
///   headers or macOS SDK (Rule 3, Rule 21).
enum TargetSysrootKind<'t> {
    Host(blaze_build_script::toolchain::Sysroot),
    CrossPinned(&'t str),
}

fn target_sysroot_kind<'h, 't>(
    host: &'h str,
    target: &'t str,
) -> Result<TargetSysrootKind<'t>, blaze_build_script::toolchain::PinError<'h>> {
    if target == host {
        blaze_proc_macro::native_setting::host_sysroot(host).map(TargetSysrootKind::Host)
    } else {
        Ok(TargetSysrootKind::CrossPinned(target))
    }
}

/// Resolves the pinned cross-sysroot SHA-256 for `target`, auto-fetching Blaze's pinned
/// sysroot archive first when `env.target_sysroot_env` is unset and `pins/clang.json` pins a URL.
fn cross_pinned_sysroot_sha256(env: &FetchEnv<'_>, target: &str) -> Option<[u8; 32]> {
    let scratch = match Frame::new(bstd::mem::Tag::Other) {
        Ok(frame) => frame,
        Err(err) => {
            bstd::error::ignored(err, Ignore::SaidInSetup);
            return None;
        }
    };
    let erased = blaze_own::Erased::new(&scratch);
    let alloc: Alloc<'_> = erased.handle();
    let sysroots_root = env.home_root().map(|root| {
        root.format_subpath(blaze_build_script::toolchain::PINNED_SYSROOT_DIR_NAME, &scratch)
    });
    if let Some(root_str) = sysroots_root.as_ref().map(|s| s.as_str()).filter(|root| {
        env.target_sysroot_env.map_or(true, |v| v.trim_end_matches('/').is_empty())
            && blaze_proc_macro::clang_shelf::resolve_cross_sysroot_paths_at_root(root, target).is_ok()
    }) {
        if let Err(err) = blaze_proc_macro::clang_shelf::ensure_cross_sysroot_at_root(
            root_str,
            target,
            env.shelf_mode,
            blaze_proc_macro::clang_shelf::TlsCertPlaces {
                cert_file: env.cert_file,
                cert_dir: env.cert_dir,
            },
            env.heap,
            None,
        ) {
            bstd::error::ignored(err, Ignore::SaidInSetup);
        }
    }
    match blaze_proc_macro::native_setting::resolve_verified_pinned_sysroot(
        target,
        env.target_sysroot_env,
        sysroots_root.as_ref().map(|s| s.as_str()),
        alloc,
    ) {
        Ok((_, observed_sha256, _)) => Some(observed_sha256),
        Err(err) => {
            bstd::error::ignored(err, Ignore::SaidInSetup);
            None
        }
    }
}

/// The identity of the command's target C library sysroot (macOS `SdkId`, Linux host sysroot
/// content SHA-256, or pinned sysroot SHA-256, never its folder), selected strictly by
/// `(crate::graph::TRIPLE, env.target)` so keying matches `open_native_run` on both host and
/// cross-target builds (Rule 21); `None` when the command has none, and then a native run fails
/// naming why ([`run`]).
pub(crate) fn sdk_identity(env: &FetchEnv<'_>) -> Option<NativeSysrootId> {
    sdk_identity_for(env, crate::graph::TRIPLE, env.target.as_str())
}

fn sdk_identity_for(env: &FetchEnv<'_>, host: &str, target: &str) -> Option<NativeSysrootId> {
    match target_sysroot_kind(host, target) {
        Ok(TargetSysrootKind::Host(blaze_build_script::toolchain::Sysroot::MacosSdk)) => {
            env.sdk.ok().map(|sdk| NativeSysrootId::Macos(sdk.identity()))
        }
        Ok(TargetSysrootKind::Host(blaze_build_script::toolchain::Sysroot::LinuxHost)) => {
            env.linux_sysroot.ok().flatten().map(|linux| NativeSysrootId::LinuxHost(linux.id))
        }
        Ok(TargetSysrootKind::Host(blaze_build_script::toolchain::Sysroot::Pinned { sha256 })) => {
            Some(NativeSysrootId::Pinned(sha256))
        }
        Ok(TargetSysrootKind::CrossPinned(cross_target)) => {
            cross_pinned_sysroot_sha256(env, cross_target).map(NativeSysrootId::Pinned)
        }
        Err(_) => None,
    }
}

#[cfg(test)]
fn sdk_identity_for_host(env: &FetchEnv<'_>, host: &str) -> Option<NativeSysrootId> {
    sdk_identity_for(env, host, host)
}

const MAX_SDK_KEY_LEN: usize = if blaze_apple_sdk::SdkId::KEY_LEN > 32 {
    blaze_apple_sdk::SdkId::KEY_LEN
} else {
    32
};

/// What a run's key holds of the target C library sysroot (rule 21): a native run's compiles and
/// links are made against it, so its identity ([`sdk_identity`]; a marker for none).
fn sdk_bytes(ran_as: RanAs, sdk: Option<NativeSysrootId>) -> ([u8; 1 + MAX_SDK_KEY_LEN], usize) {
    let mut out = [0; 1 + MAX_SDK_KEY_LEN];
    match (ran_as, sdk) {
        (RanAs::Native, None) => (out, 1),
        (RanAs::Native, Some(NativeSysrootId::Macos(id))) => {
            if let Some(tag) = out.first_mut() {
                *tag = 1;
            }
            let key = id.key();
            if let Some(dst) = out.get_mut(1..1 + key.len()) {
                dst.copy_from_slice(&key);
            }
            (out, 1 + key.len())
        }
        (RanAs::Native, Some(NativeSysrootId::LinuxHost(digest))) => {
            if let Some(tag) = out.first_mut() {
                *tag = 2;
            }
            if let Some(dst) = out.get_mut(1..33) {
                dst.copy_from_slice(&digest);
            }
            (out, 33)
        }
        (RanAs::Native, Some(NativeSysrootId::Pinned(digest))) => {
            if let Some(tag) = out.first_mut() {
                *tag = 3;
            }
            if let Some(dst) = out.get_mut(1..33) {
                dst.copy_from_slice(&digest);
            }
            (out, 33)
        }
    }
}

/// Read the Darwin tree once for all native runs, before either planning or reusing them.
pub(crate) fn command_parts(
    keys: impl Iterator<Item = (ContentId, ContentId, RanAs)>,
    env: &FetchEnv<'_>,
    cx: &Cx,
    probes: &SharedCommandProbes,
) -> Result<std::vec::Vec<(Name, ContentId), Global>, CliError> {
    let mut keys = keys.peekable();
    if keys.peek().is_none() {
        return Ok(std::vec::Vec::new_in(Global));
    }
    let identity = sdk_identity(env);
    if let Some(NativeSysrootId::Macos(id)) = identity {
        let sdk = env.sdk.map_err(|why| CliError::Sdk(blaze_own::text::format(env.heap.shared(), core::format_args!("{why}"))))?;
        let tree = probes.encode_sdk_hex(cx, sdk, env.heap.shared()).map_err(|why| CliError::Sdk(why.detail))?;
        return Ok(darwin_parts(keys, id, tree));
    }
    Ok(parts(keys, identity))
}

fn darwin_parts(
    keys: impl Iterator<Item = (ContentId, ContentId, RanAs)>,
    id: blaze_apple_sdk::SdkId,
    tree: &str,
) -> std::vec::Vec<(Name, ContentId), Global> {
    let bound = keys.map(|(subject, crate_key, ran_as)| {
        let mut h = blaze_ids::Hasher::new("blaze-cli script crate and Darwin SDK tree 1");
        (subject, h.id(&crate_key).part(tree.as_bytes()).finish(), ran_as)
    });
    parts(bound, Some(NativeSysrootId::Macos(id)))
}

/// The `Script` parts of a world whose crates read the runs `keys` (`Names::script_keys`: each
/// run's subject and its reading crate's world key, named with the crates' `CrateScope` parts),
/// for a command whose target sysroot is `sdk` ([`sdk_identity`]): one a subject, sorted and
/// without repeats (two crates of one subject read one run, and have one crate key: ruling D115 (3)).
pub(crate) fn parts(keys: impl Iterator<Item = (ContentId, ContentId, RanAs)>, sdk: Option<NativeSysrootId>) -> std::vec::Vec<(Name, ContentId), Global> {
    let mut parts = std::vec::Vec::new_in(Global);
    // Piece 2c (ruling D115 (5), (c)): no module listing in a run's source. Its module is a
    // read (script_modules.rs); its crate's world key holds the package's identity and its
    // dependencies' (which `links` inputs it has). Its placement is in it too (ruling D115
    // sharing (ii), rule 21): a native run and a wasm run are never one record. A native run's
    // holds the SDK's identity, never its folder (rules 21, 25).
    for (subject, crate_key, ran_as) in keys {
        let mut h = blaze_ids::Hasher::new(SOURCE_DOMAIN);
        h.id(&subject).id(&crate_key).update(&[mode_byte(MODE), match C_MODE { CMode::Deferred => 0, CMode::Built => 1 }, ran_as.wire_byte()]);
        let (bytes, len) = sdk_bytes(ran_as, sdk);
        h.update(&bytes[..len]);
        parts.push((Name::new(Kind::Script, subject), h.finish()));
    }
    parts.sort_unstable_by_key(|(name, _)| name.subject);
    parts.dedup_by_key(|(name, _)| name.subject);
    parts
}

/// The cfg `cfg` (a world row's, sorted, each once) as the atoms a script's environment is made
/// from, in `alloc`, in the same order.
pub(crate) fn side_atoms<'a>(cfg: &[(&str, Option<&str>)], alloc: Alloc<'a>) -> crate::guarded::Scratch<'a, CfgAtom<'a>> {
    with alloc = alloc {
        let mut atoms = crate::guarded::Scratch::with_capacity(cfg.len());
        for (name, value) in cfg.iter() {
            atoms.push(match value {
                Some(value) => CfgAtom::pair(name, value, alloc),
                None => CfgAtom::flag(name, alloc),
            });
        }
        atoms
    }
}

const fn mode_byte(mode: Mode) -> u8 {
    match mode {
        Mode::Check => 1,
        Mode::Build => 2,
        Mode::Run => 3,
    }
}

/// What every `Script` job of the command shares on the pool: `Sync`, made once
/// ([`Scripts::open`]) and held in the request's frame to its end.
pub(crate) struct Shared<'f> {
    result_alloc: blaze_own::SharedAlloc<'static>,
    runtime: ScriptRuntime,
    /// `<home>/.blaze`.
    store: PathBuf,
    /// The checkout's root, resolved once at the command's edge (engine_script_reads.rs
    /// `Served::at_edge`); a simulated world's member script run is refused naming it.
    checkout: crate::engine_script_reads::Served<'f>,
    spawn: Arc<SpawnSetting>,
    /// The command resolved no macOS SDK (sdk.rs). A native run's key then holds "no SDK"
    /// ([`sdk_bytes`]), so its refusal is a function of its key: filed as its record, standing
    /// until an SDK resolves, which moves the key. Never a hole, which left tempo's answer
    /// uncertified and every dependent walked again each command (check-g043851: 37 s a no-op).
    no_sdk: bool,
    /// Resolved Linux host sysroot inputs and digest retained for pre-commit revalidation after
    /// native build-script execution and before coordinator publication (Rule 21, Rule 25).
    linux_sysroot: Option<crate::sdk::ResolvedLinuxHost<'f>>,
    /// Canonical 64-hex `ProducerId<Scripts>` digest scoping self-compiled native build-script
    /// modules (`builder blaze-native`, Issue #3075, Rule 21).
    producer_id: &'f str,
    /// Runtime target triple (`--target <TRIPLE>`) passed as `TARGET` for `Side::Target` build
    /// scripts while `Side::Macro` build scripts continue to target `crate::graph::TRIPLE`.
    target: crate::graph::TargetTriple,
    /// The graph record's bytes, decoded again on each worker (its `Alloc` is a task's).
    graph_record: &'f [u8],
}

/// The command's scripts: what the pool shares, and what only the main thread touches (the
/// names world's graph, the fetched sources' records).
pub(crate) struct Scripts<'f> {
    native_table: Option<Result<&'f Arc<std::vec::Vec<Row>>, &'f str>>,
    /// What the pool shares, opened at the first job made ready to run ([`Scripts::shared`]):
    /// a command whose scripts all stand, or whose jobs only ask for inputs, opens none.
    shared: Option<Result<&'f Shared<'f>, &'f str>>,
    /// The graph record's bytes, held in the request's frame for the workers (each run decodes
    /// them again in its own frame, [`run`]).
    graph_record: &'f [u8],
    /// The unit graph decoded into the request's frame.
    graph: &'f UnitGraph<'f>,
    /// Lightweight toolchain + script-cfg world when `Names` has not built the full world yet.
    script_world: Option<&'f blaze_world::ScriptWorld<'f>>,
    /// (subject, script unit, side), sorted: each run a crate of the world reads, by the world's
    /// own subject (names.rs `Names::script_runs`): the runs a `Script` part can name.
    by_subject: crate::guarded::Scratch<'f, (ContentId, UnitId, Side)>,
    sources: StoreSources<'f, 'f, 'f, SourcesDir<'f>>,
    lock: &'f Lock<'f>,
    /// Each checkout path package's lock entry, folder (checkout-relative), and kind (member vs
    /// external), copied into the request's frame.
    members: &'f [blaze_world::CheckoutPath<'f>],
    /// Each fetched package's files as first located ([`files_of`]), sorted by lock id: a
    /// package's manifests are laid out once a command, not once for each job that runs its
    /// script or is served by it as a `links` producer (rule 77).
    files: blaze_build_script::guarded::GuardedVec<'f, (LockId, Files<'f>)>,
    /// Memoized checkout path-package `files_digest` hex strings (in `frame`), sorted by `LockId`,
    /// so `script_deps_digest_with` hashes each path build-dependency at most once per command.
    dep_files: blaze_build_script::guarded::GuardedVec<'f, (LockId, &'f str)>,
    /// The shared setups opened ([`Scripts::shared`]): 1 when a job was made ready, else 0.
    setups_opened: u32,
}

/// Why scripts.rs drops an error on purpose ([`bstd::error::ignored`]): one variant per reason.
#[derive(Clone, Copy)]
enum Ignore {
    /// Setup failures are reported as owned diagnostic text or by the
    /// subsequent native setup when the preliminary check cannot resolve it.
    SaidInSetup,
    /// Conservative clang-shelf presence probe falls through to standard shelf setup.
    ClangShelfProbe,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::SaidInSetup => "said-in-setup: the shared setup's refusal borrows inputs that end here; its words go into SetupError::Setting, with which every Script task fails",
            Ignore::ClangShelfProbe => "clang-shelf-probe: conservative false falls through to standard clang-shelf native runner",
        }
    }
}

/// Why the command's scripts could not be set up: every `Script` task fails with these
/// words (a hole: a fact outside every key, asked again next command).
#[derive(Debug)]
pub(crate) enum SetupError<'f> {
    NoHome,
    NoLock,
    NoMembers,
    Runtime(&'f str),
    /// The graph, toolchain shelf or shared spawn setting could not be opened.
    Setting(&'f str),
    Sources(&'f str),
}

impl core::fmt::Display for SetupError<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            SetupError::NoHome => f.write_str("HOME is not set: the build-script module store and the native setting are under it"),
            SetupError::NoLock => f.write_str("no lock was read this command: a build script's package is pinned by it"),
            SetupError::NoMembers => f.write_str("the workspace's members were not matched to the lock this command: a member's script has no folder"),
            SetupError::Runtime(words) => write!(f, "the build-script runtime: {words}"),
            SetupError::Setting(words) => write!(f, "the build scripts' setting: {words}"),
            SetupError::Sources(words) => write!(f, "the fetched sources: {words}"),
        }
    }
}

/// The fetched sources' records, `<home>/.blaze/sources/<hex of the key>`, MAPPED read-only
/// and read in place, as graph.rs `Mapped` does (rule 51): a package's record (a `-sys` crate's
/// is megabytes) is never copied into the request's frame, which holds only the mapping's
/// handle. `StoreSources` opens each record once a command.
pub(crate) struct SourcesDir<'f> {
    /// The sources store's folder as the machine names it (fetch.rs `sources_native`).
    folder: &'f str,
    frame: &'f Frame,
}

impl<'f> Records<'f> for SourcesDir<'f> {
    fn record(&mut self, source: &blaze_fetch::SourceId<'_>) -> Option<&'f [u8]> {
        let hex = crate::fetch::key_hex(&source.key());
        let mut path = std::string::String::with_capacity(self.folder.len() + 1 + hex.len());
        path.push_str(self.folder);
        path.push('/');
        path.extend(hex.iter().map(|digit| char::from(*digit)));
        // A record that cannot be mapped is the package's `NotFetched` (blaze-unit-graph
        // `SourceError`), named by its package and key: the same answer a missing one gets.
        let mapping = blaze_core::Mapping::map_file(std::path::Path::new(&path)).ok()?;
        // Kept for the command: the view over its bytes is read by every later job.
        let mapping: &'f blaze_core::Mapping = blaze_own::Box::into_bump_ref(blaze_own::Box::new_in(mapping, self.frame));
        Some(mapping.bytes())
    }
}

/// Bind the archive pin to the entire locally served BLZFPK05 record. The
/// archive checksum in its header alone cannot detect a repacked or edited
/// tree. A different packing also declines the optimization conservatively.
pub(crate) fn audited_source_pack(env: &FetchEnv<'_>, name: &str, version: &str, checksum: &str) -> bool {
    use blaze_fetch::pack::{FOOTER, PackView};

    let pin = match (name, version) {
        ("crossbeam-deque", "0.8.8") => "ba4de96bb6d56e0137d11457ae5cea333f89748f455e08a3d9b672b3ace9ea33",
        ("crossbeam-epoch", "0.9.21") => "b003e24be89486da0851306ac7a11c920899e9f261ea655bb95e0719238a4659",
        ("zmij", "1.0.23") => "ded3da35397eae5516c5c4361099599d10fc32597d5b7ad5341a58925ec86a54",
        ("encoding_rs", "0.8.44") => "ffa05d1e4a3df0730c41f00ee7a36b48692a27ea54ba44591a19efe9a38b70e1",
        ("rustversion", "1.0.23") => "da9d72d810fb174d98e32750c34d4c9775207cea4c643276b0ec93d002d897a0",
        ("multiversion_no_op", "1.0.0") => "be0947238e2574f531a4fa726c6e75e7f1d3c3055b4ff816c75aa95815efd402",
        _other => return false,
    };
    let Some(home) = env.home_root() else { return false };
    let Ok(sha256) = blaze_hex::decode_array::<32>(checksum.as_bytes()) else { return false };
    let source = blaze_fetch::SourceId::Crate { name, version, sha256 };
    let key = crate::fetch::key_hex(&source.key());
    let Ok(file) = core::str::from_utf8(&key) else { return false };
    let path = home.store_dir().join(blaze_paths::home::names::SOURCES).join(file);
    let Ok(mapping) = blaze_core::Mapping::map_file(&path) else { return false };
    let bytes = mapping.bytes();
    let Ok(digest) = blaze_hex::decode_array::<FOOTER>(pin.as_bytes()) else { return false };
    bytes.ends_with(&digest) && PackView::open_source(&source, bytes).is_ok()
}

/// The library-features records (blaze-world lib_features_record.rs) in the command's store:
/// a hit is read in place and never walks (rule 77); a miss is walked once and put. Each record
/// read or put is kept under the toolchain's root ([`Store::keep_with_toolchain`]): its key is
/// of the toolchain and blaze's build alone, so it lives as long as the toolchain's crates'
/// records, not as long as one checkout's answer.
pub(crate) struct CommandFeatures<'c, 's, 'm> {
    pub(crate) cx: &'c Cx,
    pub(crate) store: &'s mut dyn Store<'m>,
    /// Owned copy of the last record read (`Store::get_into`), so reading an uncommitted
    /// features record never pins its shared arena in `Lent::kept_arenas`.
    pub(crate) held: bstd::mem::Bytes<'c>,
}

impl blaze_world::lib_features_record::FeatureRecords for CommandFeatures<'_, '_, '_> {
    type Error = CliError;

    fn get(&mut self, key: ContentId) -> Result<Option<&[u8]>, CliError> {
        self.held = bstd::mem::Bytes::new_in(self.cx.frame(), "a library-features record");
        if !self.store.get_into(self.cx, blaze_drive::Key(key), &mut self.held)? {
            return Ok(None);
        }
        self.store.keep_with_toolchain(blaze_drive::Key(key))?;
        Ok(Some(self.held.as_slice()))
    }

    fn put(&mut self, key: ContentId, bytes: &[u8]) -> Result<(), CliError> {
        self.store.put(self.cx, blaze_drive::Key(key), bytes)?;
        self.store.keep_with_toolchain(blaze_drive::Key(key))
    }
}

/// `bytes` copied into `frame`, held as long as it is.
fn held_bytes<'f>(bytes: &[u8], frame: &'f Frame) -> &'f [u8] {
    frame.alloc_slice_copy(bytes)
}

/// Words held in `frame`.
fn said<'f>(frame: &'f Frame, words: core::fmt::Arguments<'_>) -> &'f str {
    let text = blaze_own::text::format(frame, core::format_args!("{words}"));
    crate::work::held_str(text.as_str(), frame)
}

/// Empty checkout tree for [`blaze_world::script_world`]: toolchain packs never read tree 0.
struct NoCheckout;

impl blaze_world::Tree for NoCheckout {
    fn file(&self, _path: &str) -> Option<&[u8]> {
        None
    }
}

static NO_CHECKOUT: NoCheckout = NoCheckout;

/// Places only checkout path packages for [`blaze_world::open_list`], without touching any
/// fetched registry or git package.
struct MembersOnly<'f> {
    members: &'f [blaze_world::CheckoutPath<'f>],
    lock: &'f Lock<'f>,
    bump: blaze_own::Bump<'f>,
}

impl<'f> blaze_world::Packages<'f> for MembersOnly<'f> {
    fn place(&mut self, package: LockId) -> Result<blaze_world::Place<'f>, blaze_world::WorldError<'f>> {
        match self.members.iter().find(|entry| entry.id == package) {
            Some(blaze_world::CheckoutPath { dir, kind: blaze_world::PathKind::Member, .. }) => Ok(blaze_world::Place::Checkout { dir }),
            Some(blaze_world::CheckoutPath { dir, kind: blaze_world::PathKind::External, .. }) => Ok(blaze_world::Place::Path { dir }),
            None => Err(blaze_world::WorldError::PathNotPlaced { package: self.bump.alloc_str(&self.lock.package(package).name) }),
        }
    }
}

impl<'f> Scripts<'f> {
    /// The command's scripts, made once at its first `Script` job from an already-made names world.
    pub(crate) fn open(
        cx: &Cx,
        env: &FetchEnv<'_>,
        names: &crate::names::NamesWorld<'_>,
        graph_record: &'f [u8],
        lock: Option<&'f Lock<'static>>,
        members: Option<&[crate::graph::CheckoutDir]>,
        frame: &'f Frame,
    ) -> Result<Scripts<'f>, SetupError<'f>> {
        let by_subject = {
            let _cx = cx.span("scripts: the world's runs by subject");
            names.script_runs(frame.arena().alloc())
        };
        let graph = Self::decode_graph(cx, graph_record, frame)?;
        Self::finish_open(cx, env, graph, None, by_subject, graph_record, lock, members.map(|dirs| Self::checkout_paths(dirs, frame)), frame)
    }

    /// Lightweight scripts setup when no `Names` task has built the full world yet: decodes the
    /// unit graph and opens only the toolchain shelf (for native probe answers) and
    /// script-reading crates' `cfg`s, without mapping or laying out any fetched package.
    #[expect(clippy::too_many_arguments, reason = "lightweight Scripts setup taking graph, lock, members, and frame")]
    pub(crate) fn open_light(
        cx: &Cx,
        env: &FetchEnv<'_>,
        names: &crate::names::Names<'f>,
        graph_record: &'f [u8],
        lock: Option<&'f Lock<'static>>,
        members: Option<&[crate::graph::CheckoutDir]>,
        frame: &'f Frame,
    ) -> Result<Scripts<'f>, SetupError<'f>> {
        let home_root = env.home_root().ok_or(SetupError::NoHome)?;
        let lock_ref: &'f Lock<'f> = lock.ok_or(SetupError::NoLock)?;
        let member_slice = Self::checkout_paths(members.ok_or(SetupError::NoMembers)?, frame);
        let bump: blaze_own::Bump<'f> = frame.alloc(Erased::new(frame)).bump();
        let graph = Self::decode_graph(cx, graph_record, frame)?;
        let mut shelf = {
            let _cx = cx.span("scripts: toolchain shelf opened");
            crate::toolchain::HomeShelf::open_ensured(cx, env, home_root, frame).map_err(|e| SetupError::Setting(said(frame, format_args!("toolchain shelf: {e}"))))?
        };
        let mut packages = MembersOnly { members: member_slice, lock: lock_ref, bump };
        let listed = {
            let _cx = cx.span("scripts: toolchain list opened");
            blaze_world::open_list(&mut shelf, env.toolchain, env.target.as_str(), graph, lock_ref, &mut packages, bump)
                .map_err(|e| SetupError::Setting(said(frame, format_args!("script list: {e}"))))?
        };
        let listed: &'f blaze_world::Listed<'f, crate::toolchain::Held<'f>> = blaze_own::Box::into_bump_ref(blaze_own::Box::new_in(listed, frame));
        let sw = {
            let _cx = cx.span("scripts: toolchain world made");
            blaze_world::script_world(graph, listed, &NO_CHECKOUT, bump).map_err(|e| SetupError::Setting(said(frame, format_args!("script world: {e}"))))?
        };
        let sw: &'f blaze_world::ScriptWorld<'f> = blaze_own::Box::into_bump_ref(blaze_own::Box::new_in(sw, frame));
        let by_subject = names.script_runs(frame.arena().alloc());
        Self::finish_open(cx, env, graph, Some(sw), by_subject, graph_record, lock, Some(member_slice), frame)
    }

    fn checkout_paths(listed: &[crate::graph::CheckoutDir], frame: &'f Frame) -> &'f [blaze_world::CheckoutPath<'f>] {
        frame.alloc_slice_from_iter(listed.iter().map(|entry| blaze_world::CheckoutPath {
            id: entry.id, dir: crate::work::held_str(entry.dir.as_str(), frame), kind: entry.kind,
        }))
    }

    fn decode_graph(cx: &Cx, graph_record: &[u8], frame: &'f Frame) -> Result<&'f UnitGraph<'f>, SetupError<'f>> {
        let _cx = cx.span("scripts: unit graph decoded");
        let alloc = frame.alloc(Erased::new(frame)).handle();
        let decoded = blaze_unit_graph::record::decode(graph_record, alloc)
            .map_err(|e| SetupError::Setting(said(frame, format_args!("unit graph decode: {e}"))))?;
        let decoded: &'f blaze_unit_graph::record::Decoded<'f> =
            blaze_own::Box::into_bump_ref(blaze_own::Box::new_in(decoded, frame));
        Ok(&decoded.graph)
    }

    #[expect(clippy::too_many_arguments, reason = "shared Scripts constructor")]
    fn finish_open(
        cx: &Cx,
        env: &FetchEnv<'_>,
        graph: &'f UnitGraph<'f>,
        script_world: Option<&'f blaze_world::ScriptWorld<'f>>,
        by_subject: crate::guarded::Scratch<'f, (ContentId, UnitId, Side)>,
        graph_record: &'f [u8],
        lock: Option<&'f Lock<'static>>,
        members: Option<&'f [blaze_world::CheckoutPath<'f>]>,
        frame: &'f Frame,
    ) -> Result<Scripts<'f>, SetupError<'f>> {
        if env.home_root().is_none() {
            return Err(SetupError::NoHome);
        }
        let lock: &'f Lock<'f> = lock.ok_or(SetupError::NoLock)?;
        let members = members.ok_or(SetupError::NoMembers)?;
        let alloc: Alloc<'f> = env.heap.alloc();
        let _cx = cx.span("scripts: the fetched sources");
        let folder = crate::fetch::sources_native(env, frame).ok_or(SetupError::NoHome)?;
        let dir = SourcesDir { folder: crate::work::held_str(folder.as_str(), frame), frame };
        let sources = StoreSources::new(lock, dir, blaze_fetch::pack::PackView::open_source_put, alloc).map_err(|error| SetupError::Sources(said(frame, format_args!("{error}"))))?;
        Ok(Scripts {
            native_table: None, shared: None, graph_record, graph, script_world,
            by_subject, sources, lock, members,
            files: blaze_build_script::guarded::GuardedVec::new_in(alloc),
            dep_files: blaze_build_script::guarded::GuardedVec::new_in(Alloc::of(frame)),
            setups_opened: 0,
        })
    }

    /// The shared setups opened this command: 1 once a job was made ready to run, else 0.
    pub(crate) fn setups_opened(&self) -> u32 {
        self.setups_opened
    }

    /// Only native admission needs try-compile facts. Keep the result (including
    /// a refusal) on the coordinator, which owns the mutable record store.
    pub(crate) fn native_table(
        &mut self, cx: &Cx, names: Option<&crate::names::Names<'f>>,
        records: &mut dyn Store<'_>, tool: blaze_drive::Tool, alloc: Alloc<'_>, frame: &'f Frame,
    ) -> Result<&'f Arc<std::vec::Vec<Row>>, &'f str> {
        if let Some(table) = self.native_table {
            return table;
        }
        let world = match names.and_then(|names| names.made()).filter(|made| made.has_open_packs()) {
            Some(made) => made.world(),
            None => &self.script_world.ok_or("missing script world for native probes")?.world,
        };
        let _span = cx.span("scripts: native probe answers (library features listed)");
        let mut features = CommandFeatures { cx, store: records, held: bstd::mem::Bytes::new_in(cx.frame(), "a library-features record") };
        // Both native placements used the host table. The old setup also
        // scanned wasm32-wasip1 and immediately discarded that table.
        let table = crate::work::unwinding(|| {
            let rows = blaze_world::script_setting::probe_table(
                world, Side::Target, crate::graph::TRIPLE, tool.0, &mut features, alloc,
            ).map_err(|error| {
                let failure = said(frame, format_args!("the probe table: {error}"));
                bstd::error::ignored(error, crate::Ignore::ReturnedAsText);
                failure
            })?;
            let held: &'f Arc<std::vec::Vec<Row>> = blaze_own::Box::into_bump_ref(
                blaze_own::Box::new_in(Arc::new(rows.to_vec()), frame),
            );
            Ok(held)
        }).unwrap_or(Err("opening the native script probe table panicked"));
        self.native_table = Some(table);
        table
    }

    /// The runtime and spawn snapshot are shared across jobs. Native probes
    /// open separately after the coordinator admits a binary.
    fn shared(
        &mut self,
        cx: &Cx,
        env: &FetchEnv<'_>,
        probes: CommandProbes<'_>,
        scripts_producer: blaze_ids::producer::ProducerId<blaze_ids::producer::Scripts>,
        frame: &'f Frame,
    ) -> Result<&'f Shared<'f>, &'f str> {
        if let Some(opened) = self.shared {
            return opened;
        }
        let _cx = cx.span("scripts: shared runtime and spawn pins");
        self.setups_opened = self.setups_opened.saturating_add(1);
        let opened = Scripts::open_shared(cx, env, probes, scripts_producer, self.graph_record, frame).map_err(|error| said(frame, format_args!("{error}")));
        self.shared = Some(opened);
        opened
    }

    fn open_shared(
        cx: &Cx,
        env: &FetchEnv<'_>,
        probes: CommandProbes<'_>,
        scripts_producer: blaze_ids::producer::ProducerId<blaze_ids::producer::Scripts>,
        graph_record: &'f [u8],
        frame: &'f Frame,
    ) -> Result<&'f Shared<'f>, SetupError<'f>> {
        let home_root = env.home_root().ok_or(SetupError::NoHome)?;
        let store = home_root.store_dir();
        let fs_root = probes
            .fs_root(cx)
            .map_err(|error| SetupError::Runtime(crate::work::held_str(error.detail.as_str(), frame)))?;
        let runtime = ScriptRuntime::new(&store, fs_root).map_err(|error| {
            let text = blaze_text::text_in(frame, |out| {
                use blaze_text::PutDisplay as _;
                out.put_display(&error)
            });
            SetupError::Runtime(crate::work::held_str(text.as_str(), frame))
        })?;

        // Native runner setup (clang shelf download/verification, jobserver FIFO, fact shim) runs
        // lazily on the worker thread inside `scripts::run` (never synchronously on the coordinator
        // thread during `AdmitPipeline`), and skips the 1.83 GiB clang download for pure-Rust
        // `VerifiedSafe` build scripts (Rule 3, Rule 30, Rule 100).
        let spawn_snapshot = match probes.spawn_setting_snapshot(cx) {
            Ok(spawn) => spawn,
            Err(error) => return Err(SetupError::Setting(said(frame, format_args!("{error}")))),
        };
        let spawn = Arc::new(spawn_snapshot);
        // The edge's resolved root, copied into the frame the shared state lives in: never
        // resolved again here.
        let checkout = env.served.within(frame);
        let linux_sysroot = if env.target.is_host() {
            env.linux_sysroot.ok().flatten().map(|linux| linux.within(frame))
        } else {
            None
        };
        let no_sdk = sdk_identity(env).is_none();
        let producer_hex = crate::producers::proc_macro_compiler_id(scripts_producer);
        let producer_id = crate::work::held_str(producer_hex.as_str(), frame);
        let shared: &'f Shared<'f> = blaze_own::Box::into_bump_ref(blaze_own::Box::new_in(Shared { result_alloc: env.heap.shared(), runtime, store, checkout, spawn, no_sdk, linux_sysroot, producer_id, target: env.target, graph_record }, frame));
        Ok(shared)
    }

    /// Revalidates the live Linux host sysroot against the command's pinned digest right before
    /// coordinator-side publication of a native `Script` record (Codex #4730283376, Rule 21/25).
    pub(crate) fn verify_linux_sysroot_unchanged<'a>(
        &self,
        host: &str,
        alloc: Alloc<'a>,
    ) -> Result<(), blaze_proc_macro::native_setting::NativeSettingError<'a>> {
        if let Some(linux) = self.shared.and_then(Result::ok).and_then(|shared| shared.linux_sysroot) {
            linux.verify_unchanged(host, alloc)?;
        }
        Ok(())
    }

    fn unit_of(&self, name: Name) -> Option<(UnitId, Side)> {
        let at = self.by_subject.binary_search_by_key(&name.subject, |(subject, _, _)| *subject).ok()?;
        self.by_subject.get(at).map(|row| (row.1, row.2))
    }
}

/// Builds the Linux native build-script setting strictly from the command's already-resolved
/// [`FetchEnv::linux_sysroot`]. When `linux_sysroot` is `Ok(None)` (deferred because the command
/// planned zero `RanAs::Native` build scripts), refuses without touching `/usr/include` or the GCC
/// runtime directory (preventing redundant recursive sysroot hashing).
fn linux_native_setting_for_env<'f>(
    shelf_dir: Option<&str>,
    work_dir: &str,
    linux_sysroot: Result<Option<crate::sdk::ResolvedLinuxHost<'_>>, &str>,
    host: &'f str,
    alloc: Alloc<'f>,
    frame: &'f Frame,
) -> Result<blaze_proc_macro::native_setting::OwnedNativeSetting<'f>, &'f str> {
    match linux_sysroot {
        Err(why) => Err(crate::work::held_str(why, frame)),
        Ok(Some(resolved)) => {
            let built = match shelf_dir {
                Some(shelf) => blaze_proc_macro::native_setting::native_setting_from_resolved_linux(
                    shelf,
                    resolved.as_setting(),
                    work_dir,
                    host,
                    alloc,
                ),
                None => blaze_proc_macro::native_setting::native_setting_from_resolved_linux_no_shelf(
                    resolved.as_setting(),
                    work_dir,
                    host,
                    alloc,
                ),
            };
            built.map_err(|error| {
                let text = blaze_text::text_in(frame, |out| {
                    use blaze_text::{PutDisplay as _, Writes as _};
                    out.str("the native runner's setting (D112): ").put_display(&error)
                });
                crate::work::held_str(text.as_str(), frame)
            })
        }
        Ok(None) => Err(
            "the native runner's setting (D112): Linux host sysroot was not resolved for this command (no native build script planned)",
        ),
    }
}

/// Shared handle to the single command-level [`blaze_proc_macro::native_setting::NativeRun`]
/// (pinned clang shelf, resolved macOS SDK / Linux sysroot, placed fact shim, and jobserver fifo).
/// Stored with [`blaze_own::SharedAlloc`] so the handle is naturally `Send + Sync` across pool
/// workers, and ends the jobserver once when the last reference drops (Rule 30).
pub(crate) struct SharedNativeRun {
    shelf: blaze_own::String<blaze_own::SharedAlloc<'static>>,
    sdk: blaze_own::String<blaze_own::SharedAlloc<'static>>,
    sdk_extra: Option<blaze_own::String<blaze_own::SharedAlloc<'static>>>,
    sdk_lib: Option<blaze_own::String<blaze_own::SharedAlloc<'static>>>,
    sdk_gcc_lib: Option<blaze_own::String<blaze_own::SharedAlloc<'static>>>,
    sdk_dynamic_linker: Option<blaze_own::String<blaze_own::SharedAlloc<'static>>>,
    sdk_rpaths_nul: blaze_own::String<blaze_own::SharedAlloc<'static>>,
    sdk_extra_reads_nul: blaze_own::String<blaze_own::SharedAlloc<'static>>,
    sdk_version: blaze_own::String<blaze_own::SharedAlloc<'static>>,
    sysroot: blaze_build_script::toolchain::Sysroot,
    work: blaze_own::String<blaze_own::SharedAlloc<'static>>,
    shim: blaze_own::String<blaze_own::SharedAlloc<'static>>,
    deadline: core::time::Duration,
    jobs: blaze_proc_macro::jobserver::Jobserver,
    fs_root: bstd::fs::Dir<bstd::fs::ReadWrite>,
}

impl SharedNativeRun {
    pub(crate) fn setting(&self) -> NativeSetting<'_> {
        NativeSetting {
            shelf: self.shelf.as_str(),
            sdk: self.sdk.as_str(),
            sdk_extra: self.sdk_extra.as_deref(),
            sdk_lib: self.sdk_lib.as_deref(),
            sdk_gcc_lib: self.sdk_gcc_lib.as_deref(),
            sdk_dynamic_linker: self.sdk_dynamic_linker.as_deref(),
            sdk_rpaths: blaze_proc_macro::native_unit::Rpaths::from_nul(self.sdk_rpaths_nul.as_str()),
            sdk_extra_reads: blaze_proc_macro::native_unit::Rpaths::from_nul(self.sdk_extra_reads_nul.as_str()),
            sdk_version: self.sdk_version.as_str(),
            sysroot: self.sysroot,
            work: self.work.as_str(),
            deadline: self.deadline,
            jobs: &self.jobs,
            shim: Some(self.shim.as_str()),
            fs_root: &self.fs_root,
        }
    }
}

impl Drop for SharedNativeRun {
    fn drop(&mut self) {
        end_jobs(&self.jobs);
    }
}

/// Stable semantic class of a dependency build-script probe/pin setup failure (hashed into
/// error-tagged task keys instead of diagnostic prose or machine paths, Rule 21).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub(crate) enum ProbeErrorKind {
    CProbesOpen = 1,
    SpawnPinsOpen = 2,
    AnswererIdentity = 3,
    RootUnitMissing = 5,
    FrameReserve = 6,
    PlannedDrift = 7,
    RustcProbesOpen = 8,
    NativeRunOpen = 9,
}

impl ProbeErrorKind {
    pub(crate) const fn tag(self) -> u8 {
        match self {
            ProbeErrorKind::CProbesOpen => 1,
            ProbeErrorKind::SpawnPinsOpen => 2,
            ProbeErrorKind::AnswererIdentity => 3,
            ProbeErrorKind::RootUnitMissing => 5,
            ProbeErrorKind::FrameReserve => 6,
            ProbeErrorKind::PlannedDrift => 7,
            ProbeErrorKind::RustcProbesOpen => 8,
            ProbeErrorKind::NativeRunOpen => 9,
        }
    }
}

/// Error initializing shared command-level C-probe or derived-fact pin settings.
#[derive(Debug)]
pub(crate) struct ProbeSetupError {
    pub(crate) kind: ProbeErrorKind,
    pub(crate) detail: blaze_own::String<blaze_own::SharedAlloc<'static>>,
}

impl ProbeSetupError {
    pub(crate) fn new(kind: ProbeErrorKind, detail: blaze_own::String<blaze_own::SharedAlloc<'static>>) -> Self {
        Self { kind, detail }
    }

    pub(crate) fn from_str(kind: ProbeErrorKind, detail: &str, shared: blaze_own::SharedAlloc<'static>) -> Self {
        Self { kind, detail: blaze_own::String::from_str_in(detail, shared) }
    }

    pub(crate) fn duplicate(&self) -> Self {
        Self::from_str(self.kind, self.detail.as_str(), *self.detail.allocator())
    }
}

impl core::fmt::Display for ProbeSetupError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(self.detail.as_str())
    }
}

/// Fault-injection plant for [`SharedCommandProbes`] DST negative controls (`AGENTS.md` `dst-not-review`).
#[cfg(test)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ProbeOncePlant {
    /// Production behavior: coalesce concurrent initializers through `bstd::sync::Once`.
    None,
    /// Planted bug: bypass `bstd::sync::Once` so racing callers initialize independently.
    SkipOnce,
}

/// Test-only bug plant for [`CheckedHexSlot`] DST negative controls (rule 23).
#[cfg(test)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CheckedHexPlant {
    None,
    /// Skips seqlock odd/mismatch verification so a concurrent mid-write read observes torn words.
    SkipSeqCheck,
}

/// Lock-free updatable `Option<Hex64>` snapshot (`Send + Sync`, zero allocations, zero `std`).
///
/// Uses a seqlock over the 32-byte `ContentId` representation of `Hex64` so a completed check
/// (certificate hit, accepted ready preflight, phase planning, or pinned JIT launch) can always
/// publish or clear the exact dependency-probe tag it selected — overwriting any earlier
/// preflight observation without blocking or allocating.
struct CheckedHexSlot {
    seq: core::sync::atomic::AtomicU64,
    present: core::sync::atomic::AtomicBool,
    words: [core::sync::atomic::AtomicU64; 4],
    #[cfg(test)]
    plant: CheckedHexPlant,
}

impl CheckedHexSlot {
    fn new() -> Self {
        Self {
            seq: core::sync::atomic::AtomicU64::new(0),
            present: core::sync::atomic::AtomicBool::new(false),
            words: [
                core::sync::atomic::AtomicU64::new(0),
                core::sync::atomic::AtomicU64::new(0),
                core::sync::atomic::AtomicU64::new(0),
                core::sync::atomic::AtomicU64::new(0),
            ],
            #[cfg(test)]
            plant: CheckedHexPlant::None,
        }
    }

    #[cfg(test)]
    fn new_with_plant(plant: CheckedHexPlant) -> Self {
        Self {
            seq: core::sync::atomic::AtomicU64::new(0),
            present: core::sync::atomic::AtomicBool::new(false),
            words: [
                core::sync::atomic::AtomicU64::new(0),
                core::sync::atomic::AtomicU64::new(0),
                core::sync::atomic::AtomicU64::new(0),
                core::sync::atomic::AtomicU64::new(0),
            ],
            plant,
        }
    }

    fn acquire_write(&self) -> u64 {
        use core::sync::atomic::Ordering;
        let mut seq = self.seq.load(Ordering::Relaxed);
        loop {
            if seq & 1 != 0 {
                core::hint::spin_loop();
                seq = self.seq.load(Ordering::Relaxed);
                continue;
            }
            let odd = seq.wrapping_add(1);
            match self.seq.compare_exchange_weak(seq, odd, Ordering::Acquire, Ordering::Relaxed) {
                Ok(_) => {
                    // Pair with try_load_once's acquire fence. A reader that sees any
                    // relaxed payload write must also see at least this odd sequence.
                    core::sync::atomic::fence(Ordering::Release);
                    return odd;
                }
                Err(actual) => seq = actual,
            }
        }
    }

    fn publish(&self, hex: crate::native_module_compile::Hex64) {
        self.publish_with_hook(hex, || {});
    }

    fn publish_with_hook(&self, hex: crate::native_module_compile::Hex64, on_mid_write: impl FnOnce()) {
        use core::sync::atomic::Ordering;
        let odd = self.acquire_write();
        let bytes = hex.to_content_id().0;
        let mut hook = Some(on_mid_write);
        for (idx, (dst, chunk)) in self.words.iter().zip(bytes.chunks_exact(8)).enumerate() {
            if let Ok(arr) = <[u8; 8]>::try_from(chunk) {
                dst.store(u64::from_le_bytes(arr), Ordering::Relaxed);
            }
            if idx == 1 {
                if let Some(cb) = hook.take() {
                    cb();
                }
            }
        }
        self.present.store(true, Ordering::Relaxed);
        self.seq.store(odd.wrapping_add(1), Ordering::Release);
    }

    fn clear(&self) {
        use core::sync::atomic::Ordering;
        let odd = self.acquire_write();
        self.present.store(false, Ordering::Relaxed);
        self.seq.store(odd.wrapping_add(1), Ordering::Release);
    }

    /// Single non-blocking seqlock read attempt: returns `Ok(val)` when a consistent snapshot was
    /// observed, or `Err(())` when a concurrent write was in progress and the caller must retry.
    fn try_load_once(&self) -> Result<Option<crate::native_module_compile::Hex64>, ()> {
        use core::sync::atomic::Ordering;
        let [w0, w1, w2, w3] = &self.words;
        let s1 = self.seq.load(Ordering::Acquire);
        #[cfg(test)]
        let skip_seq = matches!(self.plant, CheckedHexPlant::SkipSeqCheck);
        #[cfg(not(test))]
        let skip_seq = false;
        if !skip_seq && (s1 & 1 != 0) {
            return Err(());
        }
        let present = self.present.load(Ordering::Relaxed);
        let words = [
            w0.load(Ordering::Relaxed),
            w1.load(Ordering::Relaxed),
            w2.load(Ordering::Relaxed),
            w3.load(Ordering::Relaxed),
        ];
        core::sync::atomic::fence(Ordering::Acquire);
        let s2 = self.seq.load(Ordering::Relaxed);
        if !skip_seq && s1 != s2 {
            return Err(());
        }
        if !present {
            return Ok(None);
        }
        let mut bytes = [0u8; 32];
        for (dst, word) in bytes.chunks_exact_mut(8).zip(words) {
            dst.copy_from_slice(&word.to_le_bytes());
        }
        Ok(Some(crate::native_module_compile::Hex64::from_bytes(bytes)))
    }

    fn load(&self) -> Option<crate::native_module_compile::Hex64> {
        loop {
            match self.try_load_once() {
                Ok(val) => return val,
                Err(()) => core::hint::spin_loop(),
            }
        }
    }
}

/// Lifetime-free command-level lazy holder for `CProbeSetting` and derived-fact `SpawnSetting`,
/// instantiated once at the command's edge and paired with `&FetchEnv` via [`CommandProbes`] so:
/// - Zero home/clang-shelf/userland I/O runs until actually needed (workspace `Script` run, or a
///   unit whose host-unit closure runs dependency build scripts).
/// - `open_command_c_probes` (`HermeticClangProbe`'s `verify_flight` and `VerifiedExec`) and
///   `fact_pins::command_spawn_setting` are each opened at most once per command and reused
///   between planning, wave-0 self-compiles/keying, and wave-1 `Script` runs (Rule 30).
/// - `fact_pins::command_spawn_setting` errors are preserved and propagated verbatim (Rule 3).
pub(crate) struct SharedCommandProbes {
    c_probes: bstd::sync::Once<Option<blaze_proc_macro::probe_clang::CProbeSetting>>,
    sdk_hex: bstd::sync::Once<Result<blaze_own::String<blaze_own::SharedAlloc<'static>>, ProbeSetupError>>,
    rustc_probes: bstd::sync::Once<Result<Option<blaze_proc_macro::script_probes::ScriptProbes>, ProbeSetupError>>,
    spawn_setting: bstd::sync::Once<Result<SpawnSetting, ProbeSetupError>>,
    native_run: bstd::sync::Once<Result<Arc<SharedNativeRun>, ProbeSetupError>>,
    safe_native_run: bstd::sync::Once<Result<Arc<SharedNativeRun>, ProbeSetupError>>,
    fs_root: bstd::sync::Once<Result<bstd::fs::Dir<bstd::fs::ReadWrite>, ProbeSetupError>>,
    /// Dependency-probe identity published by the completed `check` (or pinned certificate),
    /// reused by start-time proc-macro runners (`RunProcs` via `Standing`) so `run`/`test`/`export`
    /// look up the exact `MacroModule` that `check` selected and produced even if a host closure
    /// shifts afterwards or shifted between an earlier preflight and phase planning.
    checked_dep_probe_hex: CheckedHexSlot,
    #[cfg(test)]
    plant: ProbeOncePlant,
}

impl SharedCommandProbes {
    /// Creates an uninitialized lazy holder (zero I/O, zero allocations).
    pub(crate) fn new() -> Self {
        Self {
            c_probes: bstd::sync::Once::new("command.c_probes"),
            sdk_hex: bstd::sync::Once::new("command.sdk_hex"),
            rustc_probes: bstd::sync::Once::new("command.rustc_probes"),
            spawn_setting: bstd::sync::Once::new("command.spawn_setting"),
            native_run: bstd::sync::Once::new("command.native_run"),
            safe_native_run: bstd::sync::Once::new("command.safe_native_run"),
            fs_root: bstd::sync::Once::new("command.fs_root"),
            checked_dep_probe_hex: CheckedHexSlot::new(),
            #[cfg(test)]
            plant: ProbeOncePlant::None,
        }
    }

    #[cfg(test)]
    pub(crate) fn new_with_plant(plant: ProbeOncePlant) -> Self {
        Self {
            c_probes: bstd::sync::Once::new("command.c_probes"),
            sdk_hex: bstd::sync::Once::new("command.sdk_hex"),
            rustc_probes: bstd::sync::Once::new("command.rustc_probes"),
            spawn_setting: bstd::sync::Once::new("command.spawn_setting"),
            native_run: bstd::sync::Once::new("command.native_run"),
            safe_native_run: bstd::sync::Once::new("command.safe_native_run"),
            fs_root: bstd::sync::Once::new("command.fs_root"),
            checked_dep_probe_hex: CheckedHexSlot::new(),
            plant,
        }
    }

    /// A command's probe setup, dependency keys and saved reads share one SDK snapshot.
    pub(crate) fn encode_sdk_hex(
        &self,
        cx: &Cx,
        sdk: blaze_apple_sdk::Sdk<'_>,
        shared: blaze_own::SharedAlloc<'static>,
    ) -> Result<&str, ProbeSetupError> {
        let slot = self.sdk_hex.get_or_make(cx, |_| {
            let identity = crate::sdk::darwin_tree_digest(sdk.folder()).map(|tree| {
                let mut hex = [0u8; 64];
                blaze_own::String::from_str_in(blaze_hex::encode_array_str(&tree.0, &mut hex), shared)
            }).map_err(|why| ProbeSetupError::new(
                ProbeErrorKind::CProbesOpen,
                blaze_own::text::format(shared, core::format_args!("hashing Darwin SDK {}: {why}", sdk.folder())),
            ));
            Ok::<_, core::convert::Infallible>(identity)
        }).map_err(|why| ProbeSetupError::new(
            ProbeErrorKind::CProbesOpen,
            blaze_own::text::format(shared, core::format_args!("opening command SDK identity: {why}")),
        ))?;
        match slot {
            Ok(hex) => Ok(hex.as_str()),
            Err(why) => Err(why.duplicate()),
        }
    }

    /// Pairs this shared command holder with the resolved command `env` (zero cost, `Copy`).
    pub(crate) fn with_env<'a>(&'a self, env: &'a FetchEnv<'a>) -> CommandProbes<'a> {
        CommandProbes { inner: self, env, sdk: env.sdk, reuse_checked_dep_probes: false }
    }

    /// Publishes the verified dependency-probe identity selected by the completed check
    /// (certificate hit, accepted ready preflight, phase planning, or pinned JIT launch),
    /// overwriting any earlier preflight observation so start-time `RunProcs` with
    /// `.with_checked_snapshot()` always look up the exact `MacroModule` tag produced.
    pub(crate) fn publish_checked_dep_probe_hex(&self, hex: crate::native_module_compile::Hex64) {
        self.checked_dep_probe_hex.publish(hex);
    }

    /// Clears any previously published dependency-probe snapshot when the completed check has no
    /// verified probe-dependent `MacroModule` tag.
    pub(crate) fn clear_checked_dep_probe_hex(&self) {
        self.checked_dep_probe_hex.clear();
    }

    #[cfg(test)]
    pub(crate) fn c_probes_initialized(&self) -> bool {
        self.c_probes.get().is_some()
    }

    #[cfg(test)]
    pub(crate) fn spawn_setting_initialized(&self) -> bool {
        self.spawn_setting.get().is_some()
    }

    #[cfg(test)]
    pub(crate) fn native_run_initialized(&self) -> bool {
        self.native_run.get().is_some()
    }

    #[cfg(test)]
    pub(crate) fn safe_native_run_initialized(&self) -> bool {
        self.safe_native_run.get().is_some()
    }
}

/// Borrowed handle combining the single command-level [`SharedCommandProbes`] with the command's
/// resolved [`FetchEnv`] and macOS SDK snapshot.
#[derive(Clone, Copy)]
pub(crate) struct CommandProbes<'a> {
    inner: &'a SharedCommandProbes,
    env: &'a FetchEnv<'a>,
    sdk: Result<blaze_apple_sdk::Sdk<'a>, blaze_apple_sdk::SdkRefused<'a>>,
    /// When `true` (start-time `RunProcs` via `Standing`), `dep_probe_identity_hex` reuses the
    /// verified check-time digest stored in `inner.checked_dep_probe_hex` instead of rescanning.
    reuse_checked_dep_probes: bool,
}

impl<'a> CommandProbes<'a> {
    /// Verify the planner's package against the same store used by script jobs.
    pub(crate) fn audited_source_pack(&self, unit: &Unit<'_>, checksum: &str) -> bool {
        audited_source_pack(self.env, unit.name.as_str(), unit.version.as_str(), checksum)
    }

    /// Shared allocator handle carried by this command's resolved environment.
    pub(crate) fn shared(&self) -> blaze_own::SharedAlloc<'static> {
        self.env.heap.shared()
    }

    /// Filesystem capability carried by this command's resolved environment (Rule 75).
    pub(crate) fn fs(&self) -> &'a bstd::fs::Fs {
        &self.env.fs
    }

    /// Resolved macOS SDK snapshot carried by this probe handle.
    pub(crate) fn sdk(&self) -> Result<blaze_apple_sdk::Sdk<'a>, blaze_apple_sdk::SdkRefused<'a>> {
        self.sdk
    }

    /// Lazily opens and shares one reusable filesystem-root [`bstd::fs::Dir<bstd::fs::ReadWrite>`]
    /// capability across all build scripts, proc-macro expansion stores, and native script
    /// runtimes in this command (zero nested `Io::native` / `io_uring` rings, Rule 75).
    pub(crate) fn fs_root(&self, cx: &Cx) -> Result<bstd::fs::Dir<bstd::fs::ReadWrite>, ProbeSetupError> {
        let shared = self.env.heap.shared();
        let slot = self
            .inner
            .fs_root
            .get_or_make(cx, |init_cx| {
                let Some(home_root) = self.env.home_root() else {
                    return Ok::<_, core::convert::Infallible>(Err(ProbeSetupError::from_str(
                        ProbeErrorKind::NativeRunOpen,
                        "BLAZE_HOME and HOME are not set: cannot open reusable filesystem-root capability",
                        shared,
                    )));
                };
                let opened = blaze_proc_macro::record::open_fs_root(init_cx, &self.env.fs, home_root.anchor_for_fs()).map_err(|error| {
                    let msg = blaze_text::text_in(shared, |out| {
                        use blaze_text::{PutDisplay as _, Writes as _};
                        out.str("opening command filesystem root: ").put_display(&error)
                    });
                    ProbeSetupError::new(ProbeErrorKind::NativeRunOpen, msg)
                });
                Ok::<_, core::convert::Infallible>(opened)
            })
            .map_err(|error| {
                let msg = blaze_text::text_in(shared, |out| {
                    use blaze_text::{PutDisplay as _, Writes as _};
                    out.str("opening command filesystem root: ").put_display(&error)
                });
                ProbeSetupError::new(ProbeErrorKind::NativeRunOpen, msg)
            })?;
        match slot {
            Ok(dir) => Ok(blaze_own::Share::share(dir)),
            Err(err) => Err(err.duplicate()),
        }
    }

    /// Lazily opens and shares the single command-level [`SharedNativeRun`] (pinned clang shelf,
    /// resolved SDK/sysroot, fact shim, and jobserver fifo) reused across wave-0 dependency build
    /// scripts (`native_module_compile.rs`) and wave-1 workspace `Script` runs (Rule 30).
    pub(crate) fn native_run(
        &self,
        cx: &Cx,
        workers: u32,
    ) -> Result<Arc<SharedNativeRun>, ProbeSetupError> {
        let shared = self.env.heap.shared();
        let fs_root = self.fs_root(cx)?;
        let slot = self
            .inner
            .native_run
            .get_or_make(cx, |_cx| Ok::<_, core::convert::Infallible>(open_native_run(self.env, self.sdk, workers, fs_root, shared, true)))
            .map_err(|error| {
                let mut msg = blaze_own::String::from_str_in("opening command native runner: ", shared);
                let err_s = error.to_string();
                msg.push_str(err_s.as_str());
                ProbeSetupError::new(ProbeErrorKind::NativeRunOpen, msg)
            })?;
        match slot {
            Ok(run) => Ok(Arc::clone(run)),
            Err(err) => Err(err.duplicate()),
        }
    }

    /// Lazily opens a [`SharedNativeRun`] for a build script:
    /// - Reuses the full clang-shelf runner if already opened or if the pinned clang shelf is
    ///   already unpacked on disk under `HomeRoot`.
    /// - When `can_skip_clang_shelf` is `true` (pure-Rust `VerifiedSafe` build script with zero
    ///   C-toolchain closure or host tools) and the 1.83 GiB clang archive is not yet unpacked,
    ///   opens a lightweight clang-free runner (`shelf = ""`) with zero download (Rule 3, Rule 30).
    pub(crate) fn native_run_for_script(
        &self,
        cx: &Cx,
        workers: u32,
        can_skip_clang_shelf: bool,
    ) -> Result<Arc<SharedNativeRun>, ProbeSetupError> {
        if let Some(Ok(run)) = self.inner.native_run.get() {
            return Ok(Arc::clone(run));
        }
        if can_skip_clang_shelf
            && self.env.home_root().map_or(false, |hr| !clang_shelf_dir_present(&hr.store_dir(), crate::graph::TRIPLE))
        {
            let shared = self.env.heap.shared();
            let fs_root = self.fs_root(cx)?;
            let slot = self
                .inner
                .safe_native_run
                .get_or_make(cx, |_cx| {
                    Ok::<_, core::convert::Infallible>(open_native_run(self.env, self.sdk, workers, fs_root, shared, false))
                })
                .map_err(|error| {
                    let msg = blaze_text::text_in(shared, |out| {
                        use blaze_text::{PutDisplay as _, Writes as _};
                        out.str("opening safe command native runner: ").put_display(&error)
                    });
                    ProbeSetupError::new(ProbeErrorKind::NativeRunOpen, msg)
                })?;
            return match slot {
                Ok(run) => Ok(Arc::clone(run)),
                Err(err) => Err(err.duplicate()),
            };
        }
        self.native_run(cx, workers)
    }

    /// Overrides the macOS SDK snapshot carried by this probe handle (used by start-time
    /// `RunProcs` so `run`/`test`/`export` share the exact SDK resolved by `check` without
    /// cloning `FetchEnv` handles).
    pub(crate) fn with_sdk(
        self,
        sdk: Result<blaze_apple_sdk::Sdk<'a>, blaze_apple_sdk::SdkRefused<'a>>,
    ) -> Self {
        Self { sdk, ..self }
    }

    /// Marks this handle as a start-time consumer (`run`/`test`/`export` via `Standing`) that
    /// reuses the verified check-time probe identity snapshot when present.
    pub(crate) fn with_checked_snapshot(self) -> Self {
        Self { reuse_checked_dep_probes: true, ..self }
    }

    /// Lazily opens and shares the single command-level `CProbeSetting` (`Ok(None)` when neither
    /// `BLAZE_HOME` nor `HOME` is set).
    pub(crate) fn c_probes(
        &self,
        cx: &Cx,
    ) -> Result<Option<blaze_proc_macro::probe_clang::CProbeSetting>, ProbeSetupError> {
        let Some(home_root) = self.env.home_root() else { return self.c_probes_with(cx, |_| None) };
        let sdk_pair = match self.sdk {
            Ok(sdk) => Some((sdk.folder(), self.inner.encode_sdk_hex(cx, sdk, self.shared())?)),
            Err(_) => None,
        };
        self.c_probes_with(cx, |cx| {
            Some(open_c_probes_with_sdk(cx, self.env, sdk_pair, home_root, crate::graph::TRIPLE, self.env.heap.alloc()))
        })
    }

    fn c_probes_with(
        &self,
        cx: &Cx,
        open: impl FnOnce(&Cx) -> Option<blaze_proc_macro::probe_clang::CProbeSetting>,
    ) -> Result<Option<blaze_proc_macro::probe_clang::CProbeSetting>, ProbeSetupError> {
        #[cfg(test)]
        if matches!(self.inner.plant, ProbeOncePlant::SkipOnce) {
            return Ok(open(cx));
        }
        let shared = self.env.heap.shared();
        let slot = self
            .inner
            .c_probes
            .get_or_make(cx, |cx| Ok::<_, core::convert::Infallible>(open(cx)))
            .map_err(|error| {
                let mut msg = blaze_own::String::new_in(shared);
                let _ = core::fmt::Write::write_fmt(&mut msg, format_args!("opening command C probes: {error}"));
                ProbeSetupError::new(ProbeErrorKind::CProbesOpen, msg)
            })?;
        Ok(slot.as_ref().map(blaze_own::Share::share))
    }

    /// Lazily opens and shares the command's Blaze front-end `rustc` probe checker + CAS
    /// `<store>/probes/` record store (`Ok(None)` when `HOME` is unset, Issue #2909).
    pub(crate) fn rustc_probes(
        &self,
        cx: &Cx,
        producers: Option<&blaze_ids::producer::Producers>,
    ) -> Result<Option<blaze_proc_macro::script_probes::ScriptProbes>, ProbeSetupError> {
        let shared = self.env.heap.shared();
        let slot = self
            .inner
            .rustc_probes
            .get_or_make(cx, |cx| {
                let Some(home_root) = self.env.home_root() else {
                    return Ok::<_, core::convert::Infallible>(Ok(None));
                };
                let default_producers;
                let prod = match producers {
                    Some(p) => p,
                    None => {
                        default_producers = match crate::producers::scripts_source().and_then(|source| crate::producers::table(&source)) {
                            Ok(table) => table,
                            Err(why) => {
                                let msg = blaze_own::String::from_str_in(why, shared);
                                return Ok(Err(ProbeSetupError::new(ProbeErrorKind::RustcProbesOpen, msg)));
                            }
                        };
                        &default_producers
                    }
                };
                match crate::probe_checker::open_command_rustc_probes(
                    cx,
                    &self.env.fs,
                    &self.env.clock,
                    home_root,
                    self.env.toolchain,
                    prod,
                    self.env.heap,
                ) {
                    Ok(opened) => Ok(Ok(Some(opened))),
                    Err(why) => {
                        let msg = blaze_own::String::from_str_in(&why, shared);
                        Ok(Err(ProbeSetupError::new(ProbeErrorKind::RustcProbesOpen, msg)))
                    }
                }
            })
            .map_err(|error| {
                let mut msg = blaze_own::String::new_in(shared);
                let _ = core::fmt::Write::write_fmt(&mut msg, format_args!("opening command rustc probes: {error}"));
                ProbeSetupError::new(ProbeErrorKind::RustcProbesOpen, msg)
            })?;
        match slot {
            Ok(opt) => Ok(opt.as_ref().map(blaze_own::Share::share)),
            Err(err) => Err(err.duplicate()),
        }
    }

    /// Lazily computes the command's derived-fact `SpawnSetting` (`command_spawn_setting`),
    /// propagating any `CommandPinsError` verbatim (never falling back to `SpawnSetting::off()`).
    pub(crate) fn spawn_setting(&self, cx: &Cx) -> Result<&'a SpawnSetting, ProbeSetupError> {
        let shared = self.env.heap.shared();
        self.spawn_setting_with(cx, |_cx| open_spawn_setting(self.env, shared))
    }

    fn spawn_setting_with(
        &self,
        cx: &Cx,
        open: impl FnOnce(&Cx) -> Result<SpawnSetting, ProbeSetupError>,
    ) -> Result<&'a SpawnSetting, ProbeSetupError> {
        let shared = self.env.heap.shared();
        #[cfg(test)]
        if matches!(self.inner.plant, ProbeOncePlant::SkipOnce) {
            // Planted bug: invoke `open(cx)` on every call bypassing `Once` so the DST oracle
            // immediately catches duplicate initialization.
            let opened = open(cx);
            let slot = self
                .inner
                .spawn_setting
                .get_or_make(cx, |_cx| Ok::<_, core::convert::Infallible>(opened))
                .map_err(|error| {
                    let mut msg = blaze_own::String::new_in(shared);
                    let _ = core::fmt::Write::write_fmt(&mut msg, format_args!("opening command spawn pins: {error}"));
                    ProbeSetupError::new(ProbeErrorKind::SpawnPinsOpen, msg)
                })?;
            return match slot {
                Ok(setting) => Ok(setting),
                Err(why) => Err(why.duplicate()),
            };
        }
        let slot = self
            .inner
            .spawn_setting
            .get_or_make(cx, |cx| Ok::<_, core::convert::Infallible>(open(cx)))
            .map_err(|error| {
                let mut msg = blaze_own::String::new_in(shared);
                let _ = core::fmt::Write::write_fmt(&mut msg, format_args!("opening command spawn pins: {error}"));
                ProbeSetupError::new(ProbeErrorKind::SpawnPinsOpen, msg)
            })?;
        match slot {
            Ok(setting) => Ok(setting),
            Err(why) => Err(why.duplicate()),
        }
    }

    /// Returns an owned hermetic snapshot of the single command-level `SpawnSetting` (`Once`
    /// cached and shared between workspace `Script` execution and dep-script execution /
    /// keying).
    pub(crate) fn spawn_setting_snapshot(&self, cx: &Cx) -> Result<SpawnSetting, ProbeSetupError> {
        let shared = self.env.heap.shared();
        self.spawn_setting_snapshot_with(cx, |_cx| open_spawn_setting(self.env, shared))
    }

    fn spawn_setting_snapshot_with(
        &self,
        cx: &Cx,
        open: impl FnOnce(&Cx) -> Result<SpawnSetting, ProbeSetupError>,
    ) -> Result<SpawnSetting, ProbeSetupError> {
        #[cfg(test)]
        if matches!(self.inner.plant, ProbeOncePlant::SkipOnce) {
            return match open(cx) {
                Ok(setting) => Ok(crate::native_module_compile::dep_script_spawn_setting(Some(&setting))),
                Err(why) => Err(why),
            };
        }
        let shared = self.env.heap.shared();
        let slot = self
            .inner
            .spawn_setting
            .get_or_make(cx, |cx| Ok::<_, core::convert::Infallible>(open(cx)))
            .map_err(|error| {
                let mut msg = blaze_own::String::new_in(shared);
                let _ = core::fmt::Write::write_fmt(&mut msg, format_args!("opening command spawn pins: {error}"));
                ProbeSetupError::new(ProbeErrorKind::SpawnPinsOpen, msg)
            })?;
        match slot {
            Ok(setting) => Ok(crate::native_module_compile::dep_script_spawn_setting(Some(setting))),
            Err(why) => Err(why.duplicate()),
        }
    }

    /// Computes the deterministic 64-hex digest of all probe/pin inputs observable by a dependency
    /// build script — including the shared `SpawnSetting` derived-fact pins AND the live C-probe
    /// answerer's identity bounded by `cx` (`ready.answerer_id_in_cx(cx, alloc)` on Linux, which
    /// folds the live host ELF runtime closure of `clang-23`) — reusing the single coalesced
    /// command-level `CProbeSetting`.
    pub(crate) fn dep_probe_identity_hex(
        &self,
        cx: &Cx,
    ) -> Result<crate::native_module_compile::Hex64, ProbeSetupError> {
        if self.reuse_checked_dep_probes {
            if let Some(hex) = self.inner.checked_dep_probe_hex.load() {
                return Ok(hex);
            }
        }
        let spawn = self.spawn_setting(cx)?;
        let c_probes = self.c_probes(cx)?;
        use blaze_proc_macro::probe_clang::CProbeSetting;
        let sdk_id = match c_probes.as_ref() {
            Some(CProbeSetting::Unavailable(_)) => match self.sdk {
                Ok(sdk) => Some(self.inner.encode_sdk_hex(cx, sdk, self.shared())?),
                Err(_) => None,
            },
            Some(CProbeSetting::Ready(_)) | None => None,
        };
        crate::native_module_compile::dep_probe_identity_from_setting(
            cx,
            crate::graph::TRIPLE,
            spawn,
            c_probes.as_ref(),
            sdk_id,
            self.env.heap.alloc(),
            self.env.heap.shared(),
        )
    }
}

pub(crate) fn clang_shelf_dir_present(store_dir: &Path, host: &str) -> bool {
    let Some(sha256) = blaze_proc_macro::probe_clang::active_clang_pin(host) else {
        return false;
    };
    let mut hex = [0u8; 64];
    for (i, &b) in sha256.iter().enumerate() {
        let hi = b >> 4;
        let lo = b & 15;
        hex[2 * i] = if hi < 10 { b'0' + hi } else { b'a' + (hi - 10) };
        hex[2 * i + 1] = if lo < 10 { b'0' + lo } else { b'a' + (lo - 10) };
    }
    let hex_str = match core::str::from_utf8(&hex) {
        Ok(s) => s,
        Err(err) => {
            bstd::error::ignored(err, Ignore::ClangShelfProbe);
            return false;
        }
    };
    store_dir.join("toolchain").join("clang").join(hex_str).is_dir()
}

fn open_native_run(
    env: &FetchEnv<'_>,
    sdk: Result<blaze_apple_sdk::Sdk<'_>, blaze_apple_sdk::SdkRefused<'_>>,
    workers: u32,
    fs_root: bstd::fs::Dir<bstd::fs::ReadWrite>,
    shared: blaze_own::SharedAlloc<'static>,
    require_clang_shelf: bool,
) -> Result<Arc<SharedNativeRun>, ProbeSetupError> {
    use blaze_text::PutDisplay as _;

    let Some(home_root) = env.home_root() else {
        return Err(ProbeSetupError::from_str(
            ProbeErrorKind::NativeRunOpen,
            "BLAZE_HOME and HOME are not set: the native runner's clang shelf and work folder are under them",
            shared,
        ));
    };
    let store_dir = home_root.store_dir();
    let shelf_root_path = store_dir.join("toolchain").join("clang");
    let Some(shelf_root_str) = shelf_root_path.to_str() else {
        return Err(ProbeSetupError::from_str(
            ProbeErrorKind::NativeRunOpen,
            "the native runner's clang shelf root path is not UTF-8",
            shared,
        ));
    };
    let work_leaf = if require_clang_shelf { NATIVE_WORK } else { "native-safe" };
    let work_path = store_dir.join("native-work").join(work_leaf);
    let Some(work_str) = work_path.to_str() else {
        return Err(ProbeSetupError::from_str(
            ProbeErrorKind::NativeRunOpen,
            "the native runner's work folder path is not UTF-8",
            shared,
        ));
    };
    let Some(workers) = core::num::NonZeroU32::new(workers) else {
        return Err(ProbeSetupError::from_str(
            ProbeErrorKind::NativeRunOpen,
            "the command's worker count is 0: the native runner's jobserver needs at least one (scripts.rs)",
            shared,
        ));
    };
    let host = crate::graph::TRIPLE;
    let Ok(scratch) = Frame::new(bstd::mem::Tag::Other) else {
        return Err(ProbeSetupError::from_str(
            ProbeErrorKind::FrameReserve,
            "failed to reserve scratch frame for native runner setup",
            shared,
        ));
    };
    let ensure_shelf = || {
        blaze_proc_macro::clang_shelf::ensure_clang_shelf_at_root(
            shelf_root_str,
            host,
            env.shelf_mode,
            blaze_proc_macro::clang_shelf::TlsCertPlaces {
                cert_file: env.cert_file,
                cert_dir: env.cert_dir,
            },
            env.heap,
            None,
        )
    };
    let scratch_erased = blaze_own::Erased::new(&scratch);
    let scratch_alloc: Alloc<'_> = scratch_erased.handle();
    let owned = match target_sysroot_kind(host, env.target.as_str()) {
        Ok(TargetSysrootKind::Host(blaze_build_script::toolchain::Sysroot::MacosSdk)) => match sdk {
            Err(refused) => {
                let mut msg = blaze_own::String::new_in(shared);
                msg.put_display(&refused);
                return Err(ProbeSetupError::new(ProbeErrorKind::NativeRunOpen, msg));
            }
            Ok(sdk) => {
                let built = if require_clang_shelf {
                    let ensured = match ensure_shelf() {
                        Ok(ensured) => ensured,
                        Err(error) => {
                            let mut msg = blaze_own::String::from_str_in("the native runner's setting (D112): ", shared);
                            let err_s = error.to_string();
                            msg.push_str(err_s.as_str());
                            return Err(ProbeSetupError::new(ProbeErrorKind::NativeRunOpen, msg));
                        }
                    };
                    blaze_proc_macro::native_setting::native_setting(
                        ensured.shelf_dir(),
                        sdk.folder(),
                        work_str,
                        host,
                        scratch_alloc,
                    )
                } else {
                    blaze_proc_macro::native_setting::native_setting_no_shelf(
                        sdk.folder(),
                        work_str,
                        host,
                        scratch_alloc,
                    )
                };
                match built {
                    Ok(owned) => owned,
                    Err(error) => {
                        let mut msg = blaze_own::String::from_str_in("the native runner's setting (D112): ", shared);
                        let err_s = error.to_string();
                        msg.push_str(err_s.as_str());
                        return Err(ProbeSetupError::new(ProbeErrorKind::NativeRunOpen, msg));
                    }
                }
            }
        },
        Ok(TargetSysrootKind::Host(blaze_build_script::toolchain::Sysroot::LinuxHost)) => {
            let ensured_shelf = if require_clang_shelf && matches!(env.linux_sysroot, Ok(Some(_))) {
                match ensure_shelf() {
                    Ok(ensured) => Some(ensured),
                    Err(error) => {
                        let mut msg = blaze_own::String::from_str_in("the native runner's setting (D112): ", shared);
                        let err_s = error.to_string();
                        msg.push_str(err_s.as_str());
                        return Err(ProbeSetupError::new(ProbeErrorKind::NativeRunOpen, msg));
                    }
                }
            } else {
                None
            };
            match linux_native_setting_for_env(
                ensured_shelf.as_ref().map(|e| e.shelf_dir()),
                work_str,
                env.linux_sysroot,
                host,
                scratch_alloc,
                &scratch,
            ) {
                Ok(owned) => owned,
                Err(why) => return Err(ProbeSetupError::from_str(ProbeErrorKind::NativeRunOpen, why, shared)),
            }
        }
        Ok(kind @ (TargetSysrootKind::Host(blaze_build_script::toolchain::Sysroot::Pinned { .. }) | TargetSysrootKind::CrossPinned(_))) => {
            let (sysroot_target, expected_sha256) = match kind {
                TargetSysrootKind::Host(blaze_build_script::toolchain::Sysroot::Pinned { sha256 }) => (host, Some(sha256)),
                TargetSysrootKind::CrossPinned(cross_target) => (cross_target, None),
                TargetSysrootKind::Host(blaze_build_script::toolchain::Sysroot::LinuxHost | blaze_build_script::toolchain::Sysroot::MacosSdk) => {
                    return Err(ProbeSetupError::from_str(ProbeErrorKind::NativeRunOpen, "expected a pinned native sysroot", shared));
                }
            };
            let ensured_shelf = if require_clang_shelf {
                match ensure_shelf() {
                    Ok(ensured) => Some(ensured),
                    Err(error) => {
                        let mut msg = blaze_own::String::from_str_in("the native runner's setting (D112): ", shared);
                        msg.put_display(&error);
                        return Err(ProbeSetupError::new(ProbeErrorKind::NativeRunOpen, msg));
                    }
                }
            } else {
                None
            };
            let sysroots_root_path = store_dir.join(blaze_build_script::toolchain::PINNED_SYSROOT_DIR_NAME);
            let sysroots_root = sysroots_root_path.to_str();
            if let Some(root_str) = sysroots_root.filter(|root| {
                env.target_sysroot_env.map_or(true, |v| v.trim_end_matches('/').is_empty())
                    && blaze_proc_macro::clang_shelf::resolve_cross_sysroot_paths_at_root(root, sysroot_target).is_ok()
            }) {
                if let Err(error) = blaze_proc_macro::clang_shelf::ensure_cross_sysroot_at_root(
                    root_str,
                    sysroot_target,
                    env.shelf_mode,
                    blaze_proc_macro::clang_shelf::TlsCertPlaces {
                        cert_file: env.cert_file,
                        cert_dir: env.cert_dir,
                    },
                    env.heap,
                    None,
                ) {
                    let mut msg = blaze_own::String::from_str_in("the native runner's pinned sysroot: ", shared);
                    msg.put_display(&error);
                    return Err(ProbeSetupError::new(ProbeErrorKind::NativeRunOpen, msg));
                }
            }
            let (sysroot_path, observed_sha256, source) = match blaze_proc_macro::native_setting::resolve_verified_pinned_sysroot(
                sysroot_target,
                env.target_sysroot_env,
                sysroots_root,
                scratch_alloc,
            ) {
                Ok(found) => found,
                Err(error) => {
                    let mut msg = blaze_own::String::new_in(shared);
                    msg.put_display(&error);
                    return Err(ProbeSetupError::new(ProbeErrorKind::NativeRunOpen, msg));
                }
            };
            let verified = match blaze_build_script::toolchain::verify_pinned_sysroot(
                sysroot_target,
                sysroot_path.as_str(),
                source,
                expected_sha256.unwrap_or(observed_sha256),
                |_| Some(observed_sha256),
            ) {
                Ok(v) => v,
                Err(error) => {
                    let msg = with alloc = scratch_alloc { error.format_message() };
                    return Err(ProbeSetupError::from_str(ProbeErrorKind::NativeRunOpen, msg.as_str(), shared));
                }
            };
            let built = match ensured_shelf.as_ref() {
                Some(ensured) => blaze_proc_macro::native_setting::native_setting_for_pinned(
                    ensured.shelf_dir(),
                    &verified,
                    work_str,
                    host,
                    scratch_alloc,
                ),
                None => blaze_proc_macro::native_setting::native_setting_for_pinned_no_shelf(
                    &verified,
                    work_str,
                    host,
                    scratch_alloc,
                ),
            };
            match built {
                Ok(owned) => owned,
                Err(error) => {
                    let mut msg = blaze_own::String::from_str_in("the native runner's setting (D112): ", shared);
                    msg.put_display(&error);
                    return Err(ProbeSetupError::new(ProbeErrorKind::NativeRunOpen, msg));
                }
            }
        }
        Err(error) => {
            let mut msg = blaze_own::String::from_str_in("the native runner's setting (D112): ", shared);
            let err_s = error.to_string();
            msg.push_str(err_s.as_str());
            return Err(ProbeSetupError::new(ProbeErrorKind::NativeRunOpen, msg));
        }
    };
    let shim_dir = match env.exe_dir {
        Ok(dir) => dir,
        Err(why) => {
            let mut msg = blaze_own::String::from_str_in("the native runner's fact shim (D112, N7): ", shared);
            let why_s = why.to_string();
            msg.push_str(why_s.as_str());
            return Err(ProbeSetupError::new(ProbeErrorKind::NativeRunOpen, msg));
        }
    };
    let mut shim = blaze_own::String::with_capacity_in(
        shim_dir.len() + 1 + blaze_build_script::fact_shim::SHIM_NAME.len(),
        &scratch,
    );
    shim.push_str(shim_dir);
    shim.push('/');
    shim.push_str(blaze_build_script::fact_shim::SHIM_NAME);
    let run = match blaze_proc_macro::native_setting::NativeRun::new(
        blaze_proc_macro::native_setting::NativeRunOpts {
            setting: owned,
            shim: shim.as_str(),
            workers,
            fs_root,
        },
    ) {
        Ok(run) => run,
        Err(error) => {
            let mut msg = blaze_own::String::new_in(shared);
            let err_s = error.to_string();
            msg.push_str(err_s.as_str());
            return Err(ProbeSetupError::new(ProbeErrorKind::NativeRunOpen, msg));
        }
    };
    let s = run.setting();
    let shelf = blaze_own::String::from_str_in(s.shelf, shared);
    let sdk = blaze_own::String::from_str_in(s.sdk, shared);
    let sdk_extra = s.sdk_extra.map(|v| blaze_own::String::from_str_in(v, shared));
    let sdk_lib = s.sdk_lib.map(|v| blaze_own::String::from_str_in(v, shared));
    let sdk_gcc_lib = s.sdk_gcc_lib.map(|v| blaze_own::String::from_str_in(v, shared));
    let sdk_dynamic_linker = s.sdk_dynamic_linker.map(|v| blaze_own::String::from_str_in(v, shared));
    let sdk_rpaths_nul = blaze_own::String::from_str_in(s.sdk_rpaths.as_nul(), shared);
    let sdk_extra_reads_nul = blaze_own::String::from_str_in(s.sdk_extra_reads.as_nul(), shared);
    let sdk_version = blaze_own::String::from_str_in(s.sdk_version, shared);
    let sysroot = s.sysroot;
    let work = blaze_own::String::from_str_in(s.work, shared);
    let deadline = s.deadline;
    let shim = blaze_own::String::from_str_in(run.shim.as_str(), shared);
    Ok(Arc::new(SharedNativeRun {
        shelf,
        sdk,
        sdk_extra,
        sdk_lib,
        sdk_gcc_lib,
        sdk_dynamic_linker,
        sdk_rpaths_nul,
        sdk_extra_reads_nul,
        sdk_version,
        sysroot,
        work,
        shim,
        deadline,
        jobs: run.jobs,
        fs_root: run.fs_root,
    }))
}

fn open_spawn_setting(
    env: &FetchEnv<'_>,
    shared: blaze_own::SharedAlloc<'static>,
) -> Result<SpawnSetting, ProbeSetupError> {
    blaze_proc_macro::fact_pins::command_spawn_setting(crate::graph::TRIPLE, env.heap.alloc()).map_err(|error| {
        let mut msg = blaze_own::String::new_in(shared);
        let _ = core::fmt::Write::write_fmt(
            &mut msg,
            format_args!("the command's spawn setting (the derived facts' pins): {error}"),
        );
        ProbeSetupError::new(ProbeErrorKind::SpawnPinsOpen, msg)
    })
}

/// Opens the command's hermetic C compiler probe setting (`probe_clang::open_command_c_probes_at_root`)
/// for `host`, honoring `HomeRoot` (`$BLAZE_HOME` or `<home>/.blaze`) and encoding any resolved
/// Apple SDK identity into the `(folder, hex_id)` pair.
/// Called lazily at most once per command through [`SharedCommandProbes`] (rule 30).
fn open_c_probes_with_sdk(
    cx: &Cx,
    env: &FetchEnv<'_>,
    sdk_pair: Option<(&str, &str)>,
    home_root: crate::store::HomeRoot<'_>,
    host: &str,
    alloc: Alloc<'_>,
) -> blaze_proc_macro::probe_clang::CProbeSetting {
    let (home_parent, home_leaf) = match home_root.split_for_fs() {
        Ok(pair) => pair,
        Err(error) => {
            let msg = blaze_text::text_in(env.heap.shared(), |out| {
                use blaze_text::{PutDisplay as _, Writes as _};
                out.str("c-probe home root: ").put_display(&error)
            });
            return blaze_proc_macro::probe_clang::CProbeSetting::Unavailable(
                blaze_own::Arc::from_str_in(msg.as_str(), env.heap.shared()),
            );
        }
    };
    let store_dir = home_root.store_dir();
    blaze_proc_macro::probe_clang::open_command_c_probes_at_root(
        cx,
        &env.fs,
        home_parent,
        home_leaf,
        &store_dir,
        host,
        sdk_pair,
        env.shelf_mode,
        blaze_proc_macro::clang_shelf::TlsCertPlaces {
            cert_file: env.cert_file,
            cert_dir: env.cert_dir,
        },
        env.heap,
        env.heap.shared(),
        alloc,
    )
}

/// The command's jobserver ended: its descriptor closed, its fifo removed. A drop cannot return
/// the failure, so it is said on standard error naming the fifo (rule 3: never quiet).
pub(crate) fn end_jobs(jobs: &blaze_proc_macro::jobserver::Jobserver) {
    if let Err(error) = jobs.end() {
        _ = std::io::Write::write_fmt(&mut std::io::stderr(), format_args!("blaze: {error}\n"));
    }
}

/// Where a script's package files come from, as a job carries them to its worker.
#[derive(Clone, Copy)]
enum Files<'j> {
    /// A workspace member at `dir` (checkout-relative): its script sees `/workspace/<dir>`.
    Member { dir: &'j str },
    /// An external checkout path package (`[patch.*]` or excluded path dep) at `dir`
    /// (checkout-relative): its script is confined to `/package` (its own folder, never the whole
    /// workspace).
    External { dir: &'j str },
    /// A fetched package's record: its files under `dir`; a git source answers `git` from the
    /// lock's commit (D54).
    Pack { view: blaze_fetch::pack::PackView<'j>, dir: &'j str, git: Option<blaze_build_script::git::Oid> },
}

/// A source refusal can resume exactly once, retaining the original input
/// snapshot and the digest that admission verified for this binary.
#[derive(Clone, Copy)]
pub(crate) enum Admission<'j> {
    Native,
    Source(crate::script_modules::Wanted<'j>),
    /// A restored synthetic module no longer qualifies for the fast path.
    NeedsNative(crate::script_modules::Wanted<'j>),
    Resumed(crate::script_modules::Wanted<'j>, ContentId),
}

impl<'j> Admission<'j> {
    pub(crate) fn pending_module(self) -> Option<crate::script_modules::Wanted<'j>> {
        match self {
            Self::Source(wanted) | Self::NeedsNative(wanted) => Some(wanted),
            Self::Native | Self::Resumed(..) => None,
        }
    }

    pub(crate) fn native_probes<T>(self, open: impl FnOnce() -> T) -> Option<T> {
        self.pending_module().is_none().then(open)
    }
}

#[cfg(test)]
#[test]
fn source_jobs_never_open_native_feature_records() {
    let pin = crate::native_module_compile::Hex64::from_bytes([1; 32]);
    let wanted = crate::script_modules::Wanted {
        script_unit: UnitId(0), ran_as: RanAs::Native, package: "ripgrep", version: "16.0.0",
        features: &[], files: Some(pin.as_str()), deps: None, expected_probes: None,
    };
    let mut opens = 0;
    let mut open = || { opens += 1; opens };
    assert_eq!(Admission::Source(wanted).native_probes(&mut open), None);
    assert_eq!(Admission::NeedsNative(wanted).native_probes(&mut open), None);
    assert_eq!(Admission::NeedsNative(wanted).pending_module().map(|w| w.script_unit), Some(wanted.script_unit));
    assert_eq!(Admission::Source(wanted).pending_module().and_then(|w| w.files), Some(pin.as_str()));
    let digest = ContentId::of("test script module", b"binary");
    assert!(Admission::Resumed(wanted, digest).pending_module().is_none());
    assert_eq!(Admission::Resumed(wanted, digest).native_probes(&mut open), Some(1));
    assert_eq!(Admission::Native.native_probes(&mut open), Some(2));
}

/// One `Script` task's job: all of it `Sync`, so it runs on any worker.
#[derive(Clone, Copy)]
pub(crate) struct ScriptJob<'j> {
    pub(crate) admission: Admission<'j>,
    pub(crate) native_table: Option<Result<&'j Arc<std::vec::Vec<Row>>, &'j str>>,
    name: Name,
    shared: &'j Shared<'j>,
    /// Command-level lazy probe/native-runner handle resolved on the worker thread so
    /// `AdmitPipeline` never blocks synchronously on clang shelf downloads or jobserver setup.
    probes: CommandProbes<'j>,
    workers: u32,
    pub(crate) script: UnitId,
    /// The side of the crates that read it: a macro-side run has the host triple as TARGET.
    side: Side,
    /// The cfg of the crate of the list that reads this run (its world row's, sorted): a
    /// macro-side run's `CARGO_CFG_*` (wasm32-wasip1's atoms, the profile's, its features).
    cfg: &'j [(&'j str, Option<&'j str>)],
    files: Files<'j>,
    /// Includes the unit's script root, so it cannot live in the package-wide files cache.
    fetched_pin: Option<&'j str>,
    /// Each script of its `links` closure ([`links_closure`]), sorted by unit, each once.
    producers: &'j [Producer<'j>],
    /// What a member's run that read the checkout gives ([`CheckoutReads`]): a hole unless its
    /// caller keeps the reads as cells.
    pub(crate) checkout: CheckoutReads,
    /// Transitive build-dependency digest (`deps <sha256>`, rule 21) when the build script has
    /// build-dependencies; `None` when it has none.
    deps_digest: Option<&'j str>,
}

/// What a member build script's reads of the checkout give (engine_scripts.rs sets it).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum CheckoutReads {
    /// The request planned no `Given` cells for the reads (engine_scripts.rs `plan_reads` not
    /// called): a run that read the checkout is a hole, its outputs not kept, run again next
    /// command; it has no cell for a read.
    Hole,
    /// The engine keeps the outputs when its cells or a producer's pin cover every observation.
    /// An unnameable read leaves the outputs usable for this command and the script owed.
    Kept { plant: crate::engine_script_reads::ReadsPlant, status: Option<crate::engine_script_reads::StatusView> },
}

/// A script whose run a reading script is served of: a direct `links` input (its metadata is
/// the reader's `DEP_<LINKS>_*`) or one upstream of those (its files serve a forwarded path).
#[derive(Clone, Copy)]
struct Producer<'j> {
    script: UnitId,
    /// The `links` of the unit it serves.
    links: &'j str,
    /// Its `Script` name and the out its record had: a read of the reader.
    name: Name,
    out: ContentId,
    /// Its outputs record, as handed.
    bytes: &'j [u8],
    /// Where its package's files are: the tree it was served, which a path under it names.
    files: Files<'j>,
    /// A `links` input of the reader itself (not only upstream of one).
    direct: bool,
}

/// Where the package of `unit` has its files: a member's folder (checkout-relative), else its
/// fetched record, located once a command and kept in `found` (its folder in `frame`). `Err`:
/// the job's refusal, naming the package (a manifest of it refused, the manifest too).
fn files_of<'f: 'j, 'j>(
    sources: &mut StoreSources<'f, 'f, 'f, SourcesDir<'f>>,
    found: &mut blaze_build_script::guarded::GuardedVec<'f, (LockId, Files<'f>)>,
    members: &'f [blaze_world::CheckoutPath<'f>],
    lock: &'f Lock<'f>,
    unit: &Unit<'_>,
    frame: &'f Frame,
    jobs: &'j Frame,
) -> Result<Files<'j>, Prepared<'j>> {
    if let Some(entry) = members.iter().find(|entry| entry.id == unit.package) {
        return Ok(match entry.kind {
            blaze_world::PathKind::Member => Files::Member { dir: entry.dir },
            blaze_world::PathKind::External => Files::External { dir: entry.dir },
        });
    }
    let at = match found.binary_search_by_key(&unit.package, |(id, _)| *id) {
        Ok(at) => return Ok(found[at].1),
        Err(at) => at,
    };
    match sources.files(unit.package) {
        Err(error @ blaze_unit_graph::SourceError::Layout { .. }) => {
            Err(Prepared::Said { what: "a build script's package manifests were refused", words: said(jobs, format_args!("the build script of {} {}: {error}", unit.name.as_str(), unit.version.as_str())), hole: true })
        }
        Ok((view, dir)) => {
            let package = lock.packages.get(unit.package.index()).ok_or_else(|| Prepared::Said {
                what: "a build script package outside the lock",
                words: said(jobs, format_args!("{} {}: missing lock package {}", unit.name.as_str(), unit.version.as_str(), unit.package.index())),
                hole: false,
            })?;
            let git = match &package.source {
                LockSource::Git { commit, .. } => match blaze_build_script::git::Oid::parse_hex(commit.as_bytes()) {
                    Some(oid) => Some(oid),
                    None => {
                        return Err(Prepared::Said { what: "a git package whose lock commit is not 40 hex digits", words: said(jobs, format_args!("{} {}: the lock's commit `{commit}` is not 40 hex digits", unit.name.as_str(), unit.version.as_str())), hole: false });
                    }
                },
                LockSource::Path | LockSource::Registry { .. } => None,
            };
            let files: Files<'f> = Files::Pack { view, dir: crate::work::held_str(dir.as_str(), frame), git };
            found.insert_shift(at, (unit.package, files));
            Ok(files)
        }
        Err(error) => Err(Prepared::Said { what: "a build script's package has no fetched sources", words: said(jobs, format_args!("the build script of {} {}: {error}", unit.name.as_str(), unit.version.as_str())), hole: true }),
    }
}

/// Both the run and the next command's replay use the checkout granted at the
/// command edge. Its host path is never a subject in the read record.
pub(crate) fn checkout_path(checkout: &str) -> &Path {
    Path::new(if checkout.is_empty() { "." } else { checkout })
}

/// The tree `files` serves a script of `package`, and the root it sees it at. `Err`: the
/// run's failure, naming the package and the folder.
fn tree_of(files: &Files<'_>, checkout: crate::engine_script_reads::Served<'_>, package: &str) -> Result<(Tree, ScriptRoot), Ran> {
    match files {
        Files::Member { dir } | Files::External { dir } => match (ScriptRoot::member(dir), checkout) {
            (Ok(root), crate::engine_script_reads::Served::Root(checkout)) => Ok((dir_tree(checkout), root)),
            (Ok(_), crate::engine_script_reads::Served::Simulated) => {
                Err(failed("a member's script with no served checkout", format_args!("the build script of {package}: its folder '{dir}': a simulated world serves no checkout on disk"), false))
            }
            (Err(error), _) => Err(failed("a member folder a script cannot see", format_args!("the build script of {package}: its folder '{dir}': {error}"), false)),
        },
        // The one mount plan of a fetched package (D230): a git dependency's repository whole
        // at `/repo`, its package at `/repo/<dir>`; a registry crate at `/package`. Submodule
        // records are not handed yet (git-dep-root.md, piece C2): a gitlink stays unpopulated
        // and a read in it is refused by name.
        Files::Pack { view, dir, git } => {
            let Ok(frame) = bstd::mem::Frame::new(bstd::mem::Tag::Other) else {
                return Err(failed("a build script's decode frame failed", format_args!("the build script of {package}: out of memory"), false));
            };
            fetched_tree(view, dir, *git, &[], &frame)
                .map_err(|why| failed("a build script's fetched tree was refused", format_args!("the build script of {package}: {why}"), false))
        }
    }
}

/// What making a job gave.
pub(crate) enum Prepared<'j> {
    Ready(ScriptJob<'j>),
    /// The inputs it lacks: the graph, or a `links` input's record.
    Need(std::vec::Vec<Want, Global>),
    /// It fails with these words; `hole` when the cause is outside its key (asked again).
    Said { what: &'static str, words: &'j str, hole: bool },
    /// A need of it failed this command (its module's lookup, a `links` producer): it fails
    /// `Waited` on it, alone (rule 20); asking again would loop.
    Waited(Name),
}

/// The `Script` job of `task`, made on the engine's scripts stage from record bytes
/// (engine_scripts.rs): the command's scripts opened at the first task, the unit found by its
/// subject, its `links` inputs' records read from the store into `jobs`, its files located.
#[expect(clippy::too_many_arguments, reason = "a task's edge: each argument one handle or frame of it")]
pub(crate) fn job<'f: 'j, 'j>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    store: &mut dyn Store<'_>,
    scripts: &mut Option<Result<Scripts<'f>, &'f str>>,
    names: &mut Option<crate::names::Names<'f>>,
    env: &FetchEnv<'_>,
    probes: CommandProbes<'j>,
    planned_script_probes: &[(ContentId, crate::engine_scripts::PlannedProbe)],
    scripts_producer: blaze_ids::producer::ProducerId<blaze_ids::producer::Scripts>,
    workers: u32,
    lock: Option<&'f Lock<'static>>,
    members: Option<&[crate::graph::CheckoutDir]>,
    task: &Task<'_>,
    frame: &'f Frame,
    jobs: &'j Frame,
) -> Result<Prepared<'j>, CliError> {
    let cx = cx.span("script: make the job");
    if let Some(failed) = task.failed.first() {
        return Ok(Prepared::Waited(*failed));
    }
    const NOT_SET_UP: &str = "the command's build scripts could not be set up";
    if let Some(Err(words)) = scripts {
        return Ok(Prepared::Said { what: NOT_SET_UP, words: said(jobs, format_args!("{words}")), hole: true });
    }
    if scripts.is_none() || names.is_none() {
        let Some(graph) = task.inputs.iter().find(|input: &&Input| input.name == Name::unit_graph()) else {
            let mut wants = std::vec::Vec::new_in(Global);
            wants.push(Want { name: Name::unit_graph(), home: Name::unit_graph() });
            return Ok(Prepared::Need(wants));
        };
        // Held in the request's frame: every job of the command decodes it again on its worker.
        let read = crate::work::payload(&cx, store, graph, frame)?;
        let sections = read.unit_graph(graph.name)?;
        // The world (the crate list's rows, both sides): made once a command, here when no
        // `CrateScope` task made it first, as engine_units.rs does.
        if names.is_none() {
            match crate::names::world(&cx, root, sections.graph, lock, members, env) {
                Ok(made) => {
                    crate::names::tell_public(store, &made);
                    *names = Some(made);
                }
                Err(error) => return Ok(Prepared::Said { what: "the crates' inputs could not be made", words: said(jobs, format_args!("names not resolved: {error}")), hole: false }),
            }
        }
        if scripts.is_none() {
            let bytes: &'f [u8] = held_bytes(sections.graph, frame);
            let Some(listed) = names.as_ref() else { return Err(CliError::Text { what: "the names world, made above, is gone" }) };
            // Avoid building the full 1,200-crate world (mapping all fetched packages) when no
            // `Names` task has needed it yet: `open_light` opens only the toolchain shelf and
            // unit graph for script execution.
            let opened = match listed.made().filter(|made| made.has_open_packs()) {
                Some(made) => Scripts::open(&cx, env, made, bytes, lock, members, frame),
                None => Scripts::open_light(&cx, env, listed, bytes, lock, members, frame),
            };
            match opened {
                Ok(opened) => *scripts = Some(Ok(opened)),
                Err(error) => {
                    // Kept for the command: the next `Script` task says it, never opens again.
                    let words = said(frame, format_args!("{error}"));
                    *scripts = Some(Err(words));
                    return Ok(Prepared::Said { what: NOT_SET_UP, words: said(jobs, format_args!("{words}")), hole: true });
                }
            }
        }
    }
    let Some(Ok(scripts)) = scripts.as_mut() else { return Err(CliError::Text { what: "the command's scripts, opened above, are not there" }) };
    let Some((script, side)) = scripts.unit_of(task.name) else {
        return Ok(Prepared::Said { what: "a `Script` part names no build script of this command's graph", words: "a `Script` part names no build-script unit of this command's graph", hole: false });
    };
    // The crate of the list that reads this run: its cfg is the run's side's.
    let script_world = scripts.script_world;
    let (world, raw_cfg): (&blaze_world::World<'_>, Option<&[(&str, Option<&str>)]>) = match names.as_ref().and_then(|n| n.made()).filter(|made| made.has_open_packs()) {
        Some(made) => {
            let world = made.world();
            let wanted = blaze_world::Script::Read { subject: task.name.subject };
            match world.crates.iter().find(|krate| krate.script == wanted) {
                Some(row) => {
                    if row.side != side {
                        return Ok(Prepared::Said {
                            what: "a `Script` part whose world row is of another side",
                            words: said(jobs, format_args!("the build script run read by crate `{}` is of the {:?} side in the world and of the {side:?} side in the graph's subjects: one subject function names both (blaze_world::script_subject)", row.input.name, row.side)),
                            hole: false,
                        });
                    }
                    (world, Some(row.input.cfg))
                }
                None => (world, None),
            }
        }
        None => {
            let Some(sw) = script_world else {
                return Err(CliError::Text { what: "neither the names world nor the lightweight script world is open" });
            };
            match sw.script_cfgs.iter().find(|(subject, _, _)| *subject == task.name.subject) {
                Some((_, row_side, row_cfg)) => {
                    if *row_side != side {
                        return Ok(Prepared::Said {
                            what: "a `Script` part whose world row is of another side",
                            words: said(jobs, format_args!("the build script run is of the {row_side:?} side in the world and of the {side:?} side in the graph's subjects")),
                            hole: false,
                        });
                    }
                    (&sw.world, Some(*row_cfg))
                }
                None => (&sw.world, None),
            }
        }
    };
    let cfg: &'j [(&'j str, Option<&'j str>)] = if let Some(raw_cfg) = raw_cfg {
        jobs.alloc_slice_from_iter(raw_cfg.iter().map(|(name, value)| {
            (crate::work::held_str(name, jobs), value.map(|v| crate::work::held_str(v, jobs)))
        }))
    } else if let Some(serves) = script_unit::served(scripts.graph, script).and_then(|u| scripts.graph.units.get(u.index())) {
        let mut cfg = blaze_run::guarded::GuardedVec::new_in(env.heap.alloc());
        // A transitive `links_closure` producer run with no direct crate row on `side`
        // (Issue #2894): derive its `CARGO_CFG_*` from `side`'s base cfg (if macro side) plus
        // the served unit's features, or from the served unit's graph cfg on target side.
        let macro_base = match side {
            Side::Macro => world.crates.iter().find(|krate| krate.side == Side::Macro),
            Side::Target => None,
        };
        if let Some(base) = macro_base {
            for &(name, value) in base.input.cfg.iter() {
                if name != "feature" {
                    cfg.push((crate::work::held_str(name, jobs), value.map(|v| crate::work::held_str(v, jobs))));
                }
            }
            for feat in serves.features.iter() {
                cfg.push(("feature", Some(crate::work::held_str(feat.as_str(), jobs))));
            }
        } else {
            for atom in serves.cfg.iter() {
                let name = atom.name.as_str();
                let value = atom.value.as_ref().map(|v| v.as_str());
                cfg.push((crate::work::held_str(name, jobs), value.map(|v| crate::work::held_str(v, jobs))));
            }
        }
        cfg.sort_unstable();
        cfg.dedup();
        jobs.alloc_slice_copy(cfg.as_slice())
    } else {
        return Ok(Prepared::Said { what: "a `Script` part that no crate of the world reads", words: "a `Script` part names a run that no crate of this command's world reads", hole: false });
    };
    // Copied out of `scripts`, which the sources' lookup below borrows mutably.
    let (graph, members, lock) = (scripts.graph, scripts.members, scripts.lock);
    let unit = graph.units.get(script.index()).ok_or_else(|| CliError::Text { what: "build script outside the unit graph" })?;
    // The links closure: each producing script's record (direct and upstream), asked for until
    // handed, and where its package's files are (a path in its metadata may name them).
    let closure = links_closure(graph, script);
    let mut wants = std::vec::Vec::new_in(Global);
    // Its module, looked up by its own task (script_modules.rs, ruling D115 (c)): read, so a
    // rebuilt module reruns this run alone and an equal one moves nothing.
    let Some(module_row) = names.as_ref().and_then(|n| n.script_module_for_run(task.name)) else {
        return Ok(Prepared::Said { what: "a build script with no module lookup", words: "the build script read here has no unit in the graph to name its module by", hole: false });
    };
    let module_subject = module_row.subject;
    let module = crate::script_modules::name(module_subject);
    if !task.inputs.iter().any(|input: &Input| input.name == module) {
        wants.push(Want { name: module, home: Name::unit_graph() });
    }
    let mut producers = blaze_run::guarded::GuardedVec::with_capacity_in(closure.len(), env.heap.alloc());
    for (input, links, direct) in closure.iter() {
        // A producer of a reader on one side is that side's run (its `links` crate is a crate
        // of the same side's list).
        let erased = Erased::new(jobs);
        let Some(dep) = name_of(graph, *input, side, erased.handle()) else {
            return Ok(Prepared::Said { what: "a `links` input that serves no unit", words: said(jobs, format_args!("the build script of {} {} reads the `links` metadata of a script that serves no unit", unit.name.as_str(), unit.version.as_str())), hole: false });
        };
        match task.inputs.iter().find(|handed: &&Input| handed.name == dep) {
            None => wants.push(Want { name: dep, home: Name::unit_graph() }),
            Some(handed) => {
                let bytes = held_bytes(crate::work::payload(&cx, store, handed, jobs)?.payload(), jobs);
                let producer = graph.units.get(input.index()).ok_or_else(|| CliError::Text { what: "links producer outside the unit graph" })?;
                let files = match files_of(&mut scripts.sources, &mut scripts.files, members, lock, producer, frame, jobs) {
                    Ok(files) => files,
                    Err(refused) => return Ok(refused),
                };
                producers.push(Producer { script: *input, links: crate::work::held_str(links, jobs), name: dep, out: handed.out, bytes, files, direct: *direct });
            }
        }
    }
    if !wants.is_empty() {
        return Ok(Prepared::Need(wants));
    }
    let files = match files_of(&mut scripts.sources, &mut scripts.files, members, lock, unit, frame, jobs) {
        Ok(files) => files,
        Err(refused) => return Ok(refused),
    };
    let fetched_pin = match files {
        Files::Member { .. } | Files::External { .. } => None,
        Files::Pack { .. } => match crate::native_module_compile::fetched_script_digest(lock, unit) {
            Ok(pin) => Some(crate::work::held_str(pin.as_str(), jobs)),
            Err(error) => {
                let words = said(jobs, format_args!("pinning build script of {}: {error}", unit.name.as_str()));
                bstd::error::ignored(error, Ignore::SaidInSetup);
                return Ok(Prepared::Said { what: "cannot pin fetched build script", words, hole: false });
            }
        },
    };
    // The first job made ready opens what the pool shares; a job that only asked for inputs
    // (above) opened none.
    let shared = match scripts.shared(&cx, env, probes, scripts_producer, frame) {
        Ok(shared) => shared,
        Err(words) => return Ok(Prepared::Said { what: NOT_SET_UP, words: said(jobs, format_args!("{words}")), hole: true }),
    };
    let mut io_scratch = match bstd::mem::Frame::new(bstd::mem::Tag::Other) {
        Ok(scratch) => scratch,
        Err(error) => return Ok(Prepared::Said { what: NOT_SET_UP, words: said(jobs, format_args!("{error}")), hole: true }),
    };
    let dep_files = &mut scripts.dep_files;
    let deps_digest = match blaze_proc_macro::script_unit::script_deps_digest_with(
        graph,
        None,
        lock,
        script,
        |dep_pkg| match dep_files.binary_search_by_key(&dep_pkg, |(id, _)| *id) {
            Ok(at) => Ok::<_, CliError>(dep_files[at].1),
            Err(at) => {
                let member = members.iter().find(|m| m.id == dep_pkg)
                    .ok_or_else(|| CliError::Text { what: "no checkout directory for path build dependency" })?;
                let held = crate::macro_files::package_files_digest_in_dir(&cx, &root.read_only(), member.dir, frame, &io_scratch)?;
                io_scratch.reset();
                dep_files.insert_shift(at, (dep_pkg, held));
                Ok(held)
            }
        },
        frame,
    ) {
        Ok(opt) => opt.map(|hex| crate::work::held_str(hex.as_str(), jobs)),
        Err(error) => {
            let words = said(jobs, format_args!("{error}"));
            bstd::error::ignored(error, Ignore::SaidInSetup);
            return Ok(Prepared::Said { what: NOT_SET_UP, words, hole: true });
        }
    };
    let deps_digest = match fold_script_dep_probes(
        &cx,
        graph,
        script,
        module_subject,
        Some(planned_script_probes),
        deps_digest,
        probes,
        jobs,
    ) {
        Ok(folded) => folded,
        Err(error) => return Ok(Prepared::Said { what: NOT_SET_UP, words: said(jobs, format_args!("{error}")), hole: true }),
    };
    Ok(Prepared::Ready(ScriptJob { name: task.name, native_table: None, shared, probes, workers, script, side, cfg, files, fetched_pin, producers: jobs.alloc_slice_copy(producers.as_slice()), checkout: CheckoutReads::Hole, deps_digest, admission: Admission::Native }))
}

/// Folds the dependency build-script probe identity digest into `deps_digest` when `script`'s
/// host-unit dependency closure executes dependency build scripts. When `planned_script_probes`
/// is supplied by `ScriptsStage`, binds strictly to the planned `MacroModule` probe tag instead
/// of rescanning live probe state so wave-1 `Script` runs always match wave-0 compilation (Rule 21).
#[expect(clippy::too_many_arguments, reason = "build-script deps-digest folding over cx, graph, unit, module_subject, planned, digest, probes, and bump")]
fn fold_script_dep_probes<'j>(
    cx: &Cx,
    graph: &UnitGraph<'_>,
    script: UnitId,
    module_subject: ContentId,
    planned_script_probes: Option<&[(ContentId, crate::engine_scripts::PlannedProbe)]>,
    deps_digest: Option<&'j str>,
    probes: CommandProbes<'_>,
    jobs: &'j Frame,
) -> Result<Option<&'j str>, ProbeSetupError> {
    let planned_entry = planned_script_probes.and_then(|table| {
        let at = table.binary_search_by_key(&module_subject, |(s, _)| *s).ok()?;
        table.get(at).map(|(_, entry)| entry)
    });
    match planned_entry {
        Some(crate::engine_scripts::PlannedProbe::Digest(planned_hex)) => {
            Ok(Some(crate::native_module_compile::fold_dep_probes_opt(deps_digest, planned_hex.as_str(), jobs)))
        }
        Some(crate::engine_scripts::PlannedProbe::Failed(err)) => Err(err.duplicate()),
        None => match crate::native_module_compile::unit_has_dep_build_scripts(graph, script, false, probes.shared())? {
            true if planned_script_probes.is_some() => Err(ProbeSetupError::from_str(
                ProbeErrorKind::PlannedDrift,
                "build script has dependency build scripts at job time without a planned module probe identity",
                probes.shared(),
            )),
            true => {
                let probes_hex = probes.dep_probe_identity_hex(cx)?;
                Ok(Some(crate::native_module_compile::fold_dep_probes_opt(deps_digest, probes_hex.as_str(), jobs)))
            }
            false => Ok(deps_digest),
        },
    }
}

/// What a script's run gave on its worker, in `Global` (its task frame ends with it): the
/// record, or a failure with its words.
pub(crate) enum Ran {
    /// No transcript was committed. Resume this same job after module admission.
    NeedsModule,
    FastPath(Record<Global>),
    Made(Record<Global>),
    Failed { what: &'static str, words: std::vec::Vec<u8>, hole: bool },
}

impl Ran {
    pub(crate) fn fast_path(self) -> Self {
        match self {
            Self::Made(record) => Self::FastPath(record),
            Self::NeedsModule | Self::Failed { .. } | Self::FastPath(_) => self,
        }
    }
}

/// What the pool hands back.
pub(crate) struct PooledScript {
    pub(crate) did: Result<Ran, blaze_drive::Why>,
    pub(crate) used: usize,
    pub(crate) ns: u64,
    /// The run's reads of the checkout as cells, its record's `Given` reads in the same order:
    /// filled only for a kept member run ([`CheckoutReads::Kept`]) that made its record.
    pub(crate) checkout: crate::engine_script_reads::ReadList,
    /// Why the record made is right for this command only: a read no cell names, so no read
    /// list makes it stand. The engine uses it this command, owes its row so it runs again next
    /// command, and hands on none of its reads (engine_scripts.rs `run_phase`).
    pub(crate) unkept: Option<crate::engine_script_reads::NoCell>,
}

/// `job` on a pool worker, in the worker's task frame: a panic or a full frame fails this
/// script alone (rule 20).
pub(crate) fn pooled(cx: &Cx, job: &ScriptJob<'_>, clock: &bstd::clock::Clock) -> PooledScript {
    let began = clock.now();
    let scratch = cx.frame();
    let mut checkout = crate::engine_script_reads::ReadList::new_in(job.shared.result_alloc);
    let mut unkept = None;
    let ran = crate::work::unwinding(|| run(cx, job, scratch, &mut checkout, &mut unkept));
    let (used, limit) = (scratch.peak(), scratch.reserved());
    let did = ran.map_err(|crate::work::Panicked| blaze_drive::Why::Panicked { used: bstd::int::Cast::<usize, u64>::widen(used), limit: bstd::int::Cast::<usize, u64>::widen(limit) });
    // Only a kept record stands on its reads: a failure's, a panic's or an unkept record's are
    // not handed on.
    if !matches!(did, Ok(Ran::Made(_) | Ran::FastPath(_))) || unkept.is_some() {
        checkout.clear();
    }
    if !matches!(did, Ok(Ran::Made(_) | Ran::FastPath(_))) {
        unkept = None;
    }
    PooledScript { did, used, ns: clock.now().since(began).map_or(0, |d| u64::try_from(d.as_nanos()).unwrap_or(u64::MAX)), checkout, unkept }
}

/// A run's failure with its words; `hole` when its cause is outside its key and its reads (it is
/// asked again next command). Also a test's runner's (engine_scripts.rs `ScriptRunner`).
pub(crate) fn failed(what: &'static str, words: core::fmt::Arguments<'_>, hole: bool) -> Ran {
    Ran::Failed { what, words: std::fmt::format(words).into_bytes(), hole }
}

fn failed_text(what: &'static str, text: &str, hole: bool) -> Ran {
    Ran::Failed { what, words: text.as_bytes().to_vec(), hole }
}

/// The run on the worker; a kept member run's reads of the checkout onto `checkout`, or why its
/// record is right for this command only onto `unkept`.
fn run(cx: &Cx, job: &ScriptJob<'_>, scratch: &Frame, checkout: &mut crate::engine_script_reads::ReadList, unkept: &mut Option<crate::engine_script_reads::NoCell>) -> Ran {
    let cx = cx.span("script: run one build script");
    let erased = Erased::new(scratch);
    let alloc = erased.handle();
    let shared = job.shared;
    let decoded = {
        let _span = cx.span("script: decode unit graph");
        match blaze_unit_graph::record::decode(shared.graph_record, alloc) {
            Ok(decoded) => decoded,
            Err(refused) => return failed("the unit graph record does not decode", format_args!("the unit graph record at byte {}: {}", refused.at, refused.why), false),
        }
    };
    let graph = &decoded.graph;
    let Some(unit) = graph.units.get(job.script.index()) else {
        return failed("build script outside the decoded unit graph", format_args!("missing build script unit {}", job.script.index()), false);
    };
    let package = std::format!("{} {}", unit.name.as_str(), unit.version.as_str());
    // Each run of its `links` closure, as its record was handed (read in place) with the tree
    // its package is served: `script_unit::outputs_given` makes the `DEP_<LINKS>_*` pairs and
    // what each producer serves (brief S1), wasm or native alike, the one function the census's
    // exporter calls too (rule 30).
    let mut given = blaze_build_script::guarded::GuardedVec::with_capacity_in(job.producers.len(), alloc);
    for producer in job.producers.iter() {
        let (links, dep) = (producer.links, producer.name);
        let opened = match payload_parts(producer.bytes) {
            Some((_, record)) => OutputsRef::open(record),
            None => Err(blaze_build_script::outputs::RecordError::Layout),
        };
        let outputs = match opened {
            Ok(outputs) => outputs,
            Err(why) => return failed("a `links` input's record is not an outputs record", format_args!("the build script of {package}: the record of {dep:?}, whose `links = \"{links}\"` metadata it is served, is not an outputs record: {why:?}"), false),
        };
        let (tree, root) = match tree_of(&producer.files, shared.checkout, &package) {
            Ok(served) => served,
            Err(ran) => return ran,
        };
        given.push(script_unit::GivenRun { script: producer.script, links, outputs, tree, root, direct: producer.direct });
    }
    let (tree, root) = match tree_of(&job.files, shared.checkout, &package) {
        Ok(served) => served,
        Err(ran) => return ran,
    };
    let placement = cx.span("script: digest inputs and place native module");
    let checkout_digest;
    let files_digest = match (&job.files, shared.checkout) {
        (Files::Member { dir } | Files::External { dir }, crate::engine_script_reads::Served::Root(checkout)) => {
            let pkg_dir = if dir.is_empty() { checkout.path().to_path_buf() } else { checkout.path().join(dir) };
            match script_unit::script_files_digest(&pkg_dir, unit.root.as_str()) {
                Ok(digest) => {
                    checkout_digest = digest;
                    checkout_digest.as_str()
                }
                Err(error) => return failed(
                    "cannot digest build script inputs",
                    format_args!("the build script of {package} at {}: {error}", pkg_dir.display()),
                    true,
                ),
            }
        }
        (Files::Member { .. } | Files::External { .. }, crate::engine_script_reads::Served::Simulated) => {
            return failed("no served checkout", format_args!("cannot digest the build script of {package}"), false);
        }
        (Files::Pack { .. }, _) => match job.fetched_pin {
            Some(pin) => pin,
            None => return failed("missing fetched build script pin", format_args!("the build script of {package}"), false),
        },
    };
    // The one choice point (D112 / D175 zero-Wasm), opened lazily on the worker thread so
    // `AdmitPipeline` never blocks on clang shelf downloads, and skipping the 1.83 GiB clang
    // archive altogether for statically verified pure-Rust build scripts (Rule 3, Rule 30).
    let runner = blaze_proc_macro::native_unit::placed_in_store(&shared.store, graph, job.script, MODE, crate::graph::TRIPLE, alloc);
    let ran_as = RanAs::of(&runner);
    let try_source = if let Admission::Source(wanted) | Admission::NeedsNative(wanted) | Admission::Resumed(wanted, _) = job.admission {
        if wanted.files != Some(files_digest) || wanted.deps != job.deps_digest
            || wanted.script_unit != job.script || wanted.ran_as != ran_as
            || unit.kind != blaze_unit_graph::UnitKind::BuildScript
            || wanted.package != unit.name.as_str() || wanted.version != unit.version.as_str()
            || !unit.features.iter().map(|feature| feature.as_str()).eq(wanted.features.iter().copied())
        {
            return failed("build script inputs changed after planning", format_args!("the source inputs of {package} changed before execution"), true);
        }
        // Revalidate the exact binary selected before resuming this job.
        if let Admission::Resumed(_, expected) = job.admission {
            match crate::script_modules::lookup_digest(&shared.store, &wanted, shared.producer_id) {
                Ok(Some(digest)) if crate::script_modules::module_out(&digest) == expected => false,
                Ok(Some(_)) | Ok(None) => return failed("build script changed after admission", format_args!("the admitted module of {package} changed before execution"), true),
                Err(error) => return failed("cannot validate admitted build script", format_args!("the build script of {package}: {error}"), true),
            }
        } else if matches!(job.admission, Admission::NeedsNative(_))
            || !given.is_empty() || !unit.deps.is_empty() || unit.links.is_some() || unit.root.as_str() != "build.rs"
        {
            return Ran::NeedsModule;
        } else {
            // Always isolate the attempt, even if a previous command published
            // a binary. Only Resumed can execute it with verified inputs.
            true
        }
    } else {
        false
    };
    let script_target = match job.side {
        Side::Target => shared.target.as_str(),
        Side::Macro => crate::graph::TRIPLE,
    };
    // A macro-side run is made with its row's cfg; a target-side run with the graph's, which its
    // row copies.
    let side_cfg = match job.side {
        Side::Target => None,
        Side::Macro => Some(side_atoms(job.cfg, alloc.clone())),
    };
    let checkout_prefix = match job.files {
        Files::Member { .. } | Files::External { .. } => Some(""),
        Files::Pack { .. } => None,
    };
    let is_checkout = checkout_prefix.is_some();
    // A kept checkout-backed run's failure is a hole: the reads it made are not handed back with
    // its error (`ScriptError`), so no read list makes it stand, and standing on its drive inputs
    // alone would keep it failed past the edit that fixes it (rule 21).
    let failed_hole = is_checkout && matches!(job.checkout, CheckoutReads::Kept { .. });
    let mut c_probes = None;
    let ran = if try_source {
        drop(placement);
        let inputs = blaze_proc_macro::native_unit::SourceInputs {
            target: script_target, host: crate::graph::TRIPLE, c_mode: C_MODE,
            spawn: &shared.spawn, deadline: blaze_proc_macro::native_setting::NATIVE_RUN_DEADLINE,
        };
        match blaze_proc_macro::native_unit::source_outputs(
            inputs, graph, job.script, side_cfg.as_ref().map(|atoms| atoms.as_slice()), &tree, &root, alloc,
        ) {
            blaze_proc_macro::patches::inproc_eval::InprocOutcome::Done(run) => run,
            blaze_proc_macro::patches::inproc_eval::InprocOutcome::Bail(_) => return Ran::NeedsModule,
        }
    } else {
        let table = match job.native_table {
            Some(Ok(table)) => Arc::clone(table),
            Some(Err(words)) => return failed_text("cannot open native script probes", words, true),
            None => return failed_text("invalid script admission", "missing native probe table", true),
        };
        // Only a native job can issue compiler probes. Keep its C answerer
        // through read validation, including after a source refusal.
        let answerer = match job.probes.c_probes(&cx) {
            Ok(Some(answerer)) => answerer,
            Ok(None) => return failed_text("cannot open native script probes", "missing home for C probes", true),
            Err(why) => return failed("cannot open native script probes", format_args!("{why}"), true),
        };
        let probes = match job.probes.rustc_probes(&cx, None) {
            Ok(Some(probes)) => Some(probes),
            Ok(None) => return failed_text("cannot open native script probes", "missing home for rustc probes", true),
            Err(why) => return failed("cannot open native script probes", format_args!("{why}"), true),
        };
        let can_skip_clang_shelf = blaze_proc_macro::native_unit::script_can_skip_clang_shelf(
            &shared.store,
            graph,
            job.script,
            crate::graph::TRIPLE,
            blaze_proc_macro::script_unit::NativeInputs {
                files: Some(files_digest), build_deps: job.deps_digest, producer: shared.producer_id,
            },
            alloc,
        );
        drop(placement);
        let native_run = match runner {
            Runner::Native { .. } => match job.probes.native_run_for_script(&cx.span("script: initialize shared runner"), job.workers, can_skip_clang_shelf) {
                // No SDK: a function of the run's key, which holds "no SDK" ([`Shared::no_sdk`]), so
                // filed. An SDK and the setting still refused (its shelf, its fact shim): a fact of the
                // machine no key holds yet, so a hole, asked again next command.
                Err(why) => return failed("a native build script with no native setting", format_args!("the build script of {package} runs native (D112): {why}"), !shared.no_sdk),
                Ok(native) => Some(native),
            },
        };
        let native = native_run.as_deref().map(SharedNativeRun::setting);
        let setting = Setting {
            store: &shared.store,
            // Target-side build scripts see the requested `--target` triple in `TARGET` and
            // `CARGO_CFG_TARGET_*`, while host/macro-side build scripts keep the host triple.
            target: script_target,
            host: crate::graph::TRIPLE,
            table,
            // Blaze's own front-end probe checker + CAS `<store>/probes/` record store (Issue #2909):
            // fast pinned table answers first, any other `autocfg` / `build.rs` probe is checked by
            // Blaze's front end (ZERO `rustc`).
            probes,
            c_probes: Some(answerer.with_cx(&cx)),
            c_mode: C_MODE,
            mode: MODE,
            native,
            spawn_setting: Arc::clone(&shared.spawn),
            files_digest: Some(files_digest),
            deps_digest: job.deps_digest,
            producer: Some(shared.producer_id),
        };
        c_probes = Some(answerer);
        let outputs = {
            let _span = cx.span("script: outputs_given");
            script_unit::outputs_given(&shared.runtime, &setting, graph, job.script, side_cfg.as_ref().map(|atoms| atoms.as_slice()), tree, root, &given, alloc)
        };
        match outputs {
            Ok(ran) => ran,
            Err(error) => {
                let hole = failed_hole || error.is_host_environment_failure();
                return failed("a build script failed", format_args!("the build script of {package} failed: {error}"), hole);
            }
        }
    };
    if let Some(Err(why)) = shared.linux_sysroot.map(|linux| linux.verify_unchanged(crate::graph::TRIPLE, alloc)) {
        use blaze_text::{PutDisplay as _, Writes as _};
        let mut text = blaze_own::String::new_in(scratch);
        text.str("the build script of ")
            .str(&package)
            .str(" cannot commit outputs: ")
            .put_display(&why);
        return failed_text(
            "the Linux host sysroot changed during build-script execution",
            text.as_str(),
            true,
        );
    }
    if let Some(error) = ran.outputs.errors.first() {
        let probed = ran.reads.iter().any(|read| blaze_build_script::facts::parse_cc_probe_subject(read.subject.as_str()).is_some());
        return failed("a build script printed `cargo::error`", format_args!("the build script of {package} failed: cargo::error={}", error.as_str()), failed_hole || probed);
    }
    // The record's reads, in the run's frame until the record is made.
    let mut reads = blaze_build_script::guarded::GuardedVec::with_capacity_in(ran.reads.len() + job.producers.len(), alloc);
    // A member's tree is the checkout: what it read there is a read of today's file. A fetched
    // package's tree is its record, pinned by the lock in the graph's source: its reads (files,
    // listings, git facts from the lock's commit) are functions of that pin.
    //
    // On the engine a member's `file:`, `dir:`, `stat:` and `git:` reads are cells whose digests
    // are the sandbox's own answers (engine_script_reads.rs), so the record stands until one
    // moves. An unknown or incomplete observation leaves the record right for this command only: its row
    // owed, so it runs again next command (`unkept`; engine_scripts.rs `run_phase`); it fails no
    // dependent. Under [`CheckoutReads::Hole`] every read of the checkout is a hole: its outputs
    // serve nothing and it runs again next command.
    // Native certification sorts dir: before file: and appends probe reads
    // after those specs. The whole-workspace walk starts with files. Report
    // just the first observation: traced runs can have a different order,
    // and this says nothing about whether admission will keep the record.
    let validation = cx.span(if !is_checkout {
        "script: validate pinned reads"
    } else {
        match ran.reads.first() {
            Some(read) if read.subject.starts_with("dir:") => "script: first checkout observation is a listing",
            Some(read) if read.subject.starts_with("file:") => "script: first checkout observation is a file",
            Some(_) => "script: other first observation on checkout",
            None => "script: no observations on checkout",
        }
    });
    match job.checkout {
        CheckoutReads::Kept { plant, status } => match admit_reads_with_probes(&ran.reads, ran_as, &shared.spawn, c_probes.as_ref().and_then(|answerer| answerer.ready()), checkout_prefix, plant, status, checkout, alloc) {
            Ok(()) => {
                for read in checkout.iter() {
                    reads.push((read.name(), read.answer));
                }
            }
            Err(AdmitError::Unkept(no_cell)) => *unkept = Some(no_cell),
            Err(AdmitError::FactFailed(why)) => {
                return failed(
                    "a build script fact validation failed",
                    format_args!("the build script of {package} failed to validate a compiler probe fact: {why}"),
                    failed_hole,
                );
            }
        },
        // No cells planned: a hole.
        CheckoutReads::Hole => {
            if let Some(read) = ran.reads.first().filter(|_| is_checkout) {
                return failed(
                    "a member's build script read a checkout file the drive cannot name yet",
                    format_args!("the build script of {package} read `{}` of the checkout: a read of a checkout file is not a drive read on this path (engine_script_reads.rs keeps them on the engine's), so its outputs are not kept; it runs again next command", read.subject),
                    true,
                );
            }
        }
    }
    drop(validation);
    // Every producer of the closure, by its out (dep_paths.rs: per producer mounted, its outputs
    // record's id; a fetched tree is under the graph's source, a member tree has checkout reads).
    for producer in job.producers.iter() {
        reads.push((producer.name, producer.out));
    }
    let record = outputs_record(job.name, &reads[..], ran_as, &ran.outputs, &package);
    if try_source { record.fast_path() } else { record }
}

/// Package files in a fetched tree stand on the lock. A checkout read needs a cell.
/// The fact mount is shared by members and fetched packages. A reply file is named by the
/// whole question and followed under the next command's pins. The wasm answerer is part of
/// the producer. A native reply additionally depends on the shim image the runner observed.
/// Rebases a package-relative sandbox read subject (`file:`, `stat:`, `dir:`, `git:`) under
/// `prefix` (checkout-relative external package dir) so `collect_reads` tracks the real checkout
/// leaf path.
fn rebase_read_subject<'a>(prefix: &str, subject: &str) -> Option<crate::guarded::Guarded<'a, blaze_own::cap::String>> using alloc: Alloc<'a> {
    let mut out = crate::guarded::guard(blaze_own::cap::String::new(), alloc);
    if let Some((tag, rel)) = subject.split_once(':') {
        match tag {
            "file" | "stat" | "dir" => {
                out.0.push_str(tag);
                out.0.push(':');
                out.0.push_str(prefix);
                if !rel.is_empty() {
                    out.0.push('/');
                    out.0.push_str(rel);
                }
                return Some(out);
            }
            "git" => {
                if let Some((folder, rest)) = rel.split_once('\n') {
                    out.0.push_str("git:");
                    out.0.push_str(prefix);
                    if !folder.is_empty() {
                        out.0.push('/');
                        out.0.push_str(folder);
                    }
                    out.0.push('\n');
                    out.0.push_str(rest);
                    return Some(out);
                }
            }
            _ => {}
        }
    }
    None
}

pub(crate) enum AdmitError<'a> {
    Unkept(crate::engine_script_reads::NoCell),
    FactFailed(blaze_own::String<Alloc<'a>>),
}

#[cfg(test)]
pub(crate) fn admit_reads(
    observed: &[blaze_proc_macro::script_sandbox::Read],
    ran_as: RanAs,
    setting: &SpawnSetting,
    checkout_prefix: Option<&str>,
    plant: crate::engine_script_reads::ReadsPlant,
    status: Option<crate::engine_script_reads::StatusView>,
    cells: &mut crate::engine_script_reads::ReadList,
    alloc: Alloc<'_>,
) -> Result<(), crate::engine_script_reads::NoCell> {
    match admit_reads_with_probes(observed, ran_as, setting, None, checkout_prefix, plant, status, cells, alloc) {
        Ok(()) => Ok(()),
        Err(AdmitError::Unkept(no_cell)) => Err(no_cell),
        Err(AdmitError::FactFailed(why)) => Err(crate::engine_script_reads::NoCell::Unobserved {
            subject: crate::engine_script_reads::Subject::from_str_in(why.as_str(), *cells.allocator()),
        }),
    }
}

#[expect(clippy::too_many_arguments, reason = "build-script read admission: each input one capability or mode")]
pub(crate) fn admit_reads_with_probes<'a>(
    observed: &[blaze_proc_macro::script_sandbox::Read],
    ran_as: RanAs,
    setting: &SpawnSetting,
    c_probes: Option<&blaze_proc_macro::probe_clang::CScriptProbes>,
    checkout_prefix: Option<&str>,
    plant: crate::engine_script_reads::ReadsPlant,
    status: Option<crate::engine_script_reads::StatusView>,
    cells: &mut crate::engine_script_reads::ReadList,
    alloc: Alloc<'a>,
) -> Result<(), AdmitError<'a>> {
    let result_alloc = *cells.allocator();
    if let Some(extra) = observed.get(READS_CAP) {
        let subject = extra.subject.strip_prefix("read-limit:").unwrap_or(&extra.subject);
        return Err(AdmitError::Unkept(NoCell::TooMany { reads: READS_CAP + 1, subject: Subject::from_str_in(subject, result_alloc) }));
    }
    let RanAs::Native = ran_as;
    let image_subject = blaze_proc_macro::native_facts::IMAGE_SUBJECT;
    let image = observed.iter().find(|read| read.subject == image_subject).and_then(|read| read.digest);
    let mut receipts = blaze_own::BTreeMap::new_in(alloc);
    let mut file = |path: Subject, answer| cells.push(reads::CheckoutRead { kind: reads::ReadKind::File, path, answer });
    for read in observed {
        let subject = read.subject.as_str();
        let rejected = || AdmitError::Unkept(NoCell::Unobserved { subject: Subject::from_str_in(subject, result_alloc) });
        if let Some((grant, key)) = blaze_build_script::host_tools::spawn_receipt(subject) {
            let pair = receipts.entry(key).or_insert([None; 2]);
            let digest = read.digest.ok_or_else(rejected)?;
            if pair[usize::from(grant)].replace(digest).map_or(false, |was| was != digest) {
                return Err(AdmitError::Unkept(NoCell::Conflicting { subject: Subject::from_str_in(subject, result_alloc) }));
            }
        } else if subject == image_subject {
            let digest = read.digest.ok_or_else(rejected)?;
            if image != Some(digest) {
                return Err(AdmitError::Unkept(NoCell::Conflicting { subject: Subject::from_str_in(subject, result_alloc) }));
            }
            file(Subject::from_str_in(crate::sweep::SHIM_FILE, result_alloc), digest);
            file(Subject::from_str_in(crate::sweep::PINS_FILE, result_alloc), blaze_proc_macro::native_facts::pins_digest(setting.pins.as_ref(), alloc));
        } else if blaze_proc_macro::spawn_route::is_fact_reply(subject, alloc) {
            // A derived fact (pkg-config, sw_vers, cc-version, cc-probe): its reply is a function
            // of the pins or cached c-probe record, so it is a keyed read of a reply file the next
            // command answers again.
            let digest = read.digest.ok_or_else(rejected)?;
            let matched = blaze_proc_macro::spawn_route::fact_reply_matches_with_probes(
                subject,
                Some(digest),
                setting.pins.as_ref(),
                c_probes,
                alloc,
            )
            .map_err(AdmitError::FactFailed)?;
            if !matched {
                return Err(rejected());
            }
            let mut path = Subject::from_str_in(crate::sweep::REPLY_FILES, result_alloc);
            path.push_str(subject);
            file(path, digest);
        }
    }
    if !receipts.is_empty() {
        // The request key binds argv, the effective child env, stdin, the served input tree
        // and previous OUT_DIR writes. The script and its earlier reads determine those
        // values. The externally supplied tool images and userland must stand independently.
        let context = setting.executor_id(alloc);
        for (key, [reply, grant]) in receipts.iter() {
            if reply.is_none() || grant.is_none() || *grant != context {
                let mut subject = Subject::from_str_in("spawn:", result_alloc);
                subject.push_str(key);
                return Err(AdmitError::Unkept(NoCell::Unobserved { subject }));
            }
        }
        let executor = Subject::from_str_in(crate::sweep::EXECUTOR_FILE, result_alloc);
        let Some(context) = context else {
            return Err(AdmitError::Unkept(NoCell::Unobserved { subject: executor }));
        };
        file(executor, context);
    }
    let tree_reads = observed.iter().filter_map(|read| {
        let subject = read.subject.as_str();
        let executor = blaze_build_script::host_tools::spawn_receipt(subject).is_some();
        (!executor && !blaze_proc_macro::spawn_route::is_fact_reply(subject, alloc) && subject != image_subject).then_some((subject, read.digest))
    });
    match checkout_prefix {
        Some("") => reads::collect_reads(tree_reads, plant, status, cells).map_err(AdmitError::Unkept),
        Some(prefix) => with alloc = alloc {
            let mut rebased = crate::guarded::Scratch::new();
            for (subject, digest) in tree_reads {
                let text = rebase_read_subject(prefix, subject).unwrap_or_else(|| {
                    with alloc = alloc {
                        crate::guarded::guard(blaze_own::cap::String::from_str(subject), alloc)
                    }
                });
                rebased.push((text, digest));
            }
            reads::collect_reads(rebased.iter().map(|(s, d)| (s.0.as_str(), *d)), plant, status, cells).map_err(AdmitError::Unkept)
        },
        None => reads::pinned_reads(tree_reads, result_alloc).map_err(AdmitError::Unkept),
    }
}

/// The record `name` of a run that read `reads` and made `outputs`: how it ran, then the
/// outputs record ([`payload_parts`]); the out is the outputs' alone, so a reader moves only
/// when what it reads moves. Both encoding and record storage live on the heap so large
/// records never consume the worker's frame (rules 11 and 51). The one
/// maker of a script's record: the real run's and a test's runner's (engine_scripts.rs
/// `ScriptRunner`).
pub(crate) fn outputs_record(name: Name, reads: &[(Name, ContentId)], ran_as: RanAs, outputs: &blaze_build_script::outputs::Outputs<'_>, package: &str) -> Ran {
    let mut made = Record::new_in(name, Global);
    made.reads.extend_from_slice(reads);
    let heap = Erased::new(Global);
    let mut payload = blaze_build_script::guarded::GuardedVec::new_in(heap.handle());
    payload.push(ran_as.wire_byte());
    outputs.encode_into(&mut payload);
    made.out = ContentId::of(OUT_DOMAIN, &payload[1..]);
    if let Err(error) = made.hand(blaze_own::CloneIn::clone_in(payload.as_slice(), Global)) {
        return failed("a build script's record refused its outputs", format_args!("the build script of {package}: {error}"), false);
    }
    Ran::Made(made)
}

#[cfg(test)]
mod shared_command_probes_dst {
    use core::sync::atomic::{AtomicU32, Ordering};

    use blaze_build_script::c_tasks_probe::{CanonicalProbe, ProbeAnswer, ProbeAnswerer};
    use blaze_build_script::guarded::GuardedString;
    use blaze_ids::ContentId;
    use blaze_own::SharedAlloc;
    use blaze_proc_macro::probe_clang::CProbeSetting;
    use blaze_proc_macro::spawn_route::{FactPins, SpawnSetting};
    use blaze_sim::{Broke, Config, Tape, check as sim_check, control};
    use bstd::cx::Cx;
    use bstd::io::{Io, Limits, SimWorld};

    use super::{FetchEnv, ProbeErrorKind, ProbeOncePlant, ProbeSetupError, SharedCommandProbes};

    struct MutableAnswerer(blaze_own::Arc<core::sync::atomic::AtomicU8, SharedAlloc<'static>>);
    impl ProbeAnswerer for MutableAnswerer {
        fn id<'a>(&self, _alloc: blaze_own::Alloc<'a>) -> Result<ContentId, GuardedString<'a>> {
            Ok(ContentId([self.0.load(Ordering::SeqCst); 32]))
        }
        fn answer<'a, 'b>(
            &self,
            _probe: &CanonicalProbe<'_, '_>,
            _input_bytes: &mut dyn FnMut(&str) -> Option<&'b [u8]>,
            alloc: blaze_own::Alloc<'a>,
        ) -> Result<ProbeAnswer<'a>, GuardedString<'a>> {
            Err(GuardedString::from_str_in("unused", alloc))
        }
    }

    fn sim_env<'a>(io: &Io) -> FetchEnv<'a> {
        FetchEnv {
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
        }
    }

    /// Operation executed by one simulated caller against the real production `SharedCommandProbes`
    /// instance under `blaze_sim::Tape` control.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum ProbeOp {
        CallCProbes,
        CallSpawnSetting,
        CallSpawnSnapshot,
        CallDepIdentity,
        CancelledIdentity,
    }

    /// Tape-driven deterministic schedule explorer that drives the **actual production**
    /// `SharedCommandProbes` / `CommandProbes` (`c_probes_with`, `spawn_setting_with`,
    /// `spawn_setting_snapshot_with`, and `dep_probe_identity_from_setting`) on `Io::simulated`
    /// across interleaved caller sequences, injected spawn-pin errors, and cancelled caller `Cx`s.
    /// Every interleaving is 100% single-threaded and replayable from `tape`.
    fn probe_init_schedule(tape: &Tape, plant: ProbeOncePlant) -> Result<(), Broke> {
        let seed = *tape.one_of(&[1u64, 7, 19, 42, 99, 137], "sim seed");
        let callers = *tape.one_of(&[2usize, 3, 4, 5, 6], "callers");
        let steps = *tape.one_of(&[6usize, 10, 16, 24], "steps");
        let inject_spawn_error = tape.one_in(2, "inject spawn-pin error");
        let c_probes_present = tape.one_in(2, "c_probes present");

        let io = Io::simulated(SimWorld::new(seed, Limits::USUAL));
        let cx = io
            .cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME)
            .map_err(|_| Broke::Oracle("sim cx failed".into()))?;
        let env = sim_env(&io);
        let holder = SharedCommandProbes::new_with_plant(plant);
        let probes = holder.with_env(&env);

        let c_inits = AtomicU32::new(0);
        let s_inits = AtomicU32::new(0);
        let mut first_c_tag = None;
        let mut first_spawn_ok = None;
        let mut first_spawn_err = None;
        let mut first_dep_hex: Option<crate::native_module_compile::Hex64> = None;

        let test_alloc = env.heap.alloc();
        let snapshot = |text: &str| with alloc = test_alloc {
            crate::guarded::guard(blaze_own::cap::String::from_str(text), test_alloc)
        };
        let test_shared = env.heap.shared();
        let open_c = |_cx: &Cx| -> Option<CProbeSetting> {
            let n = c_inits.fetch_add(1, Ordering::SeqCst) + 1;
            if !c_probes_present {
                return None;
            }
            Some(CProbeSetting::Unavailable(blaze_own::Arc::from_str_in(
                blaze_own::text::format(cx.frame(), core::format_args!("unavail-init-{n}")).as_str(),
                test_shared,
            )))
        };
        let open_s = |_cx: &Cx| -> Result<SpawnSetting, ProbeSetupError> {
            let n = s_inits.fetch_add(1, Ordering::SeqCst) + 1;
            if inject_spawn_error {
                Err(ProbeSetupError::from_str(
                    ProbeErrorKind::SpawnPinsOpen,
                    blaze_own::text::format(cx.frame(), core::format_args!("injected-pin-err-{n}")).as_str(),
                    test_shared,
                ))
            } else {
                Ok(SpawnSetting::facts_only(blaze_proc_macro::spawn_route::FactPins {
                    clang_version_text: blaze_own::text::format(cx.frame(), core::format_args!("clang version 23.0.{n}")).as_str().into(),
                    macos_product_version: Default::default(),
                    macos_build_version: Default::default(),
                }))
            }
        };

        let mut c_calls: u32 = 0;
        let mut s_calls: u32 = 0;
        let ops = [
            ProbeOp::CallCProbes,
            ProbeOp::CallSpawnSetting,
            ProbeOp::CallSpawnSnapshot,
            ProbeOp::CallDepIdentity,
            ProbeOp::CancelledIdentity,
        ];
        for step in 0..steps {
            let _caller = step % callers;
            let op = *tape.one_of(&ops, "probe op");
            match op {
                ProbeOp::CallCProbes => {
                    c_calls += 1;
                    let got = probes
                        .c_probes_with(&cx, &open_c)
                        .map_err(|e| Broke::Oracle(blaze_own::text::format(cx.frame(), core::format_args!("c_probes_with failed: {e}")).as_str().into()))?;
                    let tag: Option<&str> = match got.as_ref() {
                        None => None,
                        Some(CProbeSetting::Unavailable(reason)) => Some(reason.as_ref()),
                        Some(CProbeSetting::Ready(_)) => Some("ready"),
                    };
                    let first = first_c_tag.get_or_insert_with(|| tag.map(snapshot));
                    let prev = first.as_ref().map(|text| text.0.as_str());
                    if prev != tag {
                        return Err(Broke::Oracle(blaze_own::text::format(
                            cx.frame(),
                            core::format_args!(
                                "duplicate or divergent c_probes outcome: got {tag:?}, expected {prev:?}"
                            ),
                        ).as_str().into()));
                    }
                }
                ProbeOp::CallSpawnSetting => {
                    s_calls += 1;
                    match probes.spawn_setting_with(&cx, &open_s) {
                        Ok(setting) => {
                            if inject_spawn_error {
                                return Err(Broke::Oracle(
                                    "spawn_setting_with returned Ok under injected error".into(),
                                ));
                            }
                            let ver = setting.pins.as_ref().map_or("", |p| p.clang_version_text.as_str());
                            let prev = first_spawn_ok.get_or_insert_with(|| snapshot(ver)).0.as_str();
                            if prev != ver {
                                return Err(Broke::Oracle(blaze_own::text::format(
                                    cx.frame(),
                                    core::format_args!(
                                        "duplicate or divergent spawn_setting: got {ver:?}, expected {prev:?}"
                                    ),
                                ).as_str().into()));
                            }
                        }
                        Err(err) => {
                            if !inject_spawn_error {
                                return Err(Broke::Oracle(blaze_own::text::format(
                                    cx.frame(),
                                    core::format_args!(
                                        "unexpected spawn_setting_with error: {err}"
                                    ),
                                ).as_str().into()));
                            }
                            if err.kind != ProbeErrorKind::SpawnPinsOpen {
                                return Err(Broke::Oracle(blaze_own::text::format(
                                    cx.frame(),
                                    core::format_args!(
                                        "wrong ProbeErrorKind: {:?}",
                                        err.kind
                                    ),
                                ).as_str().into()));
                            }
                            let detail = err.detail.as_str();
                            let prev = first_spawn_err.get_or_insert_with(|| snapshot(detail)).0.as_str();
                            if prev != detail {
                                return Err(Broke::Oracle(blaze_own::text::format(
                                    cx.frame(),
                                    core::format_args!(
                                        "duplicate or divergent spawn error: got {detail:?}, expected {prev:?}"
                                    ),
                                ).as_str().into()));
                            }
                        }
                    }
                }
                ProbeOp::CallSpawnSnapshot => {
                    s_calls += 1;
                    match probes.spawn_setting_snapshot_with(&cx, &open_s) {
                        Ok(setting) => {
                            if inject_spawn_error {
                                return Err(Broke::Oracle(
                                    "spawn_setting_snapshot_with returned Ok under injected error".into(),
                                ));
                            }
                            let ver = setting.pins.as_ref().map_or("", |p| p.clang_version_text.as_str());
                            let prev = first_spawn_ok.get_or_insert_with(|| snapshot(ver)).0.as_str();
                            if prev != ver {
                                return Err(Broke::Oracle(blaze_own::text::format(
                                    cx.frame(),
                                    core::format_args!(
                                        "duplicate or divergent spawn snapshot: got {ver:?}, expected {prev:?}"
                                    ),
                                ).as_str().into()));
                            }
                        }
                        Err(err) => {
                            if !inject_spawn_error {
                                return Err(Broke::Oracle(blaze_own::text::format(
                                    cx.frame(),
                                    core::format_args!(
                                        "unexpected spawn_setting_snapshot_with error: {err}"
                                    ),
                                ).as_str().into()));
                            }
                            let detail = err.detail.as_str();
                            let prev = first_spawn_err.get_or_insert_with(|| snapshot(detail)).0.as_str();
                            if prev != detail {
                                return Err(Broke::Oracle(blaze_own::text::format(
                                    cx.frame(),
                                    core::format_args!(
                                        "duplicate or divergent snapshot error: got {detail:?}, expected {prev:?}"
                                    ),
                                ).as_str().into()));
                            }
                        }
                    }
                }
                ProbeOp::CallDepIdentity => {
                    c_calls += 1;
                    s_calls += 1;
                    let cp = probes
                        .c_probes_with(&cx, &open_c)
                        .map_err(|e| Broke::Oracle(blaze_own::text::format(cx.frame(), core::format_args!("c_probes_with failed: {e}")).as_str().into()))?;
                    match probes.spawn_setting_snapshot_with(&cx, &open_s) {
                        Ok(sp) => {
                            if inject_spawn_error {
                                return Err(Broke::Oracle(
                                    "dep identity saw Ok spawn setting under injected error".into(),
                                ));
                            }
                            let hex = crate::native_module_compile::dep_probe_identity_from_setting(
                                &cx,
                                crate::graph::TRIPLE,
                                &sp,
                                cp.as_ref(),
                                None,
                                env.heap.alloc(),
                                env.heap.shared(),
                            )
                            .map_err(|e| Broke::Oracle(blaze_own::text::format(cx.frame(), core::format_args!("dep_probe_identity_from_setting failed: {e}")).as_str().into()))?;
                            if let Some(prev) = first_dep_hex {
                                if prev != hex {
                                    return Err(Broke::Oracle(blaze_own::text::format(
                                        cx.frame(),
                                        core::format_args!(
                                            "duplicate or divergent dep_probe_identity: got {}, expected {}",
                                            hex.as_str(),
                                            prev.as_str()
                                        ),
                                    ).as_str().into()));
                                }
                            } else {
                                first_dep_hex = Some(hex);
                            }
                        }
                        Err(err) => {
                            if !inject_spawn_error {
                                return Err(Broke::Oracle(blaze_own::text::format(
                                    cx.frame(),
                                    core::format_args!(
                                        "unexpected dep identity spawn error: {err}"
                                    ),
                                ).as_str().into()));
                            }
                            let detail = err.detail.as_str();
                            let prev = first_spawn_err.get_or_insert_with(|| snapshot(detail)).0.as_str();
                            if prev != detail {
                                return Err(Broke::Oracle(blaze_own::text::format(
                                    cx.frame(),
                                    core::format_args!(
                                        "duplicate or divergent dep identity spawn error: got {detail:?}, expected {prev:?}"
                                    ),
                                ).as_str().into()));
                            }
                        }
                    }
                }
                ProbeOp::CancelledIdentity => {
                    let mut cancelled_ok = false;
                    let _ = cx.scope_with(|scope| {
                        scope.cancel();
                        let sp = SpawnSetting::off();
                        let res = crate::native_module_compile::dep_probe_identity_from_setting(
                            scope.cx(),
                            crate::graph::TRIPLE,
                            &sp,
                            None,
                            None,
                            env.heap.alloc(),
                            env.heap.shared(),
                        );
                        // With `c_probes = None`, no answerer I/O runs so `dep_probe_identity` is pure.
                        cancelled_ok = res.is_ok();
                    });
                    if !cancelled_ok {
                        return Err(Broke::Oracle(
                            "pure c_probes=None identity unexpectedly failed under cancelled scope".into(),
                        ));
                    }
                }
            }

            // Safety invariants checked after EVERY single real production call:
            let c_count = c_inits.load(Ordering::SeqCst);
            if c_count > 1 {
                return Err(Broke::Oracle(blaze_own::text::format(
                    cx.frame(),
                    core::format_args!(
                        "duplicate c_probes initialization in SharedCommandProbes: {c_count} inits"
                    ),
                ).as_str().into()));
            }
            let s_count = s_inits.load(Ordering::SeqCst);
            if s_count > 1 {
                return Err(Broke::Oracle(blaze_own::text::format(
                    cx.frame(),
                    core::format_args!(
                        "duplicate spawn_setting initialization in SharedCommandProbes: {s_count} inits"
                    ),
                ).as_str().into()));
            }
        }

        // Exact-once quiescence oracle on the real `SharedCommandProbes` slots:
        let expected_c = u32::from(c_calls > 0);
        let expected_s = u32::from(s_calls > 0);
        if c_inits.load(Ordering::SeqCst) != expected_c {
            return Err(Broke::Oracle(blaze_own::text::format(
                cx.frame(),
                core::format_args!(
                    "duplicate or missing c_probes init: got {}, expected {expected_c}",
                    c_inits.load(Ordering::SeqCst)
                ),
            ).as_str().into()));
        }
        if s_inits.load(Ordering::SeqCst) != expected_s {
            return Err(Broke::Oracle(blaze_own::text::format(
                cx.frame(),
                core::format_args!(
                    "duplicate or missing spawn_setting init: got {}, expected {expected_s}",
                    s_inits.load(Ordering::SeqCst)
                ),
            ).as_str().into()));
        }
        Ok(())
    }

    #[test]
    fn shared_command_probes_dst_tape_schedule_initializes_once_across_interleavings() {
        sim_check(Config::cases(500), |tape| probe_init_schedule(tape, ProbeOncePlant::None));
    }

    #[test]
    fn shared_command_probes_dst_negative_control_catches_duplicate_init() {
        control(
            Config::cases(500),
            ProbeOncePlant::None,
            ProbeOncePlant::SkipOnce,
            "duplicate",
            probe_init_schedule,
        );
    }

    /// Directly exercises the real `SharedCommandProbes` `bstd::sync::Once` slots on `Io::sim`
    /// (zero OS threads): verifies single-init caching, sticky error publication across callers,
    /// and the `ProbeOncePlant::SkipOnce` negative control.
    #[test]
    fn shared_command_probes_real_once_single_init_and_sticky_error() {
        let io = Io::simulated(SimWorld::new(42, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("root sim cx");
        let env = sim_env(&io);

        let shared = env.heap.shared();
        // 1. Real `c_probes` initializes exactly once and returns the exact same setting.
        let holder = SharedCommandProbes::new();
        let probes = holder.with_env(&env);
        let c_inits = AtomicU32::new(0);
        for _ in 0..4 {
            let res = probes
                .c_probes_with(&cx, |_| {
                    let n = c_inits.fetch_add(1, Ordering::SeqCst) + 1;
                    Some(CProbeSetting::Unavailable(blaze_own::Arc::from_str_in(
                        blaze_own::text::format(cx.frame(), core::format_args!("ok-{n}")).as_str(),
                        shared,
                    )))
                })
                .expect("c_probes succeeds");
            assert!(matches!(res, Some(CProbeSetting::Unavailable(ref s)) if s.as_ref() == "ok-1"));
        }
        assert_eq!(c_inits.load(Ordering::SeqCst), 1);

        // 2. Injected spawn-pin error is published once and returned identically to all callers.
        let err_holder = SharedCommandProbes::new();
        let err_probes = err_holder.with_env(&env);
        let s_inits = AtomicU32::new(0);
        for _ in 0..4 {
            let err = err_probes
                .spawn_setting_snapshot_with(&cx, |_| {
                    let n = s_inits.fetch_add(1, Ordering::SeqCst) + 1;
                    Err(ProbeSetupError::from_str(
                        ProbeErrorKind::SpawnPinsOpen,
                        blaze_own::text::format(cx.frame(), core::format_args!("injected plist error #{n}")).as_str(),
                        shared,
                    ))
                })
                .expect_err("injected spawn error must propagate");
            assert_eq!(err.detail.as_str(), "injected plist error #1");
        }
        assert_eq!(s_inits.load(Ordering::SeqCst), 1);

        // 3. Real `SharedCommandProbes` negative control under `ProbeOncePlant::SkipOnce`.
        let planted_holder = SharedCommandProbes::new_with_plant(ProbeOncePlant::SkipOnce);
        let planted = planted_holder.with_env(&env);
        let p_inits = AtomicU32::new(0);
        for _ in 0..2 {
            let _ = planted.spawn_setting_snapshot_with(&cx, |_| {
                p_inits.fetch_add(1, Ordering::SeqCst);
                Ok(SpawnSetting::facts_only(FactPins {
                    clang_version_text: "clang version 23.0.0".into(),
                    macos_product_version: Default::default(),
                    macos_build_version: Default::default(),
                }))
            });
        }
        assert_eq!(p_inits.load(Ordering::SeqCst), 2, "SkipOnce plant must duplicate init");
    }

    #[test]
    fn script_without_dep_build_scripts_skips_probe_init() {
        let io = Io::simulated(SimWorld::new(71, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("root sim cx");
        let env = sim_env(&io);
        let holder = SharedCommandProbes::new();
        let probes = holder.with_env(&env);

        let frame = bstd::mem::Frame::with_reserve(2 << 20, bstd::mem::Tag::Other).expect("frame");
        let erased = blaze_own::Erased::new(&frame);
        let a = erased.handle();
        let mut units = blaze_unit_graph::scratch(a);
        units.push(blaze_unit_graph::Unit {
            package: blaze_manifest::lock::LockId(0),
            name: blaze_own::String::from_str_in("native-pkg", a),
            version: blaze_own::String::from_str_in("0.1.0", a),
            kind: blaze_unit_graph::UnitKind::BuildScript,
            for_host: true,
            feature_side: blaze_unit_graph::HostFeatureSide::Target,
            edition: edition::PackageEdition::of_manifest("2024").expect("edition"),
            crate_name: blaze_own::String::from_str_in("build_script_build", a),
            root: blaze_own::String::from_str_in("build.rs", a),
            features: blaze_unit_graph::scratch(a),
            cfg: blaze_unit_graph::scratch(a),
            deps: blaze_unit_graph::scratch(a),
            build_script: None,
            links: None,
        });
        let graph = blaze_unit_graph::UnitGraph {
            resolver: blaze_unit_graph::Resolver::V3,
            units,
            meta: blaze_unit_graph::scratch(a),
            left_out: blaze_unit_graph::scratch(a),
        };

        // Build script with no dependency build scripts MUST succeed untouched without
        // initializing `SharedCommandProbes`.
        let mod_subj = blaze_ids::ContentId([0x33; 32]);
        let native_res = super::fold_script_dep_probes(
            &cx,
            &graph,
            blaze_unit_graph::UnitId(0),
            mod_subj,
            Some(&[]),
            Some("orig-deps"),
            probes,
            &frame,
        )
        .expect("script without dep build scripts must succeed untouched");
        assert_eq!(native_res, Some("orig-deps"));
        assert!(!holder.c_probes_initialized());
        assert!(!holder.spawn_setting_initialized());

        // Contrast: out-of-range root unit MUST refuse with `RootUnitMissing`.
        let missing_err = super::fold_script_dep_probes(
            &cx,
            &graph,
            blaze_unit_graph::UnitId(99),
            mod_subj,
            Some(&[]),
            Some("orig-deps"),
            probes,
            &frame,
        )
        .expect_err("out-of-range script unit must refuse with RootUnitMissing");
        assert_eq!(missing_err.kind, ProbeErrorKind::RootUnitMissing);
    }

    #[test]
    fn start_time_probes_reuse_check_time_snapshot_after_live_answerer_drift() {
        use blaze_proc_macro::probe_clang::{CProbeStore, CScriptProbes, MemCProbeStore};

        let io = Io::simulated(SimWorld::new(72, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("root sim cx");
        let env = sim_env(&io);
        let shared = env.heap.shared();
        let state = blaze_own::Arc::new_in(core::sync::atomic::AtomicU8::new(0xaa), shared);
        let answerer: blaze_own::Arc<dyn ProbeAnswerer + Send + Sync, SharedAlloc<'static>> =
            blaze_own::Arc::new_in(MutableAnswerer(blaze_own::Share::share(&state)), shared);
        let records: blaze_own::Arc<dyn CProbeStore, SharedAlloc<'static>> =
            blaze_own::Arc::new_in(MemCProbeStore::new_in(shared), shared);
        let ready = CProbeSetting::Ready(CScriptProbes {
            answerer,
            #[cfg(target_os = "linux")]
            hermetic: None,
            records,
            sdk_dir: blaze_own::Arc::from_str_in("", shared),
            sdk_id: blaze_own::Arc::from_str_in("", shared),
            sdk_digest: [0; 32],
            clang_sha256: [0x99; 32],
        });

        // Simulate check phase populating `SharedCommandProbes` once (as `checking` does).
        let holder = SharedCommandProbes::new();
        let check_probes = holder.with_env(&env);
        let c_opens = AtomicU32::new(0);
        let s_opens = AtomicU32::new(0);
        let _ = check_probes
            .c_probes_with(&cx, |_| {
                c_opens.fetch_add(1, Ordering::SeqCst);
                Some(ready)
            })
            .expect("seed c_probes");
        let _ = check_probes
            .spawn_setting_with(&cx, |_| {
                s_opens.fetch_add(1, Ordering::SeqCst);
                Ok(SpawnSetting::facts_only(FactPins {
                    clang_version_text: "clang version 23.0.0".into(),
                    macos_product_version: Default::default(),
                    macos_build_version: Default::default(),
                }))
            })
            .expect("seed spawn_setting");
        let check_hex = check_probes
            .dep_probe_identity_hex(&cx)
            .expect("check-time dep_probe_identity_hex");
        holder.publish_checked_dep_probe_hex(check_hex);
        assert_eq!(c_opens.load(Ordering::SeqCst), 1);
        assert_eq!(s_opens.load(Ordering::SeqCst), 1);

        // Host ELF closure shifts between `check` and start-time `run`/`test`/`export`!
        state.store(0xbb, Ordering::SeqCst);

        // Check-time handles (without `.with_checked_snapshot()`) still observe live drift so
        // mid-compile revalidation keeps refusing drifted publications.
        let live_drifted_hex = check_probes
            .dep_probe_identity_hex(&cx)
            .expect("live check handle observes drift");
        assert_ne!(live_drifted_hex, check_hex);

        // Start-time `RunProcs` handle (borrowing the same `SharedCommandProbes` via `Standing`
        // with `.with_checked_snapshot()`) MUST reuse the exact check-time probe snapshot and
        // never reopen `c_probes` or `spawn_setting`.
        let start_probes = holder.with_env(&env).with_sdk(env.sdk).with_checked_snapshot();
        let start_hex = start_probes
            .dep_probe_identity_hex(&cx)
            .expect("start-time dep_probe_identity_hex reuses check snapshot");
        assert_eq!(
            start_hex, check_hex,
            "start-time RunProcs must reuse check-time probe identity snapshot instead of rereading drifted closure"
        );
        assert_eq!(c_opens.load(Ordering::SeqCst), 1);
        assert_eq!(s_opens.load(Ordering::SeqCst), 1);
    }

    #[test]
    fn certificate_dep_probes_leaf_validates_populates_snapshot_and_invalidates_on_drift() {
        use blaze_proc_macro::probe_clang::{CProbeStore, CScriptProbes, MemCProbeStore};

        let io = Io::simulated(SimWorld::new(73, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("root sim cx");
        let fs = io.need_fs().expect("sim fs");
        let root = fs.root();
        let env = sim_env(&io);
        let shared = env.heap.shared();
        let frame = cx.frame();

        let make_ready = |state: &blaze_own::Arc<core::sync::atomic::AtomicU8, SharedAlloc<'static>>| {
            let answerer: blaze_own::Arc<dyn ProbeAnswerer + Send + Sync, SharedAlloc<'static>> =
                blaze_own::Arc::new_in(MutableAnswerer(blaze_own::Share::share(state)), shared);
            let records: blaze_own::Arc<dyn CProbeStore, SharedAlloc<'static>> =
                blaze_own::Arc::new_in(MemCProbeStore::new_in(shared), shared);
            CProbeSetting::Ready(CScriptProbes {
                answerer,
                #[cfg(target_os = "linux")]
                hermetic: None,
                records,
                sdk_dir: blaze_own::Arc::from_str_in("", shared),
                sdk_id: blaze_own::Arc::from_str_in("", shared),
                sdk_digest: [0; 32],
                clang_sha256: [0x99; 32],
            })
        };

        // 0. Zero-overhead workspace without `LeafKind::DepProbes`: sweep NEVER invokes `dep_probes_fn`.
        let plain_rows = crate::sweep::Rows::new_in(frame);
        let plain_bytes = crate::sweep::Leaves::bytes_in(&plain_rows, frame).expect("plain leaves");
        let (plain_leaves, _) = crate::sweep::Leaves::of(&plain_bytes).expect("parse plain leaves");
        let plain_calls = AtomicU32::new(0);
        let plain_cb = || -> Result<ContentId, crate::CliError> {
            plain_calls.fetch_add(1, Ordering::SeqCst);
            Ok(ContentId([0; 32]))
        };
        let follow = crate::sweep::Follow {
            stamps: crate::sweep::FromMeta::now(&env.clock),
            plant: crate::sweep::Plant::None,
        };
        let (plain_followed, _) = follow
            .follow_served_with_sdk(&cx, &root, None, None, &plain_leaves, None, None, None, Some(&plain_cb), frame)
            .expect("follow plain");
        assert_eq!(plain_calls.load(Ordering::SeqCst), 0, "workspaces without DepProbes leaf must pay zero probe overhead");
        assert!(!plain_followed.now.rows.iter().zip(plain_followed.was.iter()).any(|(n, w)| n.state() != *w));

        // 1. Seed initial stored leaf table with probe identity A (answerer 0xaa, clang 23.0.0).
        let state = blaze_own::Arc::new_in(core::sync::atomic::AtomicU8::new(0xaa), shared);
        let holder1 = SharedCommandProbes::new();
        let probes1 = holder1.with_env(&env);
        let _ = probes1.c_probes_with(&cx, |_| Some(make_ready(&state))).expect("seed c1");
        let _ = probes1
            .spawn_setting_with(&cx, |_| {
                Ok(SpawnSetting::facts_only(FactPins {
                    clang_version_text: "clang version 23.0.0".into(),
                    macos_product_version: Default::default(),
                    macos_build_version: Default::default(),
                }))
            })
            .expect("seed s1");
        let hex_a = probes1.dep_probe_identity_hex(&cx).expect("hex A");

        let mut stored_rows = crate::sweep::Rows::new_in(frame);
        crate::sweep::record_dep_probes(&mut stored_rows, hex_a.to_content_id());
        let stored_bytes = crate::sweep::Leaves::bytes_in(&stored_rows, frame).expect("encode leaves");
        let (stored_leaves, _) = crate::sweep::Leaves::of(&stored_bytes).expect("parse leaves");

        // 2. No-op certificate command with UNCHANGED probe inputs (fresh `SharedCommandProbes`
        //    as a new `blaze run`/`test`/`export` command creates):
        //    - Sweep sees `!moved` (certificate hit!),
        //    - AND populates `holder2`'s checked snapshot so start-time `with_checked_snapshot()`
        //      returns `hex_a` even if the live answerer shifts after the certificate check!
        let holder2 = SharedCommandProbes::new();
        let probes2 = holder2.with_env(&env);
        let _ = probes2.c_probes_with(&cx, |_| Some(make_ready(&state))).expect("seed c2");
        let _ = probes2
            .spawn_setting_with(&cx, |_| {
                Ok(SpawnSetting::facts_only(FactPins {
                    clang_version_text: "clang version 23.0.0".into(),
                    macos_product_version: Default::default(),
                    macos_build_version: Default::default(),
                }))
            })
            .expect("seed s2");
        let cert_hex_cell = core::cell::Cell::new(None);
        let cert_cb = || -> Result<ContentId, crate::CliError> {
            let hex = probes2.dep_probe_identity_hex(&cx).expect("live cert hex");
            cert_hex_cell.set(Some(hex));
            Ok(hex.to_content_id())
        };
        let (cert_followed, _) = follow
            .follow_served_with_sdk(&cx, &root, None, None, &stored_leaves, Some(&[false]), None, None, Some(&cert_cb), frame)
            .expect("follow cert hit");
        let cert_moved = cert_followed.layout_moved
            || cert_followed.now.rows.iter().zip(cert_followed.was.iter()).any(|(n, w)| n.state() != *w);
        assert!(!cert_moved, "unchanged probe inputs must allow certificate hit (even with unmarked journal slice)");
        holder2.publish_checked_dep_probe_hex(cert_hex_cell.get().expect("cert callback ran"));

        // Now shift live answerer AFTER the certificate hit: start-time runner reusing `holder2`
        // MUST return `hex_a` from the certificate-populated checked snapshot!
        state.store(0xbb, Ordering::SeqCst);
        let start_hex = holder2
            .with_env(&env)
            .with_checked_snapshot()
            .dep_probe_identity_hex(&cx)
            .expect("start snapshot after cert hit");
        assert_eq!(start_hex, hex_a, "certificate hit must populate checked snapshot for start-time runners");

        // 3. Changing clang runtime closure (0xaa -> 0xbb) MUST invalidate the certificate (`moved == true`),
        //    while keeping `layout_moved == false` so `Stood` graph read-back still applies.
        let holder3 = SharedCommandProbes::new();
        let probes3 = holder3.with_env(&env);
        let _ = probes3.c_probes_with(&cx, |_| Some(make_ready(&state))).expect("seed c3");
        let _ = probes3
            .spawn_setting_with(&cx, |_| {
                Ok(SpawnSetting::facts_only(FactPins {
                    clang_version_text: "clang version 23.0.0".into(),
                    macos_product_version: Default::default(),
                    macos_build_version: Default::default(),
                }))
            })
            .expect("seed s3");
        let drift_cb = || -> Result<ContentId, crate::CliError> {
            let hex = probes3.dep_probe_identity_hex(&cx).expect("drifted hex");
            Ok(hex.to_content_id())
        };
        let (drift_followed, _) = follow
            .follow_served_with_sdk(&cx, &root, None, None, &stored_leaves, Some(&[false]), None, None, Some(&drift_cb), frame)
            .expect("follow drifted closure");
        let drift_moved = drift_followed.layout_moved
            || drift_followed.now.rows.iter().zip(drift_followed.was.iter()).any(|(n, w)| n.state() != *w);
        assert!(drift_moved, "changed clang runtime closure must invalidate certificate hit");
        assert!(!drift_followed.layout_moved, "DepProbes leaf must keep POST_GRAPH_MACRO so Stood graph stands");

        // 4. Changing derived-fact pins (clang version 23.0.0 -> 23.1.0) with restored answerer 0xaa
        //    MUST also invalidate the certificate (`moved == true`).
        state.store(0xaa, Ordering::SeqCst);
        let holder4 = SharedCommandProbes::new();
        let probes4 = holder4.with_env(&env);
        let _ = probes4.c_probes_with(&cx, |_| Some(make_ready(&state))).expect("seed c4");
        let _ = probes4
            .spawn_setting_with(&cx, |_| {
                Ok(SpawnSetting::facts_only(FactPins {
                    clang_version_text: "clang version 23.1.0".into(),
                    macos_product_version: Default::default(),
                    macos_build_version: Default::default(),
                }))
            })
            .expect("seed s4");
        let pin_cb = || -> Result<ContentId, crate::CliError> {
            let hex = probes4.dep_probe_identity_hex(&cx).expect("pin drifted hex");
            Ok(hex.to_content_id())
        };
        let (pin_followed, _) = follow
            .follow_served_with_sdk(&cx, &root, None, None, &stored_leaves, Some(&[false]), None, None, Some(&pin_cb), frame)
            .expect("follow pin drift");
        let pin_moved = pin_followed.layout_moved
            || pin_followed.now.rows.iter().zip(pin_followed.was.iter()).any(|(n, w)| n.state() != *w);
        assert!(pin_moved, "changed derived-fact pins must invalidate certificate hit");
    }

    #[test]
    fn pinned_standing_seeds_checked_probe_snapshot_from_leaf_or_stored_record() -> Result<(), crate::CliError> {
        use blaze_drive::{Kind, Name, Tool};
        use blaze_engine::{Cause, Gen, Phase, Row, Stage, Tools, pages};
        use blaze_proc_macro::probe_clang::{CProbeStore, CScriptProbes, MemCProbeStore};

        let io = Io::simulated(SimWorld::new(74, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("root sim cx");
        let fs = io.need_fs().expect("sim fs");
        let clock = io.need_clock().expect("sim clock");
        let err = io.need_err().expect("sim err");
        let env = sim_env(&io);
        let shared = env.heap.shared();
        let home = crate::store::Home::of(&cx, &fs, Some(crate::store::HomeRoot::UserHome("/h"))).expect("home");
        let heap = blaze_own::testing::heap();
        let alloc = heap.shared();
        let frame = cx.frame();
        let erased = blaze_own::Erased::new(frame);
        let lent = home
            .open_store(&blaze_cas::plain::Settings::default(), crate::store::Facts { boot: Some(1), nonce: 74 }, heap.alloc())
            .expect("open store");
        let mut store = crate::store::CommandStore::new(&cx, &lent, false, 0, None, clock, &err, erased.handle())
            .expect("command store");
        let tools = Tools([Tool(ContentId([0x44; 32])); blaze_drive::key::KINDS]);

        let hex_a = crate::native_module_compile::Hex64::from_bytes([0xa5; 32]);
        assert_eq!(
            crate::native_module_compile::Hex64::from_bytes(hex_a.to_content_id().0),
            hex_a,
            "Hex64 <-> ContentId round-trip must be exact"
        );

        // Build a pinned `MacroModule` answer containing `hex_a` in its record payload.
        let pm_subj = crate::macros::subject_of("sqlx-macros", "0.9.0");
        let pm_name = Name::new(Kind::MacroModule, pm_subj);
        let pm_src = ContentId([0x55; 32]);
        let pm_record = blaze_drive::record::write_plain(
            pm_name,
            pm_src,
            ContentId([0x88; 32]),
            &[],
            hex_a.as_str().as_bytes(),
            erased.handle(),
        );
        let pm_rec_bytes = pm_record.try_as_slice().map_err(crate::CliError::RecordEncode)?;
        let pm_rec_key = blaze_drive::key::content_key(pm_rec_bytes);
        crate::store::Store::put(&mut store, &cx, pm_rec_key, pm_rec_bytes)?;

        let mut kept = pages::Kept::new_in(alloc);
        kept.answer.serial = Gen(1);
        kept.answer.by_file.entry(pm_name).or_insert_with(|| blaze_own::Vec::new_in(alloc)).push(pm_name);
        kept.answer.rows.insert(
            pm_name,
            Row {
                key: tools.key(pm_name, &pm_src),
                phase: Phase::new(Stage::Scripts, 0),
                file: pm_name,
                source: pm_src,
                out: ContentId([0x88; 32]),
                serial: Gen(1),
                defines: blaze_own::Vec::new_in(alloc),
                reads: blaze_own::Vec::new_in(alloc),
                by_cell: blaze_own::Vec::new_in(alloc),
                findings: 0,
                inline: false,
                failed: false,
            },
        );
        kept.causes.insert(pm_name, (Gen(1), Cause::New));
        kept.records.insert(pm_name, pm_rec_key);
        let enc = crate::tests::try_encode_fixture(&kept, alloc).expect("encode pinned probe snapshot");
        for (k, b) in enc.puts.iter() {
            crate::store::Store::put(&mut store, &cx, *k, b).expect("put page");
        }
        let cert = enc.root.0;
        let stood_root = crate::engine_answer::open_root(&cx, &mut store, enc.root, alloc)
            .expect("open root io")
            .expect("valid root");
        let snap = store.snapshot_in(alloc).expect("snapshot");
        let headers = pages::Headers::Absent { since: Gen(0) };
        let stored = crate::engine_answer::Stored::new(&stood_root, &snap, &headers, pages::Check::Store, alloc);

        // Live host answerer has ALREADY drifted to 0xbb before the pinned launch runs!
        let drifted_state = blaze_own::Arc::new_in(core::sync::atomic::AtomicU8::new(0xbb), shared);
        let make_drifted_ready = || {
            let answerer: blaze_own::Arc<dyn ProbeAnswerer + Send + Sync, SharedAlloc<'static>> =
                blaze_own::Arc::new_in(MutableAnswerer(blaze_own::Share::share(&drifted_state)), shared);
            let records: blaze_own::Arc<dyn CProbeStore, SharedAlloc<'static>> =
                blaze_own::Arc::new_in(MemCProbeStore::new_in(shared), shared);
            CProbeSetting::Ready(CScriptProbes {
                answerer,
                #[cfg(target_os = "linux")]
                hermetic: None,
                records,
                sdk_dir: blaze_own::Arc::from_str_in("", shared),
                sdk_id: blaze_own::Arc::from_str_in("", shared),
                sdk_digest: [0; 32],
                clang_sha256: [0x99; 32],
            })
        };

        // Case 1: Checkout pointer absent/moved -> `seed_pinned_dep_probes` recovers `hex_a`
        // directly from the pinned `stood_root`'s `MacroModule` record payload.
        let holder_rec = SharedCommandProbes::new();
        let seeded_rec = crate::engine_check::seed_pinned_dep_probes(
            &cx,
            &mut store,
            &stored,
            &stood_root,
            cert,
            "/pinned-checkout",
            crate::engine_check::CheckScope::Whole,
            &holder_rec,
            frame,
        )
        .expect("seed from record");
        assert_eq!(seeded_rec, Some(hex_a));
        let _ = holder_rec.with_env(&env).c_probes_with(&cx, |_| Some(make_drifted_ready()));
        let got_rec = holder_rec
            .with_env(&env)
            .with_checked_snapshot()
            .dep_probe_identity_hex(&cx)
            .expect("pinned start snapshot from record");
        assert_eq!(got_rec, hex_a, "pinned launch must return cert's probe tag even after live drift");

        // Case 2: Pointer matching `cert` with `LeafKind::DepProbes` carrying `hex_b` seeds
        // directly from the certificate's `DepProbes` leaf (O(leaves), zero MacroModule reads).
        let hex_b = crate::native_module_compile::Hex64::from_bytes([0xb6; 32]);
        let mut ptr_rows = crate::sweep::Rows::new_in(frame);
        crate::sweep::record_dep_probes(&mut ptr_rows, hex_b.to_content_id());
        let root_name = crate::engine_answer::root_name("/pinned-checkout", frame);
        let leaves = crate::sweep::Leaves::bytes_in(&ptr_rows, frame).expect("leaves");
        let mut ptr_bytes = blaze_own::Vec::new_in(frame);
        ptr_bytes.extend_from_slice(crate::engine_answer::POINTER_MAGIC);
        ptr_bytes.extend_from_slice(&enc.root.0.0);
        ptr_bytes.extend_from_slice(&[0x99u8; 32]);
        ptr_bytes.extend_from_slice(&enc.files.to_le_bytes());
        ptr_bytes.push(0x07u8);
        ptr_bytes.extend_from_slice(&enc.findings.to_le_bytes());
        ptr_bytes.extend_from_slice(&enc.owed.to_le_bytes());
        ptr_bytes.extend_from_slice(&[0u8; 32]);
        ptr_bytes.push(1u8);
        ptr_bytes.extend_from_slice(&0u64.to_le_bytes());
        ptr_bytes.extend_from_slice(&[0u8; 32 * pages::HeaderPages::COUNT]);
        crate::journal_sweep::Stored::encode_units(core::iter::empty(), None, &mut ptr_bytes);
        let sealed = crate::seal::seal(&ptr_bytes, &leaves, frame).expect("seal");
        let ptr_key = blaze_drive::key::content_key(&sealed);
        crate::store::Store::put(&mut store, &cx, ptr_key, &sealed).expect("put pointer");
        store.pin(root_name.as_str(), &[ptr_key]).expect("pin pointer");
        lent.commit().expect("commit pointer");
        let loaded_ptr = crate::engine_answer::load_pointer(&cx, &mut store, root_name.as_str())
            .expect("load pointer io")
            .expect("pointer present")
            .expect("pointer readable");
        assert_eq!(loaded_ptr.root, enc.root);

        let holder_leaf = SharedCommandProbes::new();
        let seeded_leaf = crate::engine_check::seed_pinned_dep_probes(
            &cx,
            &mut store,
            &stored,
            &stood_root,
            cert,
            "/pinned-checkout",
            crate::engine_check::CheckScope::Whole,
            &holder_leaf,
            frame,
        )
        .expect("seed from pointer leaf");
        assert_eq!(seeded_leaf, Some(hex_b));
        let got_leaf = holder_leaf
            .with_env(&env)
            .with_checked_snapshot()
            .dep_probe_identity_hex(&cx)
            .expect("pinned start snapshot from leaf");
        assert_eq!(got_leaf, hex_b, "pinned launch must restore pointer DepProbes leaf tag");
        Ok(())
    }

    #[test]
    fn completed_check_probe_snapshot_overwrites_earlier_preflight_observation() {
        use blaze_proc_macro::probe_clang::{CProbeStore, CScriptProbes, MemCProbeStore};

        let io = Io::simulated(SimWorld::new(75, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("root sim cx");
        let env = sim_env(&io);
        let shared = env.heap.shared();
        let state = blaze_own::Arc::new_in(core::sync::atomic::AtomicU8::new(0xaa), shared);

        let holder = SharedCommandProbes::new();
        let check_probes = holder.with_env(&env);
        let _ = check_probes
            .c_probes_with(&cx, |_| {
                let answerer: blaze_own::Arc<dyn ProbeAnswerer + Send + Sync, SharedAlloc<'static>> =
                    blaze_own::Arc::new_in(MutableAnswerer(blaze_own::Share::share(&state)), shared);
                let records: blaze_own::Arc<dyn CProbeStore, SharedAlloc<'static>> =
                    blaze_own::Arc::new_in(MemCProbeStore::new_in(shared), shared);
                Some(CProbeSetting::Ready(CScriptProbes {
                    answerer,
                    #[cfg(target_os = "linux")]
                    hermetic: None,
                    records,
                    sdk_dir: blaze_own::Arc::from_str_in("", shared),
                    sdk_id: blaze_own::Arc::from_str_in("", shared),
                    sdk_digest: [0; 32],
                    clang_sha256: [0x99; 32],
                }))
            })
            .expect("seed c_probes");
        let _ = check_probes
            .spawn_setting_with(&cx, |_| {
                Ok(SpawnSetting::facts_only(FactPins {
                    clang_version_text: "clang version 23.0.0".into(),
                    macos_product_version: Default::default(),
                    macos_build_version: Default::default(),
                }))
            })
            .expect("seed spawn_setting");

        // 1. Certificate check or ready preflight observes tag A (and even if an earlier check
        //    stage published A, subsequent phase planning must be able to supersede it).
        let hex_a = check_probes.dep_probe_identity_hex(&cx).expect("preflight hex A");
        holder.publish_checked_dep_probe_hex(hex_a);

        // 2. Host clang runtime closure shifts to B before phase planning runs.
        state.store(0xbb, Ordering::SeqCst);
        let hex_b = check_probes.dep_probe_identity_hex(&cx).expect("phase-plan hex B");
        assert_ne!(hex_b, hex_a);
        holder.publish_checked_dep_probe_hex(hex_b);

        // 3. Host clang runtime closure shifts AGAIN to C after phase planning (mid-compile /
        //    post-check drift): live revalidation observes C WITHOUT clobbering published B.
        state.store(0xcc, Ordering::SeqCst);
        let hex_c = check_probes.dep_probe_identity_hex(&cx).expect("live drifted hex C");
        assert_ne!(hex_c, hex_b);

        // 4. Start-time `RunProcs` (`with_checked_snapshot`) MUST return B — the tag selected
        //    by the completed check — NOT stale preflight A and NOT post-check drifted C.
        let start_hex = holder
            .with_env(&env)
            .with_checked_snapshot()
            .dep_probe_identity_hex(&cx)
            .expect("start snapshot must return B");
        assert_eq!(start_hex, hex_b, "start snapshot must return phase-planned tag B, not stale preflight A or drifted C");

        // 5. Clearing the published snapshot drops B so a subsequent fallback sees live C.
        holder.clear_checked_dep_probe_hex();
        let after_clear = holder
            .with_env(&env)
            .with_checked_snapshot()
            .dep_probe_identity_hex(&cx)
            .expect("cleared snapshot falls back to live");
        assert_eq!(after_clear, hex_c);
    }

    fn checked_hex_slot_schedule(tape: &Tape, plant: super::CheckedHexPlant) -> Result<(), Broke> {
        let slot = super::CheckedHexSlot::new_with_plant(plant);
        let steps = *tape.one_of(&[8usize, 16, 24, 32], "seqlock steps");
        let palette = [
            crate::native_module_compile::Hex64::from_bytes([0x11; 32]),
            crate::native_module_compile::Hex64::from_bytes([0x22; 32]),
            crate::native_module_compile::Hex64::from_bytes([0x33; 32]),
            crate::native_module_compile::Hex64::from_bytes([0x44; 32]),
        ];
        let mut expected: Option<crate::native_module_compile::Hex64> = None;
        for _ in 0..steps {
            let op = *tape.one_of(&[0u8, 1, 2, 3], "seqlock op");
            match op {
                0 => {
                    // Interleaved publish with a concurrent mid-write reader probe after words[0..2]
                    // have been overwritten while words[2..4] still hold the previous digest!
                    let next = *tape.one_of(&palette, "next hex");
                    let mut mid_err: Option<Broke> = None;
                    let prev = expected;
                    slot.publish_with_hook(next, || match slot.try_load_once() {
                        Err(()) => {}
                        Ok(observed) => {
                            // A concurrent read mid-write must NEVER observe a torn combination of
                            // old and new words (nor an unverified in-flight write).
                            let valid = observed == prev || observed == Some(next);
                            if !valid || (prev.is_some() && prev != Some(next)) {
                                let frame = bstd::mem::Frame::new(bstd::mem::Tag::Other).expect("frame");
                                mid_err = Some(Broke::Oracle(blaze_own::text::format(
                                    &frame,
                                    core::format_args!(
                                        "mid-write seqlock read returned {:?} while transitioning {:?} -> {:?}",
                                        observed.as_ref().map(|h| h.as_str()),
                                        prev.as_ref().map(|h| h.as_str()),
                                        next.as_str(),
                                    ),
                                ).as_str().into()));
                            }
                        }
                    });
                    if let Some(err) = mid_err {
                        return Err(err);
                    }
                    expected = Some(next);
                }
                1 => {
                    slot.clear();
                    expected = None;
                }
                2 => {
                    let got = slot.load();
                    if got != expected {
                        let frame = bstd::mem::Frame::new(bstd::mem::Tag::Other).expect("frame");
                        return Err(Broke::Oracle(blaze_own::text::format(
                            &frame,
                            core::format_args!(
                                "load() returned {:?}, expected {:?}",
                                got.as_ref().map(|h| h.as_str()),
                                expected.as_ref().map(|h| h.as_str()),
                            ),
                        ).as_str().into()));
                    }
                }
                _ => {
                    let got = slot
                        .try_load_once()
                        .map_err(|()| Broke::Oracle("quiescent try_load_once unexpectedly retried".into()))?;
                    if got != expected {
                        let frame = bstd::mem::Frame::new(bstd::mem::Tag::Other).expect("frame");
                        return Err(Broke::Oracle(blaze_own::text::format(
                            &frame,
                            core::format_args!(
                                "quiescent try_load_once returned {:?}, expected {:?}",
                                got.as_ref().map(|h| h.as_str()),
                                expected.as_ref().map(|h| h.as_str()),
                            ),
                        ).as_str().into()));
                    }
                }
            }
        }
        Ok(())
    }

    #[test]
    fn checked_hex_slot_dst_never_returns_torn_reads_and_catches_planted_race() {
        sim_check(Config::cases(500), |tape| {
            checked_hex_slot_schedule(tape, super::CheckedHexPlant::None)
        });
        control(
            Config::cases(500),
            super::CheckedHexPlant::None,
            super::CheckedHexPlant::SkipSeqCheck,
            "mid-write",
            checked_hex_slot_schedule,
        );
    }

    #[test]
    fn pinned_standing_propagates_missing_and_malformed_macro_module_records() -> Result<(), crate::CliError> {
        use blaze_drive::{Key, Kind, Name, Tool};
        use blaze_engine::{Cause, Gen, Phase, Row, Stage, Tools, pages};

        let io = Io::simulated(SimWorld::new(77, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("root sim cx");
        let fs = io.need_fs().expect("sim fs");
        let clock = io.need_clock().expect("sim clock");
        let err = io.need_err().expect("sim err");
        let home = crate::store::Home::of(&cx, &fs, Some(crate::store::HomeRoot::UserHome("/h"))).expect("home");
        let heap = blaze_own::testing::heap();
        let alloc = heap.shared();
        let frame = cx.frame();
        let erased = blaze_own::Erased::new(frame);
        let lent = home
            .open_store(&blaze_cas::plain::Settings::default(), crate::store::Facts { boot: Some(1), nonce: 77 }, heap.alloc())
            .expect("open store");
        let mut store = crate::store::CommandStore::new(&cx, &lent, false, 0, None, clock, &err, erased.handle())
            .expect("command store");
        let tools = Tools([Tool(ContentId([0x44; 32])); blaze_drive::key::KINDS]);

        let build_pinned = |store: &mut crate::store::CommandStore<'_, '_, _, _>,
                            pm_name: Name,
                            rec_key: Option<Key>| {
            let pm_src = ContentId([0x55; 32]);
            let mut kept = pages::Kept::new_in(alloc);
            kept.answer.serial = Gen(1);
            kept.answer.by_file.entry(pm_name).or_insert_with(|| blaze_own::Vec::new_in(alloc)).push(pm_name);
            kept.answer.rows.insert(
                pm_name,
                Row {
                    key: tools.key(pm_name, &pm_src),
                    phase: Phase::new(Stage::Scripts, 0),
                    file: pm_name,
                    source: pm_src,
                    out: ContentId([0x88; 32]),
                    serial: Gen(1),
                    defines: blaze_own::Vec::new_in(alloc),
                    reads: blaze_own::Vec::new_in(alloc),
                    by_cell: blaze_own::Vec::new_in(alloc),
                    findings: 0,
                    inline: false,
                    failed: false,
                },
            );
            kept.causes.insert(pm_name, (Gen(1), Cause::New));
            if let Some(k) = rec_key {
                kept.records.insert(pm_name, k);
            }
            let enc = crate::tests::try_encode_fixture(&kept, alloc).expect("encode pinned probe record");
            for (k, b) in enc.puts.iter() {
                crate::store::Store::put(store, &cx, *k, b).expect("put page");
            }
            let root = crate::engine_answer::open_root(&cx, store, enc.root, alloc)
                .expect("open root io")
                .expect("valid root");
            (enc.root.0, root)
        };

        let pm_name = Name::new(Kind::MacroModule, crate::macros::subject_of("sqlx-macros", "0.9.0"));

        // 1. Missing CAS record -> MUST return Err(PinnedProbe) instead of silently Ok(None).
        let missing_key = Key(ContentId([0xde; 32]));
        let (cert_missing, root_missing) = build_pinned(&mut store, pm_name, Some(missing_key));
        let snap1 = store.snapshot_in(alloc).expect("snap1");
        let headers = pages::Headers::Absent { since: Gen(0) };
        let stored1 = crate::engine_answer::Stored::new(&root_missing, &snap1, &headers, pages::Check::Store, alloc);
        let res_missing = crate::engine_check::seed_pinned_dep_probes(
            &cx,
            &mut store,
            &stored1,
            &root_missing,
            cert_missing,
            "/missing-pinned",
            crate::engine_check::CheckScope::Whole,
            &SharedCommandProbes::new(),
            frame,
        );
        // Matched by variant: the error is consumed, and any other answer fails by name.
        match bstd::test::expect_err(res_missing) {
            crate::CliError::EngineCheck(crate::engine_check::EngineCheckError::PinnedProbe {
                why: crate::engine_check::PinnedProbeWhy::RecordMissing,
                ..
            }) => {}
            other => panic!("missing pinned MacroModule record must return Err(PinnedProbe RecordMissing) instead of falling back to live probes, got {other:?}"),
        }

        // 2. Corrupt/malformed CAS record bytes -> MUST return Err(PinnedProbe).
        let corrupt_bytes = b"not a valid blaze_drive record";
        let corrupt_key = blaze_drive::key::content_key(corrupt_bytes);
        crate::store::Store::put(&mut store, &cx, corrupt_key, corrupt_bytes).expect("put corrupt");
        let (cert_corrupt, root_corrupt) = build_pinned(&mut store, pm_name, Some(corrupt_key));
        let snap2 = store.snapshot_in(alloc).expect("snap2");
        let stored2 = crate::engine_answer::Stored::new(&root_corrupt, &snap2, &headers, pages::Check::Store, alloc);
        let res_corrupt = crate::engine_check::seed_pinned_dep_probes(
            &cx,
            &mut store,
            &stored2,
            &root_corrupt,
            cert_corrupt,
            "/corrupt-pinned",
            crate::engine_check::CheckScope::Whole,
            &SharedCommandProbes::new(),
            frame,
        );
        match bstd::test::expect_err(res_corrupt) {
            crate::CliError::EngineCheck(crate::engine_check::EngineCheckError::PinnedProbe {
                why: crate::engine_check::PinnedProbeWhy::RecordMalformed,
                ..
            }) => {}
            other => panic!("malformed pinned MacroModule record must return Err(PinnedProbe RecordMalformed), got {other:?}"),
        }

        // 3. Non-empty malformed probe payload -> MUST return Err(PinnedProbe).
        let bad_payload_record = blaze_drive::record::write_plain(
            pm_name,
            ContentId([0x55; 32]),
            ContentId([0x88; 32]),
            &[],
            b"not-64-hex-bytes",
            erased.handle(),
        );
        let bad_payload_bytes = bad_payload_record.try_as_slice().map_err(crate::CliError::RecordEncode)?;
        let bad_payload_key = blaze_drive::key::content_key(bad_payload_bytes);
        crate::store::Store::put(&mut store, &cx, bad_payload_key, bad_payload_bytes)?;
        let (cert_bad, root_bad) = build_pinned(&mut store, pm_name, Some(bad_payload_key));
        let snap3 = store.snapshot_in(alloc).expect("snap3");
        let stored3 = crate::engine_answer::Stored::new(&root_bad, &snap3, &headers, pages::Check::Store, alloc);
        let res_bad = crate::engine_check::seed_pinned_dep_probes(
            &cx,
            &mut store,
            &stored3,
            &root_bad,
            cert_bad,
            "/bad-payload-pinned",
            crate::engine_check::CheckScope::Whole,
            &SharedCommandProbes::new(),
            frame,
        );
        match bstd::test::expect_err(res_bad) {
            crate::CliError::EngineCheck(crate::engine_check::EngineCheckError::PinnedProbe {
                why: crate::engine_check::PinnedProbeWhy::PayloadMalformed,
                ..
            }) => {}
            other => panic!("non-empty malformed probe payload must return Err(PinnedProbe PayloadMalformed), got {other:?}"),
        }

        // 4. Legitimate empty payload (probe-free MacroModule) -> Ok(None).
        let empty_payload_record = blaze_drive::record::write_plain(
            pm_name,
            ContentId([0x55; 32]),
            ContentId([0x88; 32]),
            &[],
            &[],
            erased.handle(),
        );
        let empty_payload_bytes = empty_payload_record.try_as_slice().map_err(crate::CliError::RecordEncode)?;
        let empty_payload_key = blaze_drive::key::content_key(empty_payload_bytes);
        crate::store::Store::put(&mut store, &cx, empty_payload_key, empty_payload_bytes)?;
        let (cert_empty, root_empty) = build_pinned(&mut store, pm_name, Some(empty_payload_key));
        let snap4 = store.snapshot_in(alloc).expect("snap4");
        let stored4 = crate::engine_answer::Stored::new(&root_empty, &snap4, &headers, pages::Check::Store, alloc);
        let res_empty = crate::engine_check::seed_pinned_dep_probes(
            &cx,
            &mut store,
            &stored4,
            &root_empty,
            cert_empty,
            "/empty-payload-pinned",
            crate::engine_check::CheckScope::Whole,
            &SharedCommandProbes::new(),
            frame,
        )
        .expect("empty payload on non-probe MacroModule is valid");
        assert_eq!(res_empty, None);
        Ok(())
    }

    #[test]
    fn script_job_binds_deps_digest_to_planned_module_probe_tag_under_live_drift() {
        use blaze_proc_macro::probe_clang::{CProbeStore, CScriptProbes, MemCProbeStore};

        let io = Io::simulated(SimWorld::new(80, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("root sim cx");
        let env = sim_env(&io);
        let shared = env.heap.shared();
        let frame = cx.frame();
        let erased = blaze_own::Erased::new(frame);
        let a = erased.handle();

        // Build a minimal 3-unit graph:
        // 0: dep_bs (BuildScript), 1: dep_lib (Lib with build_script=0), 2: app_bs (BuildScript depending on dep_lib).
        let make_u = |pkg: u32, name: &str, kind: blaze_unit_graph::UnitKind<'static>, bs: Option<u32>, dep: Option<(&str, u32)>| {
            let mut deps = blaze_unit_graph::scratch(a);
            if let Some((dn, du)) = dep {
                deps.push(blaze_unit_graph::UnitDep {
                    name: blaze_own::String::from_str_in(dn, a),
                    unit: blaze_unit_graph::UnitId(du),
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
                deps,
                build_script: bs.map(blaze_unit_graph::UnitId),
                links: None,
            }
        };
        let mut units = blaze_unit_graph::scratch(a);
        units.push(make_u(0, "dep_bs", blaze_unit_graph::UnitKind::BuildScript, None, None));
        units.push(make_u(0, "dep_lib", blaze_unit_graph::UnitKind::Lib, Some(0), None));
        units.push(make_u(1, "app_bs", blaze_unit_graph::UnitKind::BuildScript, None, Some(("dep_lib", 1))));
        let graph = blaze_unit_graph::UnitGraph {
            resolver: blaze_unit_graph::Resolver::V3,
            units,
            meta: blaze_unit_graph::scratch(a),
            left_out: blaze_unit_graph::scratch(a),
        };

        let state = blaze_own::Arc::new_in(core::sync::atomic::AtomicU8::new(0xaa), shared);
        let holder = SharedCommandProbes::new();
        let probes = holder.with_env(&env);
        let _ = probes
            .c_probes_with(&cx, |_| {
                let answerer: blaze_own::Arc<dyn ProbeAnswerer + Send + Sync, SharedAlloc<'static>> =
                    blaze_own::Arc::new_in(MutableAnswerer(blaze_own::Share::share(&state)), shared);
                let records: blaze_own::Arc<dyn CProbeStore, SharedAlloc<'static>> =
                    blaze_own::Arc::new_in(MemCProbeStore::new_in(shared), shared);
                Some(CProbeSetting::Ready(CScriptProbes {
                    answerer,
                    #[cfg(target_os = "linux")]
                    hermetic: None,
                    records,
                    sdk_dir: blaze_own::Arc::from_str_in("", shared),
                    sdk_id: blaze_own::Arc::from_str_in("", shared),
                    sdk_digest: [0; 32],
                    clang_sha256: [0x99; 32],
                }))
            })
            .expect("seed c_probes");
        let _ = probes
            .spawn_setting_with(&cx, |_| {
                Ok(SpawnSetting::facts_only(FactPins {
                    clang_version_text: "clang version 23.0.0".into(),
                    macos_product_version: Default::default(),
                    macos_build_version: Default::default(),
                }))
            })
            .expect("seed spawn");

        // Wave-0 planning froze probe tag A for `mod_subj`.
        let hex_a = probes.dep_probe_identity_hex(&cx).expect("hex A");
        let mod_subj = ContentId([0x77; 32]);
        let planned = [(mod_subj, crate::engine_scripts::PlannedProbe::Digest(hex_a))];

        // Before wave-1 `scripts::job` runs, live answerer drifts to B!
        state.store(0xbb, Ordering::SeqCst);
        let hex_b = probes.dep_probe_identity_hex(&cx).expect("hex B");
        assert_ne!(hex_a, hex_b);

        // `fold_script_dep_probes` MUST bind strictly to planned tag A (never live B!).
        let got = super::fold_script_dep_probes(
            &cx,
            &graph,
            blaze_unit_graph::UnitId(2),
            mod_subj,
            Some(&planned),
            Some("base-deps"),
            probes,
            frame,
        )
        .expect("planned tag must bind cleanly");
        let expected_a = crate::native_module_compile::fold_dep_probes_opt(Some("base-deps"), hex_a.as_str(), frame);
        let drifted_b = crate::native_module_compile::fold_dep_probes_opt(Some("base-deps"), hex_b.as_str(), frame);
        assert_eq!(got, Some(expected_a), "Script job deps_digest must stay bound to planned module tag A");
        assert_ne!(got, Some(drifted_b));

        // Contrast: if `planned` does NOT include `mod_subj` for a dep-script-using unit, refuse PlannedDrift.
        let drift_err = super::fold_script_dep_probes(
            &cx,
            &graph,
            blaze_unit_graph::UnitId(2),
            mod_subj,
            Some(&[]),
            Some("base-deps"),
            probes,
            frame,
        )
        .expect_err("unplanned dep-script unit must refuse PlannedDrift");
        assert_eq!(drift_err.kind, ProbeErrorKind::PlannedDrift);
    }

    #[test]
    fn whole_certificate_fallback_resets_and_publishes_whole_probe_snapshot() {
        let io = Io::simulated(SimWorld::new(81, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("root sim cx");
        let env = sim_env(&io);

        let hex_scoped_stale = crate::native_module_compile::Hex64::from_bytes([0xa1; 32]);
        let hex_whole_fresh = crate::native_module_compile::Hex64::from_bytes([0xb2; 32]);
        let holder = SharedCommandProbes::new();
        let cert_cell: core::cell::Cell<Option<crate::native_module_compile::Hex64>> = core::cell::Cell::new(None);

        // 1. Stale scoped sweep observed `hex_scoped_stale`, then missed.
        cert_cell.set(Some(hex_scoped_stale));
        // 2. Own-whole fallback resets `cert_cell` before its sweep and validates `hex_whole_fresh`.
        cert_cell.set(None);
        cert_cell.set(Some(hex_whole_fresh));
        crate::engine_check::apply_cert_dep_probe_snapshot(&holder, cert_cell.get());
        let start_hex = holder
            .with_env(&env)
            .with_checked_snapshot()
            .dep_probe_identity_hex(&cx)
            .expect("whole fallback snapshot");
        assert_eq!(start_hex, hex_whole_fresh, "own-whole certificate fallback must publish whole cert tag");

        // 3. If the own-whole certificate has NO `DepProbes` leaf, reset + apply clears any prior tag.
        cert_cell.set(None);
        crate::engine_check::apply_cert_dep_probe_snapshot(&holder, cert_cell.get());
        assert_eq!(holder.checked_dep_probe_hex.load(), None);
    }
}
