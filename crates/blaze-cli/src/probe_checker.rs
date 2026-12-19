//! Blaze front-end [`ProbeChecker`] for `autocfg` and `build.rs` try-compile probes (Issue #2909;
//! Rule 1: ZERO `rustc`, Rule 21: deterministic CAS-keyed records under `<store>/probes/`,
//! Rule 3: never silently swallow internal checker errors).
//!
//! Checks each probe snippet as a synthetic 1-file crate (crate 0) against the pinned toolchain
//! shelf's pre-resolved `core`/`alloc`/`std`/`proc_macro` sysroot (`native_sysroot.rs`):
//! 1. Syntax parse (`parser::TopEntryPoint::SourceFile`) under the probe's requested edition.
//! 2. Crate-level inner attribute checks (`#![feature(...)]` against `blaze-surface` language
//!    features + lazily scanned toolchain `lib_features`, `RUSTC_BOOTSTRAP=-1` gating, `#![no_std]`,
//!    `#![no_core]`, `#![no_main]`, `#![crate_name = "..."]`).
//! 3. Name & macro resolution (`blaze_scope::crate_scope::resolve_kept` reusing
//!    [`crate::native_sysroot::ResolvedHostSysrootKept`]).
//! 4. Item head checking (`ProjectWorld::want_digest` + `want_type_misses`) for every item in
//!    crate 0 (`type`, `trait`, `struct`, `enum`, `union`, `impl`, `fn`, `const`, `static`), plus
//!    `#[stable]`/`#[unstable]` stability gating on resolved sysroot items.
//! 5. Body type & borrow checking (`ProjectWorld::each_body` + `check_borrows`).

use core::cell::RefCell;
use core::time::Duration;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use blaze_build_script::guarded::{GuardedString, GuardedVec};
use blaze_build_script::probe_check::{
    Cause, CheckerId, Checked, CompileProbe, CrateName, Edition as ProbeEdition, PrintKind, PrintProbe,
    ProbeAnswer, ProbeChecker, Question, checker_id,
};
use blaze_core::lock::Lock as BlazeLock;
use blaze_fetch::{FileBytes, PackView};
use blaze_id::{CrateItemKey, ItemKey as LibKey};
use blaze_ids::{ContentId, Hasher, producer::Producers};
use blaze_ladder::crates::DirShelf;
use blaze_ladder::front2::body_host::BodySources;
use blaze_ladder::front2::by_origin;
use blaze_ladder::front2::check::CheckFail;
use blaze_ladder::front2::heads::{HeadError, Want};
use blaze_ladder::front2::keys::{MemberKind, Origin, checker_of, member_key_of};
use blaze_ladder::front2::project::head_digest::HeadDigestError;
use blaze_ladder::front2::project::{ProjectWorld, Refused as BodyRefused};
use blaze_ladder::front2::reads::FactKind;
use blaze_ladder::front2::source::{Load, LoadedExpansion, Log, NamesSource, Records};
use blaze_ladder::front2::types::Why as TypeWhy;
use blaze_mem::{Frame, Tag};
use blaze_own::{Alloc, Arc as OwnArc, Bump, Erased, Heap, SharedAlloc, String as OwnString, Vec as OwnVec};
use blaze_proc_macro::record::DirStore;
use blaze_proc_macro::script_probes::{ProbeStore, ScriptProbes};
use blaze_scope::crate_env::{BinNames, CrateEnv, EnvFacts, SeenRoot};
use blaze_scope::crate_scope::{Ready, Solved, resolve_kept};
use blaze_scope::graph::{CrateId, Sysroot};
use blaze_scope::items_record;
use blaze_scope::lib_features::{LibFeatures, LibFeaturesOpts};
use blaze_scope::names_record;
use blaze_scope::resolve::{CrateInput, SourceTexts, aligned};
use blaze_scope::task::{Cfg, Serial};
use blaze_surface::lang_features::{self, Lang};
use blaze_surface::{Edition as SurfaceEdition, ItemKind, Namespace, RefusedWhy, ScopeError};
use blaze_toolchain::{ToolchainId, ToolchainView};
use blaze_unit_graph::{UnitKind, implicit};
use bstd::clock::Clock;
use bstd::cx::{Cx, CxSpawn};
use bstd::fs::Fs;

const PROBE_FRONT_DOMAIN: &str = "blaze-cli probe checker front end 1";
const PROBE_TARGETS_DOMAIN: &str = "blaze-cli probe checker targets 1";
const PROBE_CRATE_KEY_DOMAIN: &str = "blaze-cli probe crate key 1";

const PROBE_ROOT_PATH: &str = "/virtual/probe/src/lib.rs";
const PROBE_FOLDER: &str = "/virtual/probe/";

/// Virtual reservation for per-probe scope & type-check scratch frames (unmapped on drop).
const PROBE_FRAME_RESERVE: usize = 1 << 30;
/// Bounded wall-clock budget for cold sysroot opening inside `BlazeProbeChecker` (Rule 18).
const PROBE_SYSROOT_BUDGET: Duration = Duration::from_secs(90);

/// Opens the command's front-end `rustc` probe checker and its CAS `<store>/probes/` record store.
pub(crate) fn open_command_rustc_probes(
    cx: &Cx,
    fs: &Fs,
    clock: &Clock,
    home_root: crate::store::HomeRoot<'_>,
    tc_id: ToolchainId,
    producers: &Producers,
    heap: &'static Heap,
) -> Result<ScriptProbes, std::string::String> {
    let blaze_dir = home_root
        .open_dir(cx, fs)
        .map_err(|e| std::format!("probe store home capability under `{}`: {e}", home_root.anchor_for_fs()))?;
    let io = blaze_dir.world();
    let records: Arc<dyn ProbeStore + Send + Sync> =
        Arc::new(DirStore::probes(io.spawner(), io.boot().ok(), &blaze_dir));
    let store = home_root.store_dir();
    let checker: Arc<dyn ProbeChecker + Send + Sync> = Arc::new(BlazeProbeChecker::new(
        store,
        tc_id,
        producers.clone(),
        cx.spawner(),
        clock.clone(),
        heap,
    ));
    Ok(ScriptProbes { checker, records })
}

/// Blaze front-end implementation of [`ProbeChecker`] (ZERO `rustc`).
pub(crate) struct BlazeProbeChecker {
    store: PathBuf,
    tc_id: ToolchainId,
    producers: Producers,
    spawner: CxSpawn,
    clock: Clock,
    heap: &'static Heap,
    id: CheckerId,
    sysroots: BlazeLock<BTreeMap<std::string::String, OwnArc<crate::native_sysroot::ResolvedHostSysroot, SharedAlloc<'static>>>>,
    lib_features: BlazeLock<BTreeMap<std::string::String, Arc<[std::string::String]>>>,
}

const _: fn() = || {
    fn assert_send_sync<T: Send + Sync>() {}
    assert_send_sync::<BlazeProbeChecker>();
};

struct PackOnlyTexts<'a> {
    crates: &'a [blaze_world::ToolchainCrate<'a>],
    packs: &'a [PackView<'a>],
    frame: &'a Frame,
}
impl<'a> SourceTexts<'a> for PackOnlyTexts<'a> {
    fn read(&self, krate: usize, path: &str) -> Option<&'a str> {
        let u = self.crates.get(krate)?;
        let rel = path.strip_prefix(u.shown_from)?;
        let pack = self.packs.get(krate)?;
        let entry = pack.find_entry(rel)?;
        let bytes: &'a [u8] = match entry.read_in(self.frame).ok()? {
            FileBytes::Borrowed(b) => b,
            FileBytes::Owned(b) => self.frame.alloc_slice_copy(b.as_slice()),
        };
        core::str::from_utf8(bytes).ok()
    }
    fn read_data(&self, _krate: usize, _from: &str, _path: &str) -> Option<&'a [u8]> {
        None
    }
    fn crate_env(&self, _krate: usize) -> Option<&CrateEnv<'a>> {
        None
    }
}

impl BlazeProbeChecker {
    pub(crate) fn new(
        store: PathBuf,
        tc_id: ToolchainId,
        producers: Producers,
        spawner: CxSpawn,
        clock: Clock,
        heap: &'static Heap,
    ) -> Self {
        let id = make_checker_id(&producers, tc_id);
        Self {
            store,
            tc_id,
            producers,
            spawner,
            clock,
            heap,
            id,
            sysroots: BlazeLock::new("probe_checker.sysroots", BTreeMap::new()),
            lib_features: BlazeLock::new("probe_checker.lib_features", BTreeMap::new()),
        }
    }

    fn load_sysroot(
        &self,
        target: &str,
        tc: &blaze_world::Toolchain<'_, blaze_ladder::crates::ShelfFile>,
    ) -> Result<OwnArc<crate::native_sysroot::ResolvedHostSysroot, SharedAlloc<'static>>, std::string::String> {
        {
            let guard = self.sysroots.lock();
            if let Some(hit) = guard.get(target) {
                return Ok(OwnArc::clone(hit));
            }
        }
        let cx = self
            .spawner
            .cx(PROBE_SYSROOT_BUDGET, bstd::mem::TASK_FRAME)
            .map_err(|e| std::format!("opening probe sysroot context: {e:?}"))?;
        let resolved = crate::native_sysroot::resolve_or_load_host_sysroot(
            &cx,
            &self.clock,
            &self.store,
            target,
            self.tc_id,
            false,
            tc,
            &self.producers,
            None,
            self.heap,
        )?;
        let mut guard = self.sysroots.lock();
        let entry = guard
            .entry(target.to_owned())
            .or_insert_with(|| OwnArc::clone(&resolved));
        Ok(OwnArc::clone(entry))
    }

    fn load_lib_features(
        &self,
        target: &str,
        tc: &blaze_world::Toolchain<'_, blaze_ladder::crates::ShelfFile>,
        tc_packs: &[PackView<'_>],
    ) -> Result<Arc<[std::string::String]>, std::string::String> {
        {
            let guard = self.lib_features.lock();
            if let Some(hit) = guard.get(target) {
                return Ok(Arc::clone(hit));
            }
        }
        let frame = Frame::with_reserve(256 << 20, Tag::Other)
            .map_err(|e| std::format!("reserve lib_features frame: {e:?}"))?;
        let erased = Erased::new(&frame);
        let alloc = erased.handle();

        let tc_crates = tc.crates();
        let texts = PackOnlyTexts { crates: tc_crates, packs: tc_packs, frame: &frame };
        let mut scanner = LibFeatures::new(LibFeaturesOpts { alloc });
        for (idx, u) in tc_crates.iter().enumerate() {
            // Only `#![feature(staged_api)]` sysroot crates declare library stability features
            // (matches `native_module_compile::scan_host_feature_rows` and `rustc`'s `lib_features`).
            let staged = texts
                .read(idx, u.root)
                .map_or(false, |text| text.contains("staged_api"));
            if !staged {
                continue;
            }
            let atoms = with alloc = alloc {
                let mut atoms = crate::guarded::Scratch::with_capacity(u.cfg.len() + u.features.len());
                atoms.extend_from_slice(u.cfg);
                for &f in u.features {
                    atoms.push(("feature", Some(f)));
                }
                atoms
            };
            let cfg = Cfg::from_atoms(atoms.as_slice(), alloc);
            if let Err(err) = scanner.scan(&texts, idx, u.root, &cfg) {
                return Err(std::format!("scanning library features of `{}` for `{target}`: {err}", u.name));
            }
        }
        let listed = scanner.listed(alloc);
        let mut names: std::vec::Vec<std::string::String> =
            std::vec::Vec::with_capacity(listed.declared.len() + listed.mentioned.len());
        for &f in listed.declared.iter() {
            names.push(f.to_owned());
        }
        for &f in listed.mentioned.iter() {
            names.push(f.to_owned());
        }
        names.sort_unstable();
        names.dedup();
        let arc: Arc<[std::string::String]> = Arc::from(names);
        let mut guard = self.lib_features.lock();
        let entry = guard.entry(target.to_owned()).or_insert_with(|| Arc::clone(&arc));
        Ok(Arc::clone(entry))
    }

    fn check_print<'a>(&self, p: &PrintProbe<'_>, alloc: Alloc<'a>) -> ProbeAnswer<'a> {
        if let PrintKind::Other("target-features") = p.what {
            return match (with alloc = alloc { blaze_build_script::probe::target_features(p.target) }) {
                Some(text) => ProbeAnswer::Printed(text),
                None => ProbeAnswer::Unknown(Cause::Target),
            };
        }
        let shelf_path = self.store.join(blaze_paths::home::names::TOOLCHAIN);
        let mut shelf = DirShelf::new(shelf_path.to_string_lossy().into_owned());
        let Ok(manifest_file) = blaze_toolchain::shelf::open_manifest(&mut shelf, self.tc_id) else {
            return ProbeAnswer::Unknown(Cause::Sysroot { krate: GuardedString::from_str_in("manifest", alloc) });
        };
        let Ok(tc_view) = ToolchainView::open(manifest_file.as_ref(), self.tc_id) else {
            return ProbeAnswer::Unknown(Cause::Sysroot { krate: GuardedString::from_str_in("manifest", alloc) });
        };
        match p.what {
            PrintKind::Cfg => {
                let Some(iter) = blaze_toolchain::target_cfg(&tc_view, p.target) else {
                    return ProbeAnswer::Unknown(Cause::Target);
                };
                let mut rows: std::vec::Vec<(&str, Option<&str>)> = iter.collect();
                rows.sort_unstable();
                rows.dedup();
                let mut out = GuardedString::new_in(alloc);
                for (name, val) in rows {
                    out.push_str(name);
                    if let Some(value) = val {
                        out.push_str("=\"");
                        out.push_str(value);
                        out.push('"');
                    }
                    out.push('\n');
                }
                ProbeAnswer::Printed(out)
            }
            PrintKind::Other(_) => ProbeAnswer::Unknown(Cause::Print),
        }
    }

    fn check_compile<'a>(&self, c: &CompileProbe<'_, '_>, alloc: Alloc<'a>) -> ProbeAnswer<'a> {
        let rejected = |msg: &str| checked(1, Some(msg), &[], alloc);
        let incomplete = |item: &str, why: &str| {
            ProbeAnswer::Unknown(Cause::Incomplete {
                item: GuardedString::from_str_in(item, alloc),
                why: GuardedString::from_str_in(why, alloc),
            })
        };

        // 1. UTF-8 and syntax parse under the probe's requested edition.
        let Ok(source) = core::str::from_utf8(c.source) else {
            return rejected("error: probe source is not valid UTF-8");
        };
        let (parser_ed, surface_ed, pkg_ed_str) = match c.edition {
            ProbeEdition::E2015 => (parser::Edition::Edition2015, SurfaceEdition::E2015, "2015"),
            ProbeEdition::E2018 => (parser::Edition::Edition2018, SurfaceEdition::E2018, "2018"),
            ProbeEdition::E2021 => (parser::Edition::Edition2021, SurfaceEdition::E2021, "2021"),
            ProbeEdition::E2024 => (parser::Edition::Edition2024, SurfaceEdition::E2024, "2024"),
        };
        if let Some(parse_err) = check_syntax(source, parser_ed) {
            return rejected(&parse_err);
        }

        // 2. Scan crate-level inner attributes (`#![feature]`, `#![no_std]`, `#![no_core]`,
        //    `#![no_main]`, `#![crate_name]`).
        let crate_attrs = scan_crate_inner_attrs(source, parser_ed);
        if c.bootstrap == Some("-1") && !crate_attrs.features.is_empty() {
            return rejected("error[E0554]: `#![feature]` may not be used on the stable release channel");
        }
        if let (Some(attr_name), CrateName::Keyed(given)) = (crate_attrs.crate_name.as_deref(), c.crate_name) {
            if attr_name != given {
                let msg = std::format!("error: crate name `{attr_name}` does not match `--crate-name {given}`");
                return rejected(&msg);
            }
        }

        // 3. Open pinned toolchain for `c.target` and load/reuse its cached sysroot records.
        let tc_frame = match Frame::with_reserve(256 << 20, Tag::Other) {
            Ok(f) => f,
            Err(e) => return incomplete("probe", &std::format!("reserve toolchain frame: {e:?}")),
        };
        let tc_erased = Erased::new(&tc_frame);
        let tc_bump = tc_erased.bump();
        let target_in_tc = tc_bump.alloc_str(c.target);
        let tc = match crate::native_sysroot::open_host_toolchain(
            &self.store,
            self.tc_id,
            target_in_tc,
            false,
            tc_bump,
        ) {
            Ok(tc) => tc,
            Err(err) => {
                if err.contains("no target") || err.contains("has no cfg") || err.contains("unknown target") {
                    return ProbeAnswer::Unknown(Cause::Target);
                }
                return ProbeAnswer::Unknown(Cause::Sysroot { krate: GuardedString::from_str_in(c.target, alloc) });
            }
        };

        if !crate_attrs.no_core && tc.core().is_none() {
            return rejected("error[E0463]: can't find crate for `core`");
        }
        if !crate_attrs.no_std && !crate_attrs.no_core && tc.std().is_none() {
            return rejected("error[E0463]: can't find crate for `std`");
        }

        let tc_crates = tc.crates();
        let mut tc_packs = GuardedVec::with_capacity_in(tc_crates.len(), tc_erased.handle());
        for u in tc_crates.iter() {
            let bytes = tc.pack(u);
            match PackView::open_verified(bytes) {
                Ok(view) => tc_packs.push(view),
                Err(_) => {
                    return ProbeAnswer::Unknown(Cause::Sysroot {
                        krate: GuardedString::from_str_in(u.name, alloc),
                    });
                }
            }
        }

        // Validate `#![feature(...)]` names against pinned language + library features.
        if !crate_attrs.features.is_empty() {
            let mut need_lib_scan = false;
            for feat in &crate_attrs.features {
                match lang_features::lang(feat.as_str()) {
                    Some(Lang::Removed) => {
                        let msg = std::format!("error[E0557]: feature has been removed: `{feat}`");
                        return rejected(&msg);
                    }
                    None => need_lib_scan = true,
                    Some(Lang::Accepted | Lang::Unstable) => {}
                }
            }
            if need_lib_scan {
                let lib_feats = match self.load_lib_features(c.target, &tc, tc_packs.as_slice()) {
                    Ok(feats) => feats,
                    Err(why) => return incomplete("lib_features", &why),
                };
                for feat in &crate_attrs.features {
                    if lang_features::lang(feat.as_str()).is_none()
                        && lib_feats.binary_search(feat).is_err()
                    {
                        let msg = std::format!("error[E0635]: unknown feature `{feat}`");
                        return rejected(&msg);
                    }
                }
            }
        }

        let resolved_sysroot = match self.load_sysroot(c.target, &tc) {
            Ok(sr) => sr,
            Err(why) => return incomplete("sysroot", &why),
        };

        // 4. Assemble synthetic probe crate (index 0) + toolchain sysroot crates (index 1..).
        let check_frame = match Frame::with_reserve(PROBE_FRAME_RESERVE, Tag::Other) {
            Ok(f) => f,
            Err(e) => return incomplete("probe", &std::format!("reserve check frame: {e:?}")),
        };
        let check_erased = Erased::new(&check_frame);
        let check_bump = check_erased.bump();
        let check_alloc = check_erased.handle();

        let pkg_edition = match edition::PackageEdition::of_manifest(pkg_ed_str) {
            Ok(ed) => ed,
            Err(_) => return incomplete("probe", "failed to resolve package edition"),
        };
        let is_bin = c.line.crate_types.is_empty()
            || (c.line.crate_types.len() == 1 && c.line.crate_types[0] == "bin");
        let probe_name: &str = check_bump.alloc_str(c.crate_name.name());
        let unit_kind = if is_bin {
            UnitKind::Bin(OwnString::from_str_in(probe_name, check_alloc))
        } else {
            UnitKind::Lib
        };

        let probe_cfg = build_probe_cfg(resolved_sysroot.target_cfg(), c, check_bump);
        let probe_key = probe_crate_key(c, probe_cfg);

        let tc_base = 1usize;
        let total_crates = tc_base + tc_crates.len();
        let mut crates = GuardedVec::with_capacity_in(total_crates, check_erased.handle());
        crates.push(CrateInput {
            name: probe_name,
            key: probe_key,
            edition: surface_ed,
            implicit: implicit(pkg_edition, &unit_kind),
            root: PROBE_ROOT_PATH,
            shown_from: PROBE_FOLDER,
            features: &[],
            deps: &[],
            cfg: probe_cfg,
            script: None,
        });
        for u in tc_crates.iter() {
            let mut deps: OwnVec<(&str, usize), Bump<'_>> = OwnVec::with_capacity_in(u.deps.len(), check_bump);
            for &(name, dep_idx) in u.deps {
                deps.push((check_bump.alloc_str(name), tc_base + dep_idx));
            }
            let mut cfg_copy: OwnVec<(&str, Option<&str>), Bump<'_>> =
                OwnVec::with_capacity_in(u.cfg.len(), check_bump);
            for &(k, v) in u.cfg {
                cfg_copy.push((check_bump.alloc_str(k), v.map(|val| &*check_bump.alloc_str(val))));
            }
            let mut feats_copy: OwnVec<&str, Bump<'_>> = OwnVec::with_capacity_in(u.features.len(), check_bump);
            for &f in u.features {
                feats_copy.push(check_bump.alloc_str(f));
            }
            crates.push(CrateInput {
                name: check_bump.alloc_str(u.name),
                key: u.key,
                edition: u.edition,
                implicit: u.implicit,
                root: check_bump.alloc_str(u.root),
                shown_from: check_bump.alloc_str(u.shown_from),
                features: feats_copy.into_bump_slice(),
                deps: deps.into_bump_slice(),
                cfg: cfg_copy.into_bump_slice(),
                script: None,
            });
        }

        let role_id = |opt: Option<usize>| opt.and_then(|i| u32::try_from(tc_base + i).ok()).map(CrateId);
        let sysroot = Sysroot {
            core: role_id(tc.core()),
            alloc: role_id(tc.alloc()),
            std: role_id(tc.std()),
            proc_macro: role_id(tc.proc_macro()),
            bstd: None,
        };

        // Track every environment variable read (`env!` / `option_env!`) and any denied file read.
        let env_reads: RefCell<std::vec::Vec<std::string::String>> = RefCell::new(std::vec::Vec::new());
        let file_read_denied: RefCell<Option<std::string::String>> = RefCell::new(None);
        let mut child_env: std::vec::Vec<(&str, Option<&str>)> = std::vec::Vec::with_capacity(c.env.len() + 1);
        for &(k, v) in c.env.iter() {
            child_env.push((k, v));
        }
        if !child_env.iter().any(|(k, _)| *k == "RUSTC_BOOTSTRAP") {
            child_env.push(("RUSTC_BOOTSTRAP", c.bootstrap));
        }

        // 5. Name & macro resolution of crate 0 against the pre-resolved sysroot (`resolve_kept`).
        let scope_frame = match Frame::with_reserve(PROBE_FRAME_RESERVE, Tag::Other) {
            Ok(f) => f,
            Err(e) => return incomplete("probe", &std::format!("reserve scope frame: {e:?}")),
        };
        let scope_erased = Erased::new(&scope_frame);
        let scope_bump = scope_erased.bump();
        let scope_alloc = scope_erased.handle();

        let probe_env = match CrateEnv::of(
            EnvFacts {
                crate_name: probe_name,
                package: None,
                bin: is_bin.then_some(probe_name),
                seen: SeenRoot::Package,
                read_folder: PROBE_FOLDER,
                build_script: false,
                script: None,
                test_or_bench: c.line.test,
                bin_exes: BinNames::NONE,
                meta: None,
            },
            scope_alloc,
        ) {
            Ok(env) => env,
            Err(e) => return incomplete("probe", &std::format!("crate env: {e:?}")),
        };

        let probe_sources = ProbeScopeSources {
            source,
            probe_env,
            tc_crates,
            tc_packs: tc_packs.as_slice(),
            frame: &scope_frame,
            file_read_denied: &file_read_denied,
        };
        let sysroot_kept = crate::native_sysroot::ResolvedHostSysrootKept::new(tc_base, &resolved_sysroot);
        let ready = Ready::serial(Duration::from_secs(30));
        let (solved, _) = match resolve_kept(
            crates.as_slice(),
            sysroot,
            &probe_sources,
            &Serial,
            &ready,
            &sysroot_kept,
            scope_bump,
        ) {
            Ok(ok) => ok,
            Err((at, err)) => {
                if let Some(path) = file_read_denied.borrow().as_deref() {
                    return ProbeAnswer::Unknown(Cause::FileRead {
                        path: GuardedString::from_str_in(path, alloc),
                    });
                }
                let name = crates.get(at).map_or("probe", |cr| cr.name);
                return incomplete(name, &std::format!("scope resolve failed: {err:?}"));
            }
        };

        if let Some(path) = file_read_denied.borrow().as_deref() {
            return ProbeAnswer::Unknown(Cause::FileRead {
                path: GuardedString::from_str_in(path, alloc),
            });
        }

        let Some(Solved::Solved(root_scope)) = solved.first() else {
            return incomplete("probe", "probe crate was not solved");
        };
        let root_names = root_scope.names;

        // Check module scope errors (unresolved imports, macros, extern crates, duplicates, etc.)
        // in deterministic key order, and collect resolved sysroot `use` targets for stability.
        let mut done_keys: std::vec::Vec<LibKey> = root_names.done.keys().copied().collect();
        done_keys.sort_unstable();
        let mut imported_defs: std::vec::Vec<LibKey> = std::vec::Vec::new();
        for mod_key in &done_keys {
            let Some(resolved) = root_names.done.get(mod_key) else { continue };
            let scope = resolved.scope.as_ref();
            for err in scope.errors.iter() {
                match err {
                    ScopeError::Import { path, .. } => {
                        let msg = std::format!("error[E0432]: unresolved import `{}`", format_scope_path(path));
                        return rejected(&msg);
                    }
                    ScopeError::Macro { path, .. } => {
                        let msg = std::format!("error: cannot find macro `{}` in this scope", format_scope_path(path));
                        return rejected(&msg);
                    }
                    ScopeError::ExternCrate { name } => {
                        let msg = std::format!("error[E0463]: can't find crate for `{name}`");
                        return rejected(&msg);
                    }
                    ScopeError::RestrictedNotAncestor { path } => {
                        let msg = std::format!("error[E0742]: visibilities can only be restricted to ancestor modules (`{}`)", format_scope_path(path));
                        return rejected(&msg);
                    }
                    ScopeError::Duplicate { name, .. } => {
                        let msg = std::format!("error[E0428]: the name `{name}` is defined multiple times");
                        return rejected(&msg);
                    }
                    ScopeError::WiderReexport { name, .. } => {
                        let msg = std::format!("error[E0365]: `{name}` is private, and cannot be re-exported");
                        return rejected(&msg);
                    }
                    ScopeError::Ambiguous { name, .. } => {
                        let msg = std::format!("error[E0659]: `{name}` is ambiguous");
                        return rejected(&msg);
                    }
                    ScopeError::Inconsistent { name, .. } => {
                        let msg = std::format!("error: inconsistent resolution for `{name}`");
                        return rejected(&msg);
                    }
                    ScopeError::RecursionLimit { .. } => {
                        return rejected("error: recursion limit reached while expanding macro");
                    }
                    ScopeError::Refused { name, why, .. } => {
                        if let Some(reason) = classify_refused_macro_note(root_names, *name, *why) {
                            return match reason {
                                RefusedMacroOutcome::ProgramError(msg) => rejected(&msg),
                                RefusedMacroOutcome::FileRead(path) => ProbeAnswer::Unknown(Cause::FileRead {
                                    path: GuardedString::from_str_in(&path, alloc),
                                }),
                                RefusedMacroOutcome::Incomplete(why_str) => incomplete(name, &why_str),
                            };
                        }
                        return incomplete(name, why.text());
                    }
                }
            }
            for entry in scope.bindings.iter() {
                imported_defs.push(entry.binding.def.key);
            }
        }

        // Binary crate without `#![no_main]` and not `--test` must define `fn main`.
        if is_bin && !crate_attrs.no_main && !c.line.test {
            let has_main = root_names.done.get(&root_names.root).map_or(false, |r| {
                r.scope.as_ref()
                    .bindings
                    .iter()
                    .any(|b| b.ns == Namespace::Values && b.name == "main")
            });
            if !has_main {
                return rejected("error[E0601]: `main` function not found in crate");
            }
        }

        // 6. Freeze crate 0 records and build `ProjectWorld::from_records` over `[crate 0, sysroot...]`.
        let nr = match names_record::encode(scope_erased.arena(), root_names) {
            Ok(b) => b,
            Err(e) => return incomplete("probe", &std::format!("names_record encode: {e:?}")),
        };
        let ir = match items_record::encode(root_names, scope_alloc) {
            Ok(b) => b,
            Err(e) => return incomplete("probe", &std::format!("items_record encode: {e:?}")),
        };
        let probe_names_bytes: &[u8] = aligned(&nr, check_bump);
        let probe_items_bytes: &[u8] = aligned(&ir, check_bump);

        let mut kept_names: OwnVec<&[u8], Bump<'_>> = OwnVec::with_capacity_in(total_crates, check_bump);
        let mut kept_names_proofs: OwnVec<Option<names_record::Verified<'_>>, Bump<'_>> =
            OwnVec::with_capacity_in(total_crates, check_bump);
        let mut kept_items: OwnVec<&[u8], Bump<'_>> = OwnVec::with_capacity_in(total_crates, check_bump);
        let mut kept_items_proofs: OwnVec<Option<items_record::VerifiedItems<'_>>, Bump<'_>> =
            OwnVec::with_capacity_in(total_crates, check_bump);
        let mut kept_proc_macros: OwnVec<bool, Bump<'_>> = OwnVec::with_capacity_in(total_crates, check_bump);
        let mut kept_tc_packs: OwnVec<Option<PackView<'_>>, Bump<'_>> =
            OwnVec::with_capacity_in(total_crates, check_bump);
        let mut kept_mapped_expansions: OwnVec<Option<&[u8]>, Bump<'_>> =
            OwnVec::with_capacity_in(total_crates, check_bump);

        let mut probe_exps: OwnVec<(LibKey, &str), Bump<'_>> = OwnVec::new_in(check_bump);
        let mut probe_origins: OwnVec<(LibKey, &[u8]), Bump<'_>> = OwnVec::new_in(check_bump);
        {
            let mut e_map: BTreeMap<LibKey, (&str, &[u8])> = BTreeMap::new();
            for (call, exp) in root_names.expansions.iter() {
                if let Some(m) = exp.made.as_ref() {
                    let orig = match &m.origins {
                        Ok(b) => *b,
                        Err(_) => &[],
                    };
                    e_map.insert(*call, (m.text, orig));
                }
            }
            for (call, (text, orig)) in e_map {
                probe_exps.push((call, check_bump.alloc_str(text)));
                probe_origins.push((call, check_bump.alloc_slice_copy(orig)));
            }
        }
        let probe_exps_slice = probe_exps.into_bump_slice();
        let probe_origins_slice = probe_origins.into_bump_slice();
        let probe_source_in_check: &str = check_bump.alloc_str(source);
        let probe_files: &[(&str, &str)] = check_bump.alloc_slice_copy(&[("src/lib.rs", probe_source_in_check)]);

        kept_names.push(probe_names_bytes);
        kept_names_proofs.push(
            names_record::Verified::check_header(probe_names_bytes)
                .ok()
                .map(|v| v.bind_bump_cache(check_bump)),
        );
        kept_items.push(probe_items_bytes);
        kept_items_proofs.push(items_record::VerifiedItems::check_header(probe_items_bytes).ok());
        kept_proc_macros.push(false);
        kept_tc_packs.push(None);
        kept_mapped_expansions.push(None);

        for (tc_idx, u) in tc_crates.iter().enumerate() {
            let Some(cached) = resolved_sysroot.crate_at(tc_idx) else {
                return ProbeAnswer::Unknown(Cause::Sysroot {
                    krate: GuardedString::from_str_in(u.name, alloc),
                });
            };
            let n_bytes = cached.names.bytes();
            let i_bytes = cached.items.bytes();
            let Some(exp_v2) = cached.expansions_v2() else {
                return ProbeAnswer::Unknown(Cause::Sysroot {
                    krate: GuardedString::from_str_in(u.name, alloc),
                });
            };
            kept_names.push(n_bytes);
            kept_names_proofs.push(
                names_record::Verified::check_header(n_bytes)
                    .ok()
                    .map(|v| v.bind_bump_cache(check_bump)),
            );
            kept_items.push(i_bytes);
            kept_items_proofs.push(items_record::VerifiedItems::check_header(i_bytes).ok());
            kept_proc_macros.push(u.implicit.proc_macro);
            let Some(&pack) = tc_packs.get(tc_idx) else {
                return ProbeAnswer::Unknown(Cause::Sysroot {
                    krate: GuardedString::from_str_in(u.name, alloc),
                });
            };
            kept_tc_packs.push(Some(pack));
            kept_mapped_expansions.push(Some(exp_v2));
        }

        let mut keys_vec: OwnVec<CrateItemKey, Bump<'_>> = OwnVec::with_capacity_in(total_crates, check_bump);
        let mut names_vec: OwnVec<&str, Bump<'_>> = OwnVec::with_capacity_in(total_crates, check_bump);
        let mut lang_crates: OwnVec<usize, Bump<'_>> = OwnVec::with_capacity_in(tc_crates.len(), check_bump);
        for (idx, cr) in crates.iter().enumerate() {
            keys_vec.push(cr.key);
            names_vec.push(cr.name);
            if idx >= tc_base {
                lang_crates.push(idx);
            }
        }
        let keys_slice = keys_vec.into_bump_slice();
        let names_slice = names_vec.into_bump_slice();
        let lang_crates_slice = lang_crates.into_bump_slice();

        let load = check_frame.alloc(ProbeLoad {
            names: kept_names.into_bump_slice(),
            names_proofs: kept_names_proofs.into_bump_slice(),
            items: kept_items.into_bump_slice(),
            items_proofs: kept_items_proofs.into_bump_slice(),
            proc_macros: kept_proc_macros.into_bump_slice(),
            probe_files,
            tc_packs: kept_tc_packs.into_bump_slice(),
            probe_exps: probe_exps_slice,
            probe_origins: probe_origins_slice,
            mapped_expansions: kept_mapped_expansions.into_bump_slice(),
            frame: &check_frame,
        });
        let log: &Log<'_> = check_frame.alloc(Log::new(names_slice, check_alloc));
        let records: &Records<'_> = check_frame.alloc(Records::new(keys_slice, load, log, &check_frame, check_alloc));

        // Check stability of every sysroot item directly imported via `use` / `pub use`.
        imported_defs.sort_unstable();
        imported_defs.dedup();
        for def_key in imported_defs {
            if !records.crate_of(def_key).map_or(false, |k| k >= tc_base) {
                continue;
            }
            if let Some(unstable_feat) = check_item_stability(records, def_key, &crate_attrs.features) {
                let msg = std::format!("error[E0658]: use of unstable library feature `{unstable_feat}`");
                return rejected(&msg);
            }
        }

        let mut world = match ProjectWorld::from_records(records, &check_frame, lang_crates_slice, self.heap.alloc()) {
            Ok(w) => w,
            Err(err) => return incomplete("probe", &std::format!("front2 init failed: {err:?}")),
        };
        let body_sources = check_frame.alloc(ProbeBodySources {
            source: probe_source_in_check,
            env: check_bump.alloc_slice_copy(&child_env),
            env_reads: &env_reads,
            file_read_denied: &file_read_denied,
        });
        world.set_body_sources(body_sources);

        // 7. Check every item head declared in crate 0 (`type`, `trait`, `struct`, `enum`,
        //    `union`, `impl`, `fn`, `const`, `static`).
        let mut own_items: std::vec::Vec<LibKey> = std::vec::Vec::new();
        records.each_item(0, &mut |key, _module| {
            own_items.push(key);
        });
        own_items.sort_unstable();
        own_items.dedup();

        for &item_key in &own_items {
            let Ok(kind) = by_origin::kind_of_lib(records, item_key) else { continue };
            let Ok(want) = by_origin::item_want(records, kind) else { continue };
            if let Some(answer) = check_one_want(&mut world, want, check_alloc, alloc) {
                return answer;
            }
            if let Want::Impl(lib) = want {
                let mut members: std::vec::Vec<Want> = std::vec::Vec::new();
                records.each_member_row(lib, &mut |m| {
                    if let Some(name) = m.name.filter(|_| m.kind == ItemKind::Function) {
                        members.push(Want::MemberFn(
                            lib,
                            member_key_of(checker_of(lib), MemberKind::Fn, name),
                        ));
                    }
                });
                for m_want in members {
                    if let Some(answer) = check_one_want(&mut world, m_want, check_alloc, alloc) {
                        return answer;
                    }
                }
            }
        }

        // 8. Check every body (functions, const/static initializers, impl/trait methods, local fns)
        //    with full type + borrow checking.
        let reached = world.each_body(check_alloc, |w, body_ref| w.check_borrows(body_ref, check_alloc));

        if let Some(path) = file_read_denied.borrow().as_deref() {
            return ProbeAnswer::Unknown(Cause::FileRead {
                path: GuardedString::from_str_in(path, alloc),
            });
        }
        if !records.errors().is_empty() {
            let first_err = &records.errors()[0];
            return incomplete("probe", &std::format!("front-end record read error: {first_err:?}"));
        }

        for r in reached.iter() {
            let (verdict, borrow_verdict) = &r.got;
            if let Some(diag) = verdict.diagnostics.first() {
                let msg = if diag.code.is_empty() {
                    std::format!("error: {}", diag.text.as_str())
                } else {
                    std::format!("error[{}]: {}", diag.code, diag.text.as_str())
                };
                return checked(1, Some(&msg), &env_reads.borrow(), alloc);
            }
            if let Some(refused) = &verdict.refused {
                match classify_body_refused(refused) {
                    BodyRefusedOutcome::Ignore => {}
                    BodyRefusedOutcome::ProgramError(msg) => {
                        return checked(1, Some(&msg), &env_reads.borrow(), alloc);
                    }
                    BodyRefusedOutcome::Incomplete(why) => return incomplete("probe", &why),
                }
            }
            if let Some(gap) = verdict.gaps.first() {
                return incomplete("probe", &std::format!("type-check gap: {}", gap));
            }
            if let Some(check) = verdict.undecided.first() {
                return incomplete("probe", &std::format!("undecided check: {}", check.text.as_str()));
            }
            if let Some(finding) = borrow_verdict.findings.first() {
                let msg = std::format!("error[{}]: {}", finding.code, finding.text);
                return checked(1, Some(&msg), &env_reads.borrow(), alloc);
            }
            if let Some(refused) = &borrow_verdict.refused {
                return incomplete("probe", &std::format!("borrow-check refused: {refused:?}"));
            }
        }

        // 9. Stability check on every sysroot item directly referenced by crate 0's heads & bodies.
        let mut held_sysroot: std::vec::Vec<LibKey> = std::vec::Vec::new();
        world.each_own_referenced_lib_item(&own_items, check_alloc, &mut |lib_key| {
            if records.crate_of(lib_key).map_or(false, |k| k >= tc_base) {
                held_sysroot.push(lib_key);
            }
        });
        for r in reached.iter() {
            if let Ok(facts) = &r.got.0.facts {
                for row in facts.rows.iter() {
                    if !matches!(row.fact.kind, FactKind::Head | FactKind::Adt | FactKind::TypeAlias) {
                        continue;
                    }
                    if let Some(Origin::Item(lib_key)) = world.front.keys.origin(blaze_typeck::ItemKey(row.fact.key)) {
                        if records.crate_of(*lib_key).map_or(false, |k| k >= tc_base) {
                            held_sysroot.push(*lib_key);
                        }
                    }
                }
            }
        }
        held_sysroot.sort_unstable();
        held_sysroot.dedup();
        for sysroot_key in held_sysroot {
            if let Some(unstable_feat) = check_item_stability(records, sysroot_key, &crate_attrs.features) {
                let msg = std::format!("error[E0658]: use of unstable library feature `{unstable_feat}`");
                return checked(1, Some(&msg), &env_reads.borrow(), alloc);
            }
        }

        checked(0, None, &env_reads.borrow(), alloc)
    }
}

impl ProbeChecker for BlazeProbeChecker {
    fn id(&self) -> CheckerId {
        self.id
    }

    fn check<'a>(&self, question: &Question<'_, '_>, alloc: Alloc<'a>) -> ProbeAnswer<'a> {
        match question {
            Question::Compile(c) => self.check_compile(c, alloc),
            Question::Print(p) => self.check_print(p, alloc),
        }
    }
}

fn make_checker_id(producers: &Producers, tc_id: ToolchainId) -> CheckerId {
    let mut front = Hasher::new(PROBE_FRONT_DOMAIN);
    front.id(producers.get::<blaze_ids::producer::Names>().id());
    front.id(producers.get::<blaze_ids::producer::Expander>().id());
    front.id(producers.get::<blaze_ids::producer::Lowering>().id());
    front.id(producers.get::<blaze_ids::producer::Heads>().id());
    front.id(producers.get::<blaze_ids::producer::BodyChecker>().id());
    front.id(producers.get::<blaze_ids::producer::Whole>().id());
    let front_id = front.finish();

    let mut targets = Hasher::new(PROBE_TARGETS_DOMAIN);
    targets.part(&tc_id.0);
    let targets_id = targets.finish();

    checker_id(&front_id, &[], &targets_id)
}

/// Sort borrowed names, copying only the distinct names into the build-script answer.
fn checked<'a>(
    errors: u32,
    first: Option<&str>,
    reads: &[std::string::String],
    alloc: Alloc<'a>,
) -> ProbeAnswer<'a> {
    let sorted = with alloc = alloc {
        let mut names = crate::guarded::Scratch::with_capacity(reads.len());
        for name in reads {
            names.push(name.as_str());
        }
        names.sort_unstable();
        crate::guarded::dedup_sorted(&mut names);
        names
    };
    let mut answer = Checked {
        errors,
        first: first.map(|msg| GuardedString::from_str_in(msg, alloc)),
        env_read: GuardedVec::with_capacity_in(sorted.len(), alloc),
    };
    for &name in sorted.iter() {
        answer.env_read.push(GuardedString::from_str_in(name, alloc));
    }
    ProbeAnswer::Checked(answer)
}

fn check_syntax(source: &str, edition: parser::Edition) -> Option<std::string::String> {
    let lexed = parser::LexedStr::new(edition, source);
    if let Some((idx, msg)) = lexed.errors().next() {
        return Some(std::format!("error: lexical error at token {idx}: {msg}"));
    }
    let input = lexed.to_input(edition);
    let output = parser::TopEntryPoint::SourceFile.parse(&input);
    for step in output.iter() {
        if let parser::Step::Error { msg } = step {
            return Some(std::format!("error: syntax error: {msg}"));
        }
    }
    None
}

#[derive(Default)]
struct CrateInnerAttrs {
    no_std: bool,
    no_core: bool,
    no_main: bool,
    crate_name: Option<std::string::String>,
    features: std::vec::Vec<std::string::String>,
}

/// Scans top-level `#![...]` inner attributes using `parser::LexedStr` (zero regex).
fn scan_crate_inner_attrs(source: &str, edition: parser::Edition) -> CrateInnerAttrs {
    use parser::SyntaxKind as K;
    let mut out = CrateInnerAttrs::default();
    let lexed = parser::LexedStr::new(edition, source);
    let n = lexed.len();
    let next_non_trivia = |mut i: usize| -> usize {
        while i < n
            && (lexed.kind(i).is_trivia()
                || matches!(lexed.kind(i), K::OUTER_DOC_COMMENT | K::INNER_DOC_COMMENT))
        {
            i += 1;
        }
        i
    };
    let mut i = next_non_trivia(0);
    if i < n && lexed.kind(i) == K::SHEBANG {
        i = next_non_trivia(i + 1);
    }
    while i < n {
        if lexed.kind(i) != K::POUND {
            break;
        }
        let bang = next_non_trivia(i + 1);
        if bang >= n || lexed.kind(bang) != K::BANG {
            break;
        }
        let lbrack = next_non_trivia(bang + 1);
        if lbrack >= n || lexed.kind(lbrack) != K::L_BRACK {
            break;
        }
        // Find matching `]`.
        let mut depth = 1u32;
        let mut j = lbrack + 1;
        while j < n && depth > 0 {
            let kind = lexed.kind(j);
            if kind == K::L_BRACK {
                depth += 1;
            } else if kind == K::R_BRACK {
                depth -= 1;
            }
            j += 1;
        }
        let end = j.saturating_sub(1);
        let name_at = next_non_trivia(lbrack + 1);
        if name_at < end {
            let name = lexed.text(name_at);
            match name {
                "no_std" => out.no_std = true,
                "no_core" => out.no_core = true,
                "no_main" => out.no_main = true,
                "crate_name" => {
                    let eq = next_non_trivia(name_at + 1);
                    if eq < end && lexed.kind(eq) == K::EQ {
                        let val = next_non_trivia(eq + 1);
                        if val < end && lexed.kind(val) == K::STRING {
                            let raw = lexed.text(val);
                            if let Some(inner) = raw.strip_prefix('"').and_then(|s| s.strip_suffix('"')) {
                                out.crate_name = Some(inner.to_owned());
                            }
                        }
                    }
                }
                "feature" => {
                    let lp = next_non_trivia(name_at + 1);
                    if lp < end && lexed.kind(lp) == K::L_PAREN {
                        let mut k = next_non_trivia(lp + 1);
                        while k < end && lexed.kind(k) != K::R_PAREN {
                            if lexed.kind(k) == K::IDENT {
                                out.features.push(lexed.text(k).to_owned());
                            }
                            k = next_non_trivia(k + 1);
                        }
                    }
                }
                _ => {}
            }
        }
        i = next_non_trivia(j);
    }
    out.features.sort_unstable();
    out.features.dedup();
    out
}

fn build_probe_cfg<'b>(
    base_cfg: &[(blaze_own::String<SharedAlloc<'static>>, Option<blaze_own::String<SharedAlloc<'static>>>)],
    c: &CompileProbe<'_, '_>,
    bump: Bump<'b>,
) -> &'b [(&'b str, Option<&'b str>)] {
    let mut cfg: OwnVec<(&'b str, Option<&'b str>), Bump<'b>> =
        OwnVec::with_capacity_in(base_cfg.len() + c.line.cfgs.len() + 8, bump);
    for (k, v) in base_cfg {
        cfg.push((bump.alloc_str(k.as_str()), v.as_deref().map(|val| &*bump.alloc_str(val))));
    }
    if c.line.test {
        cfg.push(("test", None));
    }
    let mut opt_level_nonzero = false;
    let mut debug_assertions: Option<bool> = None;
    let mut overflow_checks: Option<bool> = None;
    for &(letter, value) in c.line.flags.iter() {
        match letter {
            b'O' => opt_level_nonzero = true,
            b'C' => {
                let (k, v) = value.split_once('=').map_or((value, None), |(k, v)| (k, Some(v)));
                match k {
                    "opt-level" => {
                        if let Some(level) = v {
                            opt_level_nonzero = level != "0";
                        }
                    }
                    "debug-assertions" => {
                        debug_assertions = Some(!matches!(v, Some("n" | "no" | "off" | "false")));
                    }
                    "overflow-checks" => {
                        overflow_checks = Some(!matches!(v, Some("n" | "no" | "off" | "false")));
                    }
                    "panic" => {
                        if let Some(mode) = v {
                            cfg.retain(|(name, _)| *name != "panic");
                            cfg.push(("panic", Some(bump.alloc_str(mode))));
                        }
                    }
                    "relocation-model" => {
                        if let Some(mode) = v {
                            cfg.retain(|(name, _)| *name != "relocation_model");
                            cfg.push(("relocation_model", Some(bump.alloc_str(mode))));
                        }
                    }
                    "target-feature" => {
                        if let Some(list) = v {
                            for feat in list.split(',') {
                                if let Some(added) = feat.strip_prefix('+') {
                                    cfg.push(("target_feature", Some(bump.alloc_str(added))));
                                } else if let Some(removed) = feat.strip_prefix('-') {
                                    cfg.retain(|(name, val)| !(*name == "target_feature" && *val == Some(removed)));
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            _ => {}
        }
    }
    let want_debug = debug_assertions.unwrap_or(!opt_level_nonzero);
    if want_debug {
        cfg.push(("debug_assertions", None));
    } else {
        cfg.retain(|(name, _)| *name != "debug_assertions");
    }
    let want_overflow = overflow_checks.unwrap_or(want_debug);
    if want_overflow {
        cfg.push(("overflow_checks", None));
    } else {
        cfg.retain(|(name, _)| *name != "overflow_checks");
    }
    for &raw_cfg in c.line.cfgs.iter() {
        if let Some((k, rest)) = raw_cfg.split_once('=') {
            let val = rest.trim().trim_matches('"');
            cfg.push((bump.alloc_str(k.trim()), Some(bump.alloc_str(val))));
        } else {
            cfg.push((bump.alloc_str(raw_cfg.trim()), None));
        }
    }
    cfg.sort_unstable();
    cfg.dedup();
    cfg.into_bump_slice()
}

fn probe_crate_key(c: &CompileProbe<'_, '_>, cfg: &[(&str, Option<&str>)]) -> CrateItemKey {
    let mut h = Hasher::new(PROBE_CRATE_KEY_DOMAIN);
    h.part(c.target.as_bytes());
    h.part(c.crate_name.name().as_bytes());
    h.update(&[match c.edition {
        ProbeEdition::E2015 => 0,
        ProbeEdition::E2018 => 1,
        ProbeEdition::E2021 => 2,
        ProbeEdition::E2024 => 3,
    }]);
    h.part(c.source);
    for &(k, v) in cfg {
        h.part(k.as_bytes()).opt_part(v);
    }
    CrateItemKey(h.finish())
}

fn format_scope_path(path: &blaze_surface::Path<'_, &str>) -> std::string::String {
    let mut out = std::string::String::new();
    for (idx, seg) in path.segments.iter().enumerate() {
        if idx > 0 {
            out.push_str("::");
        }
        out.push_str(seg);
    }
    out
}

enum RefusedMacroOutcome {
    ProgramError(std::string::String),
    FileRead(std::string::String),
    Incomplete(std::string::String),
}

fn classify_refused_macro_note(
    names: &blaze_scope::resolve::CrateNames<'_>,
    name: &str,
    why: RefusedWhy,
) -> Option<RefusedMacroOutcome> {
    if matches!(why, RefusedWhy::UnknownEnv) {
        return Some(RefusedMacroOutcome::ProgramError(std::format!(
            "error: environment variable `{name}` not defined at compile time"
        )));
    }
    if matches!(name, "include" | "include_str" | "include_bytes") {
        return Some(RefusedMacroOutcome::FileRead(name.to_owned()));
    }
    if name == "compile_error" || name.ends_with("::compile_error") {
        return Some(RefusedMacroOutcome::ProgramError(std::format!(
            "error: `compile_error!` triggered in probe"
        )));
    }
    for note in names.notes.iter() {
        let text = std::format!("{note:?}");
        if text.contains("compile_error") {
            return Some(RefusedMacroOutcome::ProgramError(std::format!("error: {text}")));
        }
    }
    Some(RefusedMacroOutcome::Incomplete(why.text().to_owned()))
}

fn check_one_want<'w, 'a>(
    world: &mut ProjectWorld<'w, &'w Records<'w>>,
    want: Want,
    check_alloc: Alloc<'_>,
    out_alloc: Alloc<'a>,
) -> Option<ProbeAnswer<'a>> {
    match world.want_digest(want, check_alloc) {
        Ok(_) => {
            let misses = world.want_type_misses(want);
            if let Some(first) = misses.first() {
                let msg = std::format!("error[E0412]: unresolved type in signature: {first:?}");
                let Ok(count) = u32::try_from(misses.len()) else {
                    return Some(ProbeAnswer::Unknown(Cause::Incomplete {
                        item: GuardedString::from_str_in(&std::format!("{want:?}"), out_alloc),
                        why: GuardedString::from_str_in("unresolved type count exceeds u32", out_alloc),
                    }));
                };
                return Some(checked(count, Some(&msg), &[], out_alloc));
            }
            if let Some(gap) = world.want_alias_gap(want) {
                let outcome = match gap.why.as_ref() {
                    Some(why) => classify_type_why(why),
                    None => HeadErrorOutcome::ProgramError(std::format!("error: {}", gap.text)),
                };
                return Some(match outcome {
                    HeadErrorOutcome::ProgramError(msg) => checked(1, Some(&msg), &[], out_alloc),
                    HeadErrorOutcome::Incomplete(why) => ProbeAnswer::Unknown(Cause::Incomplete {
                        item: GuardedString::from_str_in(&std::format!("{want:?}"), out_alloc),
                        why: GuardedString::from_str_in(&why, out_alloc),
                    }),
                });
            }
            if let Some(why) = world.want_fn_gap(want) {
                return Some(match classify_type_why(why) {
                    HeadErrorOutcome::ProgramError(msg) => checked(1, Some(&msg), &[], out_alloc),
                    HeadErrorOutcome::Incomplete(why) => ProbeAnswer::Unknown(Cause::Incomplete {
                        item: GuardedString::from_str_in(&std::format!("{want:?}"), out_alloc),
                        why: GuardedString::from_str_in(&why, out_alloc),
                    }),
                });
            }
            None
        }
        Err(HeadDigestError::Ensure { error, .. }) => match classify_head_error(&error) {
            HeadErrorOutcome::ProgramError(msg) => Some(checked(1, Some(&msg), &[], out_alloc)),
            HeadErrorOutcome::Incomplete(why) => Some(ProbeAnswer::Unknown(Cause::Incomplete {
                item: GuardedString::from_str_in(&std::format!("{want:?}"), out_alloc),
                why: GuardedString::from_str_in(&why, out_alloc),
            })),
        },
        Err(err) => Some(ProbeAnswer::Unknown(Cause::Incomplete {
            item: GuardedString::from_str_in(&std::format!("{want:?}"), out_alloc),
            why: GuardedString::from_str_in(&std::format!("{err:?}"), out_alloc),
        })),
    }
}

enum HeadErrorOutcome {
    ProgramError(std::string::String),
    Incomplete(std::string::String),
}

fn classify_type_why(why: &TypeWhy) -> HeadErrorOutcome {
    match why {
        TypeWhy::Program(msg, _) => HeadErrorOutcome::ProgramError(std::format!("error: {msg}")),
        TypeWhy::Resolve(err, _) => HeadErrorOutcome::ProgramError(std::format!("error[E0412]: {err:?}")),
        TypeWhy::AssocNotFound(name, _) => {
            HeadErrorOutcome::ProgramError(std::format!("error[E0220]: associated type `{name}` not found"))
        }
        TypeWhy::AssocAmbiguous(name, _, _) => {
            HeadErrorOutcome::ProgramError(std::format!("error[E0221]: ambiguous associated type `{name}`"))
        }
        TypeWhy::TwoPrincipals(_, _, _) => {
            HeadErrorOutcome::ProgramError("error[E0225]: only auto traits can be used as additional traits in a trait object".to_owned())
        }
        other => HeadErrorOutcome::Incomplete(std::format!("{other:?}")),
    }
}

fn classify_head_error(err: &HeadError) -> HeadErrorOutcome {
    match err {
        HeadError::Item(_, why) => classify_type_why(why),
        other => HeadErrorOutcome::Incomplete(std::format!("{other}")),
    }
}

enum BodyRefusedOutcome {
    Ignore,
    ProgramError(std::string::String),
    Incomplete(std::string::String),
}

fn classify_body_refused(refused: &BodyRefused) -> BodyRefusedOutcome {
    match refused {
        BodyRefused::NoBody => BodyRefusedOutcome::Ignore,
        BodyRefused::Container(err) => match classify_head_error(err) {
            HeadErrorOutcome::ProgramError(m) => BodyRefusedOutcome::ProgramError(m),
            HeadErrorOutcome::Incomplete(w) => BodyRefusedOutcome::Incomplete(w),
        },
        BodyRefused::Spell(why) => match classify_type_why(why) {
            HeadErrorOutcome::ProgramError(m) => BodyRefusedOutcome::ProgramError(m),
            HeadErrorOutcome::Incomplete(w) => BodyRefusedOutcome::Incomplete(w),
        },
        BodyRefused::Check(CheckFail::Diags { diags, .. }) => {
            let msg = diags.first().map_or_else(
                || "error: type check failed".to_owned(),
                |(code, _, about)| std::format!("error[{}]: {about}", code.code()),
            );
            BodyRefusedOutcome::ProgramError(msg)
        }
        BodyRefused::Check(CheckFail::Head { error, .. }) => match classify_head_error(error) {
            HeadErrorOutcome::ProgramError(m) => BodyRefusedOutcome::ProgramError(m),
            HeadErrorOutcome::Incomplete(w) => BodyRefusedOutcome::Incomplete(w),
        },
        BodyRefused::Check(CheckFail::Resolve { error, args, .. }) => {
            BodyRefusedOutcome::ProgramError(std::format!("error[E0277]: trait resolution failed ({error:?} for {args})"))
        }
        other => BodyRefusedOutcome::Incomplete(std::format!("{other:?}")),
    }
}

/// Checks whether a resolved sysroot item `key` is gated behind an `#[unstable(feature = "..")]`
/// attribute not enabled by `enabled_features`. Returns `Some(feature_name)` when rejected.
fn check_item_stability<'r>(
    records: &'r Records<'r>,
    key: LibKey,
    enabled_features: &[std::string::String],
) -> Option<std::string::String> {
    let text = records.text_of(key)?.text;
    match parse_outer_stability(text) {
        ItemStability::Stable => None,
        ItemStability::Unstable { feature, implied_by } => {
            let ok = enabled_features.iter().any(|f| {
                f == &feature || implied_by.as_deref().map_or(false, |imp| f == imp)
            });
            if ok { None } else { Some(feature) }
        }
        ItemStability::Unmarked => None,
    }
}

enum ItemStability {
    Unmarked,
    Stable,
    Unstable {
        feature: std::string::String,
        implied_by: Option<std::string::String>,
    },
}

/// Parses leading outer `#[stable(..)]` / `#[unstable(feature = "..", implied_by = "..")]`
/// attributes from an item's source text via `parser::LexedStr`.
fn parse_outer_stability(item_text: &str) -> ItemStability {
    use parser::SyntaxKind as K;
    let lexed = parser::LexedStr::new(parser::Edition::Edition2024, item_text);
    let n = lexed.len();
    let next_non_trivia = |mut i: usize| -> usize {
        while i < n
            && (lexed.kind(i).is_trivia()
                || matches!(lexed.kind(i), K::OUTER_DOC_COMMENT | K::INNER_DOC_COMMENT))
        {
            i += 1;
        }
        i
    };
    let mut i = next_non_trivia(0);
    while i < n && lexed.kind(i) == K::POUND {
        let mut lb = next_non_trivia(i + 1);
        if lb < n && lexed.kind(lb) == K::BANG {
            lb = next_non_trivia(lb + 1);
        }
        if lb >= n || lexed.kind(lb) != K::L_BRACK {
            break;
        }
        let mut depth = 1u32;
        let mut j = lb + 1;
        while j < n && depth > 0 {
            let kind = lexed.kind(j);
            if kind == K::L_BRACK {
                depth += 1;
            } else if kind == K::R_BRACK {
                depth -= 1;
            }
            j += 1;
        }
        let end = j.saturating_sub(1);
        let name_at = next_non_trivia(lb + 1);
        if name_at < end {
            match lexed.text(name_at) {
                "stable" => return ItemStability::Stable,
                "unstable" => {
                    let lp = next_non_trivia(name_at + 1);
                    if lp < end && lexed.kind(lp) == K::L_PAREN {
                        let mut feature: Option<std::string::String> = None;
                        let mut implied_by: Option<std::string::String> = None;
                        let mut k = next_non_trivia(lp + 1);
                        while k < end && lexed.kind(k) != K::R_PAREN {
                            if lexed.kind(k) == K::IDENT {
                                let key_name = lexed.text(k);
                                let eq = next_non_trivia(k + 1);
                                if eq < end && lexed.kind(eq) == K::EQ {
                                    let val = next_non_trivia(eq + 1);
                                    if val < end && lexed.kind(val) == K::STRING {
                                        let raw = lexed.text(val);
                                        if let Some(s) = raw.strip_prefix('"').and_then(|s| s.strip_suffix('"')) {
                                            if key_name == "feature" {
                                                feature = Some(s.to_owned());
                                            } else if key_name == "implied_by" {
                                                implied_by = Some(s.to_owned());
                                            }
                                        }
                                        k = next_non_trivia(val + 1);
                                        continue;
                                    }
                                }
                            }
                            k = next_non_trivia(k + 1);
                        }
                        if let Some(feature) = feature {
                            return ItemStability::Unstable { feature, implied_by };
                        }
                    }
                }
                _ => {}
            }
        }
        i = next_non_trivia(j);
    }
    ItemStability::Unmarked
}

struct ProbeScopeSources<'a> {
    source: &'a str,
    probe_env: CrateEnv<'a>,
    tc_crates: &'a [blaze_world::ToolchainCrate<'a>],
    tc_packs: &'a [PackView<'a>],
    frame: &'a Frame,
    file_read_denied: &'a RefCell<Option<std::string::String>>,
}

impl<'a> SourceTexts<'a> for ProbeScopeSources<'a> {
    fn read(&self, krate: usize, path: &str) -> Option<&'a str> {
        if krate == 0 {
            if path == PROBE_ROOT_PATH {
                return Some(self.source);
            }
            let mut slot = self.file_read_denied.borrow_mut();
            if slot.is_none() {
                *slot = Some(path.to_owned());
            }
            return None;
        }
        let tc_idx = krate.checked_sub(1)?;
        let u = self.tc_crates.get(tc_idx)?;
        let rel = path.strip_prefix(u.shown_from)?;
        let pack = self.tc_packs.get(tc_idx)?;
        let entry = pack.find_entry(rel)?;
        let bytes: &'a [u8] = match entry.read_in(self.frame).ok()? {
            FileBytes::Borrowed(b) => b,
            FileBytes::Owned(b) => self.frame.alloc_slice_copy(b.as_slice()),
        };
        core::str::from_utf8(bytes).ok()
    }

    fn read_data(&self, krate: usize, _from: &str, path: &str) -> Option<&'a [u8]> {
        if krate == 0 {
            let mut slot = self.file_read_denied.borrow_mut();
            if slot.is_none() {
                *slot = Some(path.to_owned());
            }
            return None;
        }
        self.read(krate, path).map(str::as_bytes)
    }

    fn crate_env(&self, krate: usize) -> Option<&CrateEnv<'a>> {
        (krate == 0).then_some(&self.probe_env)
    }
}

struct ProbeLoad<'a> {
    names: &'a [&'a [u8]],
    names_proofs: &'a [Option<names_record::Verified<'a>>],
    items: &'a [&'a [u8]],
    items_proofs: &'a [Option<items_record::VerifiedItems<'a>>],
    proc_macros: &'a [bool],
    probe_files: &'a [(&'a str, &'a str)],
    tc_packs: &'a [Option<PackView<'a>>],
    probe_exps: &'a [(LibKey, &'a str)],
    probe_origins: &'a [(LibKey, &'a [u8])],
    mapped_expansions: &'a [Option<&'a [u8]>],
    frame: &'a Frame,
}

impl<'a> Load<'a> for ProbeLoad<'a> {
    fn names(&self, krate: usize) -> Option<&'a [u8]> {
        self.names.get(krate).copied()
    }

    fn names_verified(&self, krate: usize) -> Option<names_record::Verified<'a>> {
        self.names_proofs.get(krate).copied().flatten()
    }

    fn items(&self, krate: usize) -> Option<&'a [u8]> {
        self.items.get(krate).copied()
    }

    fn items_verified(&self, krate: usize) -> Option<items_record::VerifiedItems<'a>> {
        self.items_proofs.get(krate).copied().flatten()
    }

    fn proc_macro(&self, krate: usize) -> Option<bool> {
        self.proc_macros.get(krate).copied()
    }

    fn file(&self, krate: usize, path: blaze_scope::package_path::PackagePath<'_>) -> Option<&'a str> {
        if krate == 0 {
            if let Ok(idx) = self.probe_files.binary_search_by_key(&path.as_str(), |(p, _)| *p) {
                return self.probe_files.get(idx).map(|&(_, text)| text);
            }
            return None;
        }
        let pack = self.tc_packs.get(krate).copied().flatten()?;
        let entry = pack.find_entry(path.as_str())?;
        let bytes: &'a [u8] = match entry.read_in(self.frame).ok()? {
            FileBytes::Borrowed(b) => b,
            FileBytes::Owned(b) => self.frame.alloc_slice_copy(b.as_slice()),
        };
        core::str::from_utf8(bytes).ok()
    }

    fn expansion(&self, krate: usize, call: LibKey) -> Option<LoadedExpansion<'a>> {
        if let Some(mapped) = self.mapped_expansions.get(krate).copied().flatten() {
            return crate::native_sysroot::lookup_mapped_expansion_v2(mapped, call);
        }
        if krate != 0 {
            return None;
        }
        let idx = self.probe_exps.binary_search_by_key(&call, |(k, _)| *k).ok()?;
        let &(_, text) = self.probe_exps.get(idx)?;
        let origins = self
            .probe_origins
            .binary_search_by_key(&call, |(k, _)| *k)
            .ok()
            .and_then(|oidx| self.probe_origins.get(oidx).map(|&(_, b)| b))
            .map(|bytes| {
                if bytes.is_empty() {
                    (&[][..], &[][..])
                } else {
                    blaze_scope::expansion_origins::split(bytes).unwrap_or((&[][..], &[][..]))
                }
            });
        Some(LoadedExpansion { text, origins })
    }
}

struct ProbeBodySources<'a> {
    source: &'a str,
    env: &'a [(&'a str, Option<&'a str>)],
    env_reads: &'a RefCell<std::vec::Vec<std::string::String>>,
    file_read_denied: &'a RefCell<Option<std::string::String>>,
}

impl BodySources for ProbeBodySources<'_> {
    fn read(&self, krate: usize, path: &str) -> Option<&str> {
        if krate == 0 && path == PROBE_ROOT_PATH {
            return Some(self.source);
        }
        if krate == 0 {
            let mut slot = self.file_read_denied.borrow_mut();
            if slot.is_none() {
                *slot = Some(path.to_owned());
            }
        }
        None
    }

    fn read_data(&self, krate: usize, _from: &str, path: &str) -> Option<&[u8]> {
        if krate == 0 {
            let mut slot = self.file_read_denied.borrow_mut();
            if slot.is_none() {
                *slot = Some(path.to_owned());
            }
        }
        None
    }

    fn env(&self, krate: usize, name: &str) -> Result<Option<&str>, blaze_expand::HostError> {
        if krate != 0 {
            return Err(blaze_expand::HostError {
                ask: blaze_expand::HostAsk::Env,
                why: blaze_expand::HostWhy::Refused,
            });
        }
        self.env_reads.borrow_mut().push(name.to_owned());
        if let Some((_, val)) = self.env.iter().find(|(k, _)| *k == name) {
            return Ok(*val);
        }
        Ok(None)
    }

    fn code_environment(
        &self,
        krate: usize,
        inputs: &mut blaze_ladder::front2::body_host::CrateInputs,
    ) -> Option<blaze_ladder::front2::body_host::HashedEnvironment> {
        if krate != 0 {
            return None;
        }
        // Keep the first binding like env(). A missing value is unset, never refused.
        let mut vars = self.env.to_vec();
        vars.sort_by_key(|&(name, _)| name);
        vars.dedup_by_key(|entry| entry.0);
        self.env_reads.borrow_mut().extend(vars.iter().map(|&(name, _)| name.to_owned()));
        let known = vars.into_iter().filter_map(|(name, value)| value.map(|v| (name, v)));
        Some(inputs.environment_inventory(known, core::iter::empty()))
    }

    fn folder(&self, krate: usize) -> Option<&str> {
        (krate == 0).then_some(PROBE_FOLDER)
    }

    fn seen(&self, krate: usize) -> Option<SeenRoot<'_>> {
        (krate == 0).then_some(SeenRoot::Package)
    }

    fn script_file(&self, _krate: usize, _path: &str) -> Option<Result<Option<&[u8]>, blaze_expand::HostError>> {
        None
    }

    fn run_proc_macro<'b>(
        &self,
        _krate: usize,
        _def: &blaze_expand::MacroDefinition<'_>,
        _call: blaze_expand::ProcCall<'_>,
        _alloc: Alloc<'b>,
    ) -> Result<blaze_expand::Produced<'b>, blaze_expand::HostError> {
        Err(blaze_expand::HostError {
            ask: blaze_expand::HostAsk::ProcMacro,
            why: blaze_expand::HostWhy::Refused,
        })
    }

    fn file_left_reads(
        &self,
        _krate: usize,
        _call: blaze_scope::left_reads::CallAt<'_>,
        _reads: &blaze_expand::Reads<'_>,
        _span: core::ops::Range<usize>,
        _alloc: Alloc<'_>,
    ) -> u32 {
        0
    }

    fn left_package(&self, _krate: usize, _left: blaze_scope::include_place::LeftPackage<'_>) {}
}

#[cfg(test)]
mod tests {
    use core::sync::atomic::{AtomicU32, Ordering};
    use std::path::PathBuf;
    use std::sync::Arc;

    use blaze_build_script::probe_check::{CheckerId, ProbeAnswer, ProbeChecker, Question};
    use blaze_proc_macro::record::DirStore;
    use blaze_proc_macro::script_probes::{MemProbeStore, ProbeStore, ScriptProbes, answer_probe};

    use super::{Alloc, BlazeProbeChecker, Erased, Frame, Tag};

    /// Wraps `BlazeProbeChecker` to count exact front-end invocations for CAS cache-hit proofs.
    struct CountingChecker {
        inner: BlazeProbeChecker,
        calls: AtomicU32,
    }

    impl CountingChecker {
        fn calls(&self) -> u32 {
            self.calls.load(Ordering::SeqCst)
        }
    }

    impl ProbeChecker for CountingChecker {
        fn id(&self) -> CheckerId {
            self.inner.id()
        }

        fn check<'a>(&self, question: &Question<'_, '_>, alloc: Alloc<'a>) -> ProbeAnswer<'a> {
            self.calls.fetch_add(1, Ordering::SeqCst);
            self.inner.check(question, alloc)
        }
    }

    fn real_home_dir() -> PathBuf {
        let home = std::env::var("HOME").expect("HOME set for toolchain shelf");
        PathBuf::from(home).join(blaze_paths::home::ROOT)
    }

    fn make_real_checker() -> (Arc<CountingChecker>, bstd::io::Io) {
        let store = real_home_dir();
        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(1, bstd::io::Limits::USUAL));
        let clock = io.need_clock().expect("clock");
        let producers = crate::producers::table(&crate::producers::scripts_source().expect("scripts source")).expect("producer table");
        let heap = blaze_own::testing::heap();
        let inner = BlazeProbeChecker::new(
            store.clone(),
            blaze_toolchain::PINNED,
            producers,
            io.spawner(),
            clock,
            heap,
        );
        // Preload verified real pinned sysroot (`core`/`alloc`/`std`) from `<store>/native-sysroot-v1/`
        // when present so JIT test execution completes in milliseconds instead of cold-resolving
        // 1,500 stdlib files under unoptimized baseline JIT.
        if let Ok(tc_frame) = Frame::with_reserve(256 << 20, Tag::Other) {
            let tc_erased = Erased::new(&tc_frame);
            let tc_bump = tc_erased.bump();
            let triple = tc_bump.alloc_str(crate::graph::TRIPLE);
            if let Ok(tc) = crate::native_sysroot::open_host_toolchain(
                &store,
                blaze_toolchain::PINNED,
                triple,
                false,
                tc_bump,
            ) && let Some(preloaded) = crate::native_sysroot::load_verified_sysroot_from_store(
                &store,
                crate::graph::TRIPLE,
                blaze_toolchain::PINNED,
                &tc,
                heap,
            ) {
                inner
                    .sysroots
                    .lock()
                    .insert(crate::graph::TRIPLE.to_owned(), preloaded);
            }
        }
        (Arc::new(CountingChecker { inner, calls: AtomicU32::new(0) }), io)
    }

    fn run_autocfg_snippet_with(
        probes: &ScriptProbes,
        crate_name: &str,
        edition: Option<&str>,
        env: &[(&str, &str)],
        snippet: &str,
    ) -> (i32, std::string::String) {
        let mut args: std::vec::Vec<&str> = std::vec![
            "--crate-name",
            crate_name,
            "--crate-type=lib",
            "--out-dir",
            "/out",
            "--emit=llvm-ir",
            "--target",
            crate::graph::TRIPLE,
        ];
        if let Some(ed) = edition {
            args.push("--edition");
            args.push(ed);
        }
        args.push("-");
        let reply = answer_probe(probes, &args, snippet.as_bytes(), crate::graph::TRIPLE, env, false)
            .unwrap_or_else(|e| panic!("probe `{snippet}` returned unexpected error: {e}"));
        (reply.code, std::string::String::from_utf8_lossy(&reply.stderr).into_owned())
    }

    fn run_autocfg_snippet(probes: &ScriptProbes, crate_name: &str, snippet: &str) -> (i32, std::string::String) {
        run_autocfg_snippet_with(probes, crate_name, Some("2018"), &[], snippet)
    }

    #[test]
    fn probe_expression_1u8_and_type_error_answer_accurately() {
        let (checker, _io) = make_real_checker();
        let store = Arc::new(MemProbeStore::default());
        let probes = ScriptProbes {
            checker: Arc::clone(&checker) as _,
            records: Arc::clone(&store) as _,
        };

        // `ac.probe_expression("1u8")` -> Ok(true) (exit 0).
        let (code, stderr) = run_autocfg_snippet(&probes, "autocfg_expr_0", "pub fn probe() { let _ = 1u8; }");
        assert_eq!(code, 0, "probe_expression(\"1u8\") must succeed; stderr={stderr}");

        // Invalid expression type error -> Ok(false) (exit 1).
        let (code_bad, stderr_bad) = run_autocfg_snippet(
            &probes,
            "autocfg_expr_1",
            "pub fn probe() { let _: u32 = \"not_a_number\"; }",
        );
        assert_eq!(code_bad, 1, "mismatched type expression must fail; stderr={stderr_bad}");
        assert!(!stderr_bad.is_empty(), "rejection must report diagnostic line");

        // Syntax error -> Ok(false) (exit 1).
        let (code_syn, stderr_syn) = run_autocfg_snippet(&probes, "autocfg_expr_2", "pub fn probe( {");
        assert_eq!(code_syn, 1, "syntax error must fail; stderr={stderr_syn}");
        assert!(!stderr_syn.is_empty());
    }

    #[test]
    fn probe_type_global_nonzero_unstable_and_bogus() {
        let (checker, _io) = make_real_checker();
        let store = Arc::new(MemProbeStore::default());
        let probes = ScriptProbes {
            checker: Arc::clone(&checker) as _,
            records: Arc::clone(&store) as _,
        };

        // `probe_type("core::num::NonZeroU32")` -> stable in core -> exit 0.
        let (code, stderr) = run_autocfg_snippet(
            &probes,
            "autocfg_ty_0",
            "pub type Probe = core::num::NonZeroU32;",
        );
        assert_eq!(code, 0, "core::num::NonZeroU32 must pass; stderr={stderr}");

        // `probe_type("std::alloc::Global")` (also works under default Edition 2015 without `--edition`)
        // -> stabilized in pinned nightly 1.101.0 (since 1.100.0) -> exit 0.
        let (code_global, stderr_global) = run_autocfg_snippet_with(
            &probes,
            "autocfg_ty_1",
            None,
            &[],
            "pub type Probe = std::alloc::Global;",
        );
        assert_eq!(code_global, 0, "std::alloc::Global is #[stable(since = \"1.100.0\")] in pinned std; stderr={stderr_global}");

        // Nonexistent type -> exit 1 (caught via `want_alias_gap`).
        let (code_bogus, stderr_bogus) = run_autocfg_snippet(
            &probes,
            "autocfg_ty_2",
            "pub type Probe = core::does_not_exist::Bogus;",
        );
        assert_eq!(code_bogus, 1, "nonexistent type must fail; stderr={stderr_bogus}");
        assert!(!stderr_bogus.is_empty());

        // Unstable library item without `#![feature(allocator_ext)]` -> exit 1 (E0658),
        // WITH `#![feature(allocator_ext)]` -> exit 0,
        // and WITH `RUSTC_BOOTSTRAP=-1` -> exit 1 (E0554).
        let (code_unstable, stderr_unstable) = run_autocfg_snippet(
            &probes,
            "autocfg_ty_3",
            "pub trait Probe: core::alloc::GlobalAllocator {}",
        );
        assert_eq!(code_unstable, 1, "unstable GlobalAllocator without feature gate must fail; stderr={stderr_unstable}");
        assert!(stderr_unstable.contains("E0658"), "expected E0658 stability error, got: {stderr_unstable}");

        let (code_gated_ok, stderr_gated_ok) = run_autocfg_snippet(
            &probes,
            "autocfg_ty_4",
            "#![feature(allocator_ext)]\npub trait Probe: core::alloc::GlobalAllocator {}",
        );
        assert_eq!(code_gated_ok, 0, "GlobalAllocator with #![feature(allocator_ext)] must pass; stderr={stderr_gated_ok}");

        let (code_boot, stderr_boot) = run_autocfg_snippet_with(
            &probes,
            "autocfg_ty_5",
            Some("2018"),
            &[("RUSTC_BOOTSTRAP", "-1")],
            "#![feature(allocator_ext)]\npub trait Probe: core::alloc::GlobalAllocator {}",
        );
        assert_eq!(code_boot, 1, "RUSTC_BOOTSTRAP=-1 must reject #![feature(...)]; stderr={stderr_boot}");
        assert!(stderr_boot.contains("E0554"), "expected E0554 under RUSTC_BOOTSTRAP=-1, got: {stderr_boot}");
    }

    #[test]
    fn probe_trait_fnonce_allocator_and_bogus() {
        let (checker, _io) = make_real_checker();
        let store = Arc::new(MemProbeStore::default());
        let probes = ScriptProbes {
            checker: Arc::clone(&checker) as _,
            records: Arc::clone(&store) as _,
        };

        // `core::ops::FnOnce` (as trait bound `FnOnce<()>` and as path `pub use core::ops::FnOnce`) -> exit 0.
        let (code_fn, stderr_fn) = run_autocfg_snippet(
            &probes,
            "autocfg_tr_0",
            "pub trait Probe: core::ops::FnOnce<()> {}",
        );
        assert_eq!(code_fn, 0, "core::ops::FnOnce<()> trait probe must pass; stderr={stderr_fn}");

        let (code_fn_path, stderr_fn_path) = run_autocfg_snippet(
            &probes,
            "autocfg_tr_1",
            "pub use core::ops::FnOnce;",
        );
        assert_eq!(code_fn_path, 0, "core::ops::FnOnce path probe must pass; stderr={stderr_fn_path}");

        // `smartstring` 1.0.1 probe: `alloc::alloc::Allocator` (works under Edition 2015 with `extern crate alloc;`) -> exit 0.
        let (code_alloc, stderr_alloc) = run_autocfg_snippet_with(
            &probes,
            "autocfg_tr_2",
            None,
            &[],
            "extern crate alloc;\npub trait Probe: alloc::alloc::Allocator {}",
        );
        assert_eq!(code_alloc, 0, "alloc::alloc::Allocator probe must pass; stderr={stderr_alloc}");

        // Nonexistent trait `core::does_not_exist::Bogus` -> exit 1.
        let (code_bogus, stderr_bogus) = run_autocfg_snippet(
            &probes,
            "autocfg_tr_3",
            "pub trait Probe: core::does_not_exist::Bogus {}",
        );
        assert_eq!(code_bogus, 1, "core::does_not_exist::Bogus must fail; stderr={stderr_bogus}");
        assert!(!stderr_bogus.is_empty());
    }

    #[test]
    fn second_identical_probe_hits_cas_probe_records_deterministically() {
        let (checker, _io) = make_real_checker();
        let sim_io = bstd::io::Io::simulated(bstd::io::SimWorld::new(1, bstd::io::Limits::USUAL));
        let sim_root = sim_io.need_fs().expect("sim fs").root();
        let dir_store: Arc<dyn ProbeStore + Send + Sync> =
            Arc::new(DirStore::probes(sim_io.spawner(), sim_io.boot().ok(), &sim_root));
        let probes = ScriptProbes {
            checker: Arc::clone(&checker) as _,
            records: Arc::clone(&dir_store),
        };

        let snippet = "pub fn probe() { let _ = 1u8; }";
        let (code1, err1) = run_autocfg_snippet(&probes, "autocfg_cache_0", snippet);
        assert_eq!((code1, err1.as_str()), (0, ""));
        assert_eq!(checker.calls(), 1, "first probe invokes Blaze front end once");

        // Second identical probe (with different autocfg crate name) MUST hit CAS `DirStore::probes`.
        let (code2, err2) = run_autocfg_snippet(&probes, "autocfg_cache_1", snippet);
        assert_eq!((code2, err2.as_str()), (0, ""));
        assert_eq!(checker.calls(), 1, "second identical probe must hit CAS ProbeRecords (0 extra checker calls)");

        // Even a fresh `ScriptProbes` over the same CAS directory hits the stored record directly.
        let (checker2, _io2) = make_real_checker();
        let dir_store2: Arc<dyn ProbeStore + Send + Sync> =
            Arc::new(DirStore::probes(sim_io.spawner(), sim_io.boot().ok(), &sim_root));
        let probes2 = ScriptProbes {
            checker: Arc::clone(&checker2) as _,
            records: dir_store2,
        };
        let (code3, err3) = run_autocfg_snippet(&probes2, "autocfg_cache_2", snippet);
        assert_eq!((code3, err3.as_str()), (0, ""));
        assert_eq!(checker2.calls(), 0, "fresh checker over persisted CAS DirStore::probes hits cache with 0 calls");
    }

    #[test]
    fn check_print_cfg_reads_store_toolchain_shelf_without_doubled_dot_blaze() -> Result<(), std::string::String> {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let target = "aarch64-apple-darwin";
        let manifest = crate::guarded::guard(
            blaze_toolchain::record::write(
                &[],
                &[blaze_toolchain::record::TargetIn {
                    triple: target,
                    units: &[],
                    cfg: &[("target_arch", Some("aarch64")), ("unix", None)],
                }],
                alloc,
            )
            .map_err(|e| std::format!("write test manifest: {e}"))?,
            alloc,
        );
        let manifest_bytes = manifest.0.as_slice();
        let tc_id = blaze_toolchain::ToolchainView::id_of_bytes(manifest_bytes);

        let store_dir = std::env::temp_dir().join(std::format!(
            "blaze-probe-checker-shelf-test-{}-{}",
            std::process::id(),
            tc_id.hex().as_str()
        ));
        if store_dir.try_exists().map_err(|e| std::format!("stat temp store: {e}"))? {
            std::fs::remove_dir_all(&store_dir).map_err(|e| std::format!("clean temp store: {e}"))?;
        }
        let shelf_dir = store_dir.join(blaze_paths::home::names::TOOLCHAIN);
        std::fs::create_dir_all(&shelf_dir).map_err(|e| std::format!("mkdir shelf: {e}"))?;
        std::fs::write(shelf_dir.join(tc_id.hex().as_str()), manifest_bytes)
            .map_err(|e| std::format!("write manifest: {e}"))?;
        assert!(
            !store_dir
                .join(blaze_toolchain::shelf::HOME_SHELF)
                .try_exists()
                .map_err(|e| std::format!("stat doubled shelf: {e}"))?,
            "test must have no doubled `<store>/.blaze/toolchain` directory"
        );

        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(1, bstd::io::Limits::USUAL));
        let clock = io.need_clock().map_err(|e| std::format!("clock: {e:?}"))?;
        let scripts_src = crate::producers::scripts_source().map_err(|e| std::format!("scripts source: {e}"))?;
        let producers = crate::producers::table(&scripts_src).map_err(|e| std::format!("producer table: {e}"))?;
        let checker = BlazeProbeChecker::new(
            store_dir.clone(),
            tc_id,
            producers,
            io.spawner(),
            clock,
            heap,
        );
        let probe = blaze_build_script::probe_check::PrintProbe {
            what: blaze_build_script::probe_check::PrintKind::Cfg,
            target,
            bootstrap: None,
        };
        let answer = checker.check_print(&probe, alloc);
        std::fs::remove_dir_all(&store_dir).map_err(|e| std::format!("remove temp store: {e}"))?;

        match answer {
            ProbeAnswer::Printed(out) => {
                assert!(out.as_str().contains("target_arch=\"aarch64\"\n"), "unexpected cfg output: {}", out.as_str());
                assert!(out.as_str().contains("unix\n"), "unexpected cfg output: {}", out.as_str());
                Ok(())
            }
            other => Err(std::format!("expected ProbeAnswer::Printed for PrintKind::Cfg, got {other:?}")),
        }
    }
}
