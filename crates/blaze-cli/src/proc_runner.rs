//! The command's proc-macro runner: the ONE path a function-like, attribute or derive proc
//! macro is expanded by, wherever its call is written (an item, a body): blaze-proc-macro's
//! hook, `ProcMacros::run`, which keys the call by the module's digest, the exported
//! macro, the calling edition and the call's input tokens (`record::base_key`, rule 21), finds
//! its record or runs the native shared-library module under `Limits::STANDARD` (rules 9, 10)
//! and keeps the answer (rule 51).
//!
//! Why it is here (pm-small, 2026-11-16 20:05, port27/tempo-deps/pm-6.out): `blaze check`
//! never registered a macro crate with the hook, so the names job's `JobTexts` answered
//! `SourceTexts::proc_macro_key` with the trait's default `None`, the macro crate's items
//! record held no runner key, and a body call of `mac::same!` was lowered through
//! `blaze_scope::resolve::definition_of`'s `MacroBody::Proc` arm with `runner: None`: the
//! finding "its source makes no definition: NoDefinition { shape: FnLike, name: \"same\" }".
//! And the body check's `Store::sources` was never set, so even with a key every body proc
//! macro was refused.
//!
//! A macro crate's key is its MODULE IDENTITY's (`hook::crate_key` of `module::module_key`),
//! the identity made by the same function the `MacroModule` task looks the module up by
//! (`blaze_world::procs::identify_files` over the member's `MacroFiles` row, macros.rs), so a
//! lookup, a definition and a run name one module (rule 30). The key is a function of the
//! identity alone (sources, dependency closure, features), never of whether the store holds
//! the module: a crate whose module is missing is registered all the same, each of its calls
//! is refused by the hook, and the `MacroModule` task's failure names the crate and the command
//! that builds its module (rule 3, 19), never `NoDefinition`.
//!
//! A call is routed by the calling crate's index in the names world, and the macro reads that
//! crate's own environment (`CrateEnv`, per unit: a package's lib and bin are two callers),
//! through proc_env.rs (macro-env-per-unit).
//!
//! Made once a command on the main thread, by the first `CrateScope` task after the names
//! world ([`make`], held in `Names`), and lent read-only to the pool's names and body jobs.
//! The calling crate's package (what the macro is shown) is where the names world placed it
//! (proc_callers.rs): a checkout folder, or a fetched package's record read in place.

use blaze_expand::{Edition, HostAsk, HostError, HostWhy, MacroDefinition, ProcCall, Produced};
use blaze_id::CrateItemKey;
use blaze_own::Alloc;

/// What the command gives [`make`]: the lock as read (its packages are what the dependency
/// closure of a module identity is walked over) and the macro crates' place (the home holding the module
/// store, the checkout, the members' folders and their `MacroFiles` rows).
pub(crate) struct MacroSide<'s, 'p, 'r> {
    pub reflect_patches: blaze_proc_macro::hook::ComptimePatch,
    pub elided_macros: &'s [blaze_ids::ContentId],
    pub lock: &'s crate::fetch::Lockfile<'s>,
    pub place: crate::macros::Place<'p, 'r>,
    /// Shared lazy command-level probe/pin handle so proc-macro module lookup matches
    /// `macros::list` and `native_module_compile` when a proc-macro has dependency build scripts.
    pub probes: crate::scripts::CommandProbes<'s>,
    /// Producer identity of the `Scripts` compiler pipeline (folded into proc-macro module keys
    /// so upgraded `blaze` builds never reuse an older `blaze`'s shared libraries, Issue #3075).
    pub scripts_producer: blaze_ids::producer::ProducerId<blaze_ids::producer::Scripts>,
    /// The process's heap, handed from `main` (`FetchEnv::heap`): the runtime's.
    pub heap: &'static blaze_own::Heap,
}

/// Why the runner could not be made: names what and where (rule 19).
#[derive(Debug)]
pub(crate) enum MakeError {
    /// The binary was built without the `sandbox` feature: no proc macro can run.
    NoSandbox,
    /// No home: the module store is under it.
    NoHome,
    /// The module store could not be listed (its git folders).
    Store(std::string::String),
    /// The native proc-macro runtime could not be made.
    Runtime(std::string::String),
    /// A macro crate whose module is in the store and could not be read.
    Module { krate: std::string::String, why: std::string::String },
    /// The command's derived-fact pin setting for dependency build scripts could not be opened.
    Probes(crate::scripts::ProbeSetupError),
    /// The lazy caller pack opener could not reserve room on the command heap.
    Trees(&'static str),
    Allocation(&'static str, blaze_own::AllocFailure),
}

impl core::fmt::Display for MakeError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            MakeError::NoSandbox => f.write_str("this blaze was built without the proc-macro sandbox (feature `sandbox`), so no proc macro can run"),
            MakeError::NoHome => f.write_str("no home: the proc-macro module store is under it, and HOME is not set"),
            MakeError::Store(why) => write!(f, "the proc-macro module store: {why}"),
            MakeError::Runtime(why) => write!(f, "the native proc-macro runtime: {why}"),
            MakeError::Module { krate, why } => write!(f, "the proc-macro module of {krate} could not be read: {why}"),
            MakeError::Probes(why) => write!(f, "{why}"),
            MakeError::Trees(why) => write!(f, "the proc-macro runner's lazy pack table: {why}"),
            MakeError::Allocation(table, why) => write!(f, "allocating proc-macro {table}: {why}"),
        }
    }
}

/// Where [`ProcRunner::keep`] writes: the store [`make`] opens under the home.
pub(crate) const ANSWERS_STORE: &str = "<home>/.blaze/proc-macro/expansions";

/// The expansion records' folder beneath scripts.rs `STORE_UNDER_HOME` ([`make`] joins it; the
/// layout's row, layout.rs, is this joined, a test holds [`ANSWERS_STORE`] to it).
#[cfg_attr(not(any(test, feature = "sandbox")), expect(dead_code, reason = "only the sandboxed `make` opens the expansions; layout.rs's test reads it"))]
pub(crate) const EXPANSIONS: &str = "proc-macro/expansions";

/// The answers this command's proc-macro calls made could not be written to their store
/// ([`ProcRunner::keep`]): names the store and the record that refused (rule 19). The command
/// fails with it, never quietly leaving the next command to run the calls again (rule 3).
#[derive(Debug)]
pub(crate) struct KeepError {
    pub error: blaze_proc_macro::record::RecordError,
}

impl core::fmt::Display for KeepError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "the proc-macro answers of this command could not be written to their store ({ANSWERS_STORE}): {}", self.error)
    }
}

#[cfg(feature = "sandbox")]
pub(crate) use with_sandbox::{ProcRunner, make};
#[cfg(all(test, feature = "sandbox"))]
pub(crate) use with_sandbox::TestProcEnv;
#[cfg(not(feature = "sandbox"))]
pub(crate) use without_sandbox::{ProcRunner, make};

#[cfg(feature = "sandbox")]
mod with_sandbox {
    use super::{
        Alloc, CrateItemKey, Edition, HostAsk, HostError, HostWhy, MacroDefinition, MacroSide,
        MakeError, ProcCall, Produced,
    };

    use std::alloc::Global;
    use std::sync::Arc;

    use blaze_own::cap::{String, Vec};
    use blaze_own::{DropWith, Heap, LinearGuard};
    use blaze_proc_macro::hook::{ProcMacros, RunRefused, crate_key};
    use blaze_proc_macro::module::{LockedPackages, ModuleError, module_key, read_module};
    use blaze_proc_macro::sandbox::Package;
    use blaze_world::crate_list::{CrateGraph, CrateList};
    use blaze_world::procs::files::{PackageAt, sandbox_files};
    use blaze_world::procs::{git_folders, identify};

    // The pool shares these owners. Keep the Sync heap grant, deriving its local
    // allocation handle only on the thread constructing or releasing the buffer.
    type HeapOwner<T> = LinearGuard<(T, &'static Heap), fn((T, &'static Heap))>;

    fn heap_owner<T: DropWith<Alloc<'static>>>(#[blaze::consumes] value: T, heap: &'static Heap) -> HeapOwner<T> {
        fn release<T: DropWith<Alloc<'static>>>(#[blaze::consumes] (value, heap): (T, &'static Heap)) {
            value.drop_with(heap.alloc());
        }
        let cleanup: fn((T, &'static Heap)) = release::<T>;
        LinearGuard::new((value, heap), cleanup)
    }

    struct CallerError(HeapOwner<String>);

    enum CallerFailure<'a> {
        Missing,
        Build(&'a str),
    }

    /// Shared sandbox package handle for one calling crate.
    struct CallerPkg(Arc<Package>);

    /// Per-crate lazy sandbox package table: constructs each calling crate's `Package` (files +
    /// `CrateEnv`) on first proc-macro invocation in that crate, instead of eagerly building all
    /// 1,200+ crates up front in `proc_runner::make`.
    struct LazyCallers {
        slots: HeapOwner<Vec<bstd::sync::PublishOnce<Result<CallerPkg, CallerError>>>>,
        list: CrateList<'static>,
        placed: HeapOwner<Vec<(blaze_manifest::lock::LockId, blaze_world::Place<'static>)>>,
        package_of: HeapOwner<Vec<Option<blaze_manifest::lock::LockId>>>,
        checkout: HeapOwner<String>,
        heap: &'static blaze_own::Heap,
    }

    impl LazyCallers {
        fn new(
            list: CrateList<'static>,
            names: &crate::names::NamesWorld<'_>,
            checkout: &str,
            heap: &'static blaze_own::Heap,
        ) -> Result<LazyCallers, MakeError> {
            let graph = names.graph();
            let world = names.world();
            with alloc = heap.alloc() {
                let mut slots = heap_owner(Vec::try_with_capacity(list.len())
                    .map_err(|why| MakeError::Allocation("callers table", why))?, heap);
                slots.0.extend_from_iter((0..list.len()).map(|_| bstd::sync::PublishOnce::new()));
                let mut package_of = heap_owner(Vec::try_with_capacity(world.crates.len())
                    .map_err(|why| MakeError::Allocation("caller packages", why))?, heap);
                package_of.0.extend_from_iter(world.crates.iter().map(|krate| match krate.origin {
                    blaze_world::Origin::Unit(unit) => graph.units.get(unit.index()).map(|u| u.package),
                    blaze_world::Origin::Toolchain(_) => None,
                }));
                let checkout = heap_owner(String::try_from_str(checkout)
                    .map_err(|why| MakeError::Allocation("checkout path", why))?, heap);
                let places = names.proc_places(heap.shared());
                let mut placed = heap_owner(Vec::try_with_capacity(places.len())
                    .map_err(|why| MakeError::Allocation("caller package locations", why))?, heap);
                placed.0.extend_from_iter(places);
                Ok(LazyCallers { slots, list, placed, package_of, checkout, heap })
            }
        }

        fn keep_err(&self, words: &str) -> CallerError {
            with alloc = self.heap.alloc() {
                CallerError(heap_owner(String::from_str(words), self.heap))
            }
        }

        fn of(&self, cx: &bstd::cx::Cx, packs: crate::job_texts::Packs<'_>, krate: usize) -> Result<&CallerPkg, CallerFailure<'_>> {
            let slot = self.slots.0.get(krate).ok_or(CallerFailure::Missing)?;
            let got = match slot.get() {
                Some(got) => got,
                None => {
                    let built = self.build(cx, packs, krate);
                    let _ = slot.set(built);
                    slot.get().ok_or(CallerFailure::Build("proc-macro caller slot was not published"))?
                }
            };
            got.as_ref().map_err(|CallerError(words)| CallerFailure::Build(words.0.as_str()))
        }

        fn build(&self, cx: &bstd::cx::Cx, packs: crate::job_texts::Packs<'_>, krate: usize) -> Result<CallerPkg, CallerError> {
            let pkg = self.list.package(krate);
            let kname = CrateGraph::name(&self.list, krate);
            let frame = bstd::mem::Frame::with_reserve(1 << 20, bstd::mem::Tag::Other)
                .map_err(|_| self.keep_err("could not reserve scratch frame for proc-macro caller setup"))?;
            let fail = |args: core::fmt::Arguments<'_>| -> CallerError {
                let words = blaze_own::text::format(&frame, core::format_args!("{pkg} (crate {kname}): {args}"));
                self.keep_err(words.as_str())
            };
            let checkout = self.checkout.0.as_str();
            let files = if CrateGraph::toolchain(&self.list, krate) {
                sandbox_files(PackageAt::Toolchain).map_err(|e| fail(format_args!("{e}")))?
            } else if let Some(place) = self.package_of.0.get(krate).copied().flatten().and_then(|pkg_id| blaze_cli_core::proc_callers::placed_of(&self.placed.0, pkg_id)) {
                blaze_cli_core::proc_callers::shown(place, checkout, self.heap.shared()).map_err(|e| fail(format_args!("{e}")))?
            } else if self.list.member(krate) {
                let dir = self.list.shown_from(krate).strip_prefix("/0/").unwrap_or("").trim_end_matches('/');
                blaze_cli_core::proc_callers::shown(blaze_world::Place::Checkout { dir }, checkout, self.heap.shared())
                    .map_err(|e| fail(format_args!("{e}")))?
            } else if let Some(rest) = self.list.shown_from(krate).strip_prefix("/0/") {
                let dir = rest.trim_end_matches('/');
                blaze_cli_core::proc_callers::shown(blaze_world::Place::Path { dir }, checkout, self.heap.shared())
                    .map_err(|e| fail(format_args!("{e}")))?
            } else {
                let shown_from = self.list.shown_from(krate);
                let rest = shown_from.strip_prefix('/').ok_or_else(|| fail(format_args!("invalid shown_from `{shown_from}`")))?;
                let (tree_str, dir_rest) = rest.split_once('/').ok_or_else(|| fail(format_args!("invalid shown_from `{shown_from}`")))?;
                let tree: usize = tree_str.parse().map_err(|_| fail(format_args!("invalid tree index in `{shown_from}`")))?;
                let dir = dir_rest.trim_end_matches('/');
                let view = match packs {
                    crate::job_texts::Packs::SyncLazy(lazy, fs) => lazy.tree(cx, fs, &frame, tree)
                        .ok_or_else(|| match lazy.refused() {
                            Some(why) => fail(format_args!("{why}")),
                            None => fail(format_args!("tree {tree} is not in the crate list")),
                        })?,
                    crate::job_texts::Packs::Shared(shared) => shared.tree(cx, &frame, tree)
                        .ok_or_else(|| match shared.refused() {
                            Some(why) => fail(format_args!("{why}")),
                            None => fail(format_args!("tree {tree} is not in the crate list")),
                        })?,
                    crate::job_texts::Packs::Open(_) | crate::job_texts::Packs::OnFirstRead(_) => {
                        return Err(fail(format_args!("the names world never placed its package, so a proc macro called in it cannot be shown its files")));
                    }
                };
                blaze_cli_core::proc_callers::shown(blaze_world::Place::Pack { view, dir }, checkout, self.heap.shared())
                    .map_err(|e| fail(format_args!("{e}")))?
            };
            let erased = blaze_own::Erased::new(&frame);
            let env = blaze_scope::crate_env::CrateEnv::of(self.list.env_facts(krate), erased.handle())
                .map_err(|e| fail(format_args!("{e}")))?;
            let package = blaze_cli_core::proc_env::unit_package(&env, files).map_err(|error| match error {
                blaze_cli_core::proc_env::UnitPackageError::Env(why) => fail(format_args!("the variables a proc macro called in it is shown: {why}")),
                blaze_cli_core::proc_env::UnitPackageError::Seen(why) => fail(format_args!("{why}")),
            })?;
            Ok(CallerPkg(Arc::new(package)))
        }
    }

    /// The runner: see the module's doc.
    pub(crate) struct ProcRunner<'r> {
        procs: ProcMacros<'r>,
        /// Each macro crate by its world index: its key. Sorted by index.
        keys: HeapOwner<Vec<(usize, CrateItemKey)>>,
        /// Each macro crate's package name by its runner key, sorted by key (for live status).
        crate_names: HeapOwner<Vec<(CrateItemKey, HeapOwner<String>)>>,
        /// Each crate's package as the macro is shown it, constructed lazily by world index.
        callers: LazyCallers,
    }

    fn sort_crate_names(names: &mut Vec<(CrateItemKey, HeapOwner<String>)>) {
        names.as_mut_slice().sort_unstable_by_key(|(key, _)| *key);
        let mut previous = None;
        names.retain_mut(|(key, _)| previous.replace(*key) != Some(*key));
    }

    impl<'r> ProcRunner<'r> {
        /// The runner key of the proc-macro crate at world index `krate`: what its items record
        /// holds and its definitions carry. `None`: no macro crate at that index (or one with
        /// no module identity, which the `MacroModule` task names).
        pub(crate) fn key_of(&self, krate: usize) -> Option<CrateItemKey> {
            let keys = self.keys.0.as_slice();
            let Ok(at) = keys.binary_search_by_key(&krate, |(k, _)| *k) else { return None };
            keys.get(at).map(|(_, key)| *key)
        }

        /// The macros the built module of the proc-macro crate at world index `krate` declares to
        /// the host:
        /// - `Ok(Some(exports))` when its module is present in the store (including an empty slice
        ///   when the module exports zero macros),
        /// - `Ok(None)` when `krate` is not a registered proc-macro crate,
        /// - `Err(error)` when `krate` is registered but its module is missing or unreadable (never
        ///   silently collapsed to `Ok(None)`, rule 3).
        pub(crate) fn exports_of(&self, krate: usize) -> Result<Option<&[blaze_proc_macro::module::Exported]>, &ModuleError> {
            let Some(key) = self.key_of(krate) else {
                return Ok(None);
            };
            self.procs.exports(key)
        }

        /// Package name of the proc-macro crate that defines `def` (for live status attribution).
        pub(crate) fn crate_name(&self, def: &MacroDefinition<'_>) -> Option<&str> {
            let blaze_expand::MacroKind::ProcMacro { krate, .. } = def.kind() else {
                return None;
            };
            let names = self.crate_names.0.as_slice();
            let Ok(at) = names.binary_search_by_key(&krate, |(key, _)| *key) else { return None };
            names.get(at).map(|(_, name)| name.0.as_str())
        }

        /// Runs the proc macro `def` on `call`, written in the crate at index `krate` of the
        /// names world, at `edition`: through `ProcMacros::run` alone, shown that crate's own
        /// package and variables (a lib's and a bin's of one package are two). A caller with no
        /// package here is refused (the macro is never shown another crate's). A run that
        /// stopped holds its error, naming what stopped it ([`RunRefused`]).
        pub(crate) fn run<'a>(
            &self,
            cx: &bstd::cx::Cx,
            packs: crate::job_texts::Packs<'_>,
            krate: usize,
            edition: Edition,
            def: &MacroDefinition<'_>,
            call: ProcCall<'_>,
            alloc: Alloc<'a>,
        ) -> Result<Produced<'a>, RunRefused> {
            let Ok(package) = self.callers.of(cx, packs, krate) else {
                return Err(RunRefused { host: HostError { ask: HostAsk::ProcMacro, why: HostWhy::Refused }, call: None });
            };
            self.procs.run_why(def, &call, edition, &package.0, alloc)
        }

        /// Why `def` cannot run, called in the crate at index `krate`, in words naming the
        /// macro's crate (blaze-proc-macro `ProcMacros::refusal_of`): a caller with no package
        /// here, or the module the store holds or lacks under the key asked. `None`: nothing
        /// about the module stops it.
        pub(crate) fn unusable(&self, cx: &bstd::cx::Cx, packs: crate::job_texts::Packs<'_>, krate: usize, def: &MacroDefinition<'_>) -> Option<std::string::String> {
            if let Err(failure) = self.callers.of(cx, packs, krate) {
                return Some(match failure {
                    CallerFailure::Missing => std::format!("the calling crate (index {krate} of the names world) was given no package, so no proc macro runs for it (proc_env.rs)"),
                    CallerFailure::Build(why) => why.into(),
                });
            }
            self.procs.refusal_of(def).map(|finding| finding.to_string())
        }

        /// The answers this command's calls ran, written to the answers store
        /// ([`super::ANSWERS_STORE`]) once every stage that expands (names, heads, bodies) is
        /// done: each crate whose calls ran something new has its results table written again,
        /// whole (blaze-proc-macro `ProcMacros::keep_all`), so the next command finds each call
        /// by its key and reads its answer instead of running the macro (rule 77). A crate with
        /// nothing new is not written. Before lane M14 nothing called it: every command expanded
        /// every proc macro again.
        pub(crate) fn keep(&self) -> Result<blaze_proc_macro::hook::KeptAll, super::KeepError> {
            self.procs.keep_all().map_err(|error| super::KeepError { error })
        }

        /// The command's macro-module loads so far: the profile's `macro modules` line.
        pub(crate) fn module_loads(&self) -> blaze_proc_macro::host::ModuleLoads {
            self.procs.module_loads()
        }

        pub(crate) fn reflect_patch_stats(&self) -> blaze_proc_macro::comptime_patch::ComptimePatchStats {
            self.procs.comptime_patch_stats()
        }
    }

    /// Owned test fixture backing [`ProcRunner`] instances for unit tests with zero `Box::leak`:
    /// owns the native proc-macro runtime and expansion record store on the test's stack and lends them
    /// to each [`ProcRunner<'r>`] created via [`Self::runner`].
    #[cfg(test)]
    pub(crate) struct TestProcEnv {
        runtime: blaze_proc_macro::host::Runtime,
        records: blaze_proc_macro::record::DirStore,
        heap: &'static blaze_own::Heap,
    }

    #[cfg(test)]
    impl TestProcEnv {
        pub(crate) fn new(heap: &'static blaze_own::Heap) -> Self {
            let runtime = blaze_proc_macro::host::Runtime::new(heap).expect("test native proc-macro runtime");
            let sim_io = bstd::io::Io::sim(1);
            let sim_root = sim_io.need_fs().expect("sim fs").root();
            let records = blaze_proc_macro::record::DirStore::expansions(sim_io.spawner(), sim_io.boot().ok(), &sim_root);
            Self { runtime, records, heap }
        }

        pub(crate) fn runner<'r>(
            &'r self,
            entries: std::vec::Vec<(usize, CrateItemKey, &str, Result<blaze_proc_macro::module::ModuleRecord, ModuleError>)>,
        ) -> ProcRunner<'r> {
            use blaze_world::crate_list::{HEADER_LEN, NONE, VERSION};

            static EMPTY_LIST_BYTES: [u8; HEADER_LEN] = {
                let mut buf = [0u8; HEADER_LEN];
                buf[0] = b'B';
                buf[1] = b'Z';
                buf[2] = b'C';
                buf[3] = b'L';
                let ver = VERSION.to_le_bytes();
                buf[4] = ver[0];
                buf[5] = ver[1];
                let none = NONE.to_le_bytes();
                let mut i = 0;
                while i < 5 {
                    let off = 20 + i * 4;
                    buf[off] = none[0];
                    buf[off + 1] = none[1];
                    buf[off + 2] = none[2];
                    buf[off + 3] = none[3];
                    i += 1;
                }
                buf
            };
            let list = CrateList::open(&EMPTY_LIST_BYTES).expect("valid empty BZCL header");
            let mut procs = ProcMacros::new(blaze_proc_macro::hook::ProcMacrosOpts {
                runtime: &self.runtime,
                store: &self.records,
                limits: blaze_proc_macro::host::Limits::STANDARD,
                comptime_patch: blaze_proc_macro::hook::ComptimePatch::On,
            });
            let mut keys = heap_owner(Vec::new(), self.heap);
            let mut crate_names = heap_owner(Vec::new(), self.heap);
            for (at, key, name, module) in entries {
                procs.add_crate(key, name, "0.1.0", module);
                with alloc = self.heap.alloc() { keys.0.push((at, key)); }
                with alloc = self.heap.alloc() {
                    crate_names.0.push((key, heap_owner(String::from_str(name), self.heap)));
                }
            }
            keys.0.as_mut_slice().sort_unstable_by_key(|(at, _)| *at);
            sort_crate_names(&mut crate_names.0);
            let callers = LazyCallers {
                slots: heap_owner(Vec::new(), self.heap),
                list,
                placed: heap_owner(Vec::new(), self.heap),
                package_of: heap_owner(Vec::new(), self.heap),
                checkout: heap_owner(String::new(), self.heap),
                heap: self.heap,
            };
            ProcRunner { procs, keys, crate_names, callers }
        }
    }

    /// The runner for `names`' world: each proc-macro crate of a unit registered by its module
    /// identity, its module read from `<home>/.blaze` (a missing one kept for its calls),
    /// expansion records kept under `<home>/.blaze/proc-macro/expansions`, and each calling
    /// crate's sandbox package built lazily on first proc-macro call in that crate.
    pub(crate) fn make(cx: &bstd::cx::Cx, names: &crate::names::NamesWorld<'_>, list: CrateList<'static>, side: &MacroSide<'_, '_, '_>) -> Result<&'static ProcRunner<'static>, MakeError> {
        let home_root = side.place.home_root.ok_or(MakeError::NoHome)?;
        let modules = home_root.store_dir();
        let locked = LockedPackages::of(side.lock.lock);
        let folders = git_folders(&modules).map_err(|e| MakeError::Store(e.to_string()))?;
        // The process's heap, handed from `main` through the side (D102, D120).
        let runtime = blaze_proc_macro::host::Runtime::new(side.heap).map_err(|e| MakeError::Runtime(e.to_string()))?;
        let runtime: &'static blaze_proc_macro::host::Runtime = std::boxed::Box::leak(std::boxed::Box::new_in(runtime, Global));
        let fs_root = side.probes.fs_root(cx).map_err(MakeError::Probes)?;
        let expansions_path = modules.join(super::EXPANSIONS);
        let expansions_str = expansions_path.to_str().ok_or_else(|| MakeError::Store("expansion store path is not UTF-8".into()))?;
        let records = blaze_proc_macro::record::DirStore::expansions_under(&fs_root, expansions_str)
            .map_err(|e| MakeError::Store(blaze_proc_macro::record::home_why_str(&e.why).into()))?;
        let records: &'static blaze_proc_macro::record::DirStore = std::boxed::Box::leak(std::boxed::Box::new_in(records, Global));
        let mut procs = ProcMacros::new(blaze_proc_macro::hook::ProcMacrosOpts {
            runtime,
            store: records,
            limits: blaze_proc_macro::host::Limits::STANDARD,
            comptime_patch: side.reflect_patches,
        });
        let world = names.world();
        let graph = names.graph();
        let mut keys = heap_owner(Vec::new(), side.heap);
        let mut crate_names = heap_owner(Vec::new(), side.heap);
        let mut register_name = |key, name: &str| -> Result<(), MakeError> {
            with alloc = side.heap.alloc() {
                let name = String::try_from_str(name).map_err(|why| MakeError::Allocation("crate name", why))?;
                crate_names.0.try_push((key, heap_owner(name, side.heap)))
                    .map_err(|err| MakeError::Allocation("crate names", err.why))
            }
        };
        let callers = LazyCallers::new(list, names, side.place.checkout, side.heap)?;
        let compiler_id = crate::producers::proc_macro_compiler_id(side.scripts_producer);
        let check_elision = side.reflect_patches == blaze_proc_macro::hook::ComptimePatch::On
            && !side.elided_macros.is_empty();
        let alloc = side.heap.alloc();
        let mut registered = crate::guarded::guard(blaze_hash::cap::Set::new(), alloc);
        for (at, krate) in world.crates.iter().enumerate() {
            let blaze_world::Origin::Unit(unit) = krate.origin else { continue };
            if !krate.proc_macro {
                continue;
            }
            let unit_id = unit;
            let index = unit.index();
            let unit = graph.units.get(index).ok_or(MakeError::Trees("proc-macro unit is outside the graph"))?;
            if check_elision && side.elided_macros.binary_search(&crate::macros::subject(unit)).is_ok()
            {
                let name = unit.name.as_str();
                let version = unit.version.as_str();
                let key = crate::macros::elided_crate_key(name, version);
                let first = with alloc = alloc { registered.0.insert(key) };
                if first {
                    if !procs.add_elided_crate(key, name, version) {
                        return Err(MakeError::Module {
                            krate: std::format!("{name} {version}"),
                            why: "planned reflect patch has no synthetic exports".into(),
                        });
                    }
                    register_name(key, name)?;
                }
                with alloc = alloc { keys.0.try_push((at, key)) }
                    .map_err(|err| MakeError::Allocation("keys", err.why))?;
                continue;
            }
            let identity = identify(side.lock.lock, &locked, &folders, graph, unit, compiler_id.as_str(), |id| Ok(side.place.member_files(id)), side.heap.alloc()).map_err(|e| MakeError::Store(e.to_string()))?;
            // No identity: the `MacroModule` task's failure names the crate; it gets no key.
            let Ok(identity) = identity else { continue };
            let Ok(identity) = identity.with_unit_features(side.lock.lock, graph, unit.package, |dep_id| side.place.member_files(dep_id), side.heap.alloc()) else {
                continue;
            };
            // Isolate per-macro dependency-probe failures just like `Unidentified` above: a
            // failure on one dependent proc-macro never blocks unrelated proc-macros in this
            // runner; that crate gets no key here and its own `MacroModule` task reports the error.
            let identity = match crate::native_module_compile::unit_has_dep_build_scripts(graph, unit_id, true, side.heap.shared()) {
                Ok(true) => match side.probes.dep_probe_identity_hex(cx) {
                    Ok(hex) => identity.with_dep_probes(hex.as_str()),
                    Err(_) => continue,
                },
                Ok(false) => identity,
                Err(_) => continue,
            };
            let (key, module) = identity.with_id(|id| (crate_key(&module_key(id)), read_module(&modules, id)));
            let module = module.map_err(|error| crate::macros::module_lookup_error(&modules, &identity, error));
            match &module {
                Ok(_) | Err(ModuleError::Missing { .. }) => {}
                Err(error) => {
                    return Err(MakeError::Module { krate: std::format!("{} {}", identity.package, identity.version), why: error.to_string() });
                }
            }
            procs.add_crate_from_store(&modules, key, &identity.package, &identity.version, module);
            if check_elision {
                with alloc = alloc { registered.0.insert(key); }
            }
            with alloc = alloc { keys.0.try_push((at, key)) }
                .map_err(|err| MakeError::Allocation("keys", err.why))?;
            register_name(key, identity.package.as_str())?;
        }
        sort_crate_names(&mut crate_names.0);
        let runner = ProcRunner { procs, keys, crate_names, callers };
        Ok(std::boxed::Box::leak(std::boxed::Box::new_in(runner, Global)))
    }

}

#[cfg(not(feature = "sandbox"))]
mod without_sandbox {
    use super::{
        Alloc, CrateItemKey, Edition, MacroDefinition, MacroSide, MakeError, ProcCall, Produced,
    };

    /// No sandbox in this binary: never made ([`make`] refuses), so it has no value.
    pub(crate) enum ProcRunner<'r> {
        #[expect(dead_code, reason = "uninhabited stand-in: the lifetime of the real runner")]
        Never(core::convert::Infallible, core::marker::PhantomData<&'r ()>),
    }

    impl ProcRunner<'_> {
        pub(crate) fn key_of(&self, _krate: usize) -> Option<CrateItemKey> {
            match self {
                ProcRunner::Never(never, _) => match *never {},
            }
        }

        pub(crate) fn exports_of(&self, _krate: usize) -> Result<Option<&[blaze_proc_macro::module::Exported]>, &blaze_proc_macro::module::ModuleError> {
            match self {
                ProcRunner::Never(never, _) => match *never {},
            }
        }

        pub(crate) fn crate_name(&self, _def: &MacroDefinition<'_>) -> Option<&str> {
            match self {
                ProcRunner::Never(never, _) => match *never {},
            }
        }

        pub(crate) fn run<'a>(&self, _: &bstd::cx::Cx, _: crate::job_texts::Packs<'_>, _: usize, _: Edition, _: &MacroDefinition<'_>, _: ProcCall<'_>, _: Alloc<'a>) -> Result<Produced<'a>, blaze_proc_macro::hook::RunRefused> {
            match self {
                ProcRunner::Never(never, _) => match *never {},
            }
        }

        pub(crate) fn unusable(&self, _: &bstd::cx::Cx, _: crate::job_texts::Packs<'_>, _: usize, _: &MacroDefinition<'_>) -> Option<std::string::String> {
            match self {
                ProcRunner::Never(never, _) => match *never {},
            }
        }

        pub(crate) fn keep(&self) -> Result<blaze_proc_macro::hook::KeptAll, super::KeepError> {
            match self {
                ProcRunner::Never(never, _) => match *never {},
            }
        }

        pub(crate) fn module_loads(&self) -> blaze_proc_macro::host::ModuleLoads {
            match self {
                ProcRunner::Never(never, _) => match *never {},
            }
        }

        pub(crate) fn reflect_patch_stats(&self) -> blaze_proc_macro::comptime_patch::ComptimePatchStats {
            match self {
                ProcRunner::Never(never, _) => match *never {},
            }
        }
    }

    pub(crate) fn make(_: &bstd::cx::Cx, _: &crate::names::NamesWorld<'_>, _: blaze_world::crate_list::CrateList<'static>, _: &MacroSide<'_, '_, '_>) -> Result<&'static ProcRunner<'static>, MakeError> {
        Err(MakeError::NoSandbox)
    }
}
