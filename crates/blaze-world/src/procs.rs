//! Which proc-macro crates a build reaches and the module each one runs: the one home of the
//! proc-macro hook's registration, for every caller (blaze-world's `names` example, blaze-real's
//! `names_load`, and the command line's `MacroModule` task once it is wired). A module is never
//! compiled here: it is looked up in the module store the bootstrap tool (`proc_macro_modules`)
//! fills.

/// The files a macro called in a crate is shown: that crate's own package, whoever it is.
pub mod files;

use core::ops::Bound::{Included, Unbounded};
use std::{collections::BTreeMap, format, fs, io};
use std::path::{Path, PathBuf};
use std::string::{String, ToString};
use std::vec::Vec;

#[cfg(feature = "procs-run")]
use blaze_id::CrateItemKey;
use blaze_manifest::lock::{Checksum, Lock, LockId, LockSource};
use blaze_own::{Alloc, DropWith, Erased, cap::{self, BitCol}};
#[cfg(feature = "procs-run")]
use blaze_proc_macro::hook::{AddError, ProcMacros};
use blaze_proc_macro::module::{ClosureError, CrateId, LockedPackages, ModuleError, Source};
use blaze_unit_graph::{Unit, UnitId};

/// Why a macro crate's module identity could not be made: its module is not looked up, one
/// finding per crate.
#[derive(Debug)]
pub enum Unidentified {
    /// A git macro crate whose folder in the repository no module of the store names (the
    /// lock does not say it).
    GitFolderUnknown { package: String, version: String },
    /// A path macro crate whose folder the caller did not give.
    PathWithoutFolder { package: String, version: String },
    /// Its dependency closure could not be read from the lock.
    Closure(ClosureError),
}

impl core::fmt::Display for Unidentified {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Unidentified::GitFolderUnknown { package, version } => {
                write!(f, "{package} {version}: a git macro crate whose folder in its repository no module of the store names")
            }
            Unidentified::PathWithoutFolder { package, version } => write!(f, "{package} {version}: a path macro crate whose folder was not given"),
            Unidentified::Closure(error) => write!(f, "{error}"),
        }
    }
}

/// A macro crate's module identity, owned: what its module key is the digest of.
#[derive(Clone, Debug)]
pub struct MacroIdentity {
    pub package: String,
    pub version: String,
    source: OwnedSource,
    deps: String,
    features: Vec<String>,
    compiler: String,
}

#[derive(Clone, Debug)]
enum OwnedSource {
    Registry(String),
    Git { commit: String, path: String },
    Path(String),
}

impl MacroIdentity {
    /// `f` over the borrowed identity blaze-proc-macro keys by.
    pub fn with_id<R>(&self, f: impl FnOnce(&CrateId<'_>) -> R) -> R {
        let features: Vec<&str> = self.features.iter().map(String::as_str).collect();
        let source = match &self.source {
            OwnedSource::Registry(checksum) => Source::Registry { checksum },
            OwnedSource::Git { commit, path } => Source::Git { commit, path },
            OwnedSource::Path(files_sha256) => Source::Path { files_sha256 },
        };
        f(&CrateId {
            name: &self.package,
            version: &self.version,
            source,
            deps: &self.deps,
            features: &features,
            compiler: &self.compiler,
        })
    }

    /// Folds the resolved host-unit dependency closure's unified features (bound to
    /// each package's source pin) into this identity's `deps` digest so enabling, removing, or
    /// swapping features across dependencies (including same-name/same-version packages from
    /// different sources and dependency build-scripts) invalidates the proc-macro module key
    /// (rule 21). Refuses mismatched `wasm_graph` roots and unpinned reachable path dependencies
    /// with [`Unidentified::Closure`].
    pub fn with_unit_features<D: AsRef<str>, A: core::alloc::Allocator + Copy>(
        mut self,
        lock: &Lock<'_>,
        unit_graph: &blaze_unit_graph::UnitGraph<'_>,
        package: LockId,
        path_files: impl FnMut(LockId) -> Option<D>,
        alloc: A,
    ) -> Result<Self, Unidentified> {
        let folded = blaze_proc_macro::module::deps_with_unit_features(&self.deps, lock, unit_graph, package, &self.features, path_files, alloc)
            .map_err(Unidentified::Closure)?;
        self.deps.clear();
        self.deps.push_str(folded.as_str());
        Ok(self)
    }

    /// Folds the 64-hex digest of dependency build-script probe/pin inputs into `self.deps`
    /// when this proc-macro's dependency closure runs dependency build scripts
    /// (rule 21: changes to C-probe clang/SDK identity or derived-fact pins invalidate cached
    /// proc-macro modules).
    pub fn with_dep_probes(mut self, probes_hex: &str) -> Self {
        self.deps.push_str("\ndep-probes ");
        self.deps.push_str(probes_hex);
        self.deps = blaze_proc_macro::module::sha256_hex(self.deps.as_bytes());
        self
    }
}

/// Git folders by `name version commit`, plus `name version` when all commits agree. Read from the
/// module store's `identity` files (the lock does not name a git package's folder).
pub fn git_folders(modules: &Path) -> Result<BTreeMap<String, String>, ProcsError> {
    let listing = modules.join("proc-macro/modules");
    let mut git_folders: BTreeMap<String, String> = BTreeMap::new();
    let listed = match fs::read_dir(&listing) {
        Ok(listed) => listed,
        // An empty store: no module, so no git folder either.
        Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(git_folders),
        Err(error) => return Err(ProcsError::Store { at: listing, error }),
    };
    let mut identities = Vec::new();
    for entry in listed {
        let entry = match entry {
            Ok(entry) => entry,
            Err(error) => return Err(ProcsError::Store { at: listing, error }),
        };
        if matches!(entry.file_name().to_str(), Some(n) if n.starts_with('.')) {
            continue;
        }
        identities.push(entry.path().join("identity"));
    }
    // Directory order must not select the first malformed or conflicting identity.
    identities.sort_unstable();
    for at in identities {
        // A module folder without an identity file is not a git module's: only those name one.
        let identity = match fs::read_to_string(&at) {
            Ok(identity) => identity,
            Err(error) if error.kind() == io::ErrorKind::NotFound => continue,
            Err(error) => return Err(ProcsError::Store { at, error }),
        };
        let field = |k: &str| identity.lines().find_map(|l| l.strip_prefix(k));
        let Some(git) = field("git ") else { continue };
        let invalid = |why: &'static str| ProcsError::Store {
            at,
            error: io::Error::new(io::ErrorKind::InvalidData, why),
        };
        let (Some(name), Some(version), Some((commit, folder))) = (field("name "), field("version "), git.split_once(' ')) else {
            return Err(invalid("incomplete git module identity"));
        };
        if [name, version, commit].iter().any(|s| s.is_empty() || s.contains(char::is_whitespace))
            || blaze_scope::crate_env::SeenRoot::git(folder).is_err()
        {
            return Err(invalid("invalid git module commit or package folder"));
        }
        record_git_folder(&mut git_folders, name, version, commit, folder).map_err(invalid)?;
    }
    Ok(git_folders)
}

fn record_git_folder(
    folders: &mut BTreeMap<String, String>, name: &str, version: &str, commit: &str, folder: &str,
) -> Result<(), &'static str> {
    let mut key = format!("{name} {version} ");
    let has_other = has_revision(folders, &key);
    key.push_str(commit);
    if let Some(old) = folders.get(&key) {
        if old != folder {
            return Err("conflicting folders for the same git module and commit");
        }
        return Ok(());
    }
    let alias = format!("{name} {version}");
    // Only the first revision creates the alias. Once folders differ, a package-only
    // lookup would depend on directory order. git_folder still resolves each exact commit.
    if !has_other {
        folders.insert(alias, folder.to_string());
    } else if matches!(folders.get(&alias), Some(old) if old != folder) {
        folders.remove(&alias);
    }
    folders.insert(key, folder.to_string());
    Ok(())
}

fn has_revision(folders: &BTreeMap<String, String>, prefix: &str) -> bool {
    matches!(folders.range::<str, _>((Included(prefix), Unbounded)).next(), Some((key, _)) if key.starts_with(prefix))
}

fn git_folder<'a>(folders: &'a BTreeMap<String, String>, name: &str, version: &str, commit: &str) -> Option<&'a String> {
    let mut key = format!("{name} {version}");
    let package_len = key.len();
    key.push(' ');
    // Callers may supply a package-only map. Once a commit is recorded, never
    // borrow the package directory from another revision.
    if has_revision(folders, &key) {
        key.push_str(commit);
        folders.get(&key)
    } else {
        folders.get(key.get(..package_len)?)
    }
}

/// The module identity of the macro crate `unit` of `lock` (its packages read once, `locked`):
/// a registry checksum, a git commit with the folder `git_folders` names, or a path package's
/// files digest from `path_files`: the hex of `blaze_proc_macro::module::files_digest` over the
/// package's files as the caller read them (blaze-cli: its `MacroFiles` leaf row, whose id the
/// module lookup's key holds; [`register_macro_crates`]: the folder read here), or `None` for a
/// path package it has no files of (then `PathWithoutFolder`, by name). Called at most once.
pub fn identify<D: AsRef<str>, A: core::alloc::Allocator + Copy>(
    lock: &Lock<'_>,
    locked: &LockedPackages<'_, '_>,
    git_folders: &BTreeMap<String, String>,
    graph: &blaze_unit_graph::UnitGraph<'_>,
    unit: &Unit<'_>,
    compiler: &str,
    mut path_files: impl FnMut(LockId) -> Result<Option<D>, ProcsError>,
    alloc: A,
) -> Result<Result<MacroIdentity, Unidentified>, ProcsError> {
    let (package, version) = (unit.name.as_str(), unit.version.as_str());
    let named = || (package.to_string(), version.to_string());
    let missing = || Unidentified::Closure(ClosureError::NotLocked { name: package.into(), version: version.into() });
    let unpinned = || Unidentified::Closure(ClosureError::Unpinned { name: package.into(), version: version.into() });
    let Some(locked_package) = lock.packages.get(unit.package.index()) else { return Ok(Err(missing())) };
    if locked_package.name.as_str() != package || locked_package.version.to_string() != version {
        return Ok(Err(missing()));
    }
    if !unit.for_host || unit.kind != blaze_unit_graph::UnitKind::ProcMacro {
        return Ok(Err(Unidentified::Closure(ClosureError::ProcMacroRootMissing { name: package.into(), version: version.into() })));
    }
    let source = match &locked_package.source {
        LockSource::Registry { .. } => OwnedSource::Registry(match &locked_package.checksum {
            Checksum::Sha256(t) => t.as_str().to_string(),
            Checksum::Absent => return Ok(Err(unpinned())),
        }),
        LockSource::Git { commit, .. } => match git_folder(git_folders, package, version, commit.as_str()) {
            Some(folder) => OwnedSource::Git { commit: commit.as_str().to_string(), path: folder.as_str().into() },
            None => {
                let (package, version) = named();
                return Ok(Err(Unidentified::GitFolderUnknown { package, version }));
            }
        },
        LockSource::Path => match path_files(unit.package)? {
            Some(files_sha256) => OwnedSource::Path(files_sha256.as_ref().to_string()),
            None => {
                let (package, version) = named();
                return Ok(Err(Unidentified::PathWithoutFolder { package, version }));
            }
        },
    };
    let scratch = Erased::new(alloc);
    let deps_found = with alloc = scratch.handle() { unit_dep_packages(graph, unit) };
    let Some(unit_deps) = deps_found else { return Ok(Err(unpinned())) };
    let has_path = match unit_deps.check_pins(lock, &missing) {
        Ok(has_path) => has_path || matches!(locked_package.source, LockSource::Path),
        Err(why) => return Ok(Err(why)),
    };
    // closure_with selects the first name/version match. Only use it when
    // that pair identifies this exact package.
    let mut ambiguous = false;
    for id in lock.named(package) {
        let Some(other) = lock.packages.get(id.index()) else { return Ok(Err(missing())) };
        if id != unit.package && other.version == locked_package.version {
            ambiguous = true;
            break;
        }
    }
    let deps = if has_path || ambiguous {
        // Cargo.lock mixes workspace members' `dev-dependencies` and inactive optional/target
        // dependencies into `[[package]].dependencies`; walk only the UnitGraph's compiled
        // normal/build dependency closure so uncompiled dev-deps do not poison the key or fail
        // with `ClosureError::Unpinned`.
        match locked.closure_of_packages(unit.package, unit_deps.packages.iter().copied(), &mut path_files, alloc)? {
            Ok(s) => s.as_str().into(),
            Err(error) => return Ok(Err(Unidentified::Closure(error))),
        }
    } else {
        match locked.closure_with(package, version, &mut path_files)? {
            Ok(deps) => deps,
            Err(error) => return Ok(Err(Unidentified::Closure(error))),
        }
    };
    let features = unit.features.iter().map(|f| f.as_str().to_string()).collect();
    Ok(Ok(MacroIdentity {
        package: package.to_string(),
        version: version.to_string(),
        source,
        deps,
        features,
        compiler: compiler.to_string(),
    }))
}

/// The dependency identities stay live across fallible path-pin callbacks.
struct UnitDependencies<'a> {
    packages: crate::Scoped<'a, LockId>,
}

impl UnitDependencies<'_> {
    fn check_pins(&self, lock: &Lock<'_>, missing: impl Fn() -> Unidentified) -> Result<bool, Unidentified> {
        let mut has_path = false;
        for dep in self.packages.iter() {
            let Some(p) = lock.packages.get(dep.index()) else { return Err(missing()) };
            has_path |= matches!(p.source, LockSource::Path);
            if matches!(p.source, LockSource::Registry { .. }) && matches!(p.checksum, Checksum::Absent) {
                return Err(Unidentified::Closure(ClosureError::Unpinned {
                    name: p.name.as_str().into(), version: p.version.to_string(),
                }));
            }
        }
        Ok(has_path)
    }
}

/// Both dependency walks need the bitset alive while the worklist grows.
struct Traversal<'a, T> {
    seen: BitCol,
    stack: cap::Vec<T>,
    alloc: Alloc<'a>,
}

impl<'a, T> Traversal<'a, T> {
    fn new(units: usize) -> Self using alloc: Alloc<'a> {
        Self { seen: BitCol::from_elem(false, units), stack: cap::Vec::new(), alloc }
    }
}

struct SeenGuard<'a>(BitCol, Alloc<'a>);

impl Drop for SeenGuard<'_> {
    fn drop(&mut self) {
        blaze_own::replace_linear(&mut self.0, BitCol::new()).drop_with(self.1);
    }
}

impl<T> Drop for Traversal<'_, T> {
    fn drop(&mut self) {
        let _seen = SeenGuard(blaze_own::replace_linear(&mut self.seen, BitCol::new()), self.alloc);
        let _stack = crate::Scoped::take(&mut self.stack, self.alloc);
    }
}

/// Every `LockId` transitively depended on by `unit` in `graph` (normal deps and build scripts).
fn unit_dep_packages<'a>(graph: &blaze_unit_graph::UnitGraph<'_>, unit: &Unit<'_>) -> Option<UnitDependencies<'a>> using alloc: Alloc<'a> {
    let mut work = Traversal::new(graph.units.len());
    let Traversal { seen: seen_units, stack, .. } = &mut work;
    let mut enqueue = |unit: &Unit<'_>, stack: &mut cap::Vec<UnitId>| -> Option<()> {
        for id in unit.deps.iter().map(|dep| dep.unit).chain(unit.build_script) {
            if seen_units.get(id.index())? {
                continue;
            }
            seen_units.set(id.index(), true);
            stack.push(id);
        }
        Some(())
    };
    enqueue(unit, stack)?;
    let mut deps = UnitDependencies { packages: crate::Scoped::new(cap::Vec::new(), alloc) };
    while let Some(uid) = stack.pop() {
        let u = graph.units.get(uid.index())?;
        deps.packages.push(u.package);
        enqueue(u, stack)?;
    }
    Some(deps)
}

/// A macro crate the hook could not register: its macros' calls are refused, one finding per
/// crate.
#[cfg(feature = "procs-run")]
#[derive(Debug)]
pub enum Unregistered {
    /// Its module identity could not be made.
    Unidentified(Unidentified),
    /// The hook refused it (a module that does not read).
    Refused(AddError),
}

/// Why the registration could not be made at all.
#[derive(Debug)]
pub enum ProcsError {
    /// The module store's `proc-macro/modules` folder could not be listed.
    Store { at: PathBuf, error: io::Error },
    /// A path macro crate's files could not be read for its identity.
    Files { at: PathBuf, error: ModuleError },
}

impl core::fmt::Display for ProcsError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            ProcsError::Store { at, error } => write!(f, "the module store at {}: {error}", at.display()),
            ProcsError::Files { at, error } => write!(f, "the macro crate's files at {}: {error}", at.display()),
        }
    }
}

/// What the registration made: each registered crate's caller index and module key, and the
/// crates it could not register.
#[cfg(feature = "procs-run")]
pub struct Registered {
    pub keys: Vec<(usize, CrateItemKey)>,
    pub unregistered: Vec<(usize, Unregistered)>,
}

/// Registers in `procs` each proc-macro unit of `crates` (the caller's index for it, and the
/// unit) by its lock identity: a registry checksum, a path package's files as they are now (its
/// folder from `path_dir`), a git commit with the folder the store's module identity names.
/// `modules` is the module store (its `proc-macro/modules`). A crate with no module is
/// registered without one; the hook answers its calls with a refusal naming it.
/// A macro needing dependency probes is reported as unpinned. Use
/// [`register_macro_crates_with_probes`] with the CLI's probe digest for those macros.
#[cfg(feature = "procs-run")]
pub fn register_macro_crates<'u, A: core::alloc::Allocator + Copy>(
    procs: &mut ProcMacros<'_>,
    modules: &Path,
    lock: &Lock<'_>,
    graph: &blaze_unit_graph::UnitGraph<'_>,
    crates: impl IntoIterator<Item = (usize, &'u Unit<'u>)>,
    compiler: &str,
    path_dir: impl Fn(LockId) -> Option<PathBuf>,
    alloc: A,
) -> Result<Registered, ProcsError> {
    register_macro_crates_with_probes(procs, modules, lock, graph, crates, compiler, path_dir, None, alloc)
}

/// A complete SHA-256 hex digest. The cache and the identity callback can
/// share its value without cloning an allocator-backed string on every hit.
#[cfg(feature = "procs-run")]
#[derive(Clone, Copy)]
struct PathPin(blaze_own::TextHead<64>);

#[cfg(feature = "procs-run")]
impl AsRef<str> for PathPin {
    fn as_ref(&self) -> &str {
        self.0.kept()
    }
}

/// Reuse the same file digest during identity and feature resolution.
#[cfg(feature = "procs-run")]
struct PathPins<'a> {
    slots: crate::Scoped<'a, Option<PathPin>>,
}

#[cfg(feature = "procs-run")]
impl PathPins<'_> {
    fn read<A: core::alloc::Allocator + Copy>(
        &mut self,
        id: LockId,
        path_dir: impl FnOnce(LockId) -> Option<PathBuf>,
        alloc: A,
    ) -> Result<Option<PathPin>, ProcsError> {
        let Some(slot) = self.slots.as_mut_slice().get_mut(id.index()) else { return Ok(None) };
        if slot.is_none() {
            let Some(dir) = path_dir(id) else { return Ok(None) };
            let digest = blaze_proc_macro::module::package_files_digest_in(&dir, alloc)
                .map_err(|error| ProcsError::Files { at: dir.clone(), error })?;
            if digest.len() != 64 || !digest.as_bytes().iter().all(u8::is_ascii_hexdigit) {
                return Err(ProcsError::Store {
                    at: dir,
                    error: io::Error::new(io::ErrorKind::InvalidData, "invalid package SHA-256 digest"),
                });
            }
            *slot = Some(PathPin(blaze_own::TextHead::of(digest.as_str())));
        }
        Ok(*slot)
    }
}

/// Like [`register_macro_crates`], with the command's checked dependency probe identity.
/// Only macros reaching a build script depend on this digest.
#[cfg(feature = "procs-run")]
pub fn register_macro_crates_with_probes<'u, A: core::alloc::Allocator + Copy>(
    procs: &mut ProcMacros<'_>,
    modules: &Path,
    lock: &Lock<'_>,
    graph: &blaze_unit_graph::UnitGraph<'_>,
    crates: impl IntoIterator<Item = (usize, &'u Unit<'u>)>,
    compiler: &str,
    path_dir: impl Fn(LockId) -> Option<PathBuf>,
    probes_hex: Option<&str>,
    alloc: A,
) -> Result<Registered, ProcsError> {
    let git_folders = git_folders(modules)?;
    let locked = LockedPackages::of(lock);
    let mut made = Registered { keys: Vec::new(), unregistered: Vec::new() };
    let scratch = Erased::new(alloc);
    let cap = scratch.handle();
    let slots = with alloc = cap {
        cap::Vec::try_from_elem(None::<PathPin>, lock.packages.len())
    };
    let slots = slots.map_err(|error| ProcsError::Store {
        at: modules.to_path_buf(),
        error: io::Error::new(io::ErrorKind::OutOfMemory, error),
    })?;
    // The caller's crate iterator and path lookup may unwind while this cache is live.
    let mut pins = PathPins { slots: crate::Scoped::new(slots, cap) };
    for (index, unit) in crates {
        // A path package's files as they are now, from the folder `path_dir` gives.
        let path_files = |id: LockId| pins.read(id, &path_dir, alloc);
        let identified = identify(lock, &locked, &git_folders, graph, unit, compiler, path_files, alloc)?;
        // Use the same dependency feature fold as the CLI. Reuse the exact
        // file pins read during identification, even if the checkout changes.
        let identity = match identified.and_then(|identity| {
            let identity = identity.with_unit_features(lock, graph, unit.package, |id| {
                pins.slots.as_slice().get(id.index())?.as_ref().map(PathPin::as_ref)
            }, alloc)?;
            let needs_probes = with alloc = cap { needs_dep_probes(graph, unit) };
            match needs_probes {
                Some(false) => Ok(identity),
                Some(true) => match probes_hex {
                    Some(hex) if hex.len() == 64 && hex.as_bytes().iter().all(u8::is_ascii_hexdigit) => {
                        Ok(identity.with_dep_probes(hex))
                    }
                    Some(_) | None => Err(Unidentified::Closure(ClosureError::Unpinned {
                        name: identity.package, version: identity.version,
                    })),
                },
                None => Err(Unidentified::Closure(ClosureError::ProcMacroRootMissing {
                    name: identity.package, version: identity.version,
                })),
            }
        }) {
            Ok(identity) => identity,
            Err(why) => {
                made.unregistered.push((index, Unregistered::Unidentified(why)));
                continue;
            }
        };
        let added = identity.with_id(|id| {
            let key = blaze_proc_macro::hook::crate_key(&blaze_proc_macro::module::module_key(id));
            match blaze_proc_macro::module::read_module(modules, id) {
                Err(error) if !matches!(error, ModuleError::Missing { .. }) => Err(AddError {
                    name: id.name.to_string(),
                    version: id.version.to_string(),
                    why: blaze_proc_macro::hook::AddWhy::Module(error),
                }),
                module => {
                    procs.add_crate_from_store(modules, key, id.name, id.version, module);
                    Ok(key)
                }
            }
        });
        match added {
            Ok(key) => made.keys.push((index, key)),
            Err(error) => made.unregistered.push((index, Unregistered::Refused(error))),
        }
    }
    Ok(made)
}

/// Match the CLI's `unit_has_dep_build_scripts(..., true, ...)`: include the
/// macro itself and only follow library and proc-macro edges.
#[cfg(feature = "procs-run")]
fn needs_dep_probes<'a>(graph: &blaze_unit_graph::UnitGraph<'_>, root: &Unit<'_>) -> Option<bool> using alloc: Alloc<'a> {
    use blaze_unit_graph::UnitKind;
    let mut work = Traversal::new(graph.units.len());
    let Traversal { seen, stack, .. } = &mut work;
    let mut enqueue = |current: &Unit<'_>, stack: &mut cap::Vec<usize>| -> Option<bool> {
        if current.build_script.is_some() {
            return Some(true);
        }
        for dep in current.deps.iter() {
            let index = dep.unit.index();
            if !seen.get(index)? && matches!(graph.units.get(index)?.kind, UnitKind::Lib | UnitKind::ProcMacro) {
                seen.set(index, true);
                stack.push(index);
            }
        }
        Some(false)
    };
    if enqueue(root, stack)? {
        return Some(true);
    }
    while let Some(index) = stack.pop() {
        if enqueue(graph.units.get(index)?, stack)? {
            return Some(true);
        }
    }
    Some(false)
}

#[cfg(test)]
mod tests {
    use super::{BTreeMap, ClosureError, Lock, LockedPackages, String, Unidentified, git_folder, identify, record_git_folder};
    use blaze_unit_graph::UnitKind;
    use crate::tests::{fixture_graph, unit};

    #[test]
    fn git_folder_alias_survives_revisions_in_the_same_folder() {
        for folder in ["", "crates/foo"] {
            let mut folders = BTreeMap::new();
            for commit in ["a", "b"] {
                assert_eq!(record_git_folder(&mut folders, "pm", "1", commit, folder), Ok(()));
            }
            assert_eq!(folders.get("pm 1").map(String::as_str), Some(folder));
            for commit in ["a", "b"] {
                assert_eq!(git_folder(&folders, "pm", "1", commit).map(String::as_str), Some(folder));
            }
            assert_eq!(git_folder(&folders, "pm", "1", "c"), None);
        }
    }

    #[test]
    fn git_folder_cannot_leak_between_revisions() {
        let mut folders = BTreeMap::<String, String>::new();
        folders.insert("pm 1".into(), "old".into());
        assert_eq!(git_folder(&folders, "pm", "1", "a").map(String::as_str), Some("old"));
        folders.clear();
        assert_eq!(record_git_folder(&mut folders, "pm", "1", "a", "old"), Ok(()));
        assert_eq!(record_git_folder(&mut folders, "pm", "1", "a", "old"), Ok(()));
        assert_eq!(folders.get("pm 1").map(String::as_str), Some("old"));
        assert!(record_git_folder(&mut folders, "pm", "1", "a", "other").is_err());
        assert_eq!(git_folder(&folders, "pm", "1", "b"), None);
        assert_eq!(record_git_folder(&mut folders, "pm", "1", "b", "new"), Ok(()));
        assert!(!folders.contains_key("pm 1"));
        assert_eq!(record_git_folder(&mut folders, "pm", "1", "c", "old"), Ok(()));
        assert!(!folders.contains_key("pm 1"));
        assert_eq!(git_folder(&folders, "pm", "1", "b").map(String::as_str), Some("new"));
        assert_eq!(git_folder(&folders, "pm", "1", "a").map(String::as_str), Some("old"));
    }

    #[test]
    fn macro_identity_requires_host_and_complete_pinned_closure() {
        let alloc = blaze_own::testing::heap().alloc();
        let lock = match Lock::read(br#"version = 4

[[package]]
name = "pm"
version = "0.1.0"

[[package]]
name = "unverified"
version = "1.0.0"
source = "registry+https://github.com/rust-lang/crates.io-index"
"#, alloc) {
            Ok(lock) => lock,
            Err(err) => panic!("lock: {err:?}"),
        };
        let edition = edition::PackageEdition { syntax: edition::Edition::Edition2021, blaze: None };
        let graph = fixture_graph([
            unit(&lock, "pm", UnitKind::ProcMacro, false, edition, &[], None),
            unit(&lock, "pm", UnitKind::ProcMacro, true, edition, &[], Some(99)),
            unit(&lock, "unverified", UnitKind::ProcMacro, true, edition, &[], None),
            unit(&lock, "pm", UnitKind::ProcMacro, true, edition, &[], None),
        ]);
        let locked = LockedPackages::of(&lock);
        let folders = BTreeMap::new();
        let lookup = |index: usize| {
            match identify(&lock, &locked, &folders, graph, &graph.units[index], "compiler", |_| Ok(Some("pin")), alloc) {
                Ok(result) => result,
                Err(err) => panic!("lookup: {err:?}"),
            }
        };
        assert!(matches!(lookup(0), Err(Unidentified::Closure(ClosureError::ProcMacroRootMissing { .. }))));
        assert!(matches!(lookup(1), Err(Unidentified::Closure(ClosureError::Unpinned { .. }))));
        assert!(matches!(lookup(2), Err(Unidentified::Closure(ClosureError::Unpinned { .. }))));
        let identity = match lookup(3) {
            Ok(identity) => identity,
            Err(err) => panic!("pinned host macro: {err:?}"),
        };
        let base = identity.deps.clone();
        let single = fixture_graph([unit(&lock, "pm", UnitKind::ProcMacro, true, edition, &[], None)]);
        let folded = match identity.with_unit_features(&lock, single, single.units[0].package, |_| Some("pin"), alloc) {
            Ok(folded) => folded,
            Err(err) => panic!("unique host root: {err:?}"),
        };
        assert_ne!(base, folded.deps);
        #[cfg(feature = "procs-run")]
        {
            let scripted = fixture_graph([
                unit(&lock, "pm", UnitKind::ProcMacro, true, edition, &[("helper", 1)], None),
                unit(&lock, "unverified", UnitKind::Lib, true, edition, &[], Some(2)),
                unit(&lock, "unverified", UnitKind::BuildScript, true, edition, &[], None),
            ]);
            let scratch = blaze_own::Erased::new(alloc);
            with alloc = scratch.handle() {
                assert_eq!(super::needs_dep_probes(single, &single.units[0]), Some(false));
                assert_eq!(super::needs_dep_probes(scripted, &scripted.units[0]), Some(true));
            }
        }
    }
}
