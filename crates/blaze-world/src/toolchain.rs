//! The toolchain's crates a graph reaches, read from the shelf's verified packs: core and alloc
//! always, Rust's `std` for a Rust-edition crate, bstd for a blaze-edition one, `proc_macro`
//! for a proc-macro crate, and what each is built from by its row's edges, the sysroot crates
//! its root names among them (so std comes in iff a crate of the closure names it; target
//! side; a proc-macro unit's own dependencies are the host's, not followed).
//!
//! A crate's cfg is the target's atoms as the toolchain record states them, the profile's
//! (`debug_assertions`), and a `feature` atom per feature on.

use blaze_build_script::guarded::GuardedString;
use blaze_id::{ContentId, CrateItemKey};
use blaze_own::cap::Vec;
use blaze_own::{Alloc, Bump, DropWith, replace_linear};
use blaze_scope::units::{toolchain_edition, toolchain_unit_hasher};
use blaze_surface::Edition;
use blaze_toolchain::record::RecordRefused;
use blaze_toolchain::{Role, Shelf, ToolchainId, UnitKind};
use blaze_unit_graph::Implicit;

use crate::{WorldError, join};

/// After toolchain_edition parsed a proc-macro row, its implicit prelude
/// is already Rust. Check the original package spelling on both sides.
pub(super) fn validate_proc_macro_edition<'w>(written: &str, package: impl FnOnce() -> &'w str) -> Result<(), WorldError<'w>> {
    if written.starts_with("blaze-") {
        return Err(WorldError::BlazeEditionProcMacro { package: package() });
    }
    Ok(())
}

/// The profile's atoms beside the target's: `dev`.
const PROFILE: &[(&str, Option<&str>)] = &[("debug_assertions", None)];

/// INTERIM, until std's build script runs like any other (the toolchain cut storing its outputs
/// record on the shelf beside the packs): the cfg atoms `library/std/build.rs` (pinned nightly
/// 2026-10-27) prints for each target blaze builds for. Every print of that script, with its
/// condition:
/// - line 13 `cargo:rustc-cfg=netbsd10`: `target_os == "netbsd"` and `RUSTC_STD_NETBSD10` set;
///   neither target.
/// - line 76 `cargo:rustc-cfg=restricted_std`: a `target_os` outside the list at lines 20..33
///   (which holds "linux", line 20, "macos", line 28, and "windows", line 33); none of these targets.
/// - line 80 `cargo:rustc-cfg=backtrace_in_libstd`: always; every target below.
/// - line 82 `cargo:rustc-env=STD_ENV_ARCH=<CARGO_CFG_TARGET_ARCH>`: always, matching target_arch.
///   NOT CARRIED, and std reads it: `pub const ARCH: &str = env!("STD_ENV_ARCH");`
///   (library/std/src/env.rs:1112, `std::env::consts::ARCH`). A toolchain crate's environment
///   (list.rs, `EnvFacts { package: None, script: None, .. }`) holds no such pair, so
///   blaze-scope `CrateEnv::get` answers `Ok(None)` and the const's `env!` is refused as "the
///   variable is not set" (blaze-expand failed.rs): a program reading `consts::ARCH` does not
///   build (the rung tests/ladder/front2/s7-env-01-consts-arch). The fix, which needs a field
///   of `EnvFacts` and of the crate list's row (crate_list.rs `ROW`, read back by body jobs
///   through `env_facts`), is the pair from this table: the pair's value is the target's
///   `target_arch`, which is in the crate's key through its cfg.
/// - line 89 `cargo:rustc-cfg=vxworks_lt_25_09`: `target_os == "vxworks"`; neither target.
const STD_SCRIPT_CFG: &[(&str, &[&str])] = &[
    // build.rs:80 `println!("cargo:rustc-cfg=backtrace_in_libstd");`
    ("aarch64-apple-darwin", &["backtrace_in_libstd"]),
    // build.rs:80 `println!("cargo:rustc-cfg=backtrace_in_libstd");`
    ("aarch64-unknown-linux-gnu", &["backtrace_in_libstd"]),
    // build.rs:80 `println!("cargo:rustc-cfg=backtrace_in_libstd");`
    ("x86_64-unknown-linux-gnu", &["backtrace_in_libstd"]),
    // build.rs:33 (`target_os == "windows"` is non-restricted) + build.rs:80 (`backtrace_in_libstd`).
    ("x86_64-pc-windows-msvc", &["backtrace_in_libstd"]),
    // build.rs:33 + build.rs:80
    ("x86_64-pc-windows-gnu", &["backtrace_in_libstd"]),
    // build.rs:33 + build.rs:80
    ("aarch64-pc-windows-msvc", &["backtrace_in_libstd"]),
];

/// std's build-script cfg for `triple` ([`STD_SCRIPT_CFG`]); a target with no row is refused.
fn std_script_cfg<'w>(triple: &'w str) -> Result<&'static [&'static str], WorldError<'w>> {
    STD_SCRIPT_CFG.iter().find(|(t, _)| *t == triple).map(|(_, atoms)| *atoms).ok_or(WorldError::NoStdScriptCfg { triple })
}

#[cfg(test)]
pub(crate) fn std_script_cfg_for_test(triple: &str) -> Option<&'static [&'static str]> {
    STD_SCRIPT_CFG.iter().find(|(t, _)| *t == triple).map(|(_, atoms)| *atoms)
}

/// Which toolchain crates the PROGRAM's own units need beyond core and alloc
/// ([`crate::needs`]): Rust's std for a unit given it, bstd for a blaze-edition one,
/// `proc_macro` for a proc macro. A toolchain crate's own need is its row's edges
/// (blaze_toolchain::implied), followed by [`Toolchain::open`]'s walk: so a crate of bstd's
/// closure that uses std's prelude brings std in, and a closure of `no_std` crates does not.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Needs {
    pub std: bool,
    pub bstd: bool,
    pub proc_macro: bool,
    pub test: bool,
}

/// One toolchain crate: its input's parts, owned by the allocator the toolchain was opened in.
#[derive(Clone, Copy, Debug)]
pub struct ToolchainCrate<'w> {
    pub name: &'w str,
    pub version: &'w str,
    /// Its unit's index in the manifest's unit list for the triple.
    pub unit: u32,
    pub key: CrateItemKey,
    pub edition: Edition,
    pub implicit: Implicit,
    /// What its root's text gives it from the sysroot, as the cutter read it (its unit row's
    /// `sysroot`); the crates it names are among [`ToolchainCrate::deps`].
    pub sysroot: blaze_toolchain::ImplicitSysroot,
    pub root: &'w str,
    pub shown_from: &'w str,
    pub features: &'w [&'w str],
    /// By index among the toolchain's crates (which are the world's first crates).
    pub deps: &'w [(&'w str, usize)],
    pub cfg: &'w [(&'w str, Option<&'w str>)],
    pub proc_macro: bool,
    role: Role,
    pack: usize,
    pub(crate) pack_digest: [u8; 32],
    pub(crate) pack_kind: blaze_fetch::pack::Kind,
}

impl ToolchainCrate<'_> {
    pub const fn forces_cap_prelude(&self) -> bool {
        self.implicit.forces_cap_prelude()
    }

    pub const fn forces_auto_drop_with(&self) -> bool {
        self.implicit.forces_auto_drop_with()
    }

    pub const fn forces_native_entry_and_test(&self) -> bool {
        self.implicit.forces_native_entry_and_test()
    }

    pub const fn forces_comptime_type_position(&self) -> bool {
        self.implicit.forces_comptime_type_position()
    }

    pub const fn forces_safe_defaults(&self) -> bool {
        self.implicit.forces_safe_defaults()
    }

    pub const fn forces_explicit_effects(&self) -> bool {
        self.implicit.forces_explicit_effects()
    }

    pub const fn forces_single_canonical_syntax(&self) -> bool {
        self.implicit.forces_single_canonical_syntax()
    }

    pub const fn forces_checked_arith(&self) -> bool {
        self.implicit.forces_checked_arith()
    }

    pub const fn forces_named_ambiguous_args(&self) -> bool {
        self.implicit.forces_named_ambiguous_args()
    }

    pub const fn denies_glob_imports(&self) -> bool {
        self.implicit.denies_glob_imports()
    }

    pub const fn forces_witness_diagnostics(&self) -> bool {
        self.implicit.forces_witness_diagnostics()
    }

    /// The portable directory belongs to one manifest, target and compiler.
    /// Individual rows still require the full feature- and cfg-closed unit key.
    pub fn shard_scope(id: ToolchainId, target: ContentId, compiler: ContentId) -> ContentId {
        let mut bytes = [0u8; 96];
        for (slot, digest) in bytes.chunks_exact_mut(32).zip([&id.0, &target.0, &compiler.0]) {
            slot.copy_from_slice(digest);
        }
        ContentId::of("blaze toolchain shard scope 1", &bytes)
    }

    /// The dependency-closed seed, independent of the workspace's row and pack indices.
    pub fn global_shard_seed(&self) -> ContentId {
        self.key.0
    }
}

/// Hash precisely the cfg set exposed to the compiler. A bare atom differs from
/// one with a value, including an empty value.
fn hash_cfg(cfg: &mut Vec<(&str, Option<&str>)>, mut part: impl FnMut(&[u8])) {
    cfg.as_mut_slice().sort_unstable();
    cfg.dedup();
    for &(name, value) in cfg.iter() {
        part(name.as_bytes());
        part(&[u8::from(value.is_some())]);
        if let Some(value) = value {
            part(value.as_bytes());
        }
    }
}

/// The toolchain crates a graph needs, their packs read and verified once.
pub struct Toolchain<'w, B> {
    crates: &'w [ToolchainCrate<'w>],
    // A static Listed can outlive its opener, and shelf bytes need not be Copy.
    packs: Vec<B>,
    pack_alloc: Alloc<'w>,
}

impl<B> Drop for Toolchain<'_, B> {
    fn drop(&mut self) {
        replace_linear(&mut self.packs, Vec::new()).drop_with(self.pack_alloc);
    }
}

#[derive(Clone, Copy)]
enum Visit { New, Active, Keyed }

// Manifest rows borrow the shelf record. Only bump-backed data can escape
// through the finished toolchain. One grant releases all temporary columns.
struct OpenRows<'b, 'w> {
    alloc: Alloc<'w>,
    all: Vec<blaze_toolchain::UnitRow<'b>>,
    keep_unit: Vec<bool>,
    todo: Vec<u32>,
    at: Vec<usize>,
    crates: Vec<ToolchainCrate<'w>>,
    cfg_target: Vec<(&'w str, Option<&'w str>)>,
    raw_deps: Vec<&'w mut [(&'w str, usize)]>,
    features: Vec<&'w str>,
    cfg: Vec<(&'w str, Option<&'w str>)>,
    deps: Vec<(&'w str, usize)>,
    state: Vec<Visit>,
    path: Vec<(usize, usize)>,
    bytes: Vec<u8>,
}

impl Drop for OpenRows<'_, '_> {
    fn drop(&mut self) {
        let alloc = self.alloc;
        let _all = crate::Scoped::take(&mut self.all, alloc);
        let _keep_unit = crate::Scoped::take(&mut self.keep_unit, alloc);
        let _todo = crate::Scoped::take(&mut self.todo, alloc);
        let _at = crate::Scoped::take(&mut self.at, alloc);
        let _crates = crate::Scoped::take(&mut self.crates, alloc);
        let _cfg_target = crate::Scoped::take(&mut self.cfg_target, alloc);
        let _raw_deps = crate::Scoped::take(&mut self.raw_deps, alloc);
        let _features = crate::Scoped::take(&mut self.features, alloc);
        let _cfg = crate::Scoped::take(&mut self.cfg, alloc);
        let _deps = crate::Scoped::take(&mut self.deps, alloc);
        let _state = crate::Scoped::take(&mut self.state, alloc);
        let _path = crate::Scoped::take(&mut self.path, alloc);
        let _bytes = crate::Scoped::take(&mut self.bytes, alloc);
    }
}

/// Optional `std` features and dependencies exclusively enabling DWARF/Mach-O/ELF backtrace
/// symbolization (`library/std/Cargo.toml` `backtrace = [...]`). Host proc-macro `.dylib`s and
/// `build.rs` executables carry zero DWARF debug info, so omitting these selects Rust `std`'s
/// built-in `backtrace_rs::symbolize::noop` without changing `std`'s public API while keeping
/// `core`/`alloc`/`libc`/etc. crate keys identical to normal `Stage::Names`.
const STD_BACKTRACE_FEATURES: &[&str] = &["backtrace", "addr2line", "object", "miniz_oxide"];
const STD_BACKTRACE_DEPS: &[&str] = &["addr2line", "object", "miniz_oxide"];

impl<'w, B: AsRef<[u8]>> Toolchain<'w, B> {
    /// Opens toolchain `id`'s manifest on `shelf` and reads the pack of every unit `needs`
    /// reaches for `triple`.
    pub fn open<S: Shelf<Bytes = B>>(shelf: &mut S, id: ToolchainId, triple: &'w str, needs: Needs, alloc: Bump<'w>) -> Result<Toolchain<'w, B>, WorldError<'w>> {
        let bump = alloc;
        with alloc = bump.alloc() { Self::open_inner(shelf, id, triple, needs, true, true, bump) }
    }

    /// Opens toolchain `id`'s manifest on `shelf` with `std`'s optional `backtrace` DWARF
    /// symbolizer feature and its optional dependencies (`addr2line`, `object`, `miniz_oxide`,
    /// `gimli`, `adler2`) omitted. Intended for host-native proc-macro `.dylib`s and `build.rs`
    /// executables that emit zero DWARF info; `core`/`alloc`/etc. keep the exact same
    /// [`CrateItemKey`]s as [`Toolchain::open`] while `std` (and crates depending on it) receive
    /// distinct content-addressed keys (Rule 21).
    pub fn open_without_std_backtrace<S: Shelf<Bytes = B>>(shelf: &mut S, id: ToolchainId, triple: &'w str, needs: Needs, alloc: Bump<'w>) -> Result<Toolchain<'w, B>, WorldError<'w>> {
        let bump = alloc;
        with alloc = bump.alloc() { Self::open_inner(shelf, id, triple, needs, true, false, bump) }
    }

    /// Opens toolchain `id`'s manifest on `shelf` and computes every kept toolchain crate's
    /// metadata and key identically to [`Toolchain::open`], without reading or hashing any
    /// toolchain pack from the shelf. Packs are opened on demand through `SyncLazyTrees`.
    pub fn open_manifest_only<S: Shelf<Bytes = B>>(shelf: &mut S, id: ToolchainId, triple: &'w str, needs: Needs, alloc: Bump<'w>) -> Result<Toolchain<'w, B>, WorldError<'w>> {
        let bump = alloc;
        with alloc = bump.alloc() { Self::open_inner(shelf, id, triple, needs, false, true, bump) }
    }

    fn open_inner<S: Shelf<Bytes = B>>(
        shelf: &mut S, id: ToolchainId, triple: &'w str, needs: Needs, load_packs: bool, std_backtrace: bool, bump: Bump<'w>,
    ) -> Result<Toolchain<'w, B>, WorldError<'w>> using alloc: Alloc<'w> {
        let manifest = blaze_toolchain::shelf::open_manifest(shelf, id).map_err(WorldError::Toolchain)?;
        let location = shelf.at();
        let too_large = || crate::manifest_error(id, location, RecordRefused::TooLarge);
        let view = crate::manifest_view(manifest.as_ref(), id, &*shelf)?;
        let sys = blaze_toolchain::sysroot(&view, triple, false).ok_or(WorldError::NoTarget { triple })?;
        let mut rows = OpenRows {
            alloc,
            all: Vec::new(),
            keep_unit: Vec::new(),
            todo: Vec::new(),
            at: Vec::new(),
            crates: Vec::new(),
            cfg_target: Vec::new(),
            raw_deps: Vec::new(),
            features: Vec::new(),
            cfg: Vec::new(),
            deps: Vec::new(),
            state: Vec::new(),
            path: Vec::new(),
            bytes: Vec::new(),
        };
        let OpenRows { all, keep_unit, todo, at, crates, cfg_target, raw_deps, features, cfg, deps, state, path, bytes, .. } = &mut rows;
        all.extend_from_iter(view.units(triple).ok_or(WorldError::NoTarget { triple })?);
        keep_unit.reserve_exact(all.len());
        keep_unit.resize(all.len(), false);
        // core and alloc; std for the program's own need. Every other toolchain crate comes in
        // by an edge: a row's deps hold the sysroot crates its root names (the cutter's
        // implied edges), so std is opened iff a crate of the closure names it.
        todo.extend_from_iter([sys.core.0, sys.alloc.0]);
        if needs.std {
            todo.push(sys.std.0);
        }
        if needs.bstd {
            todo.push(sys.bstd.0);
        }
        if needs.proc_macro {
            todo.push(sys.proc_macro.0);
        }
        if needs.test {
            let test = blaze_toolchain::test_unit(&view, triple, false)
                .ok_or(WorldError::NoToolchainCrate { role: "test" })?;
            todo.push(test.0);
        }
        while let Some(index) = todo.pop() {
            let u = crate::index(index);
            let keep = keep_unit.get_mut_at(u).ok_or(WorldError::NoTarget { triple })?;
            if core::mem::replace(keep, true) {
                continue;
            }
            let unit = all.get(u).ok_or(WorldError::NoTarget { triple })?;
            if unit.kind != UnitKind::ProcMacro {
                let drop_bt_deps = !std_backtrace && index == sys.std.0;
                todo.extend_from_iter(
                    unit
                        .deps()
                        .filter(|(dep_name, _)| !drop_bt_deps || !STD_BACKTRACE_DEPS.contains(dep_name))
                        .map(|(_, d)| d),
                );
            }
        }
        at.reserve_exact(all.len());
        at.resize(all.len(), usize::MAX);
        let mut tc = Toolchain { crates: &[], packs: Vec::new(), pack_alloc: alloc };
        for (name, value) in view.cfg(triple).ok_or(WorldError::NoTarget { triple })? {
            cfg_target.push((&*bump.alloc_str(name), value.map(|v| &*bump.alloc_str(v))));
        }
        // First the rows, then their dependencies by index among the kept.
        // Reuse the buffers across rows. Only the populated slices live in the toolchain.
        let mut base = GuardedString::with_capacity(16);
        let cfg_capacity = cfg_target.len().checked_add(PROFILE.len() + 1).ok_or_else(too_large)?;
        cfg.reserve_exact(cfg_capacity);
        for (u, ((row, &keep), slot)) in all.iter().zip(keep_unit.iter()).zip(at.as_mut_slice().iter_mut()).enumerate() {
            let proc_macro = row.kind == UnitKind::ProcMacro;
            if !keep || !(proc_macro || (row.kind == UnitKind::Lib && !row.for_host)) {
                continue;
            }
            let krate = view.krate(row.krate);
            let name = bump.alloc_str(krate.lib);
            let (edition, implicit) = toolchain_edition(krate.edition, row.kind)
                .map_err(|_| WorldError::ToolchainEdition { krate: name, written: bump.alloc_str(krate.edition) })?;
            if proc_macro {
                validate_proc_macro_edition(krate.edition, || &*bump.alloc_str(krate.name))?;
            }
            let pack_idx = if load_packs {
                let pack = blaze_toolchain::shelf::open_pack(shelf, id, &krate).map_err(WorldError::Toolchain)?;
                let idx = tc.packs.len();
                tc.packs.push(pack);
                idx
            } else {
                usize::MAX
            };
            let index = crates.len();
            base.truncate(0);
            base.push_str("/");
            let directory = u32::try_from(index).map_err(|_| too_large())?.checked_add(1).ok_or_else(too_large)?;
            crate::push_u32(&mut base, directory);
            base.push_str("/");
            // Some rows already include the package directory. Match a whole
            // component so e.g. `src_alt` does not stand in for `src`.
            let dir = krate.dir.trim_end_matches('/');
            let relative;
            let pack_root = if dir.is_empty() || matches!(row.root.strip_prefix(dir), Some(rest) if rest.starts_with('/')) {
                row.root
            } else {
                relative = join(dir, row.root);
                relative.as_str()
            };
            let root = join(&base, pack_root);
            let strip_bt = !std_backtrace && krate.role == Role::Std;
            let mut features: BVec<'w, &'w str> = BVec::new_in(bump);
            features.extend(
                toolchain_features(triple, &krate, row)
                    .filter(|f| !strip_bt || !STD_BACKTRACE_FEATURES.contains(f))
                    .map(|f| &*bump.alloc_str(f)),
            );
            features.as_mut_slice().sort_unstable();
            features.dedup();
            cfg.clear();
            cfg.extend_from_slice(cfg_target.as_slice());
            cfg.extend_from_slice(PROFILE);
            cfg.extend_from_iter(features.iter().map(|f| ("feature", Some(*f))));
            let script: &[&str] = if krate.role == Role::Std {
                std_script_cfg(triple)?
            } else if krate.role == Role::Library && krate.lib == "test" {
                // library/test/build.rs:10 emits `cargo:rustc-cfg=enable_unstable_features` on nightly.
                &["enable_unstable_features"]
            } else {
                &[]
            };
            cfg.extend_from_iter(script.iter().map(|atom| (*atom, None)));
            let mut key = toolchain_unit_hasher(&krate.pack, row.kind, krate.edition, features.iter().copied());
            key.part(triple.as_bytes())
                .part(krate.name.as_bytes())
                .part(krate.version.as_bytes())
                .part(krate.lib.as_bytes())
                // Both discriminants are #[repr(u8)] in the manifest schema.
                .update(&[krate.role.byte(), row.sysroot.byte(), u8::from(row.for_host), u8::from(strip_bt)])
                .part(pack_root.as_bytes());
            hash_cfg(cfg, |bytes| {
                key.part(bytes);
            });
            deps.clear();
            if !proc_macro {
                deps.extend_from_iter(
                    row.deps()
                        .filter(|(n, _)| !strip_bt || !STD_BACKTRACE_DEPS.contains(n))
                        .map(|(n, d)| (&*bump.alloc_str(n), crate::index(d))),
                );
            }
            raw_deps.push(bump.alloc_slice_copy(deps.as_slice()));
            *slot = index;
            crates.push(ToolchainCrate {
                name,
                version: bump.alloc_str(krate.version),
                unit: u32::try_from(u).map_err(|_| too_large())?,
                key: CrateItemKey(key.finish()),
                edition,
                implicit,
                sysroot: row.sysroot,
                root: bump.alloc_str(&root),
                shown_from: bump.alloc_str(&base),
                features: bump.alloc_slice_copy(features.as_slice()),
                deps: &[],
                cfg: bump.alloc_slice_copy(cfg.as_slice()),
                proc_macro,
                role: krate.role,
                pack: pack_idx,
                pack_digest: krate.pack,
                pack_kind: blaze_toolchain::record::source_pack_kind(krate.pack_kind)
                    .ok_or(WorldError::ToolchainCrateNotOpened { krate: name })?,
            });
        }
        for (c, deps) in crates.iter().zip(raw_deps.as_mut_slice().iter_mut()) {
            for dep in deps.iter_mut() {
                dep.1 = at.get(dep.1).copied().filter(|&i| i != usize::MAX)
                    .ok_or(WorldError::ToolchainDependencyNotKept { krate: c.name, dep: dep.0 })?;
            }
        }
        // Each non-sentinel entry of `at` came from a push to both crates and raw_deps.
        // The walk below indexes only those remapped rows or roots in 0..crates.len().
        // Close each unit's own key over its dependencies by extern name and key.
        // A suspended frame remembers the next edge. Even a reverse-ordered chain
        // visits each dependency once, and only an edge into this path is a cycle.
        state.reserve_exact(crates.len());
        state.resize(crates.len(), Visit::New);
        let missing_row = || crate::manifest_error(id, location, RecordRefused::Form { why: "missing kept toolchain dependency row" });
        for root in 0..crates.len() {
            let visit = state.get_mut_at(root).ok_or_else(missing_row)?;
            if matches!(*visit, Visit::Keyed) {
                continue;
            }
            *visit = Visit::Active;
            path.push((root, 0usize));
            while let Some((c, edge)) = path.pop() {
                let deps = raw_deps.get_mut_at(c).ok_or_else(missing_row)?;
                if let Some(&(_, d)) = deps.get(edge) {
                    path.push((c, edge.checked_add(1).ok_or_else(too_large)?));
                    let visit = state.get_mut_at(d).ok_or_else(missing_row)?;
                    match *visit {
                        Visit::New => {
                            *visit = Visit::Active;
                            path.push((d, 0));
                        }
                        Visit::Active => return Err(WorldError::ToolchainCycle { krate: crates.get(d).ok_or_else(missing_row)?.name }),
                        Visit::Keyed => {}
                    }
                    continue;
                }
                // Hand the resolver the same order we hash, including when two
                // edges have the same extern name but different targets.
                deps.sort_unstable_by_key(|&(name, d)| (name, crates.get(d).map(ToolchainCrate::global_shard_seed)));
                bytes.clear();
                bytes.extend_from_slice(&crates.get(c).ok_or_else(missing_row)?.key.0.0);
                for &(name, d) in deps.iter() {
                    bytes.extend_from_slice(&u64::try_from(name.len()).map_err(|_| too_large())?.to_le_bytes());
                    bytes.extend_from_slice(name.as_bytes());
                    bytes.extend_from_slice(&crates.get(d).ok_or_else(missing_row)?.global_shard_seed().0);
                }
                crates.get_mut_at(c).ok_or_else(missing_row)?.key = CrateItemKey(ContentId::of("blaze toolchain crate 3", bytes.as_slice()));
                *state.get_mut_at(c).ok_or_else(missing_row)? = Visit::Keyed;
            }
        }
        for (c, slot) in crates.as_mut_slice().iter_mut().zip(raw_deps.as_mut_slice().iter_mut()) {
            let deps = core::mem::take(slot);
            c.deps = deps;
        }
        tc.crates = bump.alloc_slice_copy(crates.as_slice());
        if tc.core().is_none() {
            return Err(WorldError::NoToolchainCrate { role: "core" });
        }
        if needs.std && tc.std().is_none() {
            return Err(WorldError::NoToolchainCrate { role: "std" });
        }
        if needs.bstd && tc.bstd().is_none() {
            return Err(WorldError::NoToolchainCrate { role: "bstd" });
        }
        if needs.proc_macro && tc.proc_macro().is_none() {
            return Err(WorldError::NoToolchainCrate { role: "proc_macro" });
        }
        Ok(tc)
    }
}

impl<'w, B: AsRef<[u8]>> Toolchain<'w, B> {
    pub fn crates(&self) -> &[ToolchainCrate<'w>] {
        self.crates
    }

    /// The verified pack bytes, or the empty slice (never a valid pack) for an
    /// unopened crate. World builders use `opened_pack` to report the missing crate.
    pub fn pack(&self, c: &ToolchainCrate<'_>) -> &[u8] {
        self.opened_pack(c).unwrap_or(&[])
    }

    pub(crate) fn opened_pack(&self, c: &ToolchainCrate<'_>) -> Option<&[u8]> {
        let row = self.crates.get(c.pack)?;
        if row.pack_digest != c.pack_digest || row.pack_kind != c.pack_kind {
            return None;
        }
        Some(self.packs.get(c.pack)?.as_ref())
    }

    fn role(&self, role: Role) -> Option<usize> {
        self.crates.iter().position(|c| c.role == role && !c.proc_macro)
    }

    pub fn core(&self) -> Option<usize> {
        self.role(Role::Core)
    }

    pub fn alloc(&self) -> Option<usize> {
        self.role(Role::Alloc)
    }

    pub fn std(&self) -> Option<usize> {
        self.role(Role::Std)
    }

    pub fn bstd(&self) -> Option<usize> {
        self.role(Role::Bstd)
    }

    pub fn proc_macro(&self) -> Option<usize> {
        self.role(Role::ProcMacro)
    }
}

#[cfg(test)]
mod tests {
    use super::{ContentId, Needs, Toolchain, ToolchainCrate, ToolchainId, Vec, hash_cfg, std_script_cfg};

    #[test]
    fn shard_scope_binds_manifest_target_and_compiler_in_order() {
        let manifest = ToolchainId([1; 32]);
        let target = ContentId([2; 32]);
        let compiler = ContentId([3; 32]);
        let scope = ToolchainCrate::shard_scope(manifest, target, compiler);
        assert_ne!(scope, ToolchainCrate::shard_scope(ToolchainId([0; 32]), target, compiler));
        assert_ne!(scope, ToolchainCrate::shard_scope(manifest, compiler, compiler));
        assert_ne!(scope, ToolchainCrate::shard_scope(manifest, target, target));
        assert_ne!(scope, ToolchainCrate::shard_scope(manifest, compiler, target));
    }

    #[test]
    fn windows_targets_have_std_script_cfg() {
        for (target, description) in [
            ("x86_64-pc-windows-msvc", "x86_64 windows msvc"),
            ("x86_64-pc-windows-gnu", "x86_64 windows gnu"),
            ("aarch64-pc-windows-msvc", "aarch64 windows msvc"),
            ("x86_64-unknown-linux-gnu", "x86_64 linux"),
        ] {
            let cfg = match std_script_cfg(target) {
                Ok(cfg) => cfg,
                Err(err) => panic!("{description}: {err:?}"),
            };
            assert_eq!(cfg, &["backtrace_in_libstd"]);
        }
        assert!(std_script_cfg("wasm32-unknown-unknown").is_err());
    }

    #[test]
    fn windows_toolchain_opens_std_with_script_cfg() {
        struct MemShelf<'a, S, B>(&'a [(S, B)]);
        impl<'a, S: AsRef<str>, B: AsRef<[u8]>> blaze_toolchain::Shelf for MemShelf<'a, S, B> {
            type Error = &'static str;
            type Bytes = &'a [u8];
            fn at(&self) -> blaze_toolchain::shelf::ShelfAt {
                blaze_toolchain::shelf::ShelfAt::Elsewhere
            }
            fn size(&mut self, name: &str) -> Result<Option<u64>, Self::Error> {
                Ok(self.0.iter().find(|(n, _)| n.as_ref() == name).map(|(_, b)| b.as_ref().len() as u64))
            }
            fn read(&mut self, name: &str, _size: u64) -> Result<Self::Bytes, Self::Error> {
                self.0.iter().find(|(n, _)| n.as_ref() == name).map(|(_, b)| b.as_ref()).ok_or("missing")
            }
        }

        const fn windows_cfg(arch: &'static str) -> [(&'static str, Option<&'static str>); 5] {
            [
                ("target_arch", Some(arch)),
                ("target_env", Some("msvc")),
                ("target_family", Some("windows")),
                ("target_os", Some("windows")),
                ("windows", None),
            ]
        }
        const X64: &[(&str, Option<&str>)] = &windows_cfg("x86_64");
        const ARM64: &[(&str, Option<&str>)] = &windows_cfg("aarch64");
        let heap = blaze_own::testing::heap();
        let (id, files) = crate::fixture::shelf("x86_64-pc-windows-msvc", crate::fixture::STD, WIN_CFG, heap.alloc());
        let mut shelf = MemShelf(&files);
        let bump = blaze_own::testing::bump();
        let tc = match super::Toolchain::open(
            &mut shelf,
            id,
            "x86_64-pc-windows-msvc",
            super::Needs { std: true, bstd: false, proc_macro: false, test: false },
            bump,
        ) {
            Ok(tc) => tc,
            Err(err) => panic!("{}: {err:?}", "open x86_64-pc-windows-msvc toolchain"),
        };
        let Some(std_idx) = tc.std() else { panic!("std crate present") };
        let std_crate = &tc.crates()[std_idx];
        assert!(std_crate.cfg.contains(&("backtrace_in_libstd", None)));
        assert!(std_crate.cfg.contains(&("target_os", Some("windows"))));
        assert!(std_crate.cfg.contains(&("target_env", Some("msvc"))));
    }

    struct MemShelf<'a, S, B>(&'a [(S, B)]);
    impl<'a, S: AsRef<str>, B: AsRef<[u8]>> blaze_toolchain::Shelf for MemShelf<'a, S, B> {
        type Error = &'static str;
        type Bytes = &'a [u8];
        fn at(&self) -> blaze_toolchain::shelf::ShelfAt {
            blaze_toolchain::shelf::ShelfAt::Elsewhere
        }
        fn size(&mut self, name: &str) -> Result<Option<u64>, Self::Error> {
            let Some((_, bytes)) = self.0.iter().find(|(n, _)| n.as_ref() == name) else {
                return Ok(None);
            };
            let Ok(len) = u64::try_from(bytes.as_ref().len()) else { panic!("fixture length") };
            Ok(Some(len))
        }
        fn read(&mut self, name: &str, _size: u64) -> Result<Self::Bytes, Self::Error> {
            self.0.iter().find(|(n, _)| n.as_ref() == name).map(|(_, b)| b.as_ref()).ok_or("missing")
        }
    }

    const TRIPLE: &str = "aarch64-unknown-linux-gnu";
    const ALL: Needs = Needs { std: true, bstd: true, proc_macro: true, test: false };
    type Files = std::vec::Vec<(std::string::String, std::vec::Vec<u8>)>;

    fn make_shelf(ecs_edition: &'static str, permuted: bool) -> (ToolchainId, Files) {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let pack = crate::fixture::pack(&[("src/lib.rs", "#![no_core]\n")], alloc);
        let Some(pack_digest) = blaze_toolchain::shelf::pack_digest(&pack) else { panic!("pack footer") };
        let pack_hex = std::string::String::from(blaze_toolchain::Hex::of(&pack_digest).as_str());
        let krate = |name: &'static str, edition: &'static str, role: blaze_toolchain::Role| blaze_toolchain::record::CrateIn {
            name,
            version: "0.0.0",
            edition,
            lib: name,
            root: "src/lib.rs",
            dir: "",
            role,
            pack_kind: 3,
            pack_len: match u64::try_from(pack.len()) {
                Ok(len) => len,
                Err(err) => panic!("{}: {err:?}", "fixture length"),
            },
            pack: pack_digest,
        };
        let crates = [
            krate("core", "2024", blaze_toolchain::Role::Core),
            krate("alloc", "2024", blaze_toolchain::Role::Alloc),
            krate("std", "2024", blaze_toolchain::Role::Std),
            krate("proc_macro", "2024", blaze_toolchain::Role::ProcMacro),
            krate("blaze_ecs", ecs_edition, blaze_toolchain::Role::Library),
            krate("bstd", "blaze-2026.11", blaze_toolchain::Role::Bstd),
        ];
        let lib = |krate: u32, deps: &'static [(&'static str, u32)]| blaze_toolchain::record::UnitIn {
            krate,
            kind: blaze_toolchain::UnitKind::Lib,
            for_host: false,
            root: "src/lib.rs",
            features: &[],
            deps,
            sysroot: blaze_toolchain::ImplicitSysroot::Core,
        };
        // The optional proc_macro row shifts every other kept crate, and
        // depends on std so a change to std must propagate back to it.
        let mut units = [
            lib(3, &[("core", 1), ("std", 3)]),
            lib(0, &[]),
            lib(1, &[("core", 1)]),
            lib(2, &[("alloc", 2), ("core", 1)]),
            lib(4, &[("core", 1)]),
            lib(5, &[("core", 1), ("blaze_ecs", 4)]),
        ];
        units[3].features = &["backtrace", "panic-unwind"];
        if permuted {
            units[3].features = &["panic-unwind", "backtrace", "panic-unwind"];
            units[3].deps = &[("core", 1), ("alloc", 2)];
        }
        let cfg = [("target_os", Some("linux")), ("unix", None)];
        let target = blaze_toolchain::record::TargetIn { triple: TRIPLE, units: &units, cfg: &cfg };
        let manifest = crate::fixture::manifest_bytes(&crates, &[target], alloc);
        let id = blaze_toolchain::ToolchainView::id_of_bytes(&manifest);
        let mut files = std::vec::Vec::new();
        files.push((std::string::String::from(blaze_toolchain::Hex::of(&id.0).as_str()), manifest));
        files.push((pack_hex, pack));
        (id, files)
    }

    #[test]
    fn requested_test_library_must_exist() {
        let (id, files) = make_shelf("blaze-2026.11", false);
        let needs = Needs { test: true, ..ALL };
        let opened = Toolchain::open(&mut MemShelf(&files), id, TRIPLE, needs, blaze_own::testing::bump());
        assert!(matches!(opened, Err(crate::WorldError::NoToolchainCrate { role: "test" })));
    }

    #[test]
    fn manifest_only_matches_full_without_access_to_packs() {
        let (id, files) = make_shelf("blaze-2026.11", false);
        let bump = blaze_own::testing::bump();
        let full = match Toolchain::open(&mut MemShelf(&files), id, TRIPLE, ALL, bump) {
            Ok(tc) => tc,
            Err(err) => panic!("{}: {err:?}", "full"),
        };
        let manifest = match Toolchain::open_manifest_only(&mut MemShelf(&files[..1]), id, TRIPLE, ALL, bump) {
            Ok(tc) => tc,
            Err(err) => panic!("{}: {err:?}", "manifest"),
        };
        assert_eq!(full.crates().len(), 6);
        // The first row reaches std through a forward edge and shares core
        // with both std and alloc. A finished sibling is not a back edge.
        assert_eq!(full.crates()[0].deps, &[("core", 1), ("std", 3)]);
        assert_eq!(manifest.crates().len(), full.crates().len());
        for (a, b) in full.crates().iter().zip(manifest.crates()) {
            assert_eq!(a.name, b.name);
            assert_eq!(a.key, b.key, "{}", a.name);
            assert_eq!(a.global_shard_seed(), b.global_shard_seed());
        }
    }

    #[test]
    fn unrelated_needs_shift_roots_without_moving_keys() {
        let (id, files) = make_shelf("blaze-2026.11", false);
        let bump = blaze_own::testing::bump();
        let needs = Needs { proc_macro: false, ..ALL };
        let small = match Toolchain::open(&mut MemShelf(&files), id, TRIPLE, needs, bump) {
            Ok(tc) => tc,
            Err(err) => panic!("{}: {err:?}", "without proc_macro"),
        };
        let full = match Toolchain::open(&mut MemShelf(&files), id, TRIPLE, ALL, bump) {
            Ok(tc) => tc,
            Err(err) => panic!("{}: {err:?}", "with proc_macro"),
        };
        assert_eq!(small.crates().len(), 5);
        for a in small.crates() {
            let Some(b) = full.crates().iter().find(|b| b.name == a.name) else { panic!("shared crate") };
            assert_ne!(a.root, b.root, "{}", a.name);
            assert_eq!(a.key, b.key, "{}", a.name);
        }
    }

    #[test]
    fn identical_cfg_does_not_hide_a_changed_triple() {
        const OTHER: &str = "x86_64-unknown-linux-gnu";
        const CFG: &[(&str, Option<&str>)] = &[("unix", None)];
        let (id, files) = crate::fixture::shelf_with_targets(
            &[(TRIPLE, CFG), (OTHER, CFG)],
            crate::fixture::STD,
            blaze_own::testing::heap().alloc(),
        );
        let bump = blaze_own::testing::bump();
        let arm = match Toolchain::open(&mut MemShelf(&files), id, TRIPLE, ALL, bump) {
            Ok(tc) => tc,
            Err(err) => panic!("{}: {err:?}", "arm"),
        };
        let x86 = match Toolchain::open(&mut MemShelf(&files), id, OTHER, ALL, bump) {
            Ok(tc) => tc,
            Err(err) => panic!("{}: {err:?}", "x86"),
        };
        for (a, b) in arm.crates().iter().zip(x86.crates()) {
            assert_eq!(a.cfg, b.cfg);
            assert_ne!(a.key, b.key, "{}", a.name);
        }
    }

    #[test]
    fn feature_and_dependency_order_do_not_move_keys() {
        let (id, files) = make_shelf("blaze-2026.11", false);
        let (other_id, other) = make_shelf("blaze-2026.11", true);
        let bump = blaze_own::testing::bump();
        let first = match Toolchain::open(&mut MemShelf(&files), id, TRIPLE, ALL, bump) {
            Ok(tc) => tc,
            Err(err) => panic!("{}: {err:?}", "first"),
        };
        let second = match Toolchain::open(&mut MemShelf(&other), other_id, TRIPLE, ALL, bump) {
            Ok(tc) => tc,
            Err(err) => panic!("{}: {err:?}", "permuted"),
        };
        for (a, b) in first.crates().iter().zip(second.crates()) {
            assert_eq!(a.features, b.features);
            assert_eq!(a.cfg, b.cfg);
            assert_eq!(a.deps, b.deps);
            assert_eq!(a.key, b.key, "{}", a.name);
        }
    }

    #[test]
    fn cfg_order_and_duplicates_are_irrelevant_but_values_and_profile_matter() {
        // The manifest writer refuses unordered target atoms. Exercise the
        // combined target, script and profile set at the production hash step.
        let digest = |atoms: &[(&str, Option<&str>)]| {
            let alloc = blaze_own::testing::bump().alloc();
            let mut cfg = crate::Scoped::new(with alloc = alloc { Vec::from_slice(atoms) }, alloc);
            let mut key = blaze_ids::Hasher::new("test toolchain cfg");
            hash_cfg(&mut cfg, |bytes| {
                key.part(bytes);
            });
            key.finish()
        };
        let script = ("backtrace_in_libstd", None);
        let target = ("unix", None);
        let profile = ("debug_assertions", None);
        let expected = digest(&[target, script, profile]);
        assert_eq!(expected, digest(&[profile, script, target, target, script]));
        assert_ne!(expected, digest(&[target, script]));
        assert_ne!(expected, digest(&[("unix", Some("")), script, profile]));
    }

    #[test]
    fn only_std_and_its_dependents_move_without_backtrace() {
        let (id, files) = make_shelf("blaze-2026.11", false);
        let bump = blaze_own::testing::bump();
        let full = match Toolchain::open(&mut MemShelf(&files), id, TRIPLE, ALL, bump) {
            Ok(tc) => tc,
            Err(err) => panic!("{}: {err:?}", "full"),
        };
        let lean = match Toolchain::open_without_std_backtrace(&mut MemShelf(&files), id, TRIPLE, ALL, bump) {
            Ok(tc) => tc,
            Err(err) => panic!("{}: {err:?}", "lean"),
        };
        for (a, b) in full.crates().iter().zip(lean.crates()) {
            assert_eq!(a.name, b.name);
            assert_eq!(a.key != b.key, matches!(a.name, "std" | "proc_macro"), "{}", a.name);
        }
    }

    #[test]
    fn toolchain_open_accepts_blaze_2026_11_edition_and_rejects_unknown_edition() {
        let bump = blaze_own::testing::bump();
        let (ok_id, ok_files) = make_shelf("blaze-2026.11", false);
        let mut ok_shelf = MemShelf(&ok_files);
        let tc = match super::Toolchain::open(
            &mut ok_shelf,
            ok_id,
            "aarch64-unknown-linux-gnu",
            super::Needs { std: false, bstd: true, proc_macro: false, test: false },
            bump,
        ) {
            Ok(tc) => tc,
            Err(err) => panic!("{}: {err:?}", "blaze-2026.11 toolchain crate must open cleanly"),
        };
        let Some(ecs) = tc.crates().iter().find(|c| c.name == "blaze_ecs") else { panic!("blaze_ecs present") };
        assert_eq!(ecs.edition, blaze_surface::Edition::E2024);
        let core = crate::must_some(tc.crates().iter().find(|c| c.name == "core"));
        for (krate, expected) in [(core, false), (ecs, true)] {
            assert_eq!(krate.forces_cap_prelude(), expected);
            assert_eq!(krate.forces_auto_drop_with(), expected);
            assert_eq!(krate.forces_native_entry_and_test(), expected);
            assert_eq!(krate.forces_comptime_type_position(), expected);
            assert_eq!(krate.forces_safe_defaults(), expected);
            assert_eq!(krate.forces_explicit_effects(), expected);
            assert_eq!(krate.forces_single_canonical_syntax(), expected);
            assert_eq!(krate.forces_checked_arith(), expected);
            assert_eq!(krate.forces_named_ambiguous_args(), expected);
            assert_eq!(krate.denies_glob_imports(), expected);
            assert_eq!(krate.forces_witness_diagnostics(), expected);
        }

        let (bad_id, bad_files) = make_shelf("1999", false);
        let mut bad_shelf = MemShelf(&bad_files);
        let Err(err) = super::Toolchain::open(
            &mut bad_shelf,
            bad_id,
            "aarch64-unknown-linux-gnu",
            super::Needs { std: false, bstd: true, proc_macro: false, test: false },
            bump,
        ) else {
            panic!("unknown edition must be refused");
        };
        assert!(matches!(err, crate::WorldError::ToolchainEdition { krate: "blaze_ecs", written: "1999" }));
    }
}
