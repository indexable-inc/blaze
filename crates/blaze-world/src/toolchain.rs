//! The toolchain's crates a graph reaches, read from the shelf's verified packs: core and alloc
//! always, Rust's `std` for a Rust-edition crate, bstd for a blaze-edition one, `proc_macro`
//! for a proc-macro crate, and what each is built from by its row's edges, the sysroot crates
//! its root names among them (so std comes in iff a crate of the closure names it; target
//! side; a proc-macro unit's own dependencies are the host's, not followed).
//!
//! A crate's cfg is the target's atoms as the toolchain record states them, the profile's
//! (`debug_assertions`), and a `feature` atom per feature on.

use blaze_id::{ContentId, CrateItemKey};
use blaze_own::{AVec, BVec, Bump};
use blaze_surface::Edition;
use blaze_toolchain::{Role, Shelf, ToolchainId, ToolchainView, UnitKind};
use blaze_unit_graph::{Implicit, implicit};
use edition::PackageEdition;

use crate::{WorldError, join};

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
}

/// The toolchain crates a graph needs, their packs read and verified once.
pub struct Toolchain<'w, B> {
    crates: AVec<'w, ToolchainCrate<'w>>,
    packs: AVec<'w, B>,
}

fn edition_of(e: edition::Edition) -> Edition {
    match e {
        edition::Edition::Edition2015 => Edition::E2015,
        edition::Edition::Edition2018 => Edition::E2018,
        edition::Edition::Edition2021 => Edition::E2021,
        edition::Edition::Edition2024 => Edition::E2024,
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
        Self::open_inner(shelf, id, triple, needs, true, true, alloc)
    }

    /// Opens toolchain `id`'s manifest on `shelf` with `std`'s optional `backtrace` DWARF
    /// symbolizer feature and its optional dependencies (`addr2line`, `object`, `miniz_oxide`,
    /// `gimli`, `adler2`) omitted. Intended for host-native proc-macro `.dylib`s and `build.rs`
    /// executables that emit zero DWARF info; `core`/`alloc`/etc. keep the exact same
    /// [`CrateItemKey`]s as [`Toolchain::open`] while `std` (and crates depending on it) receive
    /// distinct content-addressed keys (Rule 21).
    pub fn open_without_std_backtrace<S: Shelf<Bytes = B>>(shelf: &mut S, id: ToolchainId, triple: &'w str, needs: Needs, alloc: Bump<'w>) -> Result<Toolchain<'w, B>, WorldError<'w>> {
        Self::open_inner(shelf, id, triple, needs, true, false, alloc)
    }

    /// Opens toolchain `id`'s manifest on `shelf` and computes every kept toolchain crate's
    /// metadata and key identically to [`Toolchain::open`], without reading or hashing any
    /// toolchain pack from the shelf. Packs are opened on demand through `SyncLazyTrees`.
    pub fn open_manifest_only<S: Shelf<Bytes = B>>(shelf: &mut S, id: ToolchainId, triple: &'w str, needs: Needs, alloc: Bump<'w>) -> Result<Toolchain<'w, B>, WorldError<'w>> {
        Self::open_inner(shelf, id, triple, needs, false, true, alloc)
    }

    fn open_inner<S: Shelf<Bytes = B>>(shelf: &mut S, id: ToolchainId, triple: &'w str, needs: Needs, load_packs: bool, std_backtrace: bool, alloc: Bump<'w>) -> Result<Toolchain<'w, B>, WorldError<'w>> {
        let bump = alloc;
        let alloc = bump.alloc();
        let manifest = blaze_toolchain::shelf::open_manifest(shelf, id).map_err(WorldError::Toolchain)?;
        let view = ToolchainView::open(manifest.as_ref(), id).expect("open_manifest checked it");
        let sys = blaze_toolchain::sysroot(&view, triple, false).ok_or(WorldError::NoTarget { triple })?;
        let all: AVec<'w, _> = {
            let mut v = AVec::new_in(alloc);
            v.extend(view.units(triple).ok_or(WorldError::NoTarget { triple })?);
            v
        };
        let mut keep_unit: AVec<'w, bool> = AVec::with_capacity_in(all.len(), alloc);
        keep_unit.extend(all.iter().map(|_| false));
        let mut todo: AVec<'w, usize> = AVec::new_in(alloc);
        // core and alloc; std for the program's own need. Every other toolchain crate comes in
        // by an edge: a row's deps hold the sysroot crates its root names (the cutter's
        // implied edges), so std is opened iff a crate of the closure names it.
        todo.extend([sys.core.0 as usize, sys.alloc.0 as usize]);
        if needs.std {
            todo.push(sys.std.0 as usize);
        }
        if needs.bstd {
            todo.push(sys.bstd.0 as usize);
        }
        if needs.proc_macro {
            todo.push(sys.proc_macro.0 as usize);
        }
        if needs.test
            && let Some(test_u) = blaze_toolchain::test_unit(&view, triple, false)
        {
            todo.push(test_u.0 as usize);
        }
        while let Some(u) = todo.pop() {
            if keep_unit[u] {
                continue;
            }
            keep_unit[u] = true;
            if all[u].kind != UnitKind::ProcMacro {
                let drop_bt_deps = !std_backtrace && u == sys.std.0 as usize;
                todo.extend(
                    all[u]
                        .deps()
                        .filter(|(dep_name, _)| !drop_bt_deps || !STD_BACKTRACE_DEPS.contains(dep_name))
                        .map(|(_, d)| d as usize),
                );
            }
        }
        let mut at: AVec<'w, usize> = AVec::with_capacity_in(all.len(), alloc);
        at.extend(all.iter().map(|_| usize::MAX));
        let mut crates: AVec<'w, ToolchainCrate<'w>> = AVec::new_in(alloc);
        let mut packs: AVec<'w, B> = AVec::new_in(alloc);
        let cfg_target: AVec<'w, (&'w str, Option<&'w str>)> = {
            let mut v = AVec::new_in(alloc);
            for (name, value) in view.cfg(triple).ok_or(WorldError::NoTarget { triple })? {
                v.push((&*bump.alloc_str(name), value.map(|v| &*bump.alloc_str(v))));
            }
            v
        };
        // First the rows, then their dependencies by index among the kept.
        let mut raw_deps: AVec<'w, BVec<'w, (&'w str, usize)>> = AVec::new_in(alloc);
        for (u, row) in all.iter().enumerate() {
            let proc_macro = row.kind == UnitKind::ProcMacro;
            if !keep_unit[u] || !(proc_macro || (row.kind == UnitKind::Lib && !row.for_host)) {
                continue;
            }
            let krate = view.krate(row.krate);
            let name = bump.alloc_str(krate.lib);
            // Its edition and implicit are its own, from its row (Rust 2015..2024 or a Blaze
            // edition such as `blaze-2026.11` used by `bstd` / `blaze-ecs`); what it is given
            // from the sysroot is its row's value and edges (`row.sysroot`, `row.deps()`).
            let own = PackageEdition::of_manifest(krate.edition).map_err(|_| WorldError::ToolchainEdition { krate: name, written: bump.alloc_str(krate.edition) })?;
            let edition = edition_of(own.syntax);
            let own_implicit = implicit(own, if proc_macro { &blaze_unit_graph::UnitKind::ProcMacro } else { &blaze_unit_graph::UnitKind::Lib });
            let pack_idx = if load_packs {
                let pack = blaze_toolchain::shelf::open_pack(shelf, id, &krate).map_err(WorldError::Toolchain)?;
                let idx = packs.len();
                packs.push(pack);
                idx
            } else {
                usize::MAX
            };
            let index = crates.len();
            let mut base = blaze_own::AString::with_capacity_in(16, alloc);
            base.push_str("/");
            crate::push_u32(&mut base, index as u32 + 1);
            base.push_str("/");
            let root = if krate.dir.is_empty() || row.root.starts_with(krate.dir) {
                join(&base, row.root, alloc)
            } else {
                join(&join(&base, krate.dir, alloc), row.root, alloc)
            };
            let strip_bt = !std_backtrace && krate.role == Role::Std;
            let mut features: BVec<'w, &'w str> = BVec::new_in(bump);
            features.extend(
                row.features()
                    .filter(|f| !strip_bt || !STD_BACKTRACE_FEATURES.contains(f))
                    .map(|f| &*bump.alloc_str(f)),
            );
            let mut cfg: BVec<'w, (&'w str, Option<&'w str>)> = BVec::with_capacity_in(cfg_target.len() + features.len() + 1, bump);
            cfg.extend_from_slice(&cfg_target);
            cfg.extend_from_slice(PROFILE);
            cfg.extend(features.iter().map(|f| ("feature", Some(*f))));
            let script: &[&str] = if krate.role == Role::Std {
                std_script_cfg(triple)?
            } else if krate.role == Role::Library && krate.lib == "test" {
                // library/test/build.rs:10 emits `cargo:rustc-cfg=enable_unstable_features` on nightly.
                &["enable_unstable_features"]
            } else {
                &[]
            };
            cfg.extend(script.iter().map(|atom| (*atom, None)));
            let mut key_bytes: AVec<'w, u8> = AVec::new_in(alloc);
            key_bytes.extend_from_slice(&krate.pack);
            for f in row.features().filter(|f| !strip_bt || !STD_BACKTRACE_FEATURES.contains(f)) {
                key_bytes.extend_from_slice(f.as_bytes());
                key_bytes.push(0);
            }
            key_bytes.extend_from_slice(b"\0script cfg");
            for atom in script {
                key_bytes.extend_from_slice(atom.as_bytes());
                key_bytes.push(0);
            }
            let mut deps: BVec<'w, (&'w str, usize)> = BVec::new_in(bump);
            if !proc_macro {
                deps.extend(
                    row.deps()
                        .filter(|(n, _)| !strip_bt || !STD_BACKTRACE_DEPS.contains(n))
                        .map(|(n, d)| (&*bump.alloc_str(n), d as usize)),
                );
            }
            raw_deps.push(deps);
            at[u] = index;
            crates.push(ToolchainCrate {
                name,
                version: bump.alloc_str(krate.version),
                unit: u as u32,
                key: CrateItemKey(ContentId::of("blaze toolchain unit", &key_bytes)),
                edition,
                implicit: own_implicit,
                sysroot: row.sysroot,
                root: bump.alloc_str(&root),
                shown_from: bump.alloc_str(&base),
                features: features.into_bump_slice(),
                deps: &[],
                cfg: cfg.into_bump_slice(),
                proc_macro,
                role: krate.role,
                pack: pack_idx,
            });
        }
        for (c, mut deps) in crates.iter_mut().zip(raw_deps.into_iter()) {
            for dep in deps.iter_mut() {
                let kept = at[dep.1];
                if kept == usize::MAX {
                    return Err(WorldError::ToolchainDependencyNotKept { krate: c.name, dep: dep.0 });
                }
                dep.1 = kept;
            }
            c.deps = deps.into_bump_slice();
        }
        // A crate's key is its identity: its pack's digest and features (set above), the
        // target's cfg (the same pack is another crate on another target), and its dependencies'
        // keys by name. Dependencies first, by passes over the kept crates (no recursion): a
        // toolchain is a DAG, so each pass keys at least one crate; past `crates.len()` passes
        // a dependency cycle is a typed refusal.
        let mut keyed: AVec<'w, bool> = AVec::with_capacity_in(crates.len(), alloc);
        keyed.extend(crates.iter().map(|_| false));
        let mut left = crates.len();
        let mut passes = 0;
        while left > 0 {
            passes += 1;
            if passes > crates.len() {
                let c = keyed.iter().position(|k| !k).map_or("", |c| crates[c].name);
                return Err(WorldError::ToolchainCycle { krate: c });
            }
            for c in 0..crates.len() {
                if keyed[c] || crates[c].deps.iter().any(|(_, d)| !keyed[*d]) {
                    continue;
                }
                let mut bytes: AVec<'_, u8> = AVec::new_in(alloc);
                bytes.extend_from_slice(&crates[c].key.0.0);
                bytes.extend_from_slice(b"\0cfg");
                for (name, value) in cfg_target.iter() {
                    bytes.extend_from_slice(name.as_bytes());
                    bytes.push(0);
                    bytes.extend_from_slice(value.unwrap_or("\u{0}none").as_bytes());
                    bytes.push(0);
                }
                bytes.extend_from_slice(b"\0deps");
                for (name, d) in crates[c].deps.iter() {
                    bytes.extend_from_slice(name.as_bytes());
                    bytes.push(0);
                    bytes.extend_from_slice(&crates[*d].key.0.0);
                }
                crates[c].key = CrateItemKey(ContentId::of("blaze toolchain crate 2", &bytes));
                keyed[c] = true;
                left -= 1;
            }
        }
        let tc = Toolchain { crates, packs };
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
        &self.crates
    }

    /// The verified pack bytes `c` is read from.
    pub fn pack(&self, c: &ToolchainCrate<'_>) -> &[u8] {
        self.packs[c.pack].as_ref()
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
mod std_script_cfg_tests {
    use super::std_script_cfg;

    #[test]
    fn windows_targets_have_std_script_cfg() {
        assert_eq!(std_script_cfg("x86_64-pc-windows-msvc").expect("x86_64 windows msvc"), &["backtrace_in_libstd"]);
        assert_eq!(std_script_cfg("x86_64-pc-windows-gnu").expect("x86_64 windows gnu"), &["backtrace_in_libstd"]);
        assert_eq!(std_script_cfg("aarch64-pc-windows-msvc").expect("aarch64 windows msvc"), &["backtrace_in_libstd"]);
        assert_eq!(std_script_cfg("x86_64-unknown-linux-gnu").expect("x86_64 linux"), &["backtrace_in_libstd"]);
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

        const WIN_CFG: &[(&str, Option<&str>)] = &[
            ("target_arch", Some("x86_64")),
            ("target_env", Some("msvc")),
            ("target_family", Some("windows")),
            ("target_os", Some("windows")),
            ("windows", None),
        ];
        let heap = blaze_own::testing::heap();
        let (id, files) = crate::fixture::shelf("x86_64-pc-windows-msvc", crate::fixture::STD, WIN_CFG, heap.alloc());
        let mut shelf = MemShelf(&files);
        let bump = blaze_own::testing::bump();
        let tc = super::Toolchain::open(
            &mut shelf,
            id,
            "x86_64-pc-windows-msvc",
            super::Needs { std: true, bstd: false, proc_macro: false, test: false },
            bump,
        )
        .expect("open x86_64-pc-windows-msvc toolchain");
        let std_idx = tc.std().expect("std crate present");
        let std_crate = &tc.crates()[std_idx];
        assert!(std_crate.cfg.contains(&("backtrace_in_libstd", None)));
        assert!(std_crate.cfg.contains(&("target_os", Some("windows"))));
        assert!(std_crate.cfg.contains(&("target_env", Some("msvc"))));
    }

    #[test]
    fn toolchain_open_accepts_blaze_2026_11_edition_and_rejects_unknown_edition() {
        struct MemShelf<'a>(&'a [(std::string::String, std::vec::Vec<u8>)]);
        impl<'a> blaze_toolchain::Shelf for MemShelf<'a> {
            type Error = &'static str;
            type Bytes = &'a [u8];
            fn at(&self) -> blaze_toolchain::shelf::ShelfAt {
                blaze_toolchain::shelf::ShelfAt::Elsewhere
            }
            fn size(&mut self, name: &str) -> Result<Option<u64>, Self::Error> {
                Ok(self.0.iter().find(|(n, _)| n == name).map(|(_, b)| b.len() as u64))
            }
            fn read(&mut self, name: &str, _size: u64) -> Result<Self::Bytes, Self::Error> {
                self.0.iter().find(|(n, _)| n == name).map(|(_, b)| b.as_slice()).ok_or("missing")
            }
        }

        let make_shelf = |ecs_edition: &'static str| {
            let heap = blaze_own::testing::heap();
            let alloc = heap.alloc();
            let pack = crate::fixture::pack(&[("src/lib.rs", "#![no_core]\n")], alloc);
            let pack_digest = blaze_toolchain::shelf::pack_digest(&pack).expect("pack footer");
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
                pack_len: pack.len() as u64,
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
            let units = [
                lib(0, &[]),
                lib(1, &[("core", 0)]),
                lib(2, &[("alloc", 1), ("core", 0)]),
                lib(3, &[("core", 0), ("std", 2)]),
                lib(4, &[("core", 0)]),
                lib(5, &[("core", 0), ("blaze_ecs", 4)]),
            ];
            let cfg = [("target_os", Some("linux")), ("unix", None)];
            let target = blaze_toolchain::record::TargetIn { triple: "aarch64-unknown-linux-gnu", units: &units, cfg: &cfg };
            let manifest = blaze_toolchain::record::write(&crates, &[target], alloc).expect("manifest").to_vec();
            let id = blaze_toolchain::ToolchainView::id_of_bytes(&manifest);
            let mut files = std::vec::Vec::new();
            files.push((std::string::String::from(blaze_toolchain::Hex::of(&id.0).as_str()), manifest));
            files.push((pack_hex, pack));
            (id, files)
        };

        let bump = blaze_own::testing::bump();
        let (ok_id, ok_files) = make_shelf("blaze-2026.11");
        let mut ok_shelf = MemShelf(&ok_files);
        let tc = super::Toolchain::open(
            &mut ok_shelf,
            ok_id,
            "aarch64-unknown-linux-gnu",
            super::Needs { std: false, bstd: true, proc_macro: false, test: false },
            bump,
        )
        .expect("blaze-2026.11 toolchain crate must open cleanly");
        let ecs = tc.crates().iter().find(|c| c.name == "blaze_ecs").expect("blaze_ecs present");
        assert_eq!(ecs.edition, blaze_surface::Edition::E2024);

        let (bad_id, bad_files) = make_shelf("1999");
        let mut bad_shelf = MemShelf(&bad_files);
        let err = super::Toolchain::open(
            &mut bad_shelf,
            bad_id,
            "aarch64-unknown-linux-gnu",
            super::Needs { std: false, bstd: true, proc_macro: false, test: false },
            bump,
        )
        .err()
        .expect("unknown edition must be refused");
        assert!(matches!(err, crate::WorldError::ToolchainEdition { krate: "blaze_ecs", written: "1999" }));
    }
}
