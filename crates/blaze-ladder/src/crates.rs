//! The crates a blaze-edition program is made of, and their names: the program's own crate
//! and the toolchain's library units it reaches (bstd as its `std`, core, alloc and what bstd
//! depends on), read from the installed toolchain's verified packs, then resolved together by
//! `blaze_scope::resolve::resolve_crates`.
//!
//! Each toolchain crate's files are under a path of its own, `/toolchain/<unit>/` followed by
//! the file's path in its pack: a tree crate's pack paths start with its directory, so a
//! `#[path]` that leaves the directory (core's `stdarch/..`) resolves as on disk.
//!
//! A crate's cfg is the target's atoms as the toolchain record states them
//! (`ToolchainView::cfg`), the profile's, and a `feature` atom per feature on.

use core::cell::RefCell;
use core::fmt;

use blaze_fetch::{FileBytes, Mode, PackView};
use blaze_id::{ContentId, CrateItemKey};
use blaze_mem::{Arena, Frame, Tag};
use blaze_own::{Alloc, Bump, Erased};
use blaze_scope::graph::{CrateId, Sysroot};
use blaze_scope::resolve::{CrateInput, Found, Names, NamesError, SourceTexts, Unread, resolve_crates};
use blaze_scope::task::{Par, Scratch, Serial};
use blaze_scope::units::{edition_of, toolchain_edition, toolchain_unit_hasher};
use blaze_surface::Edition;
use blaze_toolchain::{ImplicitSysroot, Role, Shelf, ToolchainError, ToolchainId, ToolchainView, UnitKind};
use blaze_unit_graph::{Implicit, implicit};
use edition::PackageEdition;

pub mod library;

/// Canonical host target triples supported by the ladder (shared with `code_records::triple`).
pub(crate) const AARCH64_DARWIN: &str = "aarch64-apple-darwin";
pub(crate) const AARCH64_LINUX: &str = "aarch64-unknown-linux-gnu";
pub(crate) const X86_64_LINUX: &str = "x86_64-unknown-linux-gnu";

/// The host target the ladder runs on.
pub const TRIPLE: &str = blaze_sys::host::TRIPLE;

/// The profile's atoms, beside the target's: the ladder builds as `dev`.
const PROFILE: &[(&str, Option<&str>)] = &[("debug_assertions", None)];

/// The installed toolchain's files: `<home>/.blaze/toolchain/<64 hex digits>`.
pub struct DirShelf {
    place: String,
}

impl DirShelf {
    pub fn new(place: String) -> DirShelf {
        DirShelf { place }
    }
}

/// A file of the shelf mapped read-only and read in place: the pack's bytes are the file's
/// pages, never a heap copy. The shelf's files are written once by the toolchain's install and
/// only ever replaced by renaming another over them (`Mapping::map_file`'s contract).
pub struct ShelfFile(blaze_core::Mapping);

impl AsRef<[u8]> for ShelfFile {
    fn as_ref(&self) -> &[u8] {
        self.0.bytes()
    }
}

impl Shelf for DirShelf {
    type Error = std::io::Error;
    type Bytes = ShelfFile;

    fn at(&self) -> blaze_toolchain::shelf::ShelfAt {
        // The folder it is handed may be any (the tests' and examples' own): its callers name it.
        blaze_toolchain::shelf::ShelfAt::Elsewhere
    }

    fn size(&mut self, name: &str) -> Result<Option<u64>, std::io::Error> {
        match std::fs::metadata(format!("{}/{name}", self.place)) {
            Ok(m) => Ok(Some(m.len())),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
            Err(e) => Err(e),
        }
    }

    fn read(&mut self, name: &str, _size: u64) -> Result<ShelfFile, std::io::Error> {
        let path = format!("{}/{name}", self.place);
        blaze_core::Mapping::map_file(std::path::Path::new(&path)).map(ShelfFile)
    }
}

/// Why the program's crates could not be made.
#[derive(Debug)]
pub enum CratesError {
    Toolchain(ToolchainError),
    /// The manifest has no sysroot for the requested target.
    NoTarget { triple: String },
    /// A pack opened and verified but is no pack form (cannot happen after `open_pack`).
    Pack { krate: String },
    /// A toolchain crate's edition is neither a Rust edition (2015..2024) nor a Blaze edition.
    Edition { krate: String, written: String },
    /// A kept unit depends on a unit the closure does not keep (not a target-side library).
    DependencyNotKept { krate: String, dep: String, kind: String, for_host: bool },
}

impl fmt::Display for CratesError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CratesError::Toolchain(e) => write!(f, "{e}"),
            CratesError::NoTarget { triple } => write!(f, "the toolchain holds no sysroot for `{triple}`"),
            CratesError::Pack { krate } => write!(f, "the toolchain's pack of `{krate}` is no pack"),
            CratesError::Edition { krate, written } => write!(f, "the toolchain crate `{krate}` has the edition `{written}`, neither a Rust edition nor a Blaze edition"),
            CratesError::DependencyNotKept { krate, dep, kind, for_host } => {
                write!(f, "the toolchain crate `{krate}` depends on `{dep}`, a {kind} unit (for host: {for_host}) the program's crates do not hold")
            }
        }
    }
}

/// The program's own crate: its files (paths absolute), its root, its edition.
pub struct UserCrate<'u> {
    pub name: &'u str,
    pub dir: &'u str,
    pub root: &'u str,
    pub files: &'u [(String, String)],
    pub edition: PackageEdition,
    /// The program's ONE panic strategy (its profile's `panic`; UNWIND.md 3.1): the one
    /// carrier of that fact. Crate 0's `cfg(panic)` is derived from it ([`Inputs::new`]) and
    /// front2 reads it back from there (`panic_strategy::of_program`). The Reference,
    /// linkage.html [link.unwinding.prohibited]: "If a Rust artifact is potentially unwinding,
    /// then all its crates must be built with the unwind panic strategy."
    pub panic: blaze_build::Panic,
}

/// One toolchain unit the program reaches: its crate's name and pack, its root, features and
/// dependencies (by index among the units kept).
struct Unit {
    name: String,
    edition: Edition,
    root: String,
    shown_from: String,
    features: Vec<String>,
    deps: Vec<(String, usize)>,
    /// The pack, mapped from the shelf (read in place).
    pack: ShelfFile,
    key: CrateItemKey,
    role: Role,
    implicit: Implicit,
}

/// The toolchain units a program reaches, their packs read and verified once.
pub struct Toolchain {
    units: Vec<Unit>,
    /// The target's cfg atoms, as the record states them.
    cfg: Vec<(String, Option<String>)>,
    /// Shared arena for decompressing compressed `BLZFPK04` toolchain pack files on read.
    arena: Arena,
}

impl Toolchain {
    /// No toolchain crate: for a `#![no_core]` program, which names nothing outside itself (no
    /// toolchain resolve per run). A program that names `core` or `std` over it does not resolve.
    /// Its cfg is still [`TRIPLE`]'s whole target set ([`target_cfg`]): a `no_core` program's
    /// pattern type (`usize is 0..=HALF`) reads `target_pointer_width` as any crate's does.
    /// `alloc` is the caller's scratch for the target's cfg, copied out before this returns.
    pub fn none(alloc: Alloc<'_>) -> Toolchain {
        Toolchain { units: Vec::new(), cfg: target_cfg(alloc), arena: Arena::new(Tag::Other) }
    }

    /// Opens the shelf's pinned manifest and reads the packs of every unit reachable from bstd,
    /// core and alloc for [`TRIPLE`] (not the host side).
    pub fn open(shelf: &mut DirShelf) -> Result<Toolchain, CratesError> {
        Self::open_target(shelf, blaze_toolchain::PINNED, TRIPLE)
    }

    /// Opens `id`'s manifest from `shelf` and reads the packs of every unit reachable from bstd,
    /// core, alloc and std for `triple` (e.g., `"aarch64-apple-darwin"`).
    pub fn open_target(shelf: &mut DirShelf, id: ToolchainId, triple: &str) -> Result<Toolchain, CratesError> {
        let manifest = blaze_toolchain::shelf::open_manifest(shelf, id).map_err(CratesError::Toolchain)?;
        let at_shelf = shelf.at();
        let refused = |why| CratesError::Toolchain(ToolchainError {
            toolchain: id,
            what: blaze_toolchain::shelf::What::Manifest,
            digest: id.0,
            shelf: at_shelf,
            why: blaze_toolchain::shelf::Why::Record(why),
        });
        let bad_unit = || refused(blaze_toolchain::record::RecordRefused::Form { why: "unit index outside target" });
        let view = ToolchainView::open(manifest.as_ref(), id).map_err(refused)?;
        let no_target = || CratesError::NoTarget { triple: triple.to_owned() };
        let sys = blaze_toolchain::sysroot(&view, triple, false).ok_or_else(no_target)?;
        let all: Vec<_> = view.units(triple).ok_or_else(no_target)?.collect();
        // The closure of bstd, core, alloc, Rust's std and proc_macro over dependencies, by a work
        // list: std because Rust-edition crates name it implicitly, proc_macro for self-compiled proc-macros.
        let mut keep = vec![false; all.len()];
        let mut todo = vec![
            blaze_own::blaze_int::idx(sys.bstd.0),
            blaze_own::blaze_int::idx(sys.core.0),
            blaze_own::blaze_int::idx(sys.alloc.0),
            blaze_own::blaze_int::idx(sys.std.0),
            blaze_own::blaze_int::idx(sys.proc_macro.0),
        ];
        while let Some(u) = todo.pop() {
            let seen = keep.get_mut(u).ok_or_else(bad_unit)?;
            if *seen {
                continue;
            }
            *seen = true;
            // A proc macro is a crate of the graph (its macros are what its dependents' paths
            // name), but what it is built from is the host's: not followed.
            let row = all.get(u).ok_or_else(bad_unit)?;
            if row.kind != UnitKind::ProcMacro {
                todo.extend(row.deps().map(|(_, d)| blaze_own::blaze_int::idx(d)));
            }
        }
        let mut cfg: Vec<(String, Option<String>)> = view
            .cfg(triple)
            .ok_or_else(no_target)?
            .map(|(n, v)| (n.to_owned(), v.map(str::to_owned)))
            .collect();
        cfg.sort_unstable();
        cfg.dedup();
        let mut at = vec![usize::MAX; all.len()];
        let mut units = Vec::new();
        for (u, ((row, keep_unit), slot)) in all.iter().zip(keep).zip(&mut at).enumerate() {
            let proc_macro = row.kind == UnitKind::ProcMacro;
            if !keep_unit || !(proc_macro || (row.kind == UnitKind::Lib && !row.for_host)) {
                continue;
            }
            let krate = view.krate(row.krate);
            let (edition, implicit) = toolchain_edition(krate.edition, row.kind)
                .map_err(|_| CratesError::Edition { krate: krate.name.into(), written: krate.edition.into() })?;
            let pack = blaze_toolchain::shelf::open_pack(shelf, id, &krate).map_err(CratesError::Toolchain)?;
            let base = format!("/toolchain/{u}/");
            let relative = pack_root(krate.dir, row.root);
            let identity = UnitIdentity {
                triple,
                name: krate.name,
                version: krate.version,
                lib: krate.lib,
                root: &relative,
                role: krate.role,
                sysroot: row.sysroot,
                for_host: row.for_host,
            };
            let key = unit_key(identity, &krate.pack, row.kind, krate.edition, row.features(), cfg.iter().map(|(n, v)| (n.as_str(), v.as_deref())));
            *slot = units.len();
            units.push(Unit {
                name: krate.lib.into(),
                edition,
                root: format!("{base}{relative}"),
                shown_from: base,
                features: row.features().map(str::to_owned).collect(),
                // A proc macro's dependencies are the host's, not in this graph.
                deps: if proc_macro { Vec::new() } else { row.deps().map(|(n, d)| (n.to_owned(), blaze_own::blaze_int::idx(d))).collect() },
                implicit,
                key: CrateItemKey(key),
                pack,
                role: krate.role,
            });
        }
        // Dependencies by index among the kept units: a dependency on a unit not kept (a host
        // unit, a proc macro) is refused by name, never an index past the kept ones.
        for unit in &mut units {
            for dep in &mut unit.deps {
                let kept = *at.get(dep.1).ok_or_else(bad_unit)?;
                if kept == usize::MAX {
                    let row = all.get(dep.1).ok_or_else(bad_unit)?;
                    return Err(CratesError::DependencyNotKept {
                        krate: unit.name.clone(),
                        dep: dep.0.clone(),
                        kind: format!("{:?}", row.kind),
                        for_host: row.for_host,
                    });
                }
                dep.1 = kept;
            }
        }
        Ok(Toolchain { units, cfg, arena: Arena::new(Tag::Other) })
    }
}

/// The host target's cfg atoms when there is no toolchain record open.
fn target_cfg(alloc: Alloc<'_>) -> Vec<(String, Option<String>)> {
    let target = blaze_scope::task::Target::host();
    let cfg = blaze_scope::task::Cfg::of(&target, &[], alloc);
    cfg.atoms().iter().map(|&(n, v)| (n.to_owned(), v.map(str::to_owned))).collect()
}

/// Normalize a package-relative or already pack-relative manifest root.
pub fn pack_root(dir: &str, root: &str) -> String {
    if dir.is_empty() || root.strip_prefix(dir).is_some_and(|tail| tail.is_empty() || tail.starts_with('/')) {
        root.to_owned()
    } else {
        format!("{dir}/{root}")
    }
}

/// A pack can contain many crates. The unit's mount index is local to the
/// manifest, so only its path within the pack enters the key.
#[derive(Clone, Copy)]
struct UnitIdentity<'a> {
    triple: &'a str,
    name: &'a str,
    version: &'a str,
    lib: &'a str,
    root: &'a str,
    role: Role,
    sysroot: ImplicitSysroot,
    for_host: bool,
}

/// A unit's key combines its toolchain identity with its sorted target cfg
/// (Rule 21: covers `ToolchainView::cfg`).
fn unit_key<'f, 'c>(
    unit: UnitIdentity<'_>,
    pack: &[u8; 32],
    kind: UnitKind,
    written: &str,
    features: impl Iterator<Item = &'f str>,
    cfg: impl Iterator<Item = (&'c str, Option<&'c str>)>,
) -> ContentId {
    let mut hasher = toolchain_unit_hasher(pack, kind, written, features);
    hasher.update(&[0xfe, unit.role.byte(), unit.sysroot.byte(), u8::from(unit.for_host)]);
    for field in [unit.triple, unit.name, unit.version, unit.lib, unit.root] {
        hasher.part(field.as_bytes());
    }
    for (name, value) in cfg {
        hasher.part(name.as_bytes());
        match value {
            Some(val) => {
                hasher.update(&[1]).part(val.as_bytes());
            }
            None => {
                hasher.update(&[0]);
            }
        }
    }
    hasher.finish()
}

/// Either owned by [`Inputs::new`] or borrowed from a solved [`library::Library`].
pub(crate) enum Shared<'t, T> {
    Owned(Vec<T>),
    Borrowed(&'t [T]),
}

impl<T> core::ops::Deref for Shared<'_, T> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        match self {
            Self::Owned(v) => v,
            Self::Borrowed(s) => s,
        }
    }
}

/// The texts `resolve_crates` reads: the program's files, then each unit's pack.
pub struct Texts<'t> {
    user: &'t [(String, String)],
    packs: Shared<'t, (&'t str, PackView<'t>)>,
    arena: &'t Arena,
    // The item include host still takes Option. Keep its first read failure
    // until the enclosing solve can return a typed SourceUnread.
    failed: std::sync::OnceLock<(usize, String, String)>,
}

impl<'t> Texts<'t> {
    fn resolving<T>(&'t self, crates: &[CrateInput<'t>], solve: impl FnOnce(&Self) -> T) -> Result<T, NamesError<'t>> {
        // A speculative or concurrent solve must not poison any other solve.
        let texts = Texts { user: self.user, packs: Shared::Borrowed(&self.packs), arena: self.arena, failed: std::sync::OnceLock::new() };
        let result = solve(&texts);
        if let Some((index, path, why)) = texts.failed.into_inner() {
            let krate = crates.get(index).map_or("<unknown crate>", |input| input.name);
            return Err(NamesError::SourceUnread { krate, error: self.unread(&path, &why) });
        }
        Ok(result)
    }

    fn table_read<T>(&self, krate: usize, found: Found<T, Unread<'t>>) -> Option<T> {
        match found.known() {
            Ok(value) => value,
            Err(error) => {
                self.failed.get_or_init(|| (krate, error.path.to_owned(), error.why.to_string()));
                None
            }
        }
    }

    fn unread(&self, path: &str, message: &str) -> Unread<'t> {
        let local = self.arena.local();
        let why: &'t str = local.alloc_str(message);
        Unread { path: local.alloc_str(path), why: local.alloc(why) }
    }

    fn user_text(&self, path: &str) -> Found<&'t str, Unread<'t>> {
        Found::of_table(self.user.iter().find(|(p, _)| p == path).map(|(_, t)| t.as_str()))
    }
}

impl<'t> SourceTexts<'t> for Texts<'t> {
    fn dir_modules(&self, krate: usize, root: &str) -> Result<Option<&'t [&'t str]>, Unread<'t>> {
        let local = self.arena.local();
        let mut files: Vec<&'t str> = Vec::new();
        let (prefix, entry) = root.split_at(root.rfind('/').map_or(0, |at| at + 1));
        let mut add = |path: &str| {
            if path != entry && path.ends_with(".rs") {
                // Discovery strips one layout prefix, even for a literal child named src.
                files.push(local.alloc_str(&format!("src/{path}")));
            }
        };
        if krate == 0 {
            for (path, _) in self.user {
                if let Some(relative) = path.strip_prefix(prefix) {
                    add(relative);
                }
            }
        } else {
            let Some((mount, view)) = self.packs.get(krate - 1) else {
                return Err(self.unread(root, "no pack for crate"));
            };
            let prefix = prefix.strip_prefix(*mount).ok_or_else(|| self.unread(root, "root outside crate mount"))?;
            // A shared tree pack can contain the whole toolchain. Seek to the
            // first row of this directory and visit just its metadata.
            let row = |at| view.try_entry(at).map_err(|err| self.unread(root, &format!("pack entry {at}: {err:?}")));
            let mut low = 0;
            let mut high = view.len();
            while low < high {
                let mid = low + (high - low) / 2;
                if row(mid)?.path < prefix {
                    low = mid + 1;
                } else {
                    high = mid;
                }
            }
            for at in low..view.len() {
                let file = row(at)?;
                let Some(path) = file.path.strip_prefix(prefix) else { break };
                match file.mode {
                    Mode::File | Mode::Exec => add(path),
                    Mode::Link | Mode::Submodule => {}
                }
            }
        }
        Ok(Some(local.alloc_slice_copy(&files)))
    }

    fn read(&self, krate: usize, path: &str) -> Option<&'t str> {
        self.table_read(krate, self.source(krate, path))
    }

    fn read_data(&self, krate: usize, from: &str, path: &str) -> Option<&'t [u8]> {
        self.table_read(krate, self.source_data(krate, from, path))
    }

    fn source(&self, krate: usize, path: &str) -> Found<&'t str, Unread<'t>> {
        if krate == 0 {
            return self.user_text(path);
        }
        match self.source_data(krate, path, path) {
            Found::Known(bytes) => match core::str::from_utf8(bytes) {
                Ok(text) => Found::Known(text),
                Err(err) => Found::Unknown(self.unread(path, &err.to_string())),
            },
            Found::Absent => Found::Absent,
            Found::Unknown(err) => Found::Unknown(err),
        }
    }

    fn source_data(&self, krate: usize, _from: &str, path: &str) -> Found<&'t [u8], Unread<'t>> {
        if krate == 0 {
            return self.user_text(path).map(str::as_bytes);
        }
        let Some((mount, view)) = self.packs.get(krate - 1) else {
            return Found::Unknown(self.unread(path, "no pack for crate"));
        };
        let Some(inner) = path.strip_prefix(*mount) else { return Found::Absent };
        let local = self.arena.local();
        match view.read(inner, &local) {
            Ok(Some(file)) => match file.bytes {
                FileBytes::Borrowed(bytes) => Found::Known(bytes),
                FileBytes::Owned(bytes) => Found::Known(local.alloc_slice_copy(bytes.as_slice())),
            },
            Ok(None) => Found::Absent,
            Err(err) => Found::Unknown(self.unread(path, &format!("{err:?}"))),
        }
    }
}

/// The syntax edition a package's edition is read in.
pub fn syntax_of(e: PackageEdition) -> Edition {
    edition_of(e.syntax)
}

/// The program crate's `Implicit`: a binary of its package's edition (under a blaze edition its
/// root's `fn main` is `std::main`'s input, D104). The one home of it: [`Inputs::crates`] gives
/// it to the names library, and `blaze run`'s choice of process (run.rs `entry_start`) reads
/// its `std` before any name is resolved.
pub fn program_implicit(edition: PackageEdition) -> blaze_unit_graph::Implicit {
    implicit(edition, &blaze_unit_graph::UnitKind::Lib).binary()
}

impl Toolchain {
    /// The program crate's cfg atoms (the target's and the profile's; it has no features), as
    /// [`Inputs::crates`] gives them: what the entry's choice (front2 `entry`) lowers `main` by
    /// before names resolve. `panic` is the program's strategy: its `cfg(panic)` is derived from
    /// it ([`crate::panic_strategy::derive_cfg`]), never the target list's.
    pub fn program_cfg(&self, panic: blaze_build::Panic) -> Vec<(&str, Option<&str>)> {
        let mut atoms: Vec<(&str, Option<&str>)> = self.cfg.iter().map(|(n, v)| (n.as_str(), v.as_deref())).chain(PROFILE.iter().copied()).collect();
        crate::panic_strategy::derive_cfg(&mut atoms, panic);
        atoms
    }
}

/// The inputs of one `resolve_crates` call: the program's crate first, then the units.
pub struct Inputs<'t> {
    pub texts: Texts<'t>,
    program_cfg: Shared<'t, (&'t str, Option<&'t str>)>,
    features: Shared<'t, Vec<&'t str>>,
    /// Each unit's cfg: the target's atoms and a `feature` atom per feature on.
    cfgs: Shared<'t, Vec<(&'t str, Option<&'t str>)>>,
    deps: Shared<'t, Vec<(&'t str, usize)>>,
    user: &'t UserCrate<'t>,
    tc: &'t Toolchain,
    sysroot: Sysroot,
}

impl<'t> Inputs<'t> {
    pub fn new(user: &'t UserCrate<'t>, tc: &'t Toolchain) -> Result<Inputs<'t>, CratesError> {
        let mut packs = Vec::with_capacity(tc.units.len());
        for u in &tc.units {
            let pack = PackView::open_verified(u.pack.as_ref()).map_err(|_| CratesError::Pack { krate: u.name.clone() })?;
            packs.push((u.shown_from.as_str(), pack));
        }
        let role = |r: Role| {
            tc.units
                .iter()
                .position(|u| u.role == r && !u.implicit.proc_macro)
                .and_then(|i| u32::try_from(i + 1).ok())
                .map(CrateId)
        };
        let sysroot = Sysroot { core: role(Role::Core), alloc: role(Role::Alloc), std: role(Role::Std), proc_macro: role(Role::ProcMacro), bstd: role(Role::Bstd) };
        let mut features: Vec<Vec<&str>> = Vec::new();
        let mut deps = Vec::new();
        for u in &tc.units {
            features.push(u.features.iter().map(String::as_str).collect());
            deps.push(u.deps.iter().map(|(n, d)| (n.as_str(), d + 1)).collect());
        }
        let cfgs: Vec<Vec<(&str, Option<&str>)>> = features
            .iter()
            .map(|fs| {
                let target = tc.cfg.iter().map(|(n, v)| (n.as_str(), v.as_deref()));
                target.chain(PROFILE.iter().copied()).chain(fs.iter().map(|f| ("feature", Some(*f)))).collect()
            })
            .collect();
        // The program crate's `cfg(panic)` is its inputs' strategy; the toolchain's crates keep
        // the strategy their records were cut under (the target list's), as Rust does with std.
        Ok(Inputs {
            texts: Texts { user: user.files, packs: Shared::Owned(packs), arena: &tc.arena, failed: std::sync::OnceLock::new() },
            program_cfg: Shared::Owned(tc.program_cfg(user.panic)),
            features: Shared::Owned(features),
            cfgs: Shared::Owned(cfgs),
            deps: Shared::Owned(deps),
            user,
            tc,
            sysroot,
        })
    }

    /// The crate inputs, the program's at index 0.
    pub fn crates(&'t self) -> Vec<CrateInput<'t>> {
        let mut out = Vec::with_capacity(self.tc.units.len() + 1);
        let syntax = syntax_of(self.user.edition);
        out.push(CrateInput {
            name: self.user.name,
            key: CrateItemKey(ContentId::of("blaze program crate", self.user.name.as_bytes())),
            edition: syntax,
            // The program crate is a binary: under a blaze edition its root's `fn main` is
            // `std::main`'s input (D104, `Implicit::binary`).
            implicit: program_implicit(self.user.edition),
            root: self.user.root,
            shown_from: self.user.dir,
            features: &[],
            deps: &[],
            cfg: &self.program_cfg,
            script: None,
        });
        let metadata = self.features.iter().zip(self.deps.iter()).zip(self.cfgs.iter());
        for (u, ((features, deps), cfg)) in self.tc.units.iter().zip(metadata) {
            out.push(CrateInput {
                name: &u.name,
                key: u.key,
                edition: u.edition,
                implicit: u.implicit,
                root: &u.root,
                shown_from: &u.shown_from,
                features,
                deps,
                cfg,
                script: None,
            });
        }
        out
    }

    /// The source texts table (`SourceTexts`) backing this crate set.
    pub fn texts(&'t self) -> &'t Texts<'t> {
        &self.texts
    }

    /// Every crate's names, resolved together, held in `bump` (the caller's arena, alive as long as
    /// the names), with per-call macro scratch rolled back after each expansion.
    pub fn resolve(&'t self, crates: &[CrateInput<'t>], bump: Bump<'t>) -> Result<Names<'t>, NamesError<'t>> {
        let par = ScratchSerial::new();
        self.resolve_with(crates, &par, bump)
    }

    /// [`Inputs::resolve`] under the caller's `par` (one that asks for each crate's names
    /// groups, `Par::names_groups`).
    pub fn resolve_with<P: blaze_scope::task::Par>(&'t self, crates: &[CrateInput<'t>], par: &P, bump: Bump<'t>) -> Result<Names<'t>, NamesError<'t>> {
        self.texts.resolving(crates, |texts| resolve_crates(crates, self.sysroot, texts, par, bump))?
    }

    /// The names with `roots` (crate indices) solved whole and every other crate's groups on
    /// demand (E13, blaze-scope cells/lazy_deps.rs).
    pub fn names_on_demand(&'t self, crates: &[CrateInput<'t>], roots: &[usize], bump: Bump<'t>) -> Result<blaze_scope::NamesOnDemand<'t>, blaze_scope::NamesOnDemandError<'t>> {
        self.texts.resolving(crates, |texts| blaze_scope::names_on_demand(crates, self.sysroot, texts, roots, bump))
            .map_err(blaze_scope::NamesOnDemandError::Names)?
    }
}

/// Soft cap retained in `ScratchSerial`'s per-call expansion frame after each reset.
const SCRATCH_CALL_KEEP: usize = 2 << 20;

/// Serial `Par` whose macro-expansion (`call_scratch`) and cell-solver (`solve_scratch`) work
/// run in reusable scratch `Frame`s reset and trimmed after each step, preventing bump-arena
/// exhaustion when resolving the 85-crate toolchain library.
pub(crate) struct ScratchSerial {
    call_frame: RefCell<Option<Frame>>,
    solve_frame: RefCell<Option<Frame>>,
}

impl ScratchSerial {
    pub(crate) fn new() -> Self {
        Self {
            call_frame: RefCell::new(Frame::new(Tag::Expand).ok()),
            solve_frame: RefCell::new(Frame::new(Tag::Nameres).ok()),
        }
    }
}

impl Par for ScratchSerial {
    // blaze_scope::task::Par fixes the caller-owned output type, including its allocator.
    fn map<T, F: Fn(usize) -> T>(&self, n: usize, f: F, out: &mut blaze_scope::GuardedVec<'_, T>) {
        Serial.map(n, f, out);
    }

    fn call_scratch(&self, work: &mut dyn FnMut(blaze_own::Arena<'_>)) -> Scratch {
        let Ok(mut slot) = self.call_frame.try_borrow_mut() else {
            return Scratch::Kept;
        };
        let Some(frame) = slot.as_mut() else {
            return Scratch::Kept;
        };
        frame.scope(|f| {
            let erased = Erased::new(f);
            work(erased.arena());
        });
        frame.trim(SCRATCH_CALL_KEEP);
        Scratch::Reset
    }

    fn solve_scratch(&self, work: &mut dyn FnMut(Alloc<'_>)) -> Scratch {
        let Ok(mut slot) = self.solve_frame.try_borrow_mut() else {
            return Scratch::Kept;
        };
        let Some(frame) = slot.as_mut() else {
            return Scratch::Kept;
        };
        frame.scope(|f| {
            let erased = Erased::new(f);
            work(erased.handle());
        });
        frame.trim(0);
        if let Ok(mut call_slot) = self.call_frame.try_borrow_mut() {
            if let Some(call_frame) = call_slot.as_mut() {
                call_frame.trim(0);
            }
        }
        Scratch::Reset
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::cap::Vec;
    use blaze_scope::resolve::{Found, SourceTexts};
    use blaze_toolchain::{ImplicitSysroot, Role, ToolchainView, UnitKind};
    use blaze_toolchain::record::{TargetIn, write};

    use super::{UnitIdentity, pack_root, unit_key};
    use crate::guarded::{dedup_sorted, guard};

    const CORE: UnitIdentity<'static> = UnitIdentity {
        triple: "aarch64-apple-darwin",
        name: "core",
        version: "0.0.0",
        lib: "core",
        root: "core/src/lib.rs",
        role: Role::Core,
        sysroot: ImplicitSysroot::None,
        for_host: false,
    };

    #[test]
    fn shared_pack_distinguishes_units_even_with_identical_cfg_and_features() {
        let key = |unit| unit_key(unit, &[42; 32], UnitKind::Lib, "2024", core::iter::empty(), core::iter::empty());
        let alloc = UnitIdentity { name: "alloc", lib: "alloc", root: "alloc/src/lib.rs", role: Role::Alloc, sysroot: ImplicitSysroot::Core, ..CORE };
        for other in [
            alloc,
            UnitIdentity { triple: "aarch64-unknown-linux-gnu", ..CORE },
            UnitIdentity { name: alloc.name, ..CORE },
            UnitIdentity { version: "0.0.1", ..CORE },
            UnitIdentity { lib: alloc.lib, ..CORE },
            UnitIdentity { root: alloc.root, ..CORE },
            UnitIdentity { role: alloc.role, ..CORE },
            UnitIdentity { sysroot: alloc.sysroot, ..CORE },
            UnitIdentity { for_host: true, ..CORE },
        ] {
            assert_ne!(key(CORE), key(other));
        }
        assert_eq!(pack_root("core", CORE.root), CORE.root);
        assert_eq!(pack_root("core", "src/lib.rs"), CORE.root);
        assert_eq!(pack_root("core", "core2/lib.rs"), "core/core2/lib.rs");
    }

    #[test]
    fn unit_key_covers_edition_kind_and_target_cfg() -> Result<(), &'static str> {
        let pack = [0x42u8; 32];
        let feats = ["std", "alloc"];
        let macos_cfg = [("panic", Some("abort")), ("target_arch", Some("aarch64")), ("target_os", Some("macos"))];
        let linux_cfg = [("panic", Some("abort")), ("target_arch", Some("aarch64")), ("target_os", Some("linux"))];

        let alloc = blaze_own::testing::heap().alloc();
        let targets = [
            TargetIn { triple: "aarch64-apple-darwin", units: &[], cfg: &macos_cfg },
            TargetIn { triple: "aarch64-unknown-linux-gnu", units: &[], cfg: &linux_cfg },
        ];
        let bytes = write(&[], &targets, alloc).map_err(|_| "encode toolchain")?;
        let view = ToolchainView::open(bytes.as_slice(), ToolchainView::id_of_bytes(bytes.as_slice()))
            .map_err(|_| "open view")?;

        let sorted_cfg = |triple: &str| -> Result<_, &'static str> {
            let mut v = guard(Vec::new(), alloc);
            with alloc = alloc {
                v.0.extend_from_iter(view.cfg(triple).ok_or("target cfg")?);
            }
            v.0.sort_unstable();
            dedup_sorted(&mut v.0);
            Ok(v)
        };

        let mac_atoms = sorted_cfg("aarch64-apple-darwin")?;
        let linux_atoms = sorted_cfg("aarch64-unknown-linux-gnu")?;
        let mac = |kind, written: &str| unit_key(CORE, &pack, kind, written, feats.iter().copied(), mac_atoms.0.iter().copied());
        let mac_key = mac(UnitKind::Lib, "2024");
        let linux_key = unit_key(CORE, &pack, UnitKind::Lib, "2024", feats.iter().copied(), linux_atoms.0.iter().copied());

        // Deterministic for identical inputs.
        assert_eq!(mac_key, mac(UnitKind::Lib, "2024"));
        assert_ne!(mac_key, mac(UnitKind::Lib, "blaze-2026.11"), "same Rust syntax, different prelude");
        assert_ne!(mac_key, mac(UnitKind::ProcMacro, "2024"), "proc macros have different implicit externs");
        // Negative control: distinct target cfgs produce distinct unit keys.
        assert_ne!(mac_key, linux_key, "target cfg must enter Toolchain unit_key");
        // Flag (`None`) vs empty value (`Some("")`) hash distinctly.
        assert_ne!(
            unit_key(CORE, &pack, UnitKind::Lib, "2024", feats.iter().copied(), [("custom_flag", None)].into_iter()),
            unit_key(CORE, &pack, UnitKind::Lib, "2024", feats.iter().copied(), [("custom_flag", Some(""))].into_iter()),
        );
        Ok(())
    }

    #[test]
    fn directory_inventory_stays_under_the_root_and_data_preserves_non_utf8() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        let limits = blaze_fetch::pack::Limits { most_files: 16, most_bytes: 1 << 16, most_path: 128 };
        let mut builder = blaze_fetch::pack::Builder::new(blaze_fetch::pack::Kind::Tree, [3; 32], limits, 0, alloc).map_err(|_| "pack builder")?;
        for path in ["before.rs", "src/lib.rs", "src/src/nested.rs", "src2/other.rs"] {
            builder.file(path, blaze_fetch::Mode::File, b"").map_err(|_| "pack source")?;
        }
        builder.file("src/data.bin", blaze_fetch::Mode::File, &[0xff]).map_err(|_| "pack data")?;
        builder.file("src/vendor", blaze_fetch::Mode::Submodule, &[7; 20]).map_err(|_| "pack submodule")?;
        let bytes = builder.finish().map_err(|_| "pack finish")?;
        let pack = blaze_fetch::PackView::open(bytes.as_slice()).map_err(|_| "pack open")?;
        let packs = [("/toolchain/5/", pack)];
        let user = [
            ("/p/src/main.rs".to_owned(), String::new()),
            ("/p/src/child.rs".to_owned(), String::new()),
            ("/p/src2/other.rs".to_owned(), String::new()),
        ];
        let arena = super::Arena::new(super::Tag::Other);
        let texts = super::Texts { user: &user, packs: super::Shared::Borrowed(&packs), arena: &arena, failed: std::sync::OnceLock::new() };
        let root = "/toolchain/5/src/lib.rs";
        let data = "/toolchain/5/src/data.bin";
        let inventory = texts.dir_modules(0, "/p/src/main.rs").map_err(|_| "user inventory")?.ok_or("missing user inventory")?;
        assert_eq!(inventory, &["src/child.rs"]);
        let inventory = texts.dir_modules(1, root).map_err(|_| "pack inventory")?.ok_or("missing pack inventory")?;
        assert_eq!(inventory, &["src/src/nested.rs"]);
        assert!(matches!(texts.source(1, data), Found::Unknown(err) if err.path == data));
        assert!(matches!(texts.source_data(1, root, data), Found::Known(bytes) if bytes == &[0xff]));
        let unread = "/toolchain/5/src/vendor/item.rs";
        assert!(matches!(texts.source_data(1, root, unread), Found::Unknown(err) if err.path == unread));
        assert!(matches!(texts.source(1, unread), Found::Unknown(err) if err.path == unread));
        assert!(matches!(texts.source(1, "/toolchain/5/src/missing.rs"), Found::Absent));
        assert!(matches!(texts.resolving(&[], |files| files.read(1, data)),
            Err(super::NamesError::SourceUnread { error, .. }) if error.path == data));
        assert!(matches!(texts.resolving(&[], |files| files.read_data(1, root, unread)),
            Err(super::NamesError::SourceUnread { error, .. }) if error.path == unread));
        assert!(matches!(texts.resolving(&[], |files| files.read(1, "/toolchain/5/src/missing.rs")), Ok(None)));
        Ok(())
    }

    #[test]
    fn toolchain_open_target_accepts_blaze_2026_11_edition_and_rejects_unknown_edition() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        let limits = blaze_fetch::pack::Limits { most_files: 16, most_bytes: 1 << 16, most_path: 128 };
        let mut pb = blaze_fetch::pack::Builder::new(blaze_fetch::pack::Kind::Tree, [3; 32], limits, 0, alloc).map_err(|_| "pack builder")?;
        pb.file("src/lib.rs", blaze_fetch::Mode::File, b"#![no_core]\n").map_err(|_| "pack file")?;
        let pack = pb.finish().map_err(|_| "pack finish")?.to_vec();
        let pack_digest = blaze_toolchain::shelf::pack_digest(&pack).ok_or("pack footer")?;
        let pack_hex = blaze_toolchain::Hex::of(&pack_digest);

        let dir = std::env::temp_dir().join(format!("blaze-ladder-edition-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).map_err(|_| "mkdir")?;
        std::fs::write(dir.join(pack_hex.as_str()), &pack).map_err(|_| "write pack")?;

        let write_manifest = |ecs_edition: &'static str| -> Result<blaze_toolchain::ToolchainId, &'static str> {
            let krate = |name: &'static str, edition: &'static str, role: blaze_toolchain::Role| blaze_toolchain::record::CrateIn {
                name,
                version: "0.0.0",
                edition,
                lib: name,
                root: "src/lib.rs",
                dir: "",
                role,
                pack_kind: 3,
                pack_len: blaze_own::Int::widen_to::<u64>(pack.len()),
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
            let target = TargetIn { triple: "aarch64-unknown-linux-gnu", units: &units, cfg: &cfg };
            let bytes = write(&crates, &[target], alloc).map_err(|_| "encode")?;
            let id = ToolchainView::id_of_bytes(bytes.as_slice());
            std::fs::write(dir.join(blaze_toolchain::Hex::of(&id.0).as_str()), bytes.as_slice()).map_err(|_| "write manifest")?;
            Ok(id)
        };

        let ok_id = write_manifest("blaze-2026.11")?;
        let mut shelf = super::DirShelf::new(dir.to_string_lossy().into_owned());
        let missing = super::Toolchain::open_target(&mut shelf, ok_id, "other-target").err().ok_or("missing target must fail")?;
        assert_eq!(missing.to_string(), "the toolchain holds no sysroot for `other-target`");
        let tc = super::Toolchain::open_target(&mut shelf, ok_id, "aarch64-unknown-linux-gnu")
            .map_err(|_| "blaze-2026.11 toolchain crate must open")?;
        let core = tc.units.iter().find(|u| u.name == "core").ok_or("core unit missing")?;
        let alloc = tc.units.iter().find(|u| u.name == "alloc").ok_or("alloc unit missing")?;
        assert_ne!(core.key, alloc.key, "shared pack must not alias crates");
        let ecs = tc.units.iter().find(|u| u.name == "blaze_ecs").ok_or("blaze_ecs unit missing")?;
        assert_eq!(ecs.edition, blaze_surface::Edition::E2024);
        assert!(matches!(ecs.implicit.prelude, blaze_unit_graph::Prelude::Blaze(_)));

        let bad_id = write_manifest("1999")?;
        let err = super::Toolchain::open_target(&mut shelf, bad_id, "aarch64-unknown-linux-gnu")
            .err()
            .ok_or("unknown edition must fail")?;
        assert!(matches!(err, super::CratesError::Edition { ref krate, ref written } if krate == "blaze_ecs" && written == "1999"));

        let _ = std::fs::remove_dir_all(&dir);
        Ok(())
    }
}
