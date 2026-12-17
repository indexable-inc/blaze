//! The crate list as a record (D114 rule 1, the coordinator's ruling 2026-11-16 21:1x): what a
//! reader of the world needs of each crate, written ONCE by the job that makes the world (the
//! `UnitGraph` task) and read IN PLACE by a search, so a body edit makes no world: no shelf
//! opened, no package placed, no list made.
//!
//! One row a crate, IN THE WORLD'S ORDER (row `r` is the world's crate `r`: the toolchain's
//! first, then by key), so a world made later from the same graph (a names, script or
//! proc-macro task's, blaze-cli names.rs `Names::made_or_make`) is indexed as the list is; a
//! by-key table finds a row (strictly by key: two crates under one key are refused when
//! written, rule 21). Positions are tree paths (`/<tree>/...`, the world's), never a path of
//! this machine (rules 25, 71). Nothing of a crate's TEXT is here: a fact of a root file is read
//! from that file's outline record by whoever needs it.
//!
//! THE PLANNERS' FACTS (version 6, end-state.md D157: under a standing graph no world is made and
//! no graph decoded): what the names, scripts and units stages plan from, which the world alone
//! does not know, its maker's answers ([`ListFacts`]): each row's `test` cfg and whether its
//! records are public (the lock's checksum), each build-script module (placement, subject, the
//! script's root file), each build-script run (its unit, side, name, version and the runs its
//! `links` closure reads) and each proc-macro crate's module subject. Every one is a function of
//! the graph section and the lock the `UnitGraph` record is keyed by (its source holds the lock's
//! bytes, the layout's reads and the cfgs), and the list is a section of that record, so its out
//! moves with any of them (rule 21). A fact of checkout files the graph's key does not cover
//! (a build-script module's build dependencies' files) is NEVER one of them: a subject that held
//! one put two lists under one graph key (blaze-cli script_modules.rs `subject` 5); such content
//! keys the task that reads it (the module lookup's source) instead.
//!
//! THE TREES. A row's paths are `/<tree>/..`; tree 0 is the checkout and tree `k` (1 and up)
//! is the world's `k`th pack ([`crate::Texts::packs`]). The tree table names each pack by
//! content, as the world knew it when the list was made ([`crate::PackOrigin`]: a toolchain
//! pack by its shelf digest, a fetched package's record by its store key), with the BLAKE3 of
//! its files' listing (`PackView::tree`), which its opener checks: so a reader with no world (a
//! body job, blaze-cli body_types.rs) opens the very packs the world read, in place, and serves
//! every dependency's file text. The files read corrected (D58) follow: `(tree, path in it,
//! corrected text)`, read in place of the pack's bytes as the world reads them.
//!
//! Form (little endian), checked whole once at [`CrateList::open`], then read without checks:
//! a 64-byte header (magic, version, rows `n`, deps `d`, heap length, sysroot core, alloc, std,
//! proc_macro, bstd as row indices or `NONE`, trees `t`, corrected files `c`, modules `m`, runs
//! `u`, producers `q`, macros `p`), `n` rows of [`ROW`] bytes, `d` dependency entries of [`DEP`]
//! bytes, `t` trees of [`TREE`] bytes, `c` corrected files of [`CORRECTED`] bytes, the by-key
//! table (`n` rows, 4 bytes each), `m` modules of [`MODULE`] bytes, the module index when
//! `m > 0` (`n` entries of 4 bytes, module ordinal or [`NONE`]), `u` runs of [`RUN`] bytes,
//! `q` producers and `p` macros of [`SUBJECT`] bytes, then the string heap.

use blaze_build_script::guarded::GuardedVec;
use blaze_id::{ContentId, CrateItemKey};
use blaze_own::{Alloc, cap::Vec};
use blaze_scope::crate_env::{BinNames, EnvFacts, SeenRoot};
use blaze_scope::resolve::SourceTexts;
use blaze_unit_graph::PackageMetaVars;

use crate::{Origin, PackOrigin, Side, World};

const MAGIC: &[u8; 4] = b"BZCL";
/// 2: the tree table and the corrected files (a body job serves its dependencies' texts from
/// them); a version-1 list is refused by name at [`CrateList::open`]. 3: each row's
/// environment facts ([`CrateList::env_facts`]: a body's `env!` is answered from them). 4: the
/// package's `CARGO_PKG_*` metadata in each row ([`META_AT`]). 6: rows in the world's order
/// with a by-key table, the [`TEST`] and [`PUBLIC`] flags, and the planners' tables (modules,
/// runs, producers, macros); a version-5 list is refused by name, so its unit graph is made
/// again (D160). 7: each tree row's pack kind ([`TreeRow::kind`], the byte after the origin's),
/// so a reader of the list knows a tree's kind without mapping its pack; a version-6 list is
/// refused by name and made again. 8: each row's package binaries ([`BIN_EXES_AT`]: an
/// integration test's `CARGO_BIN_EXE_<name>`); a version-7 list is refused by name and made
/// again. 9: the header's sysroot array holds `proc_macro` (`[core, alloc, std, proc_macro,
/// bstd]`, 20 bytes, `HEADER_LEN = 64`); a version-8 list is refused by name and made again.
/// 10: the [`ENV_GIT`] flag (a git dependency sees `/repo/<dir>`, D230), its dir in the
/// member's dir slot; a version-9 list is refused by name and made again.
/// 11: the module index permits constant-time lookup and proves one module per row.
pub const VERSION: u16 = 11;
/// magic 4, version 2, pad 2, `n` 4, `d` 4, heap 4, sysroot 20, `t` 4, `c` 4, `m` 4, `u` 4,
/// `q` 4, `p` 4.
pub const HEADER_LEN: usize = 64;
/// A build-script module: row 4, placement 1 (its maker's byte, never 0), pad 3, subject 32,
/// the script's root file (package-relative) 8.
pub const MODULE: usize = 48;
/// A build-script run: subject 32, its unit 4, side 1, pad 3, the unit's package name 8 and
/// version 8, its producers' start 4 and count 4.
pub const RUN: usize = 64;
/// A producer (a `Script` run's subject) or a proc-macro crate's module subject.
pub const SUBJECT: usize = 32;
/// origin 1 ([`SHELF`] or [`SOURCE`]), the pack's kind 1 ([`pack_kind_byte`]), pad 2, its name
/// 32 (shelf digest or store key), its files' listing BLAKE3 32.
pub const TREE: usize = 68;

/// A pack kind's byte in a tree row (version 7): one per [`blaze_fetch::pack::Kind`], never 0.
fn pack_kind_byte(kind: blaze_fetch::pack::Kind) -> u8 {
    match kind {
        blaze_fetch::pack::Kind::Crate => 1,
        blaze_fetch::pack::Kind::Git => 2,
        blaze_fetch::pack::Kind::Tree => 3,
    }
}

/// A tree row's pack kind byte read back; none for a byte no kind writes.
fn pack_kind_of(byte: u8) -> Option<blaze_fetch::pack::Kind> {
    match byte {
        1 => Some(blaze_fetch::pack::Kind::Crate),
        2 => Some(blaze_fetch::pack::Kind::Git),
        3 => Some(blaze_fetch::pack::Kind::Tree),
        _ => None,
    }
}
/// tree 4, path 8, text 8.
pub const CORRECTED: usize = 20;
/// A tree whose pack is on the toolchain's shelf ([`PackOrigin::Shelf`]).
const SHELF: u8 = 1;
/// A tree whose pack is a record of the sources store ([`PackOrigin::Source`]).
const SOURCE: u8 = 2;
/// key 32, name 8, root 8, shown_from 8, deps 8, side 1, flags 1, script kind 1, pad 1, script
/// subject 32, then the crate's environment facts (blaze-scope `EnvFacts`, from its
/// `CrateEnv::facts`): crate name 8, package name 8, package version 8, binary name 8, the
/// member's dir 8, env flags 1 ([`ENV_PACKAGE`] ..), pad 3, then the package's metadata: 8
/// strings of 8 in `PackageMetaVars::NAMES`' order (all `""` without [`ENV_META`]), then the
/// package's binaries 8 (blaze-scope `BinNames`, joined by `\n`; `""` for a crate not a test or
/// bench).
pub const ROW: usize = 216;
/// Where a row's flags byte is ([`TEST`], [`PUBLIC`] ..): after the key, the five ranges and the
/// side.
pub const FLAGS_AT: usize = 65;
/// Where a row's environment facts start.
pub const ENV_AT: usize = 100;
/// Where a row's package metadata starts.
const META_AT: usize = 144;
/// Where a row's package binaries are (after the 8 metadata strings).
const BIN_EXES_AT: usize = META_AT + 64;

/// The crate has a package (name and version at 108, 116); a toolchain crate has none.
const ENV_PACKAGE: u8 = 1;
/// A binary: its name at 124.
const ENV_BIN: u8 = 2;
/// Its package has a build script.
const ENV_BUILD_SCRIPT: u8 = 4;
/// An integration test or a bench.
const ENV_TEST_OR_BENCH: u8 = 8;
/// It sees its workspace member's dir (at 132; D96 `SeenRoot::Member`), else `/package`.
pub const ENV_MEMBER: u8 = 16;
/// Its package's metadata is known (at [`META_AT`]); without it, the `CARGO_PKG_*` metadata
/// names are unknown.
const ENV_META: u8 = 32;
/// It sees its repository at `/repo` with its package at the dir (at 132; D230
/// `SeenRoot::Git`); never with [`ENV_MEMBER`] (version 10).
pub const ENV_GIT: u8 = 64;
const ENV_FLAGS: u8 = ENV_PACKAGE | ENV_BIN | ENV_BUILD_SCRIPT | ENV_TEST_OR_BENCH | ENV_MEMBER | ENV_META | ENV_GIT;
/// name 8, row 4.
pub const DEP: usize = 12;
/// No row (a sysroot crate the world has not).
pub const NONE: u32 = u32::MAX;

const PROC_MACRO: u8 = 1;
const TOOLCHAIN: u8 = 2;
const MEMBER: u8 = 4;
const REFUSED: u8 = 8;
/// Its cfg holds `test` with no value (the world crate's `CrateInput::cfg`).
pub const TEST: u8 = 16;
/// Its records may hold nothing of a project ([`ListFacts::public`]).
pub const PUBLIC: u8 = 32;
const FLAGS: u8 = PROC_MACRO | TOOLCHAIN | MEMBER | REFUSED | TEST | PUBLIC;

/// A build-script module as its maker answers it ([`ListFacts::module`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Module<'s> {
    /// The run's placement, the maker's own byte (never 0).
    pub ran_as: u8,
    pub subject: [u8; 32],
    /// The build script's root file, package-relative.
    pub root: &'s str,
}

/// A build-script run as its maker answers it ([`ListFacts::runs`]).
#[derive(Clone, Copy, Debug)]
pub struct Run<'s> {
    pub subject: [u8; 32],
    /// The build-script unit of the graph.
    pub unit: u32,
    pub side: Side,
    /// The unit's package name and version.
    pub name: &'s str,
    pub version: &'s str,
    /// The `Script` runs its `links` closure reads, by subject.
    pub producers: &'s [[u8; 32]],
}

/// What the list holds that the world alone does not know: the planners' facts, answered by the
/// list's maker from the graph and the lock the world was made from (module docs, "The planners'
/// facts").
pub trait ListFacts {
    /// The name of crate `at`'s `Script` part (its kind byte and 32-byte subject) when it has a
    /// build script whose run is a task.
    fn script(&self, at: usize) -> Option<[u8; 33]>;
    /// Whether crate `at`'s records may hold nothing of a project.
    fn public(&self, at: usize) -> bool;
    /// The module crate `at`'s package's build script is looked up by.
    fn module(&self, at: usize) -> Option<Module<'_>>;
    /// Each run the crates read, in order of subject, each once.
    fn runs(&self, each: &mut dyn FnMut(Run<'_>));
    /// Each proc-macro crate's module subject, in order, each once.
    fn macros(&self, each: &mut dyn FnMut([u8; 32]));
}

/// The facts of a world with no graph beside it (the tests' worlds): its `Script` names from
/// `script_of`, nothing public, no module, run or macro.
struct ScriptsOnly<'s>(&'s dyn Fn(usize) -> Option<[u8; 33]>);

impl ListFacts for ScriptsOnly<'_> {
    fn script(&self, at: usize) -> Option<[u8; 33]> {
        (self.0)(at)
    }
    fn public(&self, _: usize) -> bool {
        false
    }
    fn module(&self, _: usize) -> Option<Module<'_>> {
        None
    }
    fn runs(&self, _: &mut dyn FnMut(Run<'_>)) {}
    fn macros(&self, _: &mut dyn FnMut([u8; 32])) {}
}

/// A build-script module's entry, read in place.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ModuleRow<'b> {
    /// The row whose package's build script it is.
    pub row: usize,
    pub ran_as: u8,
    pub subject: [u8; 32],
    pub root: &'b str,
}

/// A build-script run's entry, read in place.
#[derive(Clone, Copy, Debug)]
pub struct RunRow<'b> {
    pub subject: [u8; 32],
    pub unit: u32,
    pub side: Side,
    pub name: &'b str,
    pub version: &'b str,
    producers: &'b [u8],
}

impl<'b> RunRow<'b> {
    /// The `Script` runs its `links` closure reads, by subject, as written.
    pub fn producers(&self) -> impl Iterator<Item = [u8; 32]> + 'b {
        self.producers.chunks_exact(SUBJECT).map(subject_of)
    }
}

fn subject_of(b: &[u8]) -> [u8; 32] {
    field(b, 0)
}

/// What a reader of a crate graph asks: the world made fresh, or the list read in place. The
/// check scope's rule ([`crate::check_scope::check_scope_in`]) is written once over it (rule 78).
/// `'n`: what its names borrow (the world's, or the list's bytes).
pub trait CrateGraph<'n> {
    fn len(&self) -> usize;
    fn name(&self, at: usize) -> &'n str;
    fn side(&self, at: usize) -> Side;
    fn proc_macro(&self, at: usize) -> bool;
    fn toolchain(&self, at: usize) -> bool;
    /// The workspace member's package name, or `None` for crates outside the checkout.
    fn member_package(&self, at: usize) -> Option<&'n str>;
    fn refused(&self, at: usize) -> bool;
    /// The crates `at` depends on, by index, in its own order.
    fn deps(&self, at: usize) -> impl Iterator<Item = usize> + '_;
    /// `core`, `alloc`, Rust's `std`, `proc_macro`, bstd.
    fn sysroot(&self) -> [Option<usize>; 5];
}

impl<'w> CrateGraph<'w> for World<'w> {
    fn len(&self) -> usize {
        self.crates.len()
    }
    fn name(&self, at: usize) -> &'w str {
        self.crates.get(at).map_or("", |c| c.input.name)
    }
    fn side(&self, at: usize) -> Side {
        self.crates.get(at).map_or(Side::Target, |c| c.side)
    }
    fn proc_macro(&self, at: usize) -> bool {
        self.crates.get(at).map_or(false, |c| c.proc_macro)
    }
    fn toolchain(&self, at: usize) -> bool {
        self.crates.get(at).map_or(false, |c| matches!(c.origin, Origin::Toolchain(_)))
    }
    fn member_package(&self, at: usize) -> Option<&'w str> {
        let krate = self.crates.get(at)?;
        krate.member.then_some(krate.package)
    }
    fn refused(&self, at: usize) -> bool {
        self.refusal(at).is_some()
    }
    fn deps(&self, at: usize) -> impl Iterator<Item = usize> + '_ {
        self.crates.get(at).into_iter().flat_map(|c| c.input.deps.iter().map(|(_, dep)| *dep))
    }
    fn sysroot(&self) -> [Option<usize>; 5] {
        self.sysroot.all().map(|id| id.map(|id| crate::index(id.0)))
    }
}

/// Why a list was not written or does not open.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ListError {
    /// Two crates of the world under one key (rule 21: the key misses an input).
    SameKey { first: usize, second: usize },
    /// A count or a length past what the form holds (`u32`).
    TooLarge { what: &'static str },
    /// The bytes are not a list of this form: what was wrong, and at which byte.
    Form { what: &'static str, at: usize },
    /// A list of another version of the form (one with no tree table is version 1).
    Version { found: u16 },
    /// The world's packs and their origins are not one to one (`Texts::origins`).
    Origins { packs: usize, origins: usize },
    /// The world holds no environment for its crate `at` (`Texts::crate_env`).
    NoEnv { at: usize },
}

impl core::fmt::Display for ListError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            ListError::Version { found } => {
                write!(f, "a crate list of version {found}, not {VERSION} (crate_list.rs `VERSION`): written by another blaze, so its unit graph is made again")
            }
            ListError::Origins { packs, origins } => write!(f, "the world has {packs} packs and {origins} pack origins (blaze-world `Texts::origins`)"),
            ListError::SameKey { first, second } => write!(f, "crates {first} and {second} of the world have one key (rule 21: its key misses an input)"),
            ListError::TooLarge { what } => write!(f, "the crate list's {what} is past what its form holds"),
            ListError::Form { what, at } => write!(f, "not a crate list of this form: {what} (at byte {at})"),
            ListError::NoEnv { at } => write!(f, "crate {at} of the world has no environment (blaze-world `Texts::crate_env`)"),
        }
    }
}

fn u32_of(n: usize, what: &'static str) -> Result<u32, ListError> {
    u32::try_from(n).map_err(|_| ListError::TooLarge { what })
}

/// The list of a world with no graph beside it: `script_of(at)` is the name of crate `at`'s
/// `Script` part (its kind byte and 32-byte subject) when it has a build script whose run is a
/// task; nothing public, no module, run or macro ([`encode_with`] for a world's maker).
pub fn encode<'a>(world: &World<'_>, script_of: &dyn Fn(usize) -> Option<[u8; 33]>, alloc: Alloc<'a>) -> Result<GuardedVec<'a, u8>, ListError> {
    encode_with(world, &ScriptsOnly(script_of), alloc)
}

/// Whether crate `at` of `world` has `test` among its cfg, with no value ([`TEST`]).
pub fn cfg_test(world: &World<'_>, at: usize) -> bool {
    world.crates.get(at).map_or(false, |c| c.input.cfg.iter().any(|(atom, value)| *atom == "test" && value.is_none()))
}

/// The list of `world`, its rows in the world's order, and the planners' facts `facts` (module
/// docs). Every table is written in an order of the world's or of a subject's, never of a map
/// or of this machine (rule 25): two makers of one world write equal bytes.
pub fn encode_with<'a>(world: &World<'_>, facts: &dyn ListFacts, alloc: Alloc<'a>) -> Result<GuardedVec<'a, u8>, ListError> {
    with alloc = alloc { encode_tables(world, facts) }
}

// The tables share one teardown capability, including across callbacks into ListFacts.
struct Tables<'a, 's> {
    alloc: Alloc<'a>,
    order: Vec<usize>,
    heap: Vec<u8>,
    rows: Vec<u8>,
    deps: Vec<u8>,
    trees: Vec<u8>,
    corrected: Vec<u8>,
    by_key: Vec<u8>,
    found: Vec<(usize, Module<'s>)>,
    modules: Vec<u8>,
    module_index: Vec<u32>,
    runs: Vec<u8>,
    producers: Vec<u8>,
    macros: Vec<u8>,
}

impl Drop for Tables<'_, '_> {
    fn drop(&mut self) {
        let alloc = self.alloc;
        let _macros = crate::Scoped::take(&mut self.macros, alloc);
        let _producers = crate::Scoped::take(&mut self.producers, alloc);
        let _runs = crate::Scoped::take(&mut self.runs, alloc);
        let _module_index = crate::Scoped::take(&mut self.module_index, alloc);
        let _modules = crate::Scoped::take(&mut self.modules, alloc);
        let _found = crate::Scoped::take(&mut self.found, alloc);
        let _by_key = crate::Scoped::take(&mut self.by_key, alloc);
        let _corrected = crate::Scoped::take(&mut self.corrected, alloc);
        let _trees = crate::Scoped::take(&mut self.trees, alloc);
        let _deps = crate::Scoped::take(&mut self.deps, alloc);
        let _rows = crate::Scoped::take(&mut self.rows, alloc);
        let _heap = crate::Scoped::take(&mut self.heap, alloc);
        let _order = crate::Scoped::take(&mut self.order, alloc);
    }
}

fn encode_tables<'a>(world: &World<'_>, facts: &dyn ListFacts) -> Result<GuardedVec<'a, u8>, ListError> using alloc: Alloc<'a> {
    let crates = &world.crates;
    let n = crates.len();
    u32_of(n, "row count")?;
    // Row `r` is the world's crate `r`; the by-key table lists the rows sorted by key.
    let mut tables = Tables {
        alloc, order: Vec::with_capacity(n), heap: Vec::new(), rows: Vec::new(), deps: Vec::new(),
        trees: Vec::new(), corrected: Vec::new(), by_key: Vec::new(), found: Vec::new(),
        modules: Vec::new(), module_index: Vec::new(), runs: Vec::new(), producers: Vec::new(), macros: Vec::new(),
    };
    let Tables {
        order, heap, rows, deps, trees, corrected, by_key, found, modules, module_index, runs, producers, macros, ..
    } = &mut tables;
    order.extend_from_iter(0..n);
    let key = |&at: &usize| crates.get(at).map(|c| c.input.key.0.0);
    order.sort_unstable_by_key(key);
    for (&a, &b) in order.iter().zip(order.iter().skip(1)) {
        if key(&a) == key(&b) {
            return Err(ListError::SameKey { first: a.min(b), second: a.max(b) });
        }
    }
    // Rows are in world order. A present reference must always name a real row,
    // including a sysroot reference (NONE is reserved for an absent crate).
    let row_of = |at: usize, what: &'static str| {
        if at < n { u32_of(at, "crate row") } else { Err(ListError::Form { what, at }) }
    };
    let table_bytes = |count: usize, width: usize| {
        count.checked_mul(width).filter(|&n| isize::try_from(n).is_ok()).ok_or(ListError::TooLarge { what: "table size" })
    };
    rows.reserve_exact(table_bytes(n, ROW)?);
    let mut d = 0usize;
    for (at, c) in crates.iter().enumerate() {
        rows.extend_from_slice(&c.input.key.0.0);
        rows.extend_from_slice(&text(c.input.name, heap)?);
        rows.extend_from_slice(&text(c.input.root, heap)?);
        rows.extend_from_slice(&text(c.input.shown_from, heap)?);
        rows.extend_from_slice(&u32_of(d, "dependency count")?.to_le_bytes());
        rows.extend_from_slice(&u32_of(c.input.deps.len(), "dependency count")?.to_le_bytes());
        for (name, dep) in c.input.deps.iter() {
            deps.extend_from_slice(&text(name, heap)?);
            deps.extend_from_slice(&row_of(*dep, "a dependency names no crate")?.to_le_bytes());
            d += 1;
        }
        rows.push(side_byte(c.side));
        let mut flags = 0;
        if c.proc_macro {
            flags |= PROC_MACRO;
        }
        if matches!(c.origin, Origin::Toolchain(_)) {
            flags |= TOOLCHAIN;
        }
        if c.member {
            flags |= MEMBER;
        }
        if world.refusal(at).is_some() {
            flags |= REFUSED;
        }
        if cfg_test(world, at) {
            flags |= TEST;
        }
        if facts.public(at) {
            flags |= PUBLIC;
        }
        rows.push(flags);
        match facts.script(at) {
            Some([kind, subject @ ..]) => {
                // A kind byte of 0 would read as "no script": the name's kind is never 0 here.
                if kind == 0 {
                    return Err(ListError::Form { what: "a script part's kind byte is 0", at: rows.len() });
                }
                rows.push(kind);
                rows.push(0);
                rows.extend_from_slice(&subject);
            }
            None => {
                rows.extend_from_slice(&[0; 34]);
            }
        }
        // The environment's facts, as the world made it (its `CrateEnv`, never joined with a
        // script's record: that is read by each reader as its own input).
        let env = world.texts.crate_env(at).ok_or(ListError::NoEnv { at })?.facts();
        let mut env_flags = 0;
        rows.extend_from_slice(&text(env.crate_name, heap)?);
        let (package, version) = (c.package, c.version);
        if env.package.is_some() {
            env_flags |= ENV_PACKAGE;
        }
        rows.extend_from_slice(&text(package, heap)?);
        rows.extend_from_slice(&text(version, heap)?);
        if env.bin.is_some() {
            env_flags |= ENV_BIN;
        }
        rows.extend_from_slice(&text(env.bin.unwrap_or(""), heap)?);
        let dir = match env.seen {
            SeenRoot::Package => "",
            SeenRoot::Git { dir } => {
                env_flags |= ENV_GIT;
                dir
            }
            SeenRoot::Member { dir } => {
                env_flags |= ENV_MEMBER;
                dir
            }
        };
        rows.extend_from_slice(&text(dir, heap)?);
        if env.build_script {
            env_flags |= ENV_BUILD_SCRIPT;
        }
        if env.test_or_bench {
            env_flags |= ENV_TEST_OR_BENCH;
        }
        if env.meta.is_some() {
            env_flags |= ENV_META;
        }
        rows.extend_from_slice(&[env_flags, 0, 0, 0]);
        for value in env.meta.unwrap_or_default().values() {
            rows.extend_from_slice(&text(value, heap)?);
        }
        rows.extend_from_slice(&text(env.bin_exes.joined(), heap)?);
    }
    // The trees past the checkout, in the world's order (tree `k` is pack `k - 1`).
    let (packs, origins) = (world.texts.packs(), world.texts.origins());
    if packs.len() != origins.len() {
        return Err(ListError::Origins { packs: packs.len(), origins: origins.len() });
    }
    trees.reserve_exact(table_bytes(packs.len(), TREE)?);
    for (pack, origin) in packs.iter().zip(origins.iter()) {
        let (kind, name) = match origin {
            PackOrigin::Shelf { digest } => (SHELF, *digest),
            PackOrigin::Source { key } => (SOURCE, key.0),
        };
        trees.extend_from_slice(&[kind, pack_kind_byte(pack.kind()), 0, 0]);
        trees.extend_from_slice(&name);
        trees.extend_from_slice(&pack.tree().0);
    }
    let corrected_files = world.texts.corrected();
    corrected.reserve_exact(table_bytes(corrected_files.len(), CORRECTED)?);
    for (tree, path, text_of) in corrected_files.iter() {
        corrected.extend_from_slice(&tree.to_le_bytes());
        corrected.extend_from_slice(&text(path, heap)?);
        corrected.extend_from_slice(&text(text_of, heap)?);
    }
    by_key.reserve_exact(table_bytes(n, 4)?);
    for at in order.iter() {
        by_key.extend_from_slice(&u32_of(*at, "by-key row")?.to_le_bytes());
    }
    // The modules, by (subject, row): a module two crates' packages share is two entries.
    for at in 0..n {
        if let Some(module) = facts.module(at) {
            if module.ran_as == 0 {
                return Err(ListError::Form { what: "a module's placement byte is 0", at });
            }
            found.push((at, module));
        }
    }
    found.sort_unstable_by(|a, b| (a.1.subject, a.0).cmp(&(b.1.subject, b.0)));
    modules.reserve_exact(table_bytes(found.len(), MODULE)?);
    if !found.is_empty() {
        module_index.extend_from_iter((0..n).map(|_| NONE));
    }
    for (e, (at, module)) in found.iter().enumerate() {
        *module_index.get_mut(*at).ok_or(ListError::Form { what: "a module names no row", at: *at })? = u32_of(e, "module index")?;
        modules.extend_from_slice(&u32_of(*at, "module row")?.to_le_bytes());
        modules.extend_from_slice(&[module.ran_as, 0, 0, 0]);
        modules.extend_from_slice(&module.subject);
        modules.extend_from_slice(&text(module.root, heap)?);
    }
    let mut last: Option<[u8; 32]> = None;
    let mut bad: Result<(), ListError> = Ok(());
    facts.runs(&mut |run| {
        if bad.is_err() {
            return;
        }
        if last.map_or(false, |last| last >= run.subject) {
            bad = Err(ListError::Form { what: "the runs are not strictly by subject", at: runs.len() });
            return;
        }
        last = Some(run.subject);
        let one = (|| -> Result<(), ListError> {
            runs.extend_from_slice(&run.subject);
            runs.extend_from_slice(&run.unit.to_le_bytes());
            runs.extend_from_slice(&[side_byte(run.side), 0, 0, 0]);
            runs.extend_from_slice(&text(run.name, heap)?);
            runs.extend_from_slice(&text(run.version, heap)?);
            runs.extend_from_slice(&u32_of(producers.len() / SUBJECT, "producer count")?.to_le_bytes());
            runs.extend_from_slice(&u32_of(run.producers.len(), "producer count")?.to_le_bytes());
            for producer in run.producers.iter() {
                producers.extend_from_slice(producer);
            }
            Ok(())
        })();
        bad = one;
    });
    bad?;
    let mut last: Option<[u8; 32]> = None;
    let mut unsorted = false;
    facts.macros(&mut |subject| {
        unsorted |= last.map_or(false, |last| last >= subject);
        last = Some(subject);
        macros.extend_from_slice(&subject);
    });
    if unsorted {
        return Err(ListError::Form { what: "the macros are not strictly by subject", at: 0 });
    }
    let sizes = [
        rows.len(), deps.len(), trees.len(), corrected.len(), by_key.len(), modules.len(),
        table_bytes(module_index.len(), 4)?, runs.len(), producers.len(), macros.len(), heap.len(),
    ];
    let total = sizes.into_iter().try_fold(HEADER_LEN, usize::checked_add)
        .filter(|&n| isize::try_from(n).is_ok()).ok_or(ListError::TooLarge { what: "record size" })?;
    let mut out = GuardedVec::with_capacity(total);
    out.extend_from_slice(MAGIC);
    out.extend_from_slice(&VERSION.to_le_bytes());
    out.extend_from_slice(&[0, 0]);
    out.extend_from_slice(&u32_of(n, "row count")?.to_le_bytes());
    out.extend_from_slice(&u32_of(d, "dependency count")?.to_le_bytes());
    out.extend_from_slice(&u32_of(heap.len(), "string heap")?.to_le_bytes());
    for id in world.sysroot.all() {
        let row = match id {
            Some(id) => {
                let at = usize::try_from(id.0).map_err(|_| ListError::TooLarge { what: "sysroot row" })?;
                row_of(at, "a sysroot entry names no crate")?
            }
            None => NONE,
        };
        out.extend_from_slice(&row.to_le_bytes());
    }
    out.extend_from_slice(&u32_of(packs.len(), "tree count")?.to_le_bytes());
    out.extend_from_slice(&u32_of(corrected_files.len(), "corrected file count")?.to_le_bytes());
    out.extend_from_slice(&u32_of(found.len(), "module count")?.to_le_bytes());
    out.extend_from_slice(&u32_of(runs.len() / RUN, "run count")?.to_le_bytes());
    out.extend_from_slice(&u32_of(producers.len() / SUBJECT, "producer count")?.to_le_bytes());
    out.extend_from_slice(&u32_of(macros.len() / SUBJECT, "macro count")?.to_le_bytes());
    out.extend_from_slice(rows);
    out.extend_from_slice(deps);
    out.extend_from_slice(trees);
    out.extend_from_slice(corrected);
    out.extend_from_slice(by_key);
    out.extend_from_slice(modules);
    for e in module_index.iter() {
        out.extend_from_slice(&e.to_le_bytes());
    }
    out.extend_from_slice(runs);
    out.extend_from_slice(producers);
    out.extend_from_slice(macros);
    out.extend_from_slice(heap);
    Ok(out)
}

pub(super) fn side_byte(side: Side) -> u8 {
    match side {
        Side::Target => 0,
        Side::Macro => 1,
    }
}

/// Where tree `k` (1 and up) of a list is kept, and its files' identity.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TreeRow {
    pub origin: PackOrigin,
    /// The pack's kind (`PackView::kind`), as the list's world mapped it: read from the row, so
    /// a reader that needs only the kind (engine_scope_reads.rs `ReadGrains::new`) maps no pack.
    pub kind: blaze_fetch::pack::Kind,
    /// The BLAKE3 of the pack's files' listing (`PackView::tree`): its opener checks the pack it
    /// mapped is this one.
    pub files: [u8; 32],
}

/// `s` into `heap`: its (offset, length), each a `u32`.
fn text(s: &str, heap: &mut Vec<u8>) -> Result<[u8; 8], ListError> using alloc: Alloc<'_> {
    let off = u32_of(heap.len(), "string heap")?;
    let len = u32_of(s.len(), "string length")?;
    let end = off.checked_add(len).ok_or(ListError::TooLarge { what: "string heap" })?;
    isize::try_from(end).map_err(|_| ListError::TooLarge { what: "string heap" })?;
    heap.extend_from_slice(s.as_bytes());
    Ok((u64::from(off) | (u64::from(len) << 32)).to_le_bytes())
}

/// A list read in place: every range checked once, at [`CrateList::open`].
#[derive(Clone, Copy)]
pub struct CrateList<'b> {
    rows: &'b [u8],
    deps: &'b [u8],
    trees: &'b [u8],
    corrected: &'b [u8],
    by_key: &'b [u8],
    modules: &'b [u8],
    module_index: &'b [u8],
    runs: &'b [u8],
    producers: &'b [u8],
    macros: &'b [u8],
    heap: &'b str,
    n: usize,
    sysroot: [u32; 5],
}

/// The first of `0..len` for which `before` is false (`before` true on a prefix).
fn partition(len: usize, before: impl Fn(usize) -> bool) -> usize {
    let (mut lo, mut hi) = (0, len);
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if before(mid) { lo = mid + 1 } else { hi = mid }
    }
    lo
}

// The header and each table have a validated width. An out-of-range public
// row lookup has no fields and reads like a zero row.
fn field<const N: usize>(bytes: &[u8], at: usize) -> [u8; N] {
    let Some(bytes) = bytes.get(at..).and_then(|tail| tail.get(..N)) else { return [0; N] };
    bytes.try_into().unwrap_or([0; N])
}

fn le32(b: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(field(b, at))
}

impl<'b> CrateList<'b> {
    /// The list in `bytes`, checked whole: the header, the lengths, every string range in the
    /// heap and on a character boundary, every dependency's row, the by-key table strictly by
    /// key over every row once, each module's row, each run's producers, the runs and macros
    /// strictly by subject and the modules by (subject, row).
    pub fn open(bytes: &'b [u8]) -> Result<CrateList<'b>, ListError> {
        let form = |what: &'static str, at: usize| ListError::Form { what, at };
        let Some([lo, hi, ..]) = bytes.strip_prefix(MAGIC) else {
            return Err(form("no magic", 0));
        };
        let found = u16::from_le_bytes([*lo, *hi]);
        if found != VERSION {
            return Err(ListError::Version { found });
        }
        if bytes.len() < HEADER_LEN {
            return Err(form("shorter than its header", 0));
        }
        let n = crate::index(le32(bytes, 8));
        let d = crate::index(le32(bytes, 12));
        let h = crate::index(le32(bytes, 16));
        let t = crate::index(le32(bytes, 40));
        let c = crate::index(le32(bytes, 44));
        let m = crate::index(le32(bytes, 48));
        let u = crate::index(le32(bytes, 52));
        let q = crate::index(le32(bytes, 56));
        let p = crate::index(le32(bytes, 60));
        let after = |start: usize, count: usize, size: usize, at: usize| {
            count.checked_mul(size).and_then(|len| start.checked_add(len)).ok_or(form("a table's length overflows", at))
        };
        let rows_end = after(HEADER_LEN, n, ROW, 8)?;
        let deps_end = after(rows_end, d, DEP, 12)?;
        let trees_end = after(deps_end, t, TREE, 40)?;
        let corrected_end = after(trees_end, c, CORRECTED, 44)?;
        let by_key_end = after(corrected_end, n, 4, 8)?;
        let modules_end = after(by_key_end, m, MODULE, 48)?;
        let index_end = after(modules_end, if m == 0 { 0 } else { n }, 4, 48)?;
        let runs_end = after(index_end, u, RUN, 52)?;
        let producers_end = after(runs_end, q, SUBJECT, 56)?;
        let macros_end = after(producers_end, p, SUBJECT, 60)?;
        if macros_end.checked_add(h) != Some(bytes.len()) {
            return Err(form("the lengths do not add up to the bytes", 16));
        }
        let table = |start: usize, end: usize| bytes.get(start..end).ok_or(form("truncated table", start));
        let heap = core::str::from_utf8(table(macros_end, bytes.len())?).map_err(|cause| {
            // valid_up_to is bounded by the tail length.
            form("the string heap is not UTF-8", macros_end + cause.valid_up_to())
        })?;
        let mut sysroot = [NONE; 5];
        for (i, s) in sysroot.iter_mut().enumerate() {
            *s = le32(bytes, 20 + 4 * i);
            if *s != NONE && crate::index(*s) >= n {
                return Err(form("a sysroot row past the rows", 20 + 4 * i));
            }
        }
        let list = CrateList {
            rows: table(HEADER_LEN, rows_end)?,
            deps: table(rows_end, deps_end)?,
            trees: table(deps_end, trees_end)?,
            corrected: table(trees_end, corrected_end)?,
            by_key: table(corrected_end, by_key_end)?,
            modules: table(by_key_end, modules_end)?,
            module_index: table(modules_end, index_end)?,
            runs: table(index_end, runs_end)?,
            producers: table(runs_end, producers_end)?,
            macros: table(producers_end, macros_end)?,
            heap,
            n,
            sysroot,
        };
        let text_ok = |b: &[u8], at: usize| {
            let (off, len) = (crate::index(le32(b, at)), crate::index(le32(b, at + 4)));
            off.checked_add(len).and_then(|end| heap.get(off..end)).is_some()
        };
        // Each edge belongs to exactly one row. Checking ranges separately would
        // permit one long edge list to be replayed by every row.
        let mut dep_end = 0;
        for (r, row) in list.rows.chunks_exact(ROW).enumerate() {
            for at in [32, 40, 48] {
                if !text_ok(row, at) {
                    return Err(form("a row's string is outside the heap", HEADER_LEN + r * ROW + at));
                }
            }
            let (start, count) = (crate::index(le32(row, 56)), crate::index(le32(row, 60)));
            if start != dep_end || count > d - dep_end {
                return Err(form("dependencies do not partition the table", HEADER_LEN + r * ROW + 56));
            }
            dep_end += count;
            if row.get(66) == Some(&0) && field::<32>(row, 68) != [0; 32] {
                return Err(form("a script subject has no kind", HEADER_LEN + r * ROW + 66));
            }
            if !matches!(row.get(64), Some(0 | 1)) {
                return Err(form("a side that is neither target nor macro", HEADER_LEN + r * ROW + 64));
            }
            for at in [ENV_AT, ENV_AT + 8, ENV_AT + 16, ENV_AT + 24, ENV_AT + 32].into_iter().chain((0..8).map(|i| META_AT + 8 * i)).chain([BIN_EXES_AT]) {
                if !text_ok(row, at) {
                    return Err(form("a row's environment string is outside the heap", HEADER_LEN + r * ROW + at));
                }
            }
            // The binaries are checked here once, so the facts read later need no check.
            if BinNames::new(list.text(row, BIN_EXES_AT)).is_none() {
                return Err(form("a row's package binaries are not sorted names, each once", HEADER_LEN + r * ROW + BIN_EXES_AT));
            }
            let [env, a, b, c] = field::<4>(row, ENV_AT + 40);
            if env & !ENV_FLAGS != 0 || [a, b, c] != [0, 0, 0] {
                return Err(form("a row's environment flags name no fact", HEADER_LEN + r * ROW + ENV_AT + 40));
            }
            // The member's dir is checked here once, so the facts read later need no check.
            if env & ENV_MEMBER != 0 && SeenRoot::member(list.text(row, ENV_AT + 32)).is_err() {
                return Err(form("a row's member dir is not a plain path under the workspace", HEADER_LEN + r * ROW + ENV_AT + 32));
            }
            // A git package's dir likewise; a row is a member's or a git package's, never both.
            if env & ENV_GIT != 0 {
                if env & ENV_MEMBER != 0 {
                    return Err(form("a row's environment is both a member's and a git package's", HEADER_LEN + r * ROW + ENV_AT + 40));
                }
                if SeenRoot::git(list.text(row, ENV_AT + 32)).is_err() {
                    return Err(form("a row's git package dir is not a plain path under its repository", HEADER_LEN + r * ROW + ENV_AT + 32));
                }
            }
            if row.get(FLAGS_AT).map_or(true, |flags| *flags & !FLAGS != 0) {
                return Err(form("a row's flags name no fact", HEADER_LEN + r * ROW + FLAGS_AT));
            }
        }
        if dep_end != d {
            return Err(form("unclaimed dependencies", 12));
        }
        // The by-key table: every entry a row, strictly by key, so each row once (n entries).
        for e in 0..n {
            let r = crate::index(le32(list.by_key, e * 4));
            if r >= n {
                return Err(form("the by-key table names no row", corrected_end + e * 4));
            }
            if e > 0 && list.key(crate::index(le32(list.by_key, (e - 1) * 4))).0.0 >= list.key(r).0.0 {
                return Err(form("the by-key table is not strictly by key", corrected_end + e * 4));
            }
        }
        let mut previous = None;
        for (e, module) in list.modules.chunks_exact(MODULE).enumerate() {
            let row = usize::try_from(le32(module, 0)).map_err(|_| form("invalid module row", by_key_end + e * MODULE))?;
            let [placement, a, b, c] = field::<4>(module, 4);
            if row >= n || placement == 0 || [a, b, c] != [0, 0, 0] || !text_ok(module, 40) {
                return Err(form("a module names no row, no placement or no string", by_key_end + e * MODULE));
            }
            let slot = row * 4;
            if usize::try_from(le32(list.module_index, slot)) != Ok(e) {
                return Err(form("a module has no unique row", modules_end + slot));
            }
            let key = (field::<SUBJECT>(module, 8), row);
            if previous.replace(key).map_or(false, |prior| prior >= key) {
                return Err(form("the modules are not strictly by subject and row", by_key_end + e * MODULE));
            }
        }
        for (r, slot) in list.module_index.chunks_exact(4).enumerate() {
            let e = le32(slot, 0);
            if e != NONE {
                let index = usize::try_from(e).map_err(|_| form("invalid module index", modules_end + r * 4))?;
                if index >= m || usize::try_from(le32(list.modules, index * MODULE)) != Ok(r) {
                    return Err(form("a row names another module", modules_end + r * 4));
                }
            }
        }
        let mut producer_end = 0;
        let mut previous = None;
        for (e, run) in list.runs.chunks_exact(RUN).enumerate() {
            let (start, count) = (crate::index(le32(run, 56)), crate::index(le32(run, 60)));
            let [side, a, b, c] = field::<4>(run, 36);
            if side > 1 || [a, b, c] != [0, 0, 0] || !text_ok(run, 40) || !text_ok(run, 48) || start != producer_end || count > q - producer_end {
                return Err(form("a run names no side, no string or producers outside the table", index_end + e * RUN));
            }
            producer_end += count;
            let subject = subject_of(run);
            if previous.replace(subject).map_or(false, |prior| prior >= subject) {
                return Err(form("the runs are not strictly by subject", index_end + e * RUN));
            }
        }
        if producer_end != q {
            return Err(form("unclaimed producers", 56));
        }
        let mut previous = None;
        for (e, subject) in list.macros.chunks_exact(SUBJECT).enumerate() {
            if previous.replace(subject).map_or(false, |prior| prior >= subject) {
                return Err(form("the macros are not strictly by subject", producers_end + e * SUBJECT));
            }
        }
        for (e, dep) in list.deps.chunks_exact(DEP).enumerate() {
            if !text_ok(dep, 0) || crate::index(le32(dep, 8)) >= n {
                return Err(form("a dependency names no row or no string", rows_end + e * DEP));
            }
        }
        for (k, tree) in list.trees.chunks_exact(TREE).enumerate() {
            let [origin, kind, a, b] = field::<4>(tree, 0);
            if !matches!(origin, SHELF | SOURCE) || [a, b] != [0, 0] {
                return Err(form("a tree's kind is neither shelf nor source", deps_end + k * TREE));
            }
            if pack_kind_of(kind).is_none() {
                return Err(form("a tree's pack kind is none of crate, git or tree", deps_end + k * TREE + 1));
            }
        }
        for (e, file) in list.corrected.chunks_exact(CORRECTED).enumerate() {
            let tree = crate::index(le32(file, 0));
            if tree == 0 || tree > t {
                return Err(form("a corrected file names no tree of the table", trees_end + e * CORRECTED));
            }
            if !text_ok(file, 4) || !text_ok(file, 12) {
                return Err(form("a corrected file's string is outside the heap", trees_end + e * CORRECTED));
            }
        }
        Ok(list)
    }

    /// How many trees past the checkout the rows' paths name: tree `k` is `1..=trees()`.
    pub fn trees(&self) -> usize {
        self.trees.len() / TREE
    }

    /// Where tree `k` (1 and up) is kept, and its files' identity; none for the checkout (0) or
    /// past the table.
    pub fn tree(&self, k: usize) -> Option<TreeRow> {
        let at = k.checked_sub(1)?.checked_mul(TREE)?;
        let row = self.trees.get(at..at.checked_add(TREE)?)?;
        let name = field(row, 4);
        let files = field(row, 36);
        let origin = match *row.first()? {
            SHELF => PackOrigin::Shelf { digest: name },
            SOURCE => PackOrigin::Source { key: ContentId(name) },
            _ => return None,
        };
        // Checked once at [`CrateList::open`]: every row's kind byte is one `pack_kind_of` reads.
        let kind = pack_kind_of(*row.get(1)?)?;
        Some(TreeRow { origin, kind, files })
    }

    /// The files read corrected (D58), in the world's order: `(tree, path in its pack, text)`,
    /// read in place of the pack's bytes (`crate::Texts::corrected`).
    pub fn corrected(&self) -> impl Iterator<Item = (u32, &'b str, &'b str)> + '_ {
        self.corrected.chunks_exact(CORRECTED).map(|file| (le32(file, 0), self.text(file, 4), self.text(file, 12)))
    }

    fn row(&self, r: usize) -> &'b [u8] {
        if r >= self.n {
            return &[];
        }
        self.rows.get(r * ROW..(r + 1) * ROW).unwrap_or_default()
    }

    fn flags(&self, r: usize) -> u8 {
        self.row(r).get(FLAGS_AT).copied().unwrap_or_default()
    }

    fn text(&self, b: &[u8], at: usize) -> &'b str {
        let (off, len) = (crate::index(le32(b, at)), crate::index(le32(b, at + 4)));
        off.checked_add(len).and_then(|end| self.heap.get(off..end)).unwrap_or_default()
    }

    /// The row of the crate `key`: a search of the by-key table in the bytes, nothing allocated.
    pub fn find(&self, key: CrateItemKey) -> Option<usize> {
        let (mut lo, mut hi) = (0, self.n);
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let r = crate::index(le32(self.by_key, mid * 4));
            match self.key(r).0.0.cmp(&key.0.0) {
                core::cmp::Ordering::Less => lo = mid + 1,
                core::cmp::Ordering::Greater => hi = mid,
                core::cmp::Ordering::Equal => return Some(r),
            }
        }
        None
    }

    /// Its cfg holds `test` with no value ([`TEST`]).
    pub fn test(&self, r: usize) -> bool {
        self.flags(r) & TEST != 0
    }
    /// Its records may hold nothing of a project ([`PUBLIC`]).
    pub fn public(&self, r: usize) -> bool {
        self.flags(r) & PUBLIC != 0
    }
    /// Its package's name as the world holds it (`Crate::package`; `""` for none).
    pub fn package(&self, r: usize) -> &'b str {
        self.text(self.row(r), ENV_AT + 8)
    }

    fn module_at(&self, e: usize) -> ModuleRow<'b> {
        let module = self.modules.chunks_exact(MODULE).nth(e).unwrap_or_default();
        ModuleRow {
            row: crate::index(le32(module, 0)),
            ran_as: module.get(4).copied().unwrap_or_default(),
            subject: field(module, 8),
            root: self.text(module, 40),
        }
    }
    /// Every build-script module, by (subject, row).
    pub fn modules(&self) -> impl Iterator<Item = ModuleRow<'b>> + '_ {
        (0..self.modules.len() / MODULE).map(|e| self.module_at(e))
    }
    /// The module row `r`'s package's build script is looked up by.
    pub fn module_of(&self, r: usize) -> Option<ModuleRow<'b>> {
        if self.module_index.is_empty() || r >= self.n {
            return None;
        }
        let e = le32(self.module_index, r * 4);
        match usize::try_from(e) {
            Ok(index) if e != NONE => Some(self.module_at(index)),
            Ok(_) | Err(_) => None,
        }
    }
    /// The first module (by row) whose subject is `subject`.
    pub fn module(&self, subject: [u8; 32]) -> Option<ModuleRow<'b>> {
        let m = self.modules.len() / MODULE;
        let at = partition(m, |e| field::<SUBJECT>(self.modules, e * MODULE + 8) < subject);
        (at < m).then(|| self.module_at(at)).filter(|module| module.subject == subject)
    }

    fn run_at(&self, e: usize) -> RunRow<'b> {
        let run = self.runs.chunks_exact(RUN).nth(e).unwrap_or_default();
        let (start, count) = (crate::index(le32(run, 56)), crate::index(le32(run, 60)));
        RunRow {
            subject: subject_of(run),
            unit: le32(run, 32),
            side: if run.get(36) == Some(&1) { Side::Macro } else { Side::Target },
            name: self.text(run, 40),
            version: self.text(run, 48),
            producers: self.producers.get(start * SUBJECT..(start + count) * SUBJECT).unwrap_or_default(),
        }
    }
    /// Every build-script run the crates read, by subject.
    pub fn runs(&self) -> impl Iterator<Item = RunRow<'b>> + '_ {
        (0..self.runs.len() / RUN).map(|e| self.run_at(e))
    }
    /// The run `subject`.
    pub fn run(&self, subject: [u8; 32]) -> Option<RunRow<'b>> {
        let u = self.runs.len() / RUN;
        let at = partition(u, |e| field::<SUBJECT>(self.runs, e * RUN) < subject);
        (at < u).then(|| self.run_at(at)).filter(|run| run.subject == subject)
    }
    /// Every proc-macro crate's module subject, in order.
    pub fn macros(&self) -> impl Iterator<Item = [u8; 32]> + 'b {
        self.macros.chunks_exact(SUBJECT).map(subject_of)
    }

    pub fn key(&self, r: usize) -> CrateItemKey {
        CrateItemKey(ContentId(subject_of(self.row(r))))
    }
    pub fn root(&self, r: usize) -> &'b str {
        self.text(self.row(r), 40)
    }
    pub fn shown_from(&self, r: usize) -> &'b str {
        self.text(self.row(r), 48)
    }
    pub fn version(&self, r: usize) -> &'b str {
        self.text(self.row(r), ENV_AT + 16)
    }
    /// Its root is in the checkout (tree 0): a workspace member's crate.
    pub fn member(&self, r: usize) -> bool {
        self.flags(r) & MEMBER != 0
    }
    /// Each dependency: the name it calls it, and its row.
    pub fn deps_named(&self, r: usize) -> impl Iterator<Item = (&'b str, usize)> + '_ {
        let row = self.row(r);
        let (start, count) = (crate::index(le32(row, 56)), crate::index(le32(row, 60)));
        self.deps.chunks_exact(DEP).skip(start).take(count).map(move |dep| {
            (self.text(dep, 0), crate::index(le32(dep, 8)))
        })
    }
    /// The name of its `Script` part (kind byte, subject), when it has one.
    pub fn script(&self, r: usize) -> Option<[u8; 33]> {
        let row = self.row(r);
        let kind = *row.get(66)?;
        if kind == 0 {
            return None;
        }
        // The padding byte just before the subject becomes the kind byte.
        let mut name = field::<33>(row, 67);
        *name.first_mut()? = kind;
        Some(name)
    }
    /// The facts of its environment as the world made it (blaze-scope `CrateEnv::facts`), its
    /// files read under `shown_from`: `CrateEnv::of` of them answers every `env!` as the
    /// world's environment of the crate does. No script record is joined (`script: None`): a
    /// reader with the crate's `Script` input passes its outputs in the facts it hands `of`.
    pub fn env_facts(&self, r: usize) -> EnvFacts<'b> {
        let row = self.row(r);
        let flags = row.get(ENV_AT + 40).copied().unwrap_or_default();
        EnvFacts {
            crate_name: self.text(row, ENV_AT),
            package: (flags & ENV_PACKAGE != 0).then(|| (self.text(row, ENV_AT + 8), self.text(row, ENV_AT + 16))),
            bin: (flags & ENV_BIN != 0).then(|| self.text(row, ENV_AT + 24)),
            // A member's or git package's dir was checked a plain path at `open`, and not both.
            seen: if flags & ENV_MEMBER != 0 {
                SeenRoot::Member { dir: self.text(row, ENV_AT + 32) }
            } else if flags & ENV_GIT != 0 {
                SeenRoot::Git { dir: self.text(row, ENV_AT + 32) }
            } else {
                SeenRoot::Package
            },
            read_folder: self.shown_from(r),
            build_script: flags & ENV_BUILD_SCRIPT != 0,
            script: None,
            test_or_bench: flags & ENV_TEST_OR_BENCH != 0,
            // Checked a `BinNames` at `open`: the `NONE` arm is never taken.
            bin_exes: BinNames::new(self.text(row, BIN_EXES_AT)).unwrap_or(BinNames::NONE),
            meta: (flags & ENV_META != 0).then(|| PackageMetaVars::from_values(core::array::from_fn(|i| self.text(row, META_AT + 8 * i)))),
        }
    }
}

/// Whether two environments' facts are one (the script record aside): `read_folder` compared
/// without its trailing `/`, as `CrateEnv::of` keeps it.
fn same_facts(a: &EnvFacts<'_>, b: &EnvFacts<'_>) -> bool {
    a.crate_name == b.crate_name
        && a.package == b.package
        && a.bin == b.bin
        && a.seen == b.seen
        && a.read_folder.trim_end_matches('/') == b.read_folder.trim_end_matches('/')
        && a.build_script == b.build_script
        && a.test_or_bench == b.test_or_bench
        && a.bin_exes == b.bin_exes
        && a.meta == b.meta
}

impl<'b> CrateGraph<'b> for CrateList<'b> {
    fn len(&self) -> usize {
        self.n
    }
    fn name(&self, at: usize) -> &'b str {
        self.text(self.row(at), 32)
    }
    fn side(&self, at: usize) -> Side {
        if self.row(at).get(64) == Some(&1) { Side::Macro } else { Side::Target }
    }
    fn proc_macro(&self, at: usize) -> bool {
        self.flags(at) & PROC_MACRO != 0
    }
    fn toolchain(&self, at: usize) -> bool {
        self.flags(at) & TOOLCHAIN != 0
    }
    fn member_package(&self, at: usize) -> Option<&'b str> {
        self.member(at).then(|| self.package(at))
    }
    fn refused(&self, at: usize) -> bool {
        self.flags(at) & REFUSED != 0
    }
    fn deps(&self, at: usize) -> impl Iterator<Item = usize> + '_ {
        self.deps_named(at).map(|(_, row)| row)
    }
    fn sysroot(&self) -> [Option<usize>; 5] {
        self.sysroot.map(|r| (r != NONE).then_some(crate::index(r)))
    }
}

/// How many fields of `world`'s crates differ from `list`'s rows (each crate found by its key;
/// a crate with no row counts once): 0 when the list is the world's. The fields: name, root,
/// shown_from, side, proc_macro, toolchain, member, refused, the environment's facts, sysroot, each dependency's name and
/// key, each tree's origin and files, and each corrected file.
pub fn differences(world: &World<'_>, list: &CrateList<'_>) -> usize {
    let mut count = 0usize;
    each_difference(world, list, Packs::Compared, &mut |_| count = count.saturating_add(1));
    count
}

/// As [`differences`], skipping the pack/origin table comparison for worlds constructed lazily
/// via [`crate::world_from_list`] whose packs are opened on demand rather than eagerly mapped.
pub fn differences_without_packs(world: &World<'_>, list: &CrateList<'_>) -> usize {
    let mut count = 0usize;
    each_difference(world, list, Packs::Skipped, &mut |_| count = count.saturating_add(1));
    count
}

/// Whether [`each_difference`] compares the tree table: a world made lazily from a list
/// ([`crate::world_from_list`]) opens its packs on demand, so it holds none to compare.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Packs {
    Compared,
    Skipped,
}

/// One value of a fact, as the list or the world answers it ([`Difference`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Shown<'a> {
    Text(&'a str),
    Flag(bool),
    /// A row or crate index.
    At(usize),
    /// A count of entries.
    Count(usize),
    /// A crate key, a pack name or a digest.
    Id([u8; 32]),
    /// The side holds no value (no row, no entry, no tree).
    None,
}

impl core::fmt::Display for Shown<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Shown::Text(text) => write!(f, "`{text}`"),
            Shown::Flag(flag) => write!(f, "{flag}"),
            Shown::At(at) => write!(f, "{at}"),
            Shown::Count(count) => write!(f, "{count} entries"),
            Shown::Id(id) => {
                for byte in id.iter().take(8) {
                    write!(f, "{byte:02x}")?;
                }
                Ok(())
            }
            Shown::None => f.write_str("none"),
        }
    }
}

/// Which fact [`each_difference`] found the list answering otherwise than the world: one name
/// per comparison it makes, so a refusal carries the fact as one byte, not its words.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Fact {
    CrateCount,
    RowOfKey,
    Row,
    TestCfg,
    Package,
    Name,
    Root,
    ShownFrom,
    SideMacro,
    ProcMacro,
    Toolchain,
    Member,
    Refused,
    EnvFacts,
    DepKey,
    DepName,
    Dep,
    Sysroot,
    TreeCount,
    TreeFiles,
    Corrected,
}

impl core::fmt::Display for Fact {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Fact::CrateCount => "the crate count",
            Fact::RowOfKey => "the row of its key",
            Fact::Row => "its row",
            Fact::TestCfg => "its `test` cfg",
            Fact::Package => "its package",
            Fact::Name => "its name",
            Fact::Root => "its root",
            Fact::ShownFrom => "its shown_from",
            Fact::SideMacro => "its side (macro)",
            Fact::ProcMacro => "its proc_macro flag",
            Fact::Toolchain => "its toolchain flag",
            Fact::Member => "its member flag",
            Fact::Refused => "its refused flag",
            Fact::EnvFacts => "its environment's facts (crate name shown)",
            Fact::DepKey => "a dependency's key",
            Fact::DepName => "a dependency's name",
            Fact::Dep => "a dependency",
            Fact::Sysroot => "a sysroot crate (core, alloc, std, proc_macro, bstd by position)",
            Fact::TreeCount => "the tree count",
            Fact::TreeFiles => "a tree's files",
            Fact::Corrected => "a corrected file",
        })
    }
}

/// One fact the list answers otherwise than the world: the world's crate it is of (`None` for a
/// fact of the whole list: its length, the sysroot, a tree, a corrected file), the fact, and
/// both values (rule 19: a refusal names the first offender, not a count).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Difference<'a> {
    pub at: Option<usize>,
    pub fact: Fact,
    pub list: Shown<'a>,
    pub world: Shown<'a>,
}

/// Each fact `list` answers otherwise than `world`, in the world's order, handed to `each` (the
/// one walk [`differences`] counts): see [`differences`] for the facts.
pub fn each_difference<'a>(world: &'a World<'_>, list: &CrateList<'a>, packs: Packs, each: &mut dyn FnMut(Difference<'a>)) {
    let mut differ = |at: Option<usize>, fact: Fact, list: Shown<'a>, world: Shown<'a>| each(Difference { at, fact, list, world });
    if list.len() != world.crates.len() {
        differ(None, Fact::CrateCount, Shown::Count(list.len()), Shown::Count(world.crates.len()));
    }
    for (at, c) in world.crates.iter().enumerate() {
        let Some(r) = list.find(c.input.key) else {
            differ(Some(at), Fact::RowOfKey, Shown::None, Shown::Id(c.input.key.0.0));
            continue;
        };
        let here = Some(at);
        // Row `r` is the world's crate `r` (version 6).
        if r != at {
            differ(here, Fact::Row, Shown::At(r), Shown::At(at));
        }
        let pairs: [(Fact, Shown<'a>, Shown<'a>); 10] = [
            (Fact::TestCfg, Shown::Flag(list.test(r)), Shown::Flag(cfg_test(world, at))),
            (Fact::Package, Shown::Text(list.package(r)), Shown::Text(c.package)),
            (Fact::Name, Shown::Text(list.name(r)), Shown::Text(c.input.name)),
            (Fact::Root, Shown::Text(list.root(r)), Shown::Text(c.input.root)),
            (Fact::ShownFrom, Shown::Text(list.shown_from(r)), Shown::Text(c.input.shown_from)),
            (Fact::SideMacro, Shown::Flag(list.side(r) == Side::Macro), Shown::Flag(c.side == Side::Macro)),
            (Fact::ProcMacro, Shown::Flag(list.proc_macro(r)), Shown::Flag(c.proc_macro)),
            (Fact::Toolchain, Shown::Flag(list.toolchain(r)), Shown::Flag(world.toolchain(at))),
            (Fact::Member, Shown::Flag(list.member(r)), Shown::Flag(c.member)),
            (Fact::Refused, Shown::Flag(list.refused(r)), Shown::Flag(world.refused(at))),
        ];
        for (fact, listed, made) in pairs {
            if listed != made {
                differ(here, fact, listed, made);
            }
        }
        // The facts are many: the crate name shown (the world's `None` when it made no
        // environment for the crate); `same_facts` holds the whole comparison.
        if !world.texts.crate_env(at).map_or(false, |env| same_facts(&env.facts(), &list.env_facts(r))) {
            differ(here, Fact::EnvFacts, Shown::Text(list.env_facts(r).crate_name), world.texts.crate_env(at).map_or(Shown::None, |_| Shown::Text(c.input.name)));
        }
        let mut deps = list.deps_named(r);
        for (name, dep) in c.input.deps.iter() {
            match deps.next() {
                Some((n, row)) if n == *name => {
                    let key = list.key(row);
                    match world.crates.get(*dep) {
                        Some(c) if c.input.key == key => {}
                        Some(c) => differ(here, Fact::DepKey, Shown::Id(key.0.0), Shown::Id(c.input.key.0.0)),
                        None => differ(here, Fact::DepKey, Shown::Id(key.0.0), Shown::At(*dep)),
                    }
                }
                Some((n, _)) => differ(here, Fact::DepName, Shown::Text(n), Shown::Text(*name)),
                None => differ(here, Fact::Dep, Shown::None, Shown::Text(*name)),
            }
        }
        for (n, _) in deps {
            differ(here, Fact::Dep, Shown::Text(n), Shown::None);
        }
    }
    let rows = list.sysroot();
    for (row, id) in rows.into_iter().zip(CrateGraph::sysroot(world)) {
        let listed = row.map_or(Shown::None, |r| Shown::Id(list.key(r).0.0));
        let want = id.map_or(Shown::None, |at| world.crates.get(at).map_or(Shown::At(at), |c| Shown::Id(c.input.key.0.0)));
        if want != listed {
            differ(None, Fact::Sysroot, listed, want);
        }
    }
    if packs == Packs::Compared {
        let (packs, origins) = (world.texts.packs(), world.texts.origins());
        if packs.len() != list.trees() {
            differ(None, Fact::TreeCount, Shown::Count(list.trees()), Shown::Count(packs.len()));
        }
        for (k, (pack, origin)) in packs.iter().zip(origins.iter()).enumerate() {
            let listed = list.tree(k + 1);
            if listed != Some(TreeRow { origin: *origin, kind: pack.kind(), files: pack.tree().0 }) {
                differ(None, Fact::TreeFiles, listed.map_or(Shown::None, |row| Shown::Id(row.files)), Shown::Id(pack.tree().0));
            }
        }
    }
    let mut corrected = list.corrected();
    for (tree, path, text) in world.texts.corrected().iter() {
        let listed = corrected.next();
        if listed != Some((*tree, *path, *text)) {
            differ(None, Fact::Corrected, listed.map_or(Shown::None, |(_, path, _)| Shown::Text(path)), Shown::Text(*path));
        }
    }
    for (_, path, _) in corrected {
        differ(None, Fact::Corrected, Shown::Text(path), Shown::None);
    }
}

#[cfg(test)]
mod record_tests {
    use super::{CrateList, DEP, HEADER_LEN, ListError, MAGIC, MODULE, NONE, ROW, RUN, SUBJECT, TREE, VERSION, encode};
    use crate::must_some;

    #[test]
    fn invalid_world_references_are_neither_absent_nor_indexed() {
        let mut world = crate::list::tests::made(true);
        let alloc = blaze_own::testing::heap().alloc();
        world.sysroot.core = None;
        assert!(encode(&world, &|_| None, alloc).is_ok());
        world.sysroot.core = Some(blaze_scope::graph::CrateId(NONE));
        assert!(matches!(encode(&world, &|_| None, alloc), Err(ListError::Form { .. })));
        world.sysroot.core = None;
        world.crates[0].input.deps = &[("missing", usize::MAX)];
        assert!(matches!(encode(&world, &|_| None, alloc), Err(ListError::Form { .. })));
    }

    #[test]
    fn module_index_is_the_inverse_even_when_subjects_reverse_row_order() {
        const KEYS: usize = HEADER_LEN + 3 * ROW;
        const MODS: usize = KEYS + 12;
        const INDEX: usize = MODS + 2 * MODULE;
        let mut bytes = [0u8; INDEX + 12];
        bytes[..4].copy_from_slice(MAGIC);
        bytes[4..6].copy_from_slice(&VERSION.to_le_bytes());
        bytes[20..40].fill(0xff);
        bytes[8] = 3;
        bytes[48] = 2;
        bytes[KEYS + 4] = 1;
        bytes[KEYS + 8] = 2;
        bytes[HEADER_LEN + ROW] = 1;
        bytes[HEADER_LEN + 2 * ROW] = 2;
        bytes[MODS] = 2;
        bytes[MODS + 4] = 1;
        bytes[MODS + MODULE + 4] = 1;
        bytes[MODS + MODULE + 8] = 1;
        bytes[INDEX] = 1;
        bytes[INDEX + 4..INDEX + 8].fill(0xff);
        let Ok(list) = CrateList::open(&bytes) else { panic!("rows 2, 0 in subject order") };
        assert_eq!(list.module_of(2), list.module([0; 32]));
        let second = must_some(list.module_of(0));
        assert_eq!(second.subject[0], 1);
        assert_eq!(list.module_of(1), None);
        assert_eq!(list.module_of(usize::MAX), None);
        for (at, value) in [(INDEX, 0), (INDEX + 4, 0), (MODS, 0)] {
            let mut bad = bytes;
            bad[at..at + 4].copy_from_slice(&u32::to_le_bytes(value));
            assert!(matches!(CrateList::open(&bad), Err(ListError::Form { .. })));
        }
    }

    #[test]
    fn edges_and_producers_each_belong_to_one_owner() {
        const KEYS: usize = HEADER_LEN + 2 * ROW + 2 * DEP;
        const RUNS: usize = KEYS + 8;
        let mut bytes = [0u8; RUNS + 2 * RUN + 2 * SUBJECT];
        bytes[..4].copy_from_slice(MAGIC);
        bytes[4..6].copy_from_slice(&VERSION.to_le_bytes());
        bytes[20..40].fill(0xff);
        for at in [8, 12, 52, 56] {
            bytes[at] = 2;
        }
        bytes[KEYS + 4] = 1;
        for (at, stride) in [(HEADER_LEN, ROW), (RUNS, RUN)] {
            bytes[at + 60] = 1;
            bytes[at + stride] = 1;
            bytes[at + stride + 56] = 1;
            bytes[at + stride + 60] = 1;
        }
        let Ok(list) = CrateList::open(&bytes) else { panic!("two rows and runs with one edge each") };
        assert!(list.tree(usize::MAX / TREE + 1).is_none());
        for second in [HEADER_LEN + ROW, RUNS + RUN] {
            for offset in [56, 60] {
                let mut bad = bytes;
                bad[second + offset] = 0;
                assert!(matches!(CrateList::open(&bad), Err(ListError::Form { .. })));
            }
        }
        bytes[HEADER_LEN + 68] = 1;
        assert!(matches!(CrateList::open(&bytes), Err(ListError::Form { .. })));
        bytes[HEADER_LEN + 66] = 1;
        assert!(CrateList::open(&bytes).is_ok());
    }
}
