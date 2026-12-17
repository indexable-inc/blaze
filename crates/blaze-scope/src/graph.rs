//! The crate graph names are resolved over: each crate as its dependents see it, its edition
//! and which `std` it has, its features, its dependencies by the names its code calls them,
//! and the order crates are resolved in (docs/plan/design/bottom.md, section 6, "Across
//! crates").
//!
//! A crate's names are resolved after every crate it depends on, and a lookup that leaves the
//! crate reads the other crate's finished `ModuleScope` records, never resolving it again; so
//! the graph's one job beyond holding the facts is the order, in waves: wave 0 is the crates
//! with no dependency, wave `n` those whose deepest dependency is in wave `n - 1`, and the
//! crates of one wave resolve in parallel. A cycle between crates is a [`GraphError::Cycle`]
//! naming its crates.
//!
//! What a crate has in scope from other crates without naming them ([`CrateGraph::try_externs`])
//! follows the package edition, independently of the Rust syntax edition:
//!
//! - the extern prelude: every dependency by its extern name; `core` unless `#![no_core]`;
//!   Rust's `std` unless `#![no_std]` (under a Blaze edition `std` always names bstd); `alloc` only by an
//!   `extern crate alloc;` at the root, which the resolver adds from the root's own items;
//! - the crates an `extern crate` may name: the extern prelude and the sysroot's (`core`,
//!   `alloc`, `std`, `proc_macro`; under a blaze edition `std` is bstd and Rust's `std` has no
//!   name);
//! - Rust editions inject `#[macro_use] extern crate std` or `core` under `#![no_std]`;
//! - the standard prelude: `std::prelude::rust_20xx`, `core::prelude::rust_20xx` under
//!   `#![no_std]`, or bstd's `prelude::<the blaze edition's module>`.
//!
//! The graph is sans-IO and allocates only in the allocator it is given; the walks are
//! explicit (no recursion) and bounded by [`MAX_GRAPH_CRATES`].

#![blaze::sans_io]

use core::fmt;

use blaze_own::blaze_int::idx;
use blaze_own::cap::Vec;
use blaze_own::{ABTreeSet, Alloc};
use blaze_surface::Edition;
use blaze_unit_graph::{Implicit, ToolchainUnit};

use crate::Name;
use crate::guarded::{GuardedVec, guard};

/// The most crates one graph holds.
pub const MAX_GRAPH_CRATES: usize = 1 << 14;

pub(crate) fn is_blaze_prelude(name: &str) -> bool {
    edition::BlazeEdition::ALL.iter().any(|edition| edition.forces_cap_prelude() && name == edition.prelude())
}

/// A crate's index in its graph.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct CrateId(pub u32);

impl CrateId {
    pub fn index(self) -> usize {
        idx(self.0)
    }
}

/// A dependency edge: the name the dependent's code calls the crate by (a `[dependencies]`
/// key renamed with `package = ".."`, else the dependency's library name), and the crate.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct GraphDep<N> {
    pub name: N,
    pub krate: CrateId,
}

/// One crate of the graph.
#[derive(Clone, Debug)]
pub struct GraphCrate<'a, N> {
    /// Its library name: what a dependent calls it unless it renames it.
    pub name: N,
    /// The Rust edition its syntax and names are.
    pub edition: Edition,
    /// What it is given without naming it: which `std` it has and its prelude
    /// (blaze-unit-graph's `implicit`, the rule's one home).
    pub implicit: Implicit,
    /// The features turned on, sorted.
    pub features: GuardedVec<'a, N>,
    /// The cfg it is compiled under, sorted: blaze-unit-graph's `Unit::cfg` as it is (the
    /// platform's atoms, `feature = ".."` per feature, `debug_assertions`, ...), each `(name,
    /// value)`. A module's declarations are lowered under it, and it is part of their key.
    pub cfg: GuardedVec<'a, (N, Option<N>)>,
    /// Its dependencies (normal ones; build and dev dependencies are other crates' graphs).
    pub deps: GuardedVec<'a, GraphDep<N>>,
}

/// The crates every crate may reach without a dependency line: the toolchain's and blaze's.
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct Sysroot {
    pub core: Option<CrateId>,
    pub alloc: Option<CrateId>,
    /// Rust's `std`.
    pub std: Option<CrateId>,
    /// Rust's `proc_macro`: nameable by `extern crate proc_macro;` on any crate, and in the
    /// extern prelude of proc-macro crates.
    pub proc_macro: Option<CrateId>,
    /// bstd: `std` under a blaze edition.
    pub bstd: Option<CrateId>,
}

impl Sysroot {
    /// Declarative library macros include bstd's implicit main and its
    /// launcher helpers. This confers no unqualified macro bindings.
    pub(crate) fn macro_libraries(self) -> [Option<CrateId>; 4] {
        [self.core, self.alloc, self.std, self.bstd]
    }

    /// `core`, `alloc`, `std`, `proc_macro`, bstd, in that order.
    pub fn all(self) -> [Option<CrateId>; 5] {
        [self.core, self.alloc, self.std, self.proc_macro, self.bstd]
    }

    /// As blaze-unit-graph's sysroot, so its rule ([`Implicit::externs`]) answers in this
    /// graph's crates: a crate's index is its `ToolchainUnit`, and a crate the graph lacks is
    /// [`ABSENT`], read back as `None` by [`Sysroot::crate_of`].
    fn units(self) -> blaze_unit_graph::Sysroot {
        let unit = |c: Option<CrateId>| c.map_or(ABSENT, |c| ToolchainUnit(c.0));
        blaze_unit_graph::Sysroot {
            core: unit(self.core),
            alloc: unit(self.alloc),
            std: unit(self.std),
            proc_macro: unit(self.proc_macro),
            bstd: unit(self.bstd),
        }
    }

    /// The graph's crate a unit of [`Sysroot::units`] is.
    fn crate_of(unit: ToolchainUnit) -> Option<CrateId> {
        (unit != ABSENT).then_some(CrateId(unit.0))
    }
}

/// A toolchain crate the graph does not hold, in [`Sysroot::units`]: no graph holds
/// [`MAX_GRAPH_CRATES`] or more crates, so no crate's index is this.
const ABSENT: ToolchainUnit = ToolchainUnit(u32::MAX);

/// The crate attributes of a root that change what is injected or how the crate expands.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RootAttrs {
    pub no_std: bool,
    pub no_core: bool,
    /// `#![blaze::arbitrary_ints]`: injects nothing; kept on the root's head, where the
    /// builtin types are looked up ([`crate::builtin_type_in`]).
    pub arbitrary_ints: bool,
    /// Effective `#![recursion_limit = "N"]` (default [`crate::RECURSION_LIMIT`]).
    pub recursion_limit: u32,
}

impl Default for RootAttrs {
    fn default() -> Self {
        Self {
            no_std: false,
            no_core: false,
            arbitrary_ints: false,
            recursion_limit: u32::from(crate::RECURSION_LIMIT),
        }
    }
}

/// The standard prelude a crate's modules import: a module of `krate`, by the path of module
/// names from its root (`prelude`, `rust_2024`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PreludePath<N> {
    pub krate: CrateId,
    pub path: [N; 2],
}

/// What a crate has from other crates without naming them: [`CrateGraph::try_externs`].
#[derive(Clone, Debug)]
pub struct Externs<'a, N> {
    /// The extern prelude (before the root's `extern crate` items), sorted by name.
    pub prelude: GuardedVec<'a, GraphDep<N>>,
    /// What an `extern crate` may name, sorted by name: the extern prelude and the sysroot's.
    pub deps: GuardedVec<'a, GraphDep<N>>,
    /// The injected `#[macro_use] extern crate`'s crate.
    pub macro_use: Option<CrateId>,
    pub std_prelude: Option<PreludePath<N>>,
    /// The extern prelude's crates the rule gives this crate that the graph cannot: never
    /// silent, each a note of the crate's resolution (`NamesNote::ExternDropped`).
    pub dropped: GuardedVec<'a, DroppedExtern>,
}

/// An implicit crate the rule (blaze-unit-graph's `implicit`) gives a crate and its graph
/// cannot give it: [`Externs::dropped`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DroppedExtern {
    /// The name it would have in the extern prelude (`core`, `std`, `proc_macro`).
    pub name: &'static str,
    pub why: ExternGone,
}

/// Why an implicit crate is not given.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ExternGone {
    /// The graph's [`Sysroot`] holds no such crate: a Rust-edition crate's `std` in a graph
    /// made with only bstd, or `proc_macro`, which no graph here holds.
    NotInGraph,
    /// It is `krate`, a sysroot crate this crate is built into, so resolved after it.
    BuiltInto { krate: CrateId },
}

impl fmt::Display for ExternGone {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ExternGone::NotInGraph => f.write_str("the graph's sysroot holds no such crate"),
            ExternGone::BuiltInto { krate } => write!(f, "it is crate {}, which this crate is built into", krate.0),
        }
    }
}

/// Why no graph: each names the crates.
#[derive(Clone, Debug)]
pub enum GraphError<'a, N> {
    /// More crates than [`MAX_GRAPH_CRATES`].
    TooMany { crates: usize },
    /// `krate`'s dependency `name` is no crate of the graph.
    NoSuchCrate { krate: N, name: N, index: u32 },
    /// The [`Sysroot`] names crate `index`, which the graph does not hold.
    NoSuchSysrootCrate { index: u32 },
    /// Two dependencies of `krate` by one name.
    TwoDepsOfOneName { krate: N, name: N },
    /// A cycle of dependencies: each depends on the next, the last on the first.
    Cycle { crates: GuardedVec<'a, N> },
}

impl<N: Name> fmt::Display for GraphError<'_, N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            GraphError::TooMany { crates } => write!(f, "{crates} crates: a graph holds at most {MAX_GRAPH_CRATES}"),
            GraphError::NoSuchCrate { krate, name, index } => {
                write!(f, "crate `{}`: dependency `{}` is crate {index}, which the graph does not hold", krate.as_ref(), name.as_ref())
            }
            GraphError::NoSuchSysrootCrate { index } => write!(f, "the sysroot names crate {index}, which the graph does not hold"),
            GraphError::TwoDepsOfOneName { krate, name } => {
                write!(f, "crate `{}`: two dependencies are called `{}`", krate.as_ref(), name.as_ref())
            }
            GraphError::Cycle { crates } => {
                f.write_str("a cycle of crate dependencies: ")?;
                for (at, name) in crates.iter().enumerate() {
                    write!(f, "{}`{}`", if at == 0 { "" } else { " -> " }, name.as_ref())?;
                }
                match crates.first() {
                    Some(first) => write!(f, " -> `{}`", first.as_ref()),
                    None => Ok(()),
                }
            }
        }
    }
}

/// The crates and the order they resolve in.
#[derive(Debug)]
pub struct CrateGraph<'a, N> {
    crates: GuardedVec<'a, GraphCrate<'a, N>>,
    sysroot: Sysroot,
    /// Every crate, each after its dependencies; by wave, then by index.
    order: GuardedVec<'a, CrateId>,
    /// Each crate's wave, by index.
    wave: GuardedVec<'a, u32>,
    /// By index: bit `s` set when the crate is [`Sysroot::all`]'s `s`-th or built into it; such
    /// a crate is resolved before that sysroot crate and cannot name it.
    built_from: GuardedVec<'a, u8>,
    alloc: Alloc<'a>,
}

impl<'a, N: Name> CrateGraph<'a, N> {
    /// The graph of `crates` (each dependency an index into it), ordered.
    pub fn new_in(crates: GuardedVec<'a, GraphCrate<'a, N>>, sysroot: Sysroot, alloc: Alloc<'a>) -> Result<CrateGraph<'a, N>, GraphError<'a, N>> {
        with alloc = alloc {
            Self::build(crates, sysroot)
        }
    }

    fn build(crates: GuardedVec<'a, GraphCrate<'a, N>>, sysroot: Sysroot) -> Result<Self, GraphError<'a, N>> using alloc: Alloc<'a> {
        let n = crates.len();
        if n > MAX_GRAPH_CRATES {
            return Err(GraphError::TooMany { crates: n });
        }
        for c in crates.iter() {
            let mut names = ABTreeSet::new_in(alloc);
            for d in c.deps.iter() {
                if d.krate.index() >= n {
                    return Err(GraphError::NoSuchCrate { krate: c.name, name: d.name, index: d.krate.0 });
                }
                if c.deps.len() > 1 && !names.insert(d.name) {
                    return Err(GraphError::TwoDepsOfOneName { krate: c.name, name: d.name });
                }
            }
        }
        // Which sysroot crates each crate is built from: bit `s` of `built_from[c]` is set when
        // `c` is the sysroot crate `s` or one of its dependencies, near or far.
        let mut built_from: GuardedVec<'a, u8> = GuardedVec::with_capacity_in(n, alloc);
        built_from.resize(n, 0);
        let mut stack = guard(Vec::new(), alloc);
        for (bit, s) in sysroot.all().iter().enumerate() {
            let Some(s) = s else { continue };
            if s.index() >= n {
                return Err(GraphError::NoSuchSysrootCrate { index: s.0 });
            }
            stack.0.push(s.0);
            while let Some(c) = stack.0.pop() {
                let Some((bits, source)) = built_from.get_mut(idx(c)).zip(crates.get(idx(c))) else {
                    return Err(GraphError::NoSuchSysrootCrate { index: c });
                };
                if *bits & (1 << bit) != 0 {
                    continue;
                }
                *bits |= 1 << bit;
                for d in source.deps.iter() {
                    stack.0.push(d.krate.0);
                }
            }
        }
        // Dependents, as a flat list of (dependency, dependent) sorted by dependency: the
        // dependency lines, and every sysroot crate before each crate it is not built from.
        let mut edges = guard(Vec::new(), alloc);
        for (i, (c, &bits)) in (0u32..).zip(crates.iter().zip(built_from.iter())) {
            for d in c.deps.iter() {
                edges.0.push((d.krate.0, i));
            }
            for (bit, s) in sysroot.all().iter().enumerate() {
                if let Some(s) = s {
                    if sysroot_before(bits, bit) && !c.deps.iter().any(|d| d.krate == *s) {
                        edges.0.push((s.0, i));
                    }
                }
            }
        }
        edges.0.sort_unstable();
        // Kahn's algorithm by waves: a crate's wave is one past its deepest dependency's.
        // Multiple dependency names may target one crate. Count edges, not crate IDs.
        let mut left = guard(Vec::from_elem(0usize, n), alloc);
        let mut wave: GuardedVec<'a, u32> = GuardedVec::with_capacity_in(n, alloc);
        wave.resize(n, 0);
        for &(_, dependent) in edges.0.iter() {
            left.0[idx(dependent)] += 1;
        }
        let mut order: GuardedVec<'a, CrateId> = GuardedVec::with_capacity_in(n, alloc);
        let mut current = guard(Vec::new(), alloc);
        for (i, l) in (0u32..).zip(left.0.iter()) {
            if *l == 0 {
                current.0.push(i);
            }
        }
        let mut depth = 0u32;
        while !current.0.is_empty() {
            let mut next = guard(Vec::new(), alloc);
            for &c in current.0.iter() {
                wave[idx(c)] = depth;
                order.push(CrateId(c));
                let start = edges.0.partition_point(|e| e.0 < c);
                for &(_, dependent) in edges.0.iter().skip(start).take_while(|e| e.0 == c) {
                    left.0[idx(dependent)] -= 1;
                    if left.0[idx(dependent)] == 0 {
                        next.0.push(dependent);
                    }
                }
            }
            next.0.sort_unstable();
            current = next;
            depth += 1;
        }
        if order.len() < n {
            return Err(GraphError::Cycle { crates: cycle_of(&crates, left.0.as_slice(), &built_from) });
        }
        Ok(CrateGraph { crates, sysroot, order, wave, built_from, alloc })
    }

    pub fn crates(&self) -> &[GraphCrate<'a, N>] {
        &self.crates
    }

    /// Returns `None` for an index outside this graph.
    pub fn get(&self, id: CrateId) -> Option<&GraphCrate<'a, N>> {
        self.crates.get(id.index())
    }

    pub fn sysroot(&self) -> Sysroot {
        self.sysroot
    }

    /// Every crate, each after every crate it depends on.
    pub fn order(&self) -> &[CrateId] {
        &self.order
    }

    /// The crate's wave: crates of one wave depend on none of each other.
    /// Returns `None` for an index outside this graph.
    pub fn wave(&self, id: CrateId) -> Option<u32> {
        self.wave.get(id.index()).copied()
    }

    /// The order cut into waves, in order.
    pub fn waves(&self) -> impl Iterator<Item = &[CrateId]> + '_ {
        let mut at = 0;
        core::iter::from_fn(move || {
            let tail = self.order.get(at..)?;
            let w = self.wave(*tail.first()?)?;
            let len = tail.iter().take_while(|c| self.wave(**c) == Some(w)).count();
            let out = tail.get(..len)?;
            at += len;
            Some(out)
        })
    }

    /// Like [`Self::try_externs`], but panics for an index outside this graph.
    pub fn externs(&self, id: CrateId, attrs: RootAttrs) -> Externs<'a, N>
    where
        N: NameOf,
    {
        let Some(e) = self.try_externs(id, attrs) else {
            panic!("crate {} is outside this graph", id.0);
        };
        e
    }

    /// What `id` has from other crates without naming them, its root's attributes being
    /// `attrs` (Rust's rule, and the blaze edition's: see the module's documentation).
    /// Returns `None` for an index outside this graph.
    pub fn try_externs(&self, id: CrateId, attrs: RootAttrs) -> Option<Externs<'a, N>>
    where
        N: NameOf,
    {
        let c = self.get(id)?;
        let word = |text: &'static str| c.name.of_static(text);
        let sys = self.sysroot;
        let units = sys.units();
        let implicit = c.implicit;
        let blaze = implicit.std.blaze_edition().filter(|edition| edition.forces_cap_prelude());
        // A sysroot crate is nameable from the crates resolved after it (`sysroot_before`).
        let built_from = self.built_from.get(id.index()).copied()?;
        let not_self = |k: Option<CrateId>| {
            k.filter(|k| sys.all().iter().enumerate().all(|(bit, s)| *s != Some(*k) || sysroot_before(built_from, bit)))
        };
        let mut prelude: GuardedVec<'a, GraphDep<N>> = GuardedVec::new_in(self.alloc);
        // Reserve the name even if bstd is missing, so a dependency called
        // `std` cannot supply a Rust prelude to a Blaze crate.
        prelude.extend(c.deps.iter().copied().filter(|d| blaze.is_none() || d.name != word("std")));
        let add = |list: &mut GuardedVec<'a, GraphDep<N>>, name: N, krate: Option<CrateId>| {
            if let Some(krate) = krate {
                if !list.iter().any(|d| d.name == name) {
                    list.push(GraphDep { name, krate });
                }
            }
        };
        // The extern prelude the rule adds (`core`, `std`, `proc_macro`), less what the root's
        // `#![no_core]` and `#![no_std]` take away.
        let mut dropped: GuardedVec<'a, DroppedExtern> = GuardedVec::new_in(self.alloc);
        if !attrs.no_core {
            for (name, unit) in implicit.externs(&units) {
                if name == "std" && attrs.no_std && blaze.is_none() {
                    continue;
                }
                let krate = Sysroot::crate_of(unit);
                let kept = not_self(krate);
                match (krate, kept) {
                    (None, _) => dropped.push(DroppedExtern { name, why: ExternGone::NotInGraph }),
                    (Some(krate), None) => dropped.push(DroppedExtern { name, why: ExternGone::BuiltInto { krate } }),
                    (Some(_), Some(_)) => {}
                }
                add(&mut prelude, word(name), kept);
            }
        }
        // What `extern crate` may name besides: the rule's `core`, `alloc`, `std` and `proc_macro`.
        let mut deps = GuardedVec::from_slice_in(&prelude, self.alloc);
        for name in ["core", "alloc", "std", "proc_macro"] {
            add(&mut deps, word(name), not_self(implicit.extern_crate(name, &units).and_then(Sysroot::crate_of)));
        }
        prelude.sort_unstable_by(|a, b| a.name.cmp(&b.name));
        deps.sort_unstable_by(|a, b| a.name.cmp(&b.name));
        let (macro_use, std_prelude) = if attrs.no_core {
            (None, None)
        } else if let Some(blaze) = blaze {
            let path = not_self(sys.bstd).map(|krate| PreludePath { krate, path: [word("prelude"), word(blaze.prelude())] });
            (None, path)
        } else {
            // The injected `#[macro_use] extern crate std;` (`core` under `#![no_std]`) names
            // its crate as every `extern crate` does, by the extern prelude's entry of that name.
            // A dependency named `core` or `std` is that entry (the macro side's own, D89 (a);
            // `core = { package = "rustc-std-workspace-core" }`), else the sysroot's added above.
            // Taking the sysroot's always gave a macro-side crate the target side's preludes:
            // every glob of its own side's `core` macros then had another outer candidate
            // (`Ambiguous(GlobVsOuter)`, tempo l3d: libc's `assert!`).
            let name = word(if attrs.no_std { "core" } else { "std" });
            let injected = prelude.iter().find(|d| d.name == name).map(|d| d.krate);
            // `#![no_std]`: core's prelude of the syntax edition; else the rule's prelude.
            let module = if attrs.no_std { rust_prelude(c.edition) } else { implicit.prelude.module() };
            let path = injected.map(|krate| PreludePath { krate, path: [word("prelude"), word(module)] });
            (injected, path)
        };
        Some(Externs { prelude, deps, macro_use, std_prelude, dropped })
    }
}

/// Whether the sysroot crate [`Sysroot::all`]`[bit]` is resolved before a crate whose
/// `built_from` bits are these: when it comes before the first sysroot crate the crate is
/// built into (a crate built into none comes after all). So `core` precedes `alloc` precedes
/// `std` precedes bstd, `std`'s own dependencies (libc, hashbrown) come after `core` and
/// `alloc` but before `std`, and no order between sysroot crates makes a cycle. Public: a
/// driver that resolves one crate at a time (blaze-cli names/scope.rs) gives each crate the
/// sysroot crates by this one rule.
pub fn sysroot_before(built_from: u8, bit: usize) -> bool {
    bit < idx(built_from.trailing_zeros())
}

/// The module of Rust's standard prelude of `edition`, under `prelude`.
pub fn rust_prelude(edition: Edition) -> &'static str {
    match edition {
        Edition::E2015 => "rust_2015",
        Edition::E2018 => "rust_2018",
        Edition::E2021 => "rust_2021",
        Edition::E2024 => "rust_2024",
    }
}

/// A name type that can name a word of the language (`std`, `prelude`): every `&str` can.
pub trait NameOf: Name {
    fn of_static(self, word: &'static str) -> Self;
}

impl<'n> NameOf for &'n str {
    fn of_static(self, word: &'static str) -> &'n str {
        word
    }
}

/// Start in the earliest unfinished sysroot group. An implicit edge always waits on
/// an earlier group, and an explicit dependency belongs to this group or an earlier
/// one. Thus every unfinished node we visit has an unfinished explicit dependency.
fn cycle_of<'a, N: Name>(crates: &[GraphCrate<'a, N>], left: &[usize], built_from: &[u8]) -> GuardedVec<'a, N> using alloc: Alloc<'a> {
    let mut path = guard(Vec::<N>::new(), alloc);
    let mut visited = guard(Vec::from_elem(usize::MAX, crates.len()), alloc);
    let mut out: GuardedVec<'a, N> = GuardedVec::new_in(alloc);
    let mut next = left.iter().zip(built_from).enumerate()
        .filter_map(|(i, (&count, &bits))| (count > 0).then_some((i, bits.trailing_zeros())))
        .min_by_key(|&(_, group)| group)
        .map(|(i, _)| i);
    // An unfinished walk is always rejected, even if a broken edge leaves
    // no diagnostic witness. Every visited crate shortens the remaining walk.
    while let Some(at) = next {
        let Some((first, current)) = visited.0.get_mut(at).zip(crates.get(at)) else { break };
        if *first != usize::MAX {
            for &p in path.0.iter().skip(*first) {
                out.push(p);
            }
            break;
        }
        *first = path.0.len();
        path.0.push(current.name);
        next = current.deps.iter().map(|d| d.krate.index())
            .find(|&dep| left.get(dep).map_or(false, |&count| count > 0));
    }
    out
}

#[cfg(test)]
mod tests {
    use std::string::ToString;

    use super::*;

    fn a() -> Alloc<'static> {
        Alloc::global()
    }

    #[test]
    fn sysroot_bit_does_not_wrap_to_zero() {
        assert!(sysroot_before(0, 0));
        assert!(!sysroot_before(0, idx(u32::MAX).saturating_add(1)));
    }

    /// A Rust 2024 library's implicit crates and prelude.
    fn rust() -> Implicit {
        blaze_unit_graph::implicit(edition::PackageEdition::of_manifest("2024").expect("an edition"), &blaze_unit_graph::UnitKind::Lib)
    }

    /// A blaze-edition library's.
    fn blaze() -> Implicit {
        blaze_unit_graph::implicit(edition::PackageEdition::of_manifest("blaze-2026.11").expect("the edition"), &blaze_unit_graph::UnitKind::Lib)
    }

    fn krate(name: &'static str, deps: &[(&'static str, u32)], implicit: Implicit) -> GraphCrate<'static, &'static str> {
        let mut d = GuardedVec::new_in(a());
        for (n, k) in deps {
            d.push(GraphDep { name: *n, krate: CrateId(*k) });
        }
        GraphCrate { name, edition: Edition::E2024, implicit, features: GuardedVec::new_in(a()), cfg: GuardedVec::new_in(a()), deps: d }
    }

    fn graph(crates: impl IntoIterator<Item = GraphCrate<'static, &'static str>>, sys: Sysroot) -> Result<CrateGraph<'static, &'static str>, GraphError<'static, &'static str>> {
        let mut v = GuardedVec::new_in(a());
        v.extend(crates);
        CrateGraph::new_in(v, sys, a())
    }

    /// core, alloc on core, app on alloc and core: three waves, each after its dependencies.
    #[test]
    fn graph_orders_crates_in_waves() {
        let g = graph(
            [
                krate("app", &[("alloc", 2), ("core", 1)], rust()),
                krate("core", &[], rust()),
                krate("alloc", &[("core", 1)], rust()),
                krate("leaf", &[], rust()),
            ],
            Sysroot::default(),
        )
        .expect("no cycle");
        assert_eq!(g.order(), &[CrateId(1), CrateId(3), CrateId(2), CrateId(0)]);
        assert!(g.get(CrateId(4)).is_none());
        assert!(g.try_externs(CrateId(4), RootAttrs::default()).is_none());
        assert!(g.waves().eq([&[CrateId(1), CrateId(3)][..], &[CrateId(2)][..], &[CrateId(0)][..]]));
    }

    /// A cycle is a typed error naming exactly the crates on it.
    #[test]
    fn graph_cycle_is_a_typed_error_naming_its_crates() {
        let e = graph(
            [krate("a", &[("b", 1)], rust()), krate("b", &[("c", 2)], rust()), krate("c", &[("b", 1)], rust())],
            Sysroot::default(),
        )
        .expect_err("b and c depend on each other");
        match &e {
            GraphError::Cycle { crates } => assert_eq!(&crates[..], &["b", "c"]),
            other => panic!("not a cycle: {other:?}"),
        }
        assert_eq!(e.to_string(), "a cycle of crate dependencies: `b` -> `c` -> `b`");
    }

    #[test]
    fn cycle_report_skips_a_crate_waiting_only_on_the_sysroot() {
        let error = graph(
            [krate("app", &[], rust()), krate("core", &[("helper", 2)], rust()), krate("helper", &[("core", 1)], rust())],
            Sysroot { core: Some(CrateId(1)), ..Sysroot::default() },
        ).expect_err("the sysroot contains a cycle");
        assert_eq!(error.to_string(), "a cycle of crate dependencies: `core` -> `helper` -> `core`");
    }

    fn fixture_externs(g: &CrateGraph<'static, &'static str>, id: CrateId, attrs: RootAttrs) -> Externs<'static, &'static str> {
        let Some(ext) = g.try_externs(id, attrs) else {
            panic!("missing fixture crate {id:?}");
        };
        ext
    }

    fn names(list: &[GraphDep<&'static str>]) -> GuardedVec<'static, (&'static str, u32)> {
        let mut names = GuardedVec::with_capacity_in(list.len(), a());
        names.extend(list.iter().map(|d| (d.name, d.krate.0)));
        names
    }

    /// Rust's injection: a std crate has `core` and `std`; a `#![no_std]` one `core` only and
    /// core's prelude; `#![no_core]` nothing; `alloc` and `proc_macro` are only nameable by
    /// `extern crate` (not in the extern prelude of a non-proc-macro crate).
    #[test]
    fn externs_follow_rusts_injection() {
        let sys = Sysroot { core: Some(CrateId(0)), alloc: Some(CrateId(1)), std: Some(CrateId(2)), proc_macro: None, bstd: None };
        let g = graph(
            [
                krate("core", &[], rust()),
                krate("alloc", &[], rust()),
                krate("std", &[], rust()),
                krate("app", &[("serde_x", 4)], rust()),
                krate("serde", &[], rust()),
            ],
            sys,
        )
        .expect("no cycle");
        let app = CrateId(3);
        let e = fixture_externs(&g, app, RootAttrs::default());
        assert_eq!(names(&e.prelude).as_slice(), [("core", 0), ("serde_x", 4), ("std", 2)]);
        assert_eq!(names(&e.deps).as_slice(), [("alloc", 1), ("core", 0), ("serde_x", 4), ("std", 2)]);
        assert_eq!(e.macro_use, Some(CrateId(2)));
        assert_eq!(e.std_prelude, Some(PreludePath { krate: CrateId(2), path: ["prelude", "rust_2024"] }));
        let e = fixture_externs(&g, app, RootAttrs { no_std: true, ..RootAttrs::default() });
        assert_eq!(names(&e.prelude).as_slice(), [("core", 0), ("serde_x", 4)]);
        assert_eq!(e.macro_use, Some(CrateId(0)));
        assert_eq!(e.std_prelude, Some(PreludePath { krate: CrateId(0), path: ["prelude", "rust_2024"] }));
        let e = fixture_externs(&g, CrateId(0), RootAttrs { no_std: true, no_core: true, ..RootAttrs::default() });
        assert!(e.prelude.is_empty() && e.macro_use.is_none() && e.std_prelude.is_none());
    }

    /// A non-`proc-macro` Rust library (such as `proc_macro2` with `feature = "proc-macro"`) has
    /// `proc_macro` in `Externs::deps` (for `extern crate proc_macro;`), NEVER in `Externs::prelude`,
    /// while a `proc-macro` crate has `proc_macro` in BOTH `prelude` and `deps` with nothing dropped.
    #[test]
    fn target_lib_gets_proc_macro_in_deps_only_not_prelude() {
        let pm_implicit = blaze_unit_graph::implicit(edition::PackageEdition::of_manifest("2024").expect("an edition"), &blaze_unit_graph::UnitKind::ProcMacro);
        let sys = Sysroot {
            core: Some(CrateId(0)),
            alloc: Some(CrateId(1)),
            std: Some(CrateId(2)),
            proc_macro: Some(CrateId(3)),
            bstd: None,
        };
        let g = graph(
            [
                krate("core", &[], rust()),
                krate("alloc", &[("core", 0)], rust()),
                krate("std", &[("alloc", 1), ("core", 0)], rust()),
                krate("proc_macro", &[("core", 0), ("std", 2)], rust()),
                krate("proc_macro2", &[], rust()),
                krate("my_macro", &[], pm_implicit),
            ],
            sys,
        )
        .expect("no cycle");
        let lib = fixture_externs(&g, CrateId(4), RootAttrs::default());
        assert_eq!(names(&lib.prelude).as_slice(), [("core", 0), ("std", 2)], "non-proc-macro lib must NOT have `proc_macro` in extern prelude");
        assert_eq!(names(&lib.deps).as_slice(), [("alloc", 1), ("core", 0), ("proc_macro", 3), ("std", 2)], "non-proc-macro lib must have `proc_macro` in deps for `extern crate proc_macro;`");
        assert!(lib.dropped.is_empty(), "{:?}", lib.dropped);
        // `#![no_std]` non-proc-macro lib also gets `proc_macro` in deps (not prelude).
        let lib_no_std = fixture_externs(&g, CrateId(4), RootAttrs { no_std: true, ..RootAttrs::default() });
        assert_eq!(names(&lib_no_std.prelude).as_slice(), [("core", 0)]);
        assert_eq!(names(&lib_no_std.deps).as_slice(), [("alloc", 1), ("core", 0), ("proc_macro", 3), ("std", 2)]);
        // A proc-macro crate gets `proc_macro` in BOTH prelude and deps.
        let pm = fixture_externs(&g, CrateId(5), RootAttrs::default());
        assert_eq!(names(&pm.prelude).as_slice(), [("core", 0), ("proc_macro", 3), ("std", 2)]);
        assert_eq!(names(&pm.deps).as_slice(), [("alloc", 1), ("core", 0), ("proc_macro", 3), ("std", 2)]);
        assert!(pm.dropped.is_empty(), "{:?}", pm.dropped);
        // `std` (built into `proc_macro`) does not name `proc_macro` (no cycle).
        let std_ext = fixture_externs(&g, CrateId(2), RootAttrs { no_std: true, ..RootAttrs::default() });
        assert!(std_ext.deps.iter().all(|d| d.name != "proc_macro"), "std must not see proc_macro: {:?}", names(&std_ext.deps));
    }

    /// Expected line: `test graph::tests::the_injected_crate_is_the_extern_preludes ... ok`.
    ///
    /// The injected `#[macro_use] extern crate` and the standard prelude name their crate by the
    /// extern prelude's entry, as every `extern crate` does (the Reference, "Extern prelude":
    /// "The `core` crate is always added to the extern prelude. The `std` crate is added as long
    /// as the `no_std` attribute is not specified in the crate root"): `libc`, whose
    /// dependencies name `core` and `std` (the macro side's copies, D89 (a)), is given those,
    /// never the sysroot's (the target side's). Before: the sysroot's, and on tempo libc's
    /// `use crate::prelude::*` bringing its side's `assert` beside the target core's was
    /// `Ambiguous(GlobVsOuter)`. The control: `app`, without such dependencies, keeps the
    /// sysroot's.
    #[test]
    fn the_injected_crate_is_the_extern_preludes() {
        let sys = Sysroot { core: Some(CrateId(0)), alloc: Some(CrateId(1)), std: Some(CrateId(2)), proc_macro: None, bstd: None };
        let g = graph(
            [
                krate("core", &[], rust()),
                krate("alloc", &[], rust()),
                krate("std", &[], rust()),
                krate("core", &[], rust()),
                krate("std", &[("core", 3)], rust()),
                krate("libc", &[("core", 3), ("std", 4)], rust()),
                krate("app", &[], rust()),
            ],
            sys,
        )
        .expect("no cycle");
        let libc = CrateId(5);
        let e = fixture_externs(&g, libc, RootAttrs { no_std: true, ..RootAttrs::default() });
        assert_eq!(e.macro_use, Some(CrateId(3)), "the side's core, its extern prelude's `core`");
        assert_eq!(e.std_prelude, Some(PreludePath { krate: CrateId(3), path: ["prelude", "rust_2024"] }));
        let e = fixture_externs(&g, libc, RootAttrs::default());
        assert_eq!(e.macro_use, Some(CrateId(4)), "the side's std, its extern prelude's `std`");
        assert_eq!(e.std_prelude.map(|p| p.krate), Some(CrateId(4)));
        let control = fixture_externs(&g, CrateId(6), RootAttrs::default());
        assert_eq!(control.macro_use, Some(CrateId(2)), "the control: the sysroot's std");
        assert_eq!(control.std_prelude.map(|p| p.krate), Some(CrateId(2)));
    }

    /// The sysroot comes before every crate without a dependency line on it, in the order
    /// core, alloc, std, bstd; a crate std is built from (libc) comes before std and cannot
    /// name it, nor bstd; no implicit edge makes a cycle.
    #[test]
    fn graph_orders_the_sysroot_before_its_users() {
        let sys = Sysroot { core: Some(CrateId(0)), alloc: Some(CrateId(1)), std: Some(CrateId(2)), proc_macro: None, bstd: Some(CrateId(4)) };
        let g = graph(
            [
                krate("core", &[], rust()),
                krate("alloc", &[("core", 0)], rust()),
                krate("std", &[("alloc", 1), ("core", 0), ("libc", 3)], rust()),
                krate("libc", &[], rust()),
                krate("bstd", &[("blaze_core", 5)], rust()),
                krate("blaze_core", &[], rust()),
                krate("hello", &[], blaze()),
            ],
            sys,
        )
        .expect("the implicit edges make no cycle");
        let order = [0, 1, 3, 2, 5, 4, 6].map(CrateId);
        assert!(g.waves().eq(order.chunks(1)));
        let libc = fixture_externs(&g, CrateId(3), RootAttrs { no_std: true, ..RootAttrs::default() });
        assert_eq!(names(&libc.deps).as_slice(), [("alloc", 1), ("core", 0)]);
        let blaze_core = fixture_externs(&g, CrateId(5), RootAttrs::default());
        assert_eq!(names(&blaze_core.prelude).as_slice(), [("core", 0), ("std", 2)]);
        let hello = fixture_externs(&g, CrateId(6), RootAttrs::default());
        assert_eq!(names(&hello.prelude).as_slice(), [("core", 0), ("std", 4)]);
    }

    /// Under a blaze edition `std` names bstd and the prelude is bstd's edition module;
    /// Rust's `std` and `proc_macro` have no name even when present in the graph's sysroot.
    #[test]
    fn externs_under_a_blaze_edition_name_bstd() {
        let sys = Sysroot { core: Some(CrateId(0)), alloc: Some(CrateId(1)), std: Some(CrateId(2)), proc_macro: Some(CrateId(4)), bstd: Some(CrateId(3)) };
        let g = graph(
            [
                krate("core", &[], rust()),
                krate("alloc", &[], rust()),
                krate("std", &[], rust()),
                krate("bstd", &[], rust()),
                krate("proc_macro", &[("core", 0), ("std", 2)], rust()),
                krate("hello", &[("std", 2)], blaze()),
            ],
            sys,
        )
        .unwrap_or_else(|error| panic!("graph: {error:?}"));
        let e = fixture_externs(&g, CrateId(5), RootAttrs::default());
        assert_eq!(names(&e.prelude).as_slice(), [("core", 0), ("std", 3)]);
        assert!(e.deps.iter().all(|d| d.krate != CrateId(2)), "Rust's std is nameable: {:?}", names(&e.deps));
        assert!(e.deps.iter().all(|d| d.krate != CrateId(4) && d.name != "proc_macro"), "Rust's proc_macro is nameable on a blaze-edition crate: {:?}", names(&e.deps));
        assert_eq!(e.macro_use, None);
        assert_eq!(e.std_prelude, Some(PreludePath { krate: CrateId(3), path: ["prelude", "blaze_2026_11"] }));
        assert!(e.dropped.is_empty(), "{:?}", e.dropped);
        let bare = fixture_externs(&g, CrateId(5), RootAttrs { no_std: true, ..RootAttrs::default() });
        assert_eq!(bare.std_prelude, e.std_prelude);
        assert_eq!(bare.macro_use, None);
        assert_eq!(bare.prelude.as_slice(), e.prelude.as_slice());
    }

    #[test]
    fn absent_bstd_never_selects_rust_std_or_core() {
        let sys = Sysroot { core: Some(CrateId(0)), std: Some(CrateId(1)), ..Sysroot::default() };
        let g = graph(
            [krate("core", &[], rust()), krate("std", &[], rust()), krate("app", &[("std", 1)], blaze())],
            sys,
        ).unwrap_or_else(|error| panic!("graph: {error:?}"));
        for no_std in [false, true] {
            let e = fixture_externs(&g, CrateId(2), RootAttrs { no_std, ..RootAttrs::default() });
            assert_eq!(names(&e.prelude).as_slice(), [("core", 0)]);
            assert_eq!(e.std_prelude, None);
            assert_eq!(e.macro_use, None);
            assert_eq!(e.dropped.as_slice(), [DroppedExtern { name: "std", why: ExternGone::NotInGraph }]);
        }
    }

    /// The Rust Reference, "Extern prelude": a crate without `#![no_std]` has `std` in its
    /// extern prelude, and under a Rust edition that is Rust's `std`, also for a crate bstd is
    /// built from (blaze_mem, Rust 2024, `use std::ffi::OsStr`). A graph made with bstd but no
    /// Rust `std` cannot give it: the drop is named, never silent; a `#![no_std]` crate loses
    /// nothing; a crate std is built from cannot name std, and says so.
    #[test]
    fn a_dropped_implicit_crate_is_named() {
        let sys = Sysroot { core: Some(CrateId(0)), alloc: Some(CrateId(1)), std: None, proc_macro: None, bstd: Some(CrateId(2)) };
        let g = graph(
            [
                krate("core", &[], rust()),
                krate("alloc", &[("core", 0)], rust()),
                krate("bstd", &[("blaze_mem", 3)], rust()),
                krate("blaze_mem", &[], rust()),
            ],
            sys,
        )
        .expect("no cycle");
        let mem = fixture_externs(&g, CrateId(3), RootAttrs::default());
        assert_eq!(names(&mem.prelude).as_slice(), [("core", 0)]);
        assert_eq!(&mem.dropped[..], &[DroppedExtern { name: "std", why: ExternGone::NotInGraph }]);
        let bare = fixture_externs(&g, CrateId(3), RootAttrs { no_std: true, ..RootAttrs::default() });
        assert!(bare.dropped.is_empty(), "{:?}", bare.dropped);
        let sys = Sysroot { core: Some(CrateId(0)), alloc: Some(CrateId(1)), std: Some(CrateId(2)), proc_macro: None, bstd: None };
        let g = graph(
            [krate("core", &[], rust()), krate("alloc", &[("core", 0)], rust()), krate("std", &[("libc", 3)], rust()), krate("libc", &[], rust())],
            sys,
        )
        .expect("no cycle");
        let libc = fixture_externs(&g, CrateId(3), RootAttrs::default());
        assert_eq!(&libc.dropped[..], &[DroppedExtern { name: "std", why: ExternGone::BuiltInto { krate: CrateId(2) } }]);
    }
}
