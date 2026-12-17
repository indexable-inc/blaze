//! Which crates one owner's bodies are checked against: the ONE rule of the records path
//! (AGENTS.md rule 30), which `blaze check`'s body job (blaze-cli body_types.rs `prepare`) takes
//! for every owner of a file. front2's names path reads the same rule over its resolved names
//! (blaze-ladder front2 linked.rs `Linked`); this is its reading over the world's crate list,
//! which the records path has before any crate's names are read.
//!
//! The rule:
//! - An owner's bodies are checked on ONE side ([`check_side`]): the side of the crates it
//!   links, which the list gives each crate on one side. A proc-macro crate's bodies are built
//!   for and run on the macro side (D89, rule 10: `wasm32-wasip1`, in Wasmtime). So is a member
//!   proc macro's library test harness (the same code, blaze-scope units/macro_crate.rs): the
//!   list points its edges at the macro side's copies (units/macro_side.rs) while the world
//!   files it among the target side's crates, so its side is read from its edges, never from
//!   its row (tempo, 2026-11-17 03:49: `tempo-precompiles-macros`'s harness was checked on the
//!   target side and its first edge refused, which failed 208 body tasks of the seven files the
//!   proc macro and its harness own). A macro-side copy of a crate (a helper both sides build)
//!   is a crate of its own, under a key of its own (the side's domain, units/macro_side.rs
//!   `side_key`), so each side's copy is an owner with its own scope. An owner that links
//!   nothing but proc macros is checked on its own side.
//! - A DEPENDENCY's proc macro on the target side (a registry or git proc macro the program
//!   names: `clap_derive`, `serde_derive`, `thiserror_impl`) has no check scope
//!   ([`ScopeError::MacrosOnly`], [`has_check_scope`]): the list keeps it for its macros only
//!   (blaze-scope units.rs `unit_crates`, "a dependency's come from the module store"), holds
//!   none of its dependencies, and gives it the target toolchain's `proc_macro` only so that its
//!   names resolve (list.rs `world`). Nothing of it is compiled or checked from this list, and
//!   by Rust's rule its code is built for the side its macros run on with that side's
//!   `proc_macro`, which this list does not hold for it: a scope made of what the list holds
//!   would be the target side's, which is not where its bodies are built. So nothing asks for
//!   one: every planner of per-crate work over the list asks [`has_check_scope`] first (rule
//!   77: a task that can only fail is not planned), and no reader needs its impls (a proc macro
//!   is never linked: [`Seen::MacrosOnly`]). Before, its scope was asked and refused as
//!   [`ScopeError::OtherSide`] (`clap_derive` -> `proc_macro`, 2026-11-17, the three derive
//!   projects), which read as a broken list. A macro-side copy of a dependency's proc macro
//!   (reached from a member's proc macro) is given the macro side's toolchain crates by the
//!   list (units/macro_side.rs `add_side_externs`), so its scope is its side's.
//! - The owner sees its dependency closure on that side: its dependencies followed to the end
//!   (a work list, no recursion), and, on the target side, the target's sysroot
//!   ([`World::sysroot`]: core, alloc, std, bstd), which the Reference's extern prelude adds
//!   unless the owner is `#![no_core]`. The macro side's own core, alloc, std and `proc_macro`
//!   are a member proc macro's dependencies in the list (list.rs), so its walk reaches them.
//! - A proc-macro crate the walk reaches (not the owner) is seen for its MACROS only
//!   ([`Seen::MacrosOnly`]): the owner's paths resolve `mac::same!` through its names, but it
//!   is never linked into the owner's program (it runs at build time in the sandbox), so its
//!   impls answer no question of the owner's, it adds no lang row, and its dependencies (the
//!   macro side's crates) are not followed.
//! - A crate of the other side reached any other way (an edge from a crate of the scope to a
//!   crate of the other side, with no proc macro between) is a world that broke the list's
//!   promise (list.rs: a member proc macro's dependencies are the macro side's, everything else
//!   the target's): refused naming the owner and the edge's two crates
//!   ([`ScopeError::OtherSide`]), never joined.
//! - Build scripts are no owners: the world holds no crate of a build script or of its
//!   build-dependencies (lib.rs: "Build scripts are not crates of the names set"), so neither
//!   reaches this rule. Owed, stated: `blaze check` does not check a `build.rs` yet.
//! - The lang table sees the owner and all linked crates, except that `#![no_core]` excludes
//!   toolchain rows. Crates are selected by id and side, never by a name both sides share.
//!   So the two sides' cores never meet in one lang table, nor their impls in one impl table.
//!   Before, the owner's set followed `mac` into the
//!   macro side and chose lang crates by name ("the lang item `AsyncGenFinished` is declared
//!   twice: .. (crate 4 of the records)", pm-small, 2026-11-16 19:51).
//!
//! Keys (rule 21): the scope is a function of the world (the unit graph, the lock and the
//! toolchain it was made from: deps, sides, proc-macro kinds, toolchain origins) and of the
//! owner's `#![no_core]` (its names record's root head). The body job's read list holds the unit
//! graph's out and every seen crate's `CrateScope` (name, out) (body_types.rs `FileTypes::new`),
//! and the owner's `CrateScope` holds its root head: a change to any of them moves a read, and
//! the body is checked again. A file both sides build (a helper of a member proc macro and of
//! a target crate) has an owner per side, each a crate under its own key (the macro side's
//! under units/macro_side.rs `SIDE_DOMAIN`): the file's one body task checks each owner in its
//! own scope (blaze-cli body_types.rs `prepare`, every crate whose root reaches the file), and
//! its read list names each owner's `CrateScope` by that key, so the side is in what it reads.

use blaze_own::cap::Vec;
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard};

use crate::crate_list::CrateGraph;
use crate::{Side, World};

// Keep allocation failures recoverable, including on the work lists that grow
// during traversal. All the vectors in a walk share its single allocator.
struct ScopeVec<'a, T>(LinearGuard<(Vec<T>, Alloc<'a>), for<'b> fn((Vec<T>, Alloc<'b>))>);

impl<'a, T> ScopeVec<'a, T> {
    fn try_with_capacity(count: usize) -> Result<Self, AllocFailure> using alloc: Alloc<'a> {
        fn release<T>(#[blaze::consumes] (values, alloc): (Vec<T>, Alloc<'_>)) {
            values.drop_with(alloc);
        }
        let values = Vec::try_with_capacity(count)?;
        Ok(Self(LinearGuard::new((values, alloc), release::<T>)))
    }

    fn as_slice(&self) -> &[T] {
        self.0.0.as_slice()
    }

    fn values_mut(&mut self) -> &mut Vec<T> {
        &mut self.0.0
    }
}

/// How an owner sees a crate of its scope.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Seen {
    /// The owner itself: its items, impls and lang rows are its program's.
    Owner,
    /// A crate the owner links on its side: its items and impls answer the owner's questions.
    /// `toolchain`: a toolchain crate of the check side, excluded from lang discovery under `no_core`.
    Linked { toolchain: bool },
    /// A proc-macro crate the owner names: its macros only (no impl, no lang row; its
    /// dependencies not followed).
    MacrosOnly,
}

/// The crates one owner's bodies are checked against, and how each is seen.
pub struct CheckScope<'a> {
    /// The owner first, then the rest by world index, each once.
    readers: Readers<'a>,
    /// The side the owner's bodies are checked on.
    side: Side,
    /// The owner is `#![no_core]`: no toolchain crate's lang rows are its.
    no_core: bool,
}

enum Readers<'a> {
    Owned(ScopeVec<'a, (usize, Seen)>),
    Shared(&'a [(usize, Seen)]),
}

impl CheckScope<'_> {
    /// The seen crates (world indexes), the owner first, then by index.
    pub fn crates(&self) -> impl Iterator<Item = usize> + '_ {
        self.readers().iter().map(|(at, _)| *at)
    }

    /// Each seen crate with how it is seen, in [`CheckScope::crates`]'s order.
    pub fn readers(&self) -> &[(usize, Seen)] {
        match &self.readers {
            Readers::Owned(readers) => readers.as_slice(),
            Readers::Shared(readers) => readers,
        }
    }

    /// The side the owner's bodies are checked on.
    pub fn side(&self) -> Side {
        self.side
    }

    /// The owner first, then linked reader positions in world order.
    /// A linked library may declare lang items even if it has no sysroot role.
    pub fn lang_places(&self) -> impl Iterator<Item = usize> + '_ {
        let no_core = self.no_core;
        self.readers().iter().enumerate().filter_map(move |(place, (_, seen))| match seen {
            Seen::Owner => Some(place),
            Seen::Linked { toolchain } if !*toolchain || !no_core => Some(place),
            Seen::Linked { .. } | Seen::MacrosOnly => None,
        })
    }
}

/// Why an owner has no check scope (rule 19: the crate named).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ScopeError<'w> {
    /// The owner, a dependency or a sysroot index is past the world's crates.
    NoSuchCrate { krate: usize, crates: usize },
    /// The owner is a crate the world could not make ([`World::refused`]: a member proc macro
    /// with no `wasm32-wasip1` cut on the shelf): its bodies have no side to be checked on.
    Refused { krate: &'w str },
    /// The owner is a dependency's proc macro on the target side, kept for its macros only
    /// (the module's rule): nothing of it is checked from this list, so it has no scope.
    /// [`has_check_scope`] says so before any task is planned for it.
    MacrosOnly { krate: &'w str },
    /// The owner's scope holds an edge `from` -> `krate` to a crate of the other side than the
    /// owner's check side `side`, with no proc macro between (`from` is the owner itself for its
    /// own edges and the target's sysroot).
    OtherSide { owner: &'w str, from: &'w str, krate: &'w str, side: Side },
    /// The allocator the caller handed in refused the memory of the owner's scope (its
    /// by-index marks, its work list or its readers): the caller's job fails with it (rule 20),
    /// the process goes on.
    Memory { owner: &'w str, why: AllocFailure },
}

impl core::fmt::Display for ScopeError<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            ScopeError::NoSuchCrate { krate, crates } => write!(f, "the scope references crate {krate}, and the world holds {crates} crates (blaze-world check_scope.rs)"),
            ScopeError::Refused { krate } => {
                write!(f, "the crate `{krate}` was refused by the crate list (its refusal is in the world), so its bodies have no side to be checked on (blaze-world check_scope.rs)")
            }
            ScopeError::MacrosOnly { krate } => write!(
                f,
                "the crate `{krate}` is a dependency's proc macro, kept in the crate list for its macros only: none of its bodies is checked from this list (its dependencies are not in it), so it has no check scope, and no task should ask for one (blaze-world check_scope.rs `has_check_scope`)"
            ),
            ScopeError::OtherSide { owner, from, krate, side } => write!(
                f,
                "the bodies of `{owner}` are checked on the {side:?} side, and the edge `{from}` -> `{krate}` reaches `{krate}` of the other side with no proc macro between: the crate list broke its promise (blaze-world check_scope.rs, list.rs)"
            ),
            ScopeError::Memory { owner, why } => write!(f, "the check scope of `{owner}` could not be made: {why} (blaze-world check_scope.rs `check_scope_in`)"),
        }
    }
}

impl ScopeError<'_> {
    /// The refusal as one fixed sentence (for a caller that carries only `&'static str`; the
    /// crate is named by [`core::fmt::Display`], and a refused crate's own names task names it).
    pub fn rule(&self) -> &'static str {
        match self {
            ScopeError::NoSuchCrate { .. } => "a scope index past the world's crates (blaze-world check_scope.rs)",
            ScopeError::Refused { .. } => "the owner was refused by the crate list, so its bodies have no side to be checked on (blaze-world check_scope.rs)",
            ScopeError::MacrosOnly { .. } => "a dependency's proc macro is kept for its macros only and has no check scope (blaze-world check_scope.rs `has_check_scope`)",
            ScopeError::OtherSide { .. } => "an edge of an owner's check scope crosses to the other side with no proc macro between (blaze-world check_scope.rs `OtherSide`)",
            ScopeError::Memory { .. } => "the allocator refused the memory of an owner's check scope (blaze-world check_scope.rs `check_scope_in`)",
        }
    }
}

/// The side `owner`'s bodies are checked on (the module's first rule): the side of the crates
/// it links (its edges to crates that are not proc macros), all of which must be on one side;
/// a proc-macro crate's is the macro side (rule 10), and its edges must be the macro side's
/// too; an owner that links nothing is checked on its own side. Two edges to two sides are
/// [`ScopeError::OtherSide`] naming the owner and the edge that differs. A dependency's proc
/// macro has no side to be checked on: [`ScopeError::MacrosOnly`].
pub fn check_side<'n, G: CrateGraph<'n>>(graph: &G, owner: usize) -> Result<Side, ScopeError<'n>> {
    check_side_with(graph, owner, || graph.deps(owner))
}

fn check_side_with<'n, G: CrateGraph<'n>, I: Iterator<Item = usize>>(
    graph: &G,
    owner: usize,
    deps: impl FnOnce() -> I,
) -> Result<Side, ScopeError<'n>> {
    let n = graph.len();
    if owner >= n {
        return Err(ScopeError::NoSuchCrate { krate: owner, crates: n });
    }
    if graph.refused(owner) {
        return Err(ScopeError::Refused { krate: graph.name(owner) });
    }
    if macros_only(graph, owner) {
        return Err(ScopeError::MacrosOnly { krate: graph.name(owner) });
    }
    let mut side = if graph.proc_macro(owner) { Some(Side::Macro) } else { None };
    for dep in deps() {
        if dep >= n {
            return Err(ScopeError::NoSuchCrate { krate: dep, crates: n });
        }
        if graph.proc_macro(dep) {
            continue;
        }
        let of = graph.side(dep);
        match side {
            None => side = Some(of),
            Some(side) if side != of => return Err(ScopeError::OtherSide { owner: graph.name(owner), from: graph.name(owner), krate: graph.name(dep), side }),
            Some(_) => {}
        }
    }
    Ok(side.unwrap_or(graph.side(owner)))
}

/// Crate `at` is a dependency's proc macro, kept for its macros only (the module's rule): a
/// proc macro whose row the list put on the target side. A member's proc macro the list builds
/// is on the macro side (list.rs `world`: `UnitCrates::macro_side`), and one it refused for want
/// of that side is refused ([`ScopeError::Refused`]), so the row's side tells the two apart.
fn macros_only<'n, G: CrateGraph<'n>>(graph: &G, at: usize) -> bool {
    graph.proc_macro(at) && graph.side(at) == Side::Target
}

/// Whether crate `at` of `graph` has a check scope ([`check_scope_in`] makes one): it is a
/// crate of the graph, the list did not refuse it ([`ScopeError::Refused`]: its refusal is
/// reported where its names are asked), and it is not a dependency's proc macro kept for its
/// macros only ([`ScopeError::MacrosOnly`]). A planner of per-crate work that needs a crate's
/// scope (the Heads stage's impl tables, blaze-cli engine_heads.rs `plan`) plans none for a
/// crate without one (rule 77): such a task could only fail, and nothing reads its result.
pub fn has_check_scope<'n, G: CrateGraph<'n>>(graph: &G, at: usize) -> bool {
    at < graph.len() && !graph.refused(at) && !macros_only(graph, at)
}

/// How the owner's walk sees crate `at`, reached by an edge from `from`, a crate of its scope:
/// a proc macro for its macros; else a crate of `side`, a toolchain crate or not; else the
/// refusal naming the edge.
fn seen_as<'n, G: CrateGraph<'n>>(graph: &G, owner: usize, from: usize, at: usize, side: Side) -> Result<Seen, ScopeError<'n>> {
    if graph.proc_macro(at) {
        return Ok(Seen::MacrosOnly);
    }
    if graph.side(at) != side {
        return Err(ScopeError::OtherSide { owner: graph.name(owner), from: graph.name(from), krate: graph.name(at), side });
    }
    Ok(Seen::Linked { toolchain: graph.toolchain(at) })
}

/// The check scope of `owner` (a world index) by the module's rule; `no_core`: the owner's
/// root says `#![no_core]` (its names record's root head).
pub fn check_scope<'w, 'a>(world: &World<'w>, owner: usize, no_core: bool, alloc: Alloc<'a>) -> Result<CheckScope<'a>, ScopeError<'w>> {
    check_scope_in(world, owner, no_core, alloc)
}

/// [`check_scope`] over any crate graph: the world made fresh, or the crate list read in place
/// (crate_list.rs), whose indices are its rows. One rule, two inputs, tested equal
/// (list_tests.rs `the_crate_list_reads_back_as_its_world`).
///
/// Memory: everything is made in `alloc`, each vector at its full size up front (the marks `n`
/// bytes, the work list `8n`, the readers 16 bytes a crate seen), so nothing grows and nothing
/// is copied; the marks and the work list are dropped at return. A caller on a bump frame
/// therefore releases a call's bytes around it (blaze-cli body_types.rs `owner_wants`, a frame
/// scope), or hands a heap that frees them. A refusal is [`ScopeError::Memory`], never a panic.
pub fn check_scope_in<'n, 'a, G: CrateGraph<'n>>(graph: &G, owner: usize, no_core: bool, alloc: Alloc<'a>) -> Result<CheckScope<'a>, ScopeError<'n>> {
    with alloc = alloc { walk(graph, owner, no_core) }
}

fn walk<'n, 'a, G: CrateGraph<'n>>(graph: &G, owner: usize, no_core: bool) -> Result<CheckScope<'a>, ScopeError<'n>> using alloc: Alloc<'a> {
    let n = graph.len();
    let side = check_side(graph, owner)?;
    let memory = |why: AllocFailure| ScopeError::Memory { owner: graph.name(owner), why };
    // By index, how each crate is seen (`None`: not seen); the work list in the order reached,
    // which holds each crate at most once, so `n` slots and no growth.
    let mut seen = filled(n, None).map_err(memory)?;
    let mut order: ScopeVec<'a, usize> = ScopeVec::try_with_capacity(n).map_err(memory)?;
    let missing = |krate| ScopeError::NoSuchCrate { krate, crates: n };
    *seen.values_mut().get_mut(owner).ok_or_else(|| missing(owner))? = Some(Seen::Owner);
    order.values_mut().push(owner);
    // The target side's sysroot, which the extern prelude adds (unless `#![no_core]`); the
    // macro side's toolchain crates are the owner's own dependencies in the list.
    if !no_core && side == Side::Target {
        for at in graph.sysroot().iter().flatten().copied() {
            let mark = seen.values_mut().get_mut(at).ok_or_else(|| missing(at))?;
            if mark.is_none() {
                *mark = Some(seen_as(graph, owner, owner, at, side)?);
                order.values_mut().push(at);
            }
        }
    }
    let mut next = 0;
    while let Some(&at) = order.as_slice().get(next) {
        next += 1;
        if seen.as_slice().get(at).copied().ok_or_else(|| missing(at))? == Some(Seen::MacrosOnly) {
            continue;
        }
        for dep in graph.deps(at) {
            let mark = seen.values_mut().get_mut(dep).ok_or_else(|| missing(dep))?;
            if mark.is_none() {
                *mark = Some(seen_as(graph, owner, at, dep, side)?);
                order.values_mut().push(dep);
            }
        }
    }
    // The owner at 0, then the rest by index: the same graph gives the same order.
    order.values_mut().get_mut(1..).ok_or_else(|| missing(owner))?.sort_unstable();
    let mut readers: ScopeVec<'a, (usize, Seen)> = ScopeVec::try_with_capacity(order.as_slice().len()).map_err(memory)?;
    for at in order.as_slice().iter().copied() {
        let how = seen.as_slice().get(at).copied().flatten().ok_or_else(|| missing(at))?;
        readers.values_mut().push((at, how));
    }
    Ok(CheckScope { readers: Readers::Owned(readers), side, no_core })
}

type ReaderSpan = core::ops::Range<usize>;

/// Flat check scopes indexed by the crate graph's row index. Reachability is computed once
/// per strongly connected component in dependency-first order. Both root policies share
/// that closure; `#![no_core]` is selected when the owner record is available.
pub struct WorkspaceScopes<'n, 'a> {
    readers: ScopeVec<'a, (usize, Seen)>,
    scopes: ScopeVec<'a, [Result<(Side, ReaderSpan), ScopeError<'n>>; 2]>,
    #[cfg(test)]
    closure_order: ScopeVec<'a, usize>,
}

impl<'n, 'a> WorkspaceScopes<'n, 'a> {
    pub fn new<G: CrateGraph<'n>>(graph: &G, alloc: Alloc<'a>) -> Result<Self, AllocFailure> {
        with alloc = alloc { Self::build(graph) }
    }

    fn build<G: CrateGraph<'n>>(graph: &G) -> Result<Self, AllocFailure> using alloc: Alloc<'a> {
        let count = graph.len();
        let mut readers = ScopeVec::try_with_capacity(0)?;
        let mut scopes = ScopeVec::try_with_capacity(count)?;
        let closure = match DependencyClosure::new(graph)? {
            Ok(closure) => closure,
            Err(krate) => {
                // An invalid edge prevents computing a complete workspace closure.
                let error = ScopeError::NoSuchCrate { krate, crates: count };
                scopes.values_mut().try_resize(count, [Err(error), Err(error)])?;
                return Ok(Self { readers, scopes, #[cfg(test)] closure_order: ScopeVec::try_with_capacity(0)? });
            }
        };
        let sysroot = graph.sysroot();
        let mut reached = WordSet::new(count)?;
        'owners: for owner in 0..count {
            let side = match closure.reach_owner(graph, owner, &mut reached) {
                Ok(side) => side,
                Err(error) => {
                    scopes.values_mut().push([Err(error), Err(error)]);
                    continue;
                }
            };
            let without = append_readers(graph, owner, side, true, &mut reached, readers.values_mut())?;
            let mut changed = false;
            if side == Side::Target {
                for root in sysroot.into_iter().flatten().filter(|&root| root != owner) {
                    let Some(added) = closure.extend(root, &mut reached) else {
                        scopes.values_mut().push([Err(ScopeError::NoSuchCrate { krate: root, crates: count }), without]);
                        continue 'owners;
                    };
                    changed |= added;
                }
            }
            let with = if changed || (side == Side::Target && without.is_err() && sysroot.iter().any(Option::is_some)) {
                append_readers(graph, owner, side, false, &mut reached, readers.values_mut())?
            } else {
                without.clone()
            };
            scopes.values_mut().push([with, without]);
        }
        Ok(Self {
            readers,
            scopes,
            #[cfg(test)]
            closure_order: closure.order,
        })
    }

    pub fn get(&self, owner: usize, no_core: bool) -> Result<CheckScope<'_>, ScopeError<'n>> {
        let missing = ScopeError::NoSuchCrate { krate: owner, crates: self.scopes.as_slice().len() };
        let [normal, bare] = self.scopes.as_slice().get(owner).ok_or(missing)?;
        let selected = if no_core { bare } else { normal };
        let (side, span) = selected.clone()?;
        let readers = self.readers.as_slice().get(span).ok_or(missing)?;
        Ok(CheckScope { readers: Readers::Shared(readers), side, no_core })
    }
}

fn append_readers<'n, G: CrateGraph<'n>>(
    graph: &G,
    owner: usize,
    side: Side,
    no_core: bool,
    reached: &mut WordSet<'_>,
    readers: &mut Vec<(usize, Seen)>,
) -> Result<Result<(Side, ReaderSpan), ScopeError<'n>>, AllocFailure> using alloc: Alloc<'_> {
    let start = readers.len();
    readers.try_push((owner, Seen::Owner)).map_err(|refused| refused.why)?;
    reached.touched.values_mut().sort_unstable();
    for &word in reached.touched.as_slice().iter() {
        let Some(mut bits) = reached.bits.as_slice().get(word).copied() else {
            readers.truncate(start);
            return Ok(Err(ScopeError::NoSuchCrate { krate: word.saturating_mul(64), crates: graph.len() }));
        };
        while bits != 0 {
            let at = word * 64 + crate::index(bits.trailing_zeros());
            bits &= bits - 1;
            if at == owner {
                continue;
            }
            let seen = if graph.proc_macro(at) {
                Seen::MacrosOnly
            } else if graph.side(at) == side {
                Seen::Linked { toolchain: graph.toolchain(at) }
            } else {
                readers.truncate(start);
                // Only a graph that breaks the side invariant needs its first bad edge.
                // Keep the walk's exact breadth-first diagnostic, including sysroot order.
                return match walk(graph, owner, no_core) {
                    Err(ScopeError::Memory { why, .. }) => Err(why),
                    Err(error) => Ok(Err(error)),
                    Ok(scope) => {
                        readers.try_extend_from_slice(scope.readers())?;
                        Ok(Ok((scope.side(), start..readers.len())))
                    }
                };
            };
            readers.try_push((at, seen)).map_err(|refused| refused.why)?;
        }
    }
    Ok(Ok((side, start..readers.len())))
}

fn filled<'a, T: Copy>(count: usize, value: T) -> Result<ScopeVec<'a, T>, AllocFailure> using alloc: Alloc<'a> {
    let mut values = ScopeVec::try_with_capacity(count)?;
    values.values_mut().try_resize(count, value)?;
    Ok(values)
}

/// One scratch bitset per pass. Each nonempty word enters the work list exactly once.
/// Clearing and copying a sparse scope never scan unrelated crates.
struct WordSet<'a> {
    bits: ScopeVec<'a, u64>,
    touched: ScopeVec<'a, usize>,
}

impl<'a> WordSet<'a> {
    fn new(count: usize) -> Result<Self, AllocFailure> using alloc: Alloc<'a> {
        let words = count / 64 + usize::from(count % 64 != 0);
        Ok(Self { bits: filled(words, 0)?, touched: ScopeVec::try_with_capacity(words)? })
    }

    fn clear(&mut self) -> Option<()> {
        for &word in self.touched.as_slice().iter() {
            *self.bits.values_mut().get_mut(word)? = 0;
        }
        self.touched.values_mut().clear();
        Some(())
    }

    fn add(&mut self, word: usize, bits: u64) -> Option<bool> using alloc: Alloc<'_> {
        let slot = self.bits.values_mut().get_mut(word)?;
        let old = *slot;
        if (old | bits) == old {
            return Some(false);
        }
        if old == 0 {
            self.touched.values_mut().push(word);
        }
        *slot = old | bits;
        Some(true)
    }

    fn union(&mut self, row: &[(usize, u64)]) -> Option<bool> using alloc: Alloc<'_> {
        let mut changed = false;
        for &(word, bits) in row {
            changed |= self.add(word, bits)?;
        }
        Some(changed)
    }
}

struct DependencyClosure<'a> {
    edges: ScopeVec<'a, usize>,
    ends: ScopeVec<'a, usize>,
    components: ScopeVec<'a, usize>,
    bits: ScopeVec<'a, (usize, u64)>,
    // Components are emitted in reverse order, sharing each boundary.
    row_bounds: ScopeVec<'a, usize>,
    #[cfg(test)]
    order: ScopeVec<'a, usize>,
}

// Each ScopeVec holds a Vec, its Alloc and a release function pointer.
#[cfg(all(target_pointer_width = "64", not(mblaze), not(test)))]
const _: () = assert!(core::mem::size_of::<DependencyClosure<'static>>() == 200);
#[cfg(all(target_pointer_width = "64", not(mblaze), test))]
const _: () = assert!(core::mem::size_of::<DependencyClosure<'static>>() == 240);

fn segment<'s, T>(items: &'s [T], ends: &[usize], at: usize) -> Option<&'s [T]> {
    let [start, end, ..] = ends.get(at..)? else { return None };
    items.get(*start..*end)
}

fn component_words<'s>(bits: &'s [(usize, u64)], bounds: &[usize], component: usize) -> Option<&'s [(usize, u64)]> {
    let [end, start, ..] = bounds.get(component..)? else { return None };
    bits.get(*start..*end)
}

impl<'a> DependencyClosure<'a> {
    // The inner error identifies the first dependency outside the graph.
    fn new<'n, G: CrateGraph<'n>>(graph: &G) -> Result<Result<Self, usize>, AllocFailure> using alloc: Alloc<'a> {
        let count = graph.len();
        let boundaries = count.checked_add(1).ok_or(AllocFailure::CapacityOverflow {
            what: "dependency boundaries", len: count, additional: 1,
        })?;
        let mut edges = ScopeVec::try_with_capacity(0)?;
        let mut incoming = ScopeVec::try_with_capacity(0)?;
        let mut ends = ScopeVec::try_with_capacity(boundaries)?;
        ends.values_mut().push(0);
        for from in 0..count {
            let terminal = graph.proc_macro(from);
            for to in graph.deps(from) {
                if to >= count {
                    return Ok(Err(to));
                }
                edges.values_mut().try_push(to).map_err(|refused| refused.why)?;
                if !terminal {
                    incoming.values_mut().try_push((to, from)).map_err(|refused| refused.why)?;
                }
            }
            ends.values_mut().push(edges.as_slice().len());
        }
        incoming.values_mut().sort_unstable();
        let mut back_ends = ScopeVec::try_with_capacity(boundaries)?;
        back_ends.values_mut().push(0);
        let mut back = 0;
        for to in 0..count {
            while matches!(incoming.as_slice().get(back), Some(edge) if edge.0 == to) {
                back += 1;
            }
            back_ends.values_mut().push(back);
        }

        // Kosaraju's first pass: iterative postorder, without recursion on long dependency chains.
        let mut seen = filled(count, false)?;
        let mut finish = ScopeVec::try_with_capacity(count)?;
        let mut stack = ScopeVec::try_with_capacity(count)?;
        for (root, &start) in ends.as_slice().iter().take(count).enumerate() {
            let Some(mark) = seen.values_mut().get_mut(root) else { return Ok(Err(root)) };
            if core::mem::replace(mark, true) {
                continue;
            }
            stack.values_mut().push((root, start));
            while let Some((at, next)) = stack.values_mut().last_mut() {
                let Some(&end) = ends.as_slice().get(*at + 1) else { return Ok(Err(*at)) };
                if graph.proc_macro(*at) || *next == end {
                    finish.values_mut().push(*at);
                    stack.values_mut().pop();
                    continue;
                }
                let Some(&dep) = edges.as_slice().get(*next) else { return Ok(Err(*at)) };
                *next += 1;
                let Some(mark) = seen.values_mut().get_mut(dep) else { return Ok(Err(dep)) };
                if !core::mem::replace(mark, true) {
                    let Some(&start) = ends.as_slice().get(dep) else { return Ok(Err(dep)) };
                    stack.values_mut().push((dep, start));
                }
            }
        }

        // The transpose pass groups cycles into contiguous member ranges. Edges between
        // components always lead to a greater component index.
        let mut components = filled(count, usize::MAX)?;
        let mut members = ScopeVec::try_with_capacity(count)?;
        let mut component_ends = ScopeVec::try_with_capacity(boundaries)?;
        component_ends.values_mut().push(0);
        for &root in finish.as_slice().iter().rev() {
            let Some(root_component) = components.values_mut().get_mut(root) else { return Ok(Err(root)) };
            if *root_component != usize::MAX {
                continue;
            }
            let component = component_ends.as_slice().len() - 1;
            let mut next = members.as_slice().len();
            *root_component = component;
            members.values_mut().push(root);
            while let Some(&at) = members.as_slice().get(next) {
                next += 1;
                let Some(parents) = segment(incoming.as_slice(), back_ends.as_slice(), at) else { return Ok(Err(at)) };
                for &(_, from) in parents {
                    let Some(found) = components.values_mut().get_mut(from) else { return Ok(Err(from)) };
                    if *found == usize::MAX {
                        *found = component;
                        members.values_mut().push(from);
                    }
                }
            }
            component_ends.values_mut().push(members.as_slice().len());
        }
        let components_count = component_ends.as_slice().len() - 1;
        let mut bits = ScopeVec::try_with_capacity(0)?;
        // Reuse the crate-count + 1 allocation, including spare slots for cycles,
        // until WorkspaceScopes finishes consuming this temporary closure.
        let mut row_bounds = component_ends;
        let mut row = WordSet::new(count)?;
        #[cfg(test)]
        let mut order = ScopeVec::try_with_capacity(count)?;
        for component in (0..components_count).rev() {
            let Some(group) = segment(members.as_slice(), row_bounds.as_slice(), component) else { return Ok(Err(component)) };
            // This member boundary is now dead. It becomes the end of the previous
            // output row and the start of this one before any dependency is read.
            let Some(bound) = row_bounds.values_mut().get_mut(component + 1) else { return Ok(Err(component)) };
            *bound = bits.as_slice().len();
            if row.clear().is_none() {
                return Ok(Err(component));
            }
            for &at in group {
                #[cfg(test)]
                order.values_mut().push(at);
                if row.add(at / 64, 1 << (at % 64)).is_none() {
                    return Ok(Err(at));
                }
                if graph.proc_macro(at) {
                    continue;
                }
                let Some(deps) = segment(edges.as_slice(), ends.as_slice(), at) else { return Ok(Err(at)) };
                for &dep in deps {
                    let Some(&other) = components.as_slice().get(dep) else { return Ok(Err(dep)) };
                    if component != other {
                        let Some(words) = component_words(bits.as_slice(), row_bounds.as_slice(), other) else { return Ok(Err(dep)) };
                        if row.union(words).is_none() {
                            return Ok(Err(dep));
                        }
                    }
                }
            }
            for &word in row.touched.as_slice().iter() {
                let Some(&value) = row.bits.as_slice().get(word) else { return Ok(Err(component)) };
                bits.values_mut().try_push((word, value)).map_err(|refused| refused.why)?;
            }
        }
        let Some(end) = row_bounds.values_mut().get_mut(0) else { return Ok(Err(0)) };
        *end = bits.as_slice().len();
        Ok(Ok(Self { edges, ends, components, bits, row_bounds, #[cfg(test)] order }))
    }

    fn reach_owner<'n, G: CrateGraph<'n>>(&self, graph: &G, owner: usize, reached: &mut WordSet<'_>) -> Result<Side, ScopeError<'n>> using alloc: Alloc<'_> {
        let missing = |krate| ScopeError::NoSuchCrate { krate, crates: self.components.as_slice().len() };
        let deps = segment(self.edges.as_slice(), self.ends.as_slice(), owner).ok_or_else(|| missing(owner))?;
        let side = check_side_with(graph, owner, || deps.iter().copied())?;
        reached.clear().ok_or_else(|| missing(owner))?;
        // A proc macro is terminal for other owners. Expand its own direct edges only here.
        if graph.proc_macro(owner) {
            for &dep in deps {
                self.extend(dep, reached).ok_or_else(|| missing(dep))?;
            }
        } else {
            self.extend(owner, reached).ok_or_else(|| missing(owner))?;
        }
        Ok(side)
    }

    fn extend(&self, at: usize, reached: &mut WordSet<'_>) -> Option<bool> using alloc: Alloc<'_> {
        let component = *self.components.as_slice().get(at)?;
        reached.union(component_words(self.bits.as_slice(), self.row_bounds.as_slice(), component)?)
    }
}

#[cfg(test)]
mod tests {
    use super::{DependencyClosure, ScopeError, WorkspaceScopes, check_scope_in, check_side};
    use crate::Side;
    use crate::crate_list::CrateGraph;
    use core::cell::Cell;

    struct Diamond {
        visits: [Cell<usize>; 5],
    }

    impl CrateGraph<'static> for Diamond {
        fn len(&self) -> usize { self.visits.len() }
        fn name(&self, at: usize) -> &'static str { ["app", "left", "right", "blaze_own", "core"][at] }
        fn side(&self, _: usize) -> Side { Side::Target }
        fn proc_macro(&self, _: usize) -> bool { false }
        fn toolchain(&self, at: usize) -> bool { at == 4 }
        fn member_package(&self, at: usize) -> Option<&'static str> {
            [Some("app"), Some("left"), Some("right"), Some("blaze-own"), None][at]
        }
        fn refused(&self, _: usize) -> bool { false }
        fn deps(&self, at: usize) -> impl Iterator<Item = usize> + '_ {
            self.visits[at].set(self.visits[at].get() + 1);
            let edges: [&[usize]; 5] = [&[2, 1], &[3], &[3], &[], &[3]];
            edges[at].iter().copied()
        }
        fn sysroot(&self) -> [Option<usize>; 5] { [Some(4), None, None, None, None] }
    }

    struct Sparse;

    impl CrateGraph<'static> for Sparse {
        fn len(&self) -> usize { 257 }
        fn name(&self, _: usize) -> &'static str { "sparse" }
        fn side(&self, _: usize) -> Side { Side::Target }
        fn proc_macro(&self, _: usize) -> bool { false }
        fn toolchain(&self, _: usize) -> bool { false }
        fn member_package(&self, _: usize) -> Option<&'static str> { None }
        fn refused(&self, at: usize) -> bool { at == 1 }
        fn deps(&self, at: usize) -> impl Iterator<Item = usize> + '_ {
            let edges: &[usize] = match at {
                0 => &[256, 64, 64],
                64 => &[0],
                _ => &[],
            };
            edges.iter().copied()
        }
        fn sysroot(&self) -> [Option<usize>; 5] { [Some(128), None, None, None, None] }
    }

    #[test]
    fn sparse_scopes_share_cycles_and_skip_empty_words() {
        let alloc = blaze_own::testing::heap().alloc();
        let graph = Sparse;
        let closure = with alloc = alloc { DependencyClosure::new(&graph) };
        let closure = match closure {
            Ok(Ok(closure)) => closure,
            Ok(Err(at)) => panic!("closure: {at}"),
            Err(err) => panic!("memory: {err:?}"),
        };
        // 255 singleton components plus one cycle spanning three words.
        assert_eq!(closure.bits.as_slice().len(), 258);
        assert_eq!(closure.row_bounds.as_slice().len(), 257);
        assert_eq!(closure.row_bounds.as_slice().first(), Some(&258));
        assert_eq!(closure.row_bounds.as_slice().last(), Some(&0));
        let Ok(workspace) = WorkspaceScopes::new(&graph, alloc) else { panic!("workspace") };
        let Ok(root) = workspace.get(0, false) else { panic!("scope") };
        assert!(root.crates().eq([0, 64, 128, 256]));
        let Ok(cycle) = workspace.get(64, true) else { panic!("scope") };
        assert!(cycle.crates().eq([64, 0, 256]));
        let Ok(singleton) = workspace.get(65, true) else { panic!("scope") };
        assert!(singleton.crates().eq([65]));
        for owner in [1, 257] {
            let expected = if owner == 1 {
                ScopeError::Refused { krate: "sparse" }
            } else {
                ScopeError::NoSuchCrate { krate: owner, crates: graph.len() }
            };
            assert_eq!(check_side(&graph, owner), Err(expected));
            assert_eq!(workspace.get(owner, true).err(), Some(expected));
            assert_eq!(check_scope_in(&graph, owner, true, alloc).err(), Some(expected));
        }
    }

    #[test]
    fn workspace_check_scope_computes_diamond_dependencies_once() {
        let graph = Diamond { visits: [Cell::new(0), Cell::new(0), Cell::new(0), Cell::new(0), Cell::new(0)] };
        let alloc = blaze_own::testing::heap().alloc();
        let Ok(workspace) = WorkspaceScopes::new(&graph, alloc) else { panic!("workspace scopes") };
        // Both branches link blaze_own. Its lang rows must be visible exactly once,
        // even without the implicit core edge.
        let Ok(scope) = workspace.get(0, false) else { panic!("scope") };
        assert!(scope.lang_places().eq([0, 1, 2, 3, 4]));
        let Ok(no_core_scope) = workspace.get(0, true) else { panic!("no_core scope") };
        assert!(no_core_scope.lang_places().eq([0, 1, 2, 3]));
        assert_eq!(workspace.closure_order.as_slice().len(), graph.len());
        let position = |at| match workspace.closure_order.as_slice().iter().position(|&one| one == at) {
            Some(row) => row,
            None => panic!("DP row"),
        };
        for (owner, dep) in [(0, 1), (0, 2), (1, 3), (2, 3), (4, 3)] {
            assert!(position(dep) < position(owner));
        }
        for owner in 0..graph.len() {
            for no_core in [false, true] {
                let Ok(first) = workspace.get(owner, no_core) else { panic!("scope") };
                let Ok(again) = workspace.get(owner, no_core) else { panic!("same scope") };
                assert_eq!(first.readers().as_ptr(), again.readers().as_ptr());
            }
        }
        for owner in 0..graph.len() {
            assert_eq!(graph.visits[owner].get(), 1, "{} adjacency read count", graph.name(owner));
        }
        for owner in 0..graph.len() {
            for no_core in [false, true] {
                let Ok(expected) = check_scope_in(&graph, owner, no_core, alloc) else { panic!("walked scope") };
                let Ok(actual) = workspace.get(owner, no_core) else { panic!("shared scope") };
                assert_eq!(expected.readers(), actual.readers());
                assert_eq!(expected.side(), actual.side());
                assert!(expected.lang_places().eq(actual.lang_places()));
            }
        }
    }
}
