//! Zig-style demand-driven module/item pull and barrierless item-granular streaming pipeline
//! (Track U66, Rules 14, 21, 23, 100, 102).
//!
//! Pure demand analysis and streaming with caller-provided allocation.
//!
//! 1. **[`LazyModuleGraph`] & [`analyze_outlined_modules`]:**
//!    Starting from the entry root (`main` / selected bin / selected test), computes the minimal
//!    transitive crate + module + item demand frontier BEFORE `Stage::Heads` runs, skipping
//!    unreferenced non-entry modules and their `Kind::Signature` tasks while failing closed on:
//!    - glob imports (`use foo::*;`, `use dep::m::Enum::*;`, `use crate::*;`, `use super::*;`),
//!    - arbitrary-depth `pub use` re-exports & alias chains regardless of declaration order,
//!    - macros (`#[macro_export]`, `#[macro_use]`, item/body custom macros, custom attributes,
//!      `include!()`),
//!    - soundness roots (`#[lang]`, `#[panic_handler]`, `#[global_allocator]`,
//!      `#[alloc_error_handler]`, `#[start]`, `#[no_mangle]`, `#[export_name]`, `#[used]`,
//!      `#[link_section]`, `#[ctor]`, `#[dtor]`, anonymous `const _`),
//!    - body-nested items (`body_holds_items: true`), and
//!    - blanket/foreign-type trait `impl`s.
//!    Every retained task keeps its byte-for-byte identical `(Name, source, task.key)` so a later
//!    full `blaze check` (`AllWorkspaceBodies`) reuses 100% of `~/.blaze/store` records (Rule 21).
//!
//! 2. **[`StreamingCoordinator`] & [`LiveStreamingSession`] (Partition-Invariant Barrierless
//!    `Names -> Heads -> Bodies`):**
//!    Flat CSR Kahn forward-wake + LPT heaviest-first priority queue scheduled strictly at
//!    **item/chunk granularity** (zero crate-level or file-level serial barriers), obeying the
//!    Partition-Invariance Law:
//!    - `T_p(G, Π) = O(W(I)/p + T_∞(G_item))` — 1 mega-module/crate parallelizes identically to
//!      20 split modules with the same item DAG.
//!    - `T_inc(Δ, Π) = O(|Cone_G(Δ)|)` — [`LazyModuleGraph::incremental_cone`] walks only the
//!      reverse item-dependency cone, independent of `|C|` and `|F|`.
//!    - Eliminates the global `Sum(Outline) + Sum(Names) + Sum(Heads) + Sum(Bodies)` barrier:
//!      as soon as any unit finishes `Names`, its `Heads` wake immediately in the shared LPT pool,
//!      and as soon as its `Heads` finish, its reachable `Bodies` enter the LPT queue immediately.

#![no_std]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

use core::alloc::Allocator;
use core::cmp::Ordering;
use core::fmt;

#[cfg(test)]
use blaze_drive::Kind;
use blaze_drive::key::Name;
use blaze_engine::{Planned, Stage, Task};
use blaze_lex::{Cpu, FrontmatterAllowed, TokenKind, tokenize};
use blaze_own::{
    Alloc, AllocFailure, Arena, BTreeSet, DropWith, Erased, LinearGuard, Provide, Vec, cap, replace_linear,
};
use blaze_surface::{AttrKind, FileItemsView, ItemDetail, ItemKind, Rename, WrittenVis};

// A partially constructed graph or scheduler can exit through any allocation or
// validation. Keep each buffer guarded until its owning object takes over.
fn guarded<'a, T>(
    #[blaze::consumes] values: cap::Vec<T>,
    alloc: Alloc<'a>,
) -> LinearGuard<cap::Vec<T>, impl FnOnce(cap::Vec<T>) + 'a> {
    LinearGuard::new(values, move |v| v.drop_with(alloc))
}

// Every scratch buffer lives within the arena that backs it. Reclaim the
// arena in bulk, including on a failed parse or an early demand refusal.
fn scratch<'f, T>(
    arena: Arena<'f>,
    capacity: usize,
) -> Option<LinearGuard<cap::Vec<T>, impl FnOnce(cap::Vec<T>) + 'f>> {
    let buffer = with alloc = arena.alloc() { cap::Vec::try_with_capacity(capacity) };
    let Ok(values) = buffer else { return None };
    Some(LinearGuard::new(values, |v| v.drop_in_bump()))
}

/// Dense crate index inside a [`LazyModuleGraph`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CrateId(pub u32);

/// Dense module/file index inside a [`LazyModuleGraph`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ModuleId(pub u32);

/// Dense item/chunk index inside a [`LazyModuleGraph`] or [`StreamingCoordinator`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ItemId(pub u32);

/// Dense or arbitrary work-unit identifier inside [`StreamingCoordinator`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct WorkUnitId(pub u32);

/// Demand mode mirrored from `engine_check::CheckDemand` without coupling to checkout lifetimes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DemandMode {
    /// Full workspace check (`blaze check`, `blaze test`, `blaze ci`): pull 100% of modules/heads.
    AllWorkspace,
    /// Executable/entry demand pull (`blaze build`, `blaze run`): pull only transitive frontier.
    ReachableFromEntry,
}

/// Directed edge kind between two modules in [`LazyModuleGraph`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum EdgeKind {
    /// Explicit `use foo::bar` or qualified path reference `foo::bar::baz()`.
    ExplicitUse,
    /// Glob import `use foo::*;` — fails closed on `to` and its transitive submodules/re-exports.
    GlobImport,
    /// Macro invocation targeting a module or macro definition — fails closed on `to`.
    MacroCall,
    /// Structural `mod child;` declaration (recorded for glob/crate fail-closed expansion, NOT
    /// eagerly pulled on its own unless referenced or fail-closed).
    SubmoduleDecl,
    /// Explicit `extern crate dep;` dependency edge.
    ExternCrate,
}

/// Conservative fail-closed scope triggered by unresolved globs or macro calls inside a module.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FailClosedScope {
    /// Module can be demand-filtered normally.
    None,
    /// Pull all direct and transitive submodules of this module when this module is pulled.
    Module,
    /// Pull all modules in this module's crate when this module is pulled.
    Crate,
}

impl FailClosedScope {
    /// Monotonically widens `self` (`None < Module < Crate`), preventing any accidental downgrade.
    #[inline]
    const fn widen(self, other: FailClosedScope) -> FailClosedScope {
        match (self, other) {
            (FailClosedScope::Crate, FailClosedScope::None | FailClosedScope::Module | FailClosedScope::Crate)
            | (FailClosedScope::None | FailClosedScope::Module, FailClosedScope::Crate) => FailClosedScope::Crate,
            (FailClosedScope::Module, FailClosedScope::None | FailClosedScope::Module)
            | (FailClosedScope::None, FailClosedScope::Module) => FailClosedScope::Module,
            (FailClosedScope::None, FailClosedScope::None) => FailClosedScope::None,
        }
    }
}

/// Stage of an item/chunk-granular work unit in [`StreamingCoordinator`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum StreamStage {
    Outline,
    Names,
    Heads,
    Bodies,
}

impl StreamStage {
    #[inline]
    pub const fn index(self) -> usize {
        match self {
            StreamStage::Outline => 0,
            StreamStage::Names => 1,
            StreamStage::Heads => 2,
            StreamStage::Bodies => 3,
        }
    }

    #[inline]
    const fn priority_rank(self) -> u8 {
        match self {
            StreamStage::Outline => 3,
            StreamStage::Names => 2,
            StreamStage::Heads => 1,
            StreamStage::Bodies => 0,
        }
    }
}

/// Causal Rule-23 telemetry counters for Zig-style lazy demand pull.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct LazyDemandCounts {
    /// Number of modules pulled into the active demand frontier.
    pub lazy_modules_pulled: u32,
    /// Number of unreferenced non-entry modules skipped before `Stage::Heads`.
    pub lazy_modules_skipped: u32,
    /// Number of `Stage::Heads` `Kind::Signature` tasks skipped.
    pub lazy_heads_skipped: u32,
    /// Number of glob imports (`use foo::*;`) that triggered fail-closed module pulls.
    pub fail_closed_globs: u32,
    /// Number of macro calls/scopes that triggered fail-closed module pulls.
    pub fail_closed_macros: u32,
}

/// Module metadata row fed into [`LazyModuleGraph::build`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ModuleSpec {
    pub crate_id: CrateId,
    pub file_name: Name,
    pub is_entry_file: bool,
    pub has_soundness_root: bool,
    pub has_foreign_implicit_impl: bool,
    pub fail_closed: FailClosedScope,
    pub head_count: u32,
}

/// Item metadata row fed into [`LazyModuleGraph::build`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ItemSpec {
    pub item_id: ItemId,
    pub module_id: ModuleId,
    #[cfg(test)]
    pub head_name: Option<Name>,
    pub is_entry_root: bool,
    pub is_soundness_root: bool,
    pub fail_closed_mod: bool,
}

/// Directed module edge row fed into [`LazyModuleGraph::build`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ModuleEdge {
    pub from: ModuleId,
    pub to: ModuleId,
    pub kind: EdgeKind,
}

/// Directed item dependency edge (`from` references/calls `to`) fed into [`LazyModuleGraph::build`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ItemEdge {
    pub from: ItemId,
    pub to: ItemId,
}

/// Flat CSR representation of the workspace/dependency module + item demand graph.
///
/// All adjacency lists live in flat CSR arrays (zero nested `Vec<Vec<_>>`, Rules 11 & 95).
pub struct LazyModuleGraph<A: Allocator> {
    storage: A,
    /// A filtered edge or ambiguous item ID invalidates negative reachability.
    complete: bool,
    modules: cap::Vec<ModuleSpec>,
    items: cap::Vec<ItemSpec>,
    mod_edges: Adjacency<(usize, EdgeKind), A>,
    /// Sorted by crate ID so sparse IDs never determine allocation size.
    crate_mods: cap::Vec<(CrateId, usize)>,
    item_fwd: Adjacency<usize, A>,
    #[cfg(test)]
    item_rev: Adjacency<usize, A>,
    mod_items: Adjacency<usize, A>,
}

impl<A: Allocator> Drop for LazyModuleGraph<A> {
    fn drop(&mut self) {
        replace_linear(&mut self.modules, cap::Vec::new()).drop_with_fn(&self.storage, drop);
        replace_linear(&mut self.items, cap::Vec::new()).drop_with_fn(&self.storage, drop);
        replace_linear(&mut self.crate_mods, cap::Vec::new()).drop_with_fn(&self.storage, drop);
    }
}

/// Output of [`LazyModuleGraph::solve`], allocated in the caller's scratch [`Arena`].
pub struct DemandPlan<'f> {
    /// Indexed by `module_id.0`: `true` iff module is in the pulled demand frontier.
    #[cfg(test)]
    pub pulled_modules: &'f [bool],
    /// Indexed by `item_id.0`: `true` iff item is reachable from entry + soundness roots.
    #[cfg(test)]
    pub pulled_items: &'f [bool],
    /// Sorted, deduplicated `Name`s of pulled module files.
    #[cfg(test)]
    pub pulled_module_files: &'f [Name],
    /// Sorted, deduplicated `Name`s of skipped non-entry module files.
    pub skipped_module_files: Vec<Name, Alloc<'f>>,
    /// Sorted, deduplicated `Kind::Signature` head `Name`s for pulled items (partition-invariant!).
    #[cfg(test)]
    pub pulled_head_names: &'f [Name],
    /// Exact Rule-23 causal counters.
    pub counts: LazyDemandCounts,
}

#[cfg(test)]
fn sorted_names<'f>(arena: Arena<'f>, names: impl Iterator<Item = Name>) -> Result<&'f [Name], AllocFailure> {
    with alloc = arena.alloc() {
        let mut sorted = guarded(cap::Vec::new(), arena.alloc());
        sorted.try_extend_from_iter(names)?;
        sorted.sort_unstable();
        sorted.dedup();
        let slice = arena.try_put_slice(sorted.as_slice())?;
        Ok(slice)
    }
}

enum ReachabilityError {
    Incomplete,
    Allocation(AllocFailure),
}

impl From<AllocFailure> for ReachabilityError {
    fn from(cause: AllocFailure) -> Self {
        Self::Allocation(cause)
    }
}

impl<A: Allocator + Copy> LazyModuleGraph<A> {
    /// Builds a flat CSR graph with sorted lookups for sparse crate and item IDs.
    pub fn build(
        modules_in: &[ModuleSpec],
        items_in: &[ItemSpec],
        mod_edges_in: &[ModuleEdge],
        item_edges_in: &[ItemEdge],
        alloc: A,
    ) -> Result<LazyModuleGraph<A>, AllocFailure> {
        let storage = alloc;
        let erased = Erased::new(storage);
        with alloc = erased.handle() {
            let mod_count = modules_in.len();
            let item_count = items_in.len();

            let modules = guarded(cap::Vec::try_from_slice(modules_in)?, erased.handle());
            let items = guarded(cap::Vec::try_from_slice(items_in)?, erased.handle());

            let mod_edges = Adjacency::new(
                mod_count,
                mod_edges_in.iter().filter_map(|edge| {
                    let from = usize::try_from(edge.from.0).ok()?;
                    let to = usize::try_from(edge.to.0).ok()?;
                    (to < mod_count).then_some((from, (to, edge.kind)))
                }),
                (0, EdgeKind::SubmoduleDecl),
                storage,
            )?;

            let mut crate_mods = guarded(cap::Vec::try_with_capacity(mod_count)?, erased.handle());
            for (idx, m) in modules.iter().enumerate() {
                crate_mods.push((m.crate_id, idx));
            }
            crate_mods.sort_unstable();

            let mut item_id_map = guarded(cap::Vec::try_with_capacity(item_count)?, erased.handle());
            for (idx, item) in items.iter().enumerate() {
                item_id_map.push((item.item_id, idx));
            }
            item_id_map.sort_unstable();
            let lookup_item = |id: ItemId| -> Option<usize> {
                let pos = item_id_map.partition_point(|&(key, _)| key < id);
                let &(key, slot) = item_id_map.get(pos)?;
                (key == id).then_some(slot)
            };
            let dependencies = item_edges_in.iter().filter_map(|edge| {
                Some((lookup_item(edge.from)?, lookup_item(edge.to)?))
            });
            #[cfg(test)]
            let item_rev = Adjacency::new(
                item_count,
                dependencies.clone().map(|(from, to)| (to, from)),
                0,
                storage,
            )?;
            let item_fwd = Adjacency::new(item_count, dependencies, 0, storage)?;
            let mod_items = Adjacency::new(
                mod_count,
                items.iter().enumerate().filter_map(|(idx, item)| {
                    Some((usize::try_from(item.module_id.0).ok()?, idx))
                }),
                0,
                storage,
            )?;

            // CSR construction omits unresolved endpoints. Only prune when every
            // input row survived and each item ID names exactly one slot.
            let complete = mod_edges.values.len() == mod_edges_in.len()
                && mod_items.values.len() == item_count
                && item_fwd.values.len() == item_edges_in.len()
                && item_id_map.iter().zip(item_id_map.iter().skip(1)).all(|(a, b)| a.0 != b.0);
            Ok(LazyModuleGraph {
                storage,
                complete,
                modules: LinearGuard::dismiss(modules),
                items: LinearGuard::dismiss(items),
                mod_edges,
                crate_mods: LinearGuard::dismiss(crate_mods),
                item_fwd,
                #[cfg(test)]
                item_rev,
                mod_items,
            })
        }
    }

    /// Solves the minimal transitive demand frontier under `demand`. If reachability
    /// is incomplete, keep all modules. Allocation failures are returned to the caller.
    pub fn solve<'f>(
        &self,
        demand: DemandMode,
        frame: &'f impl Provide<'f, Arena<'f>>,
    ) -> Result<DemandPlan<'f>, AllocFailure> {
        self.solve_in(demand, frame.provide())
    }

    fn solve_in<'f>(&self, demand: DemandMode, arena: Arena<'f>) -> Result<DemandPlan<'f>, AllocFailure> {
        match demand {
            DemandMode::AllWorkspace => {
                Ok(DemandPlan {
                    #[cfg(test)]
                    pulled_modules: arena.try_put_iter(self.modules.iter().map(|_| true))?,
                    #[cfg(test)]
                    pulled_items: arena.try_put_iter(self.items.iter().map(|_| true))?,
                    #[cfg(test)]
                    pulled_module_files: sorted_names(arena, self.modules.iter().map(|m| m.file_name))?,
                    skipped_module_files: Vec::new_in(arena.alloc()),
                    #[cfg(test)]
                    pulled_head_names: sorted_names(arena, self.items.iter().filter_map(|item| item.head_name))?,
                    counts: LazyDemandCounts {
                        lazy_modules_pulled: u32::try_from(self.modules.len()).unwrap_or(u32::MAX),
                        lazy_modules_skipped: 0,
                        lazy_heads_skipped: 0,
                        fail_closed_globs: 0,
                        fail_closed_macros: 0,
                    },
                })
            }
            DemandMode::ReachableFromEntry => match self.solve_reachable(arena) {
                Ok(plan) => Ok(plan),
                Err(ReachabilityError::Incomplete) => self.solve_in(DemandMode::AllWorkspace, arena),
                Err(ReachabilityError::Allocation(cause)) => Err(cause),
            },
        }
    }

    fn solve_reachable<'f>(&self, arena: Arena<'f>) -> Result<DemandPlan<'f>, ReachabilityError> {
        if !self.complete {
            return Err(ReachabilityError::Incomplete);
        }
        let storage = arena.alloc();
        with alloc = storage {
            let mod_count = self.modules.len();
            let item_count = self.items.len();

            let mut pulled_modules = guarded(cap::Vec::try_from_elem(false, mod_count)?, storage);
            let mut pulled_items = guarded(cap::Vec::try_from_elem(false, item_count)?, storage);
            let mut glob_expanded = guarded(cap::Vec::try_from_elem(false, mod_count)?, storage);
            // A sparse frontier only needs space for slots it actually visits.
            let mut mod_queue = guarded(cap::Vec::new(), storage);
            let mut glob_queue = guarded(cap::Vec::new(), storage);
            let mut item_queue = guarded(cap::Vec::new(), storage);
            let mut fail_closed_globs = 0u32;
            let mut fail_closed_macros = 0u32;

            // Each queue admits a slot only on its first visit, even in cyclic graphs.
            let mut crate_expanded = guarded(cap::Vec::try_from_elem(false, mod_count)?, storage);
            for (idx, m) in self.modules.iter().enumerate() {
                if m.is_entry_file || m.has_soundness_root || m.has_foreign_implicit_impl {
                    enqueue_once(idx, &mut pulled_modules, &mut mod_queue)?;
                }
            }
            for (idx, item) in self.items.iter().enumerate() {
                if item.is_entry_root || item.is_soundness_root {
                    enqueue_once(idx, &mut pulled_items, &mut item_queue)?;
                    let Ok(m) = usize::try_from(item.module_id.0) else { return Err(ReachabilityError::Incomplete) };
                    enqueue_once(m, &mut pulled_modules, &mut mod_queue)?;
                }
            }

            if mod_queue.is_empty() && item_queue.is_empty() {
                return Err(ReachabilityError::Incomplete);
            }

            // Interleaved fixed-point BFS over item edges, module edges, and fail-closed globs.
            let mut mod_head = 0usize;
            let mut glob_head = 0usize;
            let mut item_head = 0usize;
            while item_head < item_queue.len() || mod_head < mod_queue.len() || glob_head < glob_queue.len() {
                while let Some(&u) = item_queue.get(item_head) {
                    item_head = item_head.saturating_add(1);
                    let item = self.items.get(u).ok_or(ReachabilityError::Incomplete)?;
                    let Ok(m) = usize::try_from(item.module_id.0) else { return Err(ReachabilityError::Incomplete) };
                    enqueue_once(m, &mut pulled_modules, &mut mod_queue)?;
                    if item.fail_closed_mod && enqueue_once(m, &mut glob_expanded, &mut glob_queue)? {
                        fail_closed_macros = fail_closed_macros.saturating_add(1);
                    }
                    for &v in self.item_fwd.row(u) {
                        enqueue_once(v, &mut pulled_items, &mut item_queue)?;
                    }
                }

                while let Some(&m) = mod_queue.get(mod_head) {
                    mod_head = mod_head.saturating_add(1);
                    let spec = self.modules.get(m).ok_or(ReachabilityError::Incomplete)?;
                    match spec.fail_closed {
                        FailClosedScope::None => {}
                        FailClosedScope::Module => {
                            if enqueue_once(m, &mut glob_expanded, &mut glob_queue)? {
                                fail_closed_macros = fail_closed_macros.saturating_add(1);
                            }
                        }
                        FailClosedScope::Crate => {
                            fail_closed_macros = fail_closed_macros.saturating_add(1);
                            let lo = self.crate_mods.partition_point(|&(id, _)| id < spec.crate_id);
                            let expanded = crate_expanded.get_mut(lo).ok_or(ReachabilityError::Incomplete)?;
                            if !*expanded {
                                *expanded = true;
                                for &(id, cm) in self.crate_mods.iter().skip(lo) {
                                    if id != spec.crate_id {
                                        break;
                                    }
                                    enqueue_once(cm, &mut pulled_modules, &mut mod_queue)?;
                                    enqueue_once(cm, &mut glob_expanded, &mut glob_queue)?;
                                }
                            }
                        }
                    }
                    for &(target, kind) in self.mod_edges.row(m) {
                        match kind {
                            EdgeKind::SubmoduleDecl => continue,
                            EdgeKind::ExplicitUse | EdgeKind::ExternCrate => {}
                            EdgeKind::GlobImport => {
                                fail_closed_globs = fail_closed_globs.saturating_add(1);
                                enqueue_once(target, &mut glob_expanded, &mut glob_queue)?;
                            }
                            EdgeKind::MacroCall => {
                                fail_closed_macros = fail_closed_macros.saturating_add(1);
                                enqueue_once(target, &mut glob_expanded, &mut glob_queue)?;
                            }
                        }
                        enqueue_once(target, &mut pulled_modules, &mut mod_queue)?;
                    }
                }

                while let Some(&m) = glob_queue.get(glob_head) {
                    glob_head = glob_head.saturating_add(1);
                    for &it in self.mod_items.row(m) {
                        enqueue_once(it, &mut pulled_items, &mut item_queue)?;
                    }
                    for &(target, _) in self.mod_edges.row(m) {
                        enqueue_once(target, &mut pulled_modules, &mut mod_queue)?;
                        enqueue_once(target, &mut glob_expanded, &mut glob_queue)?;
                    }
                }
            }

            // 3. Summarize pulled vs skipped modules, heads, and exact Rule-23 counters.
            let mut lazy_modules_pulled = 0u32;
            let mut lazy_modules_skipped = 0u32;
            let mut lazy_heads_skipped = 0u32;
            let mut skipped_module_files = Vec::new_in(arena.alloc());
            for (m, &pulled) in self.modules.iter().zip(pulled_modules.iter()) {
                if pulled {
                    lazy_modules_pulled = lazy_modules_pulled.saturating_add(1);
                } else {
                    lazy_modules_skipped = lazy_modules_skipped.saturating_add(1);
                    lazy_heads_skipped = lazy_heads_skipped.saturating_add(m.head_count);
                    skipped_module_files.try_push(m.file_name).map_err(|r| r.why)?;
                }
            }
            skipped_module_files.sort_unstable();
            skipped_module_files.dedup();

            #[cfg(test)]
            let pulled_module_files = sorted_names(arena, self.modules.iter()
                .zip(pulled_modules.iter())
                .filter_map(|(m, &pulled)| pulled.then_some(m.file_name)))?;
            #[cfg(test)]
            let pulled_head_names = sorted_names(arena, self.items.iter()
                .zip(pulled_items.iter())
                .filter_map(|(item, &pulled)| pulled.then_some(item.head_name).flatten()))?;
            #[cfg(test)]
            let pulled_modules = arena.try_put_slice(pulled_modules.as_slice())?;
            #[cfg(test)]
            let pulled_items = arena.try_put_slice(pulled_items.as_slice())?;

            Ok(DemandPlan {
                #[cfg(test)]
                pulled_modules,
                #[cfg(test)]
                pulled_items,
                #[cfg(test)]
                pulled_module_files,
                skipped_module_files,
                #[cfg(test)]
                pulled_head_names,
                counts: LazyDemandCounts {
                    lazy_modules_pulled,
                    lazy_modules_skipped,
                    lazy_heads_skipped,
                    fail_closed_globs,
                    fail_closed_macros,
                },
            })
        }
    }

    /// Computes the exact reverse dependency cone `Cone_G(Δ)` for edited items in
    /// `O(|Cone_G(Δ)|)` time — strictly independent of `|C|` and `|F|`.
    #[cfg(test)]
    pub fn incremental_cone<'f>(
        &self,
        edited: &[ItemId],
        frame: &'f impl Provide<'f, Arena<'f>>,
    ) -> Result<&'f [ItemId], AllocFailure> {
        let arena = frame.provide();
        with alloc = arena.alloc() {
            let item_count = self.items.len();
            if !self.complete {
                // Even a conservative cone is a sorted set of item IDs.
                let mut all = guarded(cap::Vec::try_with_capacity(item_count)?, arena.alloc());
                for item in self.items.iter() {
                    all.push(item.item_id);
                }
                all.sort_unstable();
                all.dedup();
                let slice = arena.try_put_slice(all.as_slice())?;
                return Ok(slice);
            }
            let mut id_to_slot = guarded(cap::Vec::<(u32, usize)>::try_with_capacity(item_count)?, arena.alloc());
            for (slot, item) in self.items.iter().enumerate() {
                id_to_slot.push((item.item_id.0, slot));
            }
            id_to_slot.sort_unstable_by_key(|&(id, _)| id);

            let mut visited: BTreeSet<usize, Alloc<'f>> = BTreeSet::new_in(arena.alloc());
            let mut queue = guarded(cap::Vec::<usize>::try_with_capacity(edited.len())?, arena.alloc());
            let mut out = guarded(cap::Vec::try_with_capacity(edited.len())?, arena.alloc());

            for &id in edited.iter() {
                if let Ok(pos) = id_to_slot.binary_search_by_key(&id.0, |&(k, _)| k) {
                    if let Some(&(_, slot)) = id_to_slot.get(pos) {
                        if visited.try_insert(slot).map_err(|r| r.why)? {
                            queue.try_push(slot).map_err(|r| r.why)?;
                            out.try_push(id).map_err(|r| r.why)?;
                        }
                    }
                }
            }
            let mut head = 0usize;
            while let Some(&u) = queue.get(head) {
                head = head.saturating_add(1);
                for &dep_slot in self.item_rev.row(u) {
                    if let Some(item) = self.items.get(dep_slot) {
                        if visited.try_insert(dep_slot).map_err(|r| r.why)? {
                            queue.try_push(dep_slot).map_err(|r| r.why)?;
                            out.try_push(item.item_id).map_err(|r| r.why)?;
                        }
                    }
                }
            }
            out.sort_unstable();
            let slice = arena.try_put_slice(out.as_slice())?;
            Ok(slice)
        }
    }
}

/// Filters a `Planned` task slice under [`DemandPlan`], removing ONLY `Kind::Signature` tasks
/// whose `file` is in `plan.skipped_module_files` while keeping every retained task's
/// `(name, phase, source, file)` — and therefore its store key — **100% byte-for-byte identical**
/// (Rule 21).
#[cfg(test)]
pub fn filter_planned_by_demand<'f>(
    plan: &DemandPlan<'_>,
    planned: &[Planned],
    frame: &'f impl Provide<'f, Arena<'f>>,
) -> Result<(&'f [Planned], u32), AllocFailure> {
    let arena = frame.provide();
    let buffer = with alloc = arena.alloc() { cap::Vec::try_with_capacity(planned.len())? };
    let mut kept = guarded(buffer, arena.alloc());
    let mut skipped_heads = 0u32;
    for &task in planned.iter() {
        if task.name.kind == Kind::Signature
            && plan.skipped_module_files.binary_search(&task.file).is_ok()
        {
            skipped_heads = skipped_heads.saturating_add(1);
            continue;
        }
        with alloc = arena.alloc() { kept.push(task); }
    }
    let slice = arena.try_put_slice(kept.as_slice())?;
    Ok((slice, skipped_heads))
}

// ================================================================================================
// Part 1b: Pure Sans-IO Source-Level Outlined Module Analyzer (`analyze_outlined_modules`)
// ================================================================================================

/// One outlined checkout file handed into [`analyze_outlined_modules`].
pub struct OutlinedModuleInput<'a> {
    pub file_name: Name,
    pub path: &'a str,
    pub crate_id: CrateId,
    pub crate_name: &'a str,
    /// Additional Rust dependency alias names referencing this crate (e.g. `bstd` for `blaze-std`,
    /// from `CrateList::deps_named`).
    pub crate_aliases: &'a [&'a str],
    pub is_entry_file: bool,
    pub is_crate_root: bool,
    pub view: FileItemsView<'a>,
    /// Direct child `FileItems` `Name`s listed by this file's outline (`Locate::File`).
    pub child_files: &'a [Name],
    /// Count of `Kind::Signature` parts emitted by this file's outline.
    pub sig_count: u32,
}

/// Pure `#![blaze::sans_io]` source-level Zig-style demand pull over outlined checkout files,
/// unified directly over [`LazyModuleGraph::build`] + [`LazyModuleGraph::solve`] (Rule 30, 102).
///
/// `load_text(file_idx)` is called **lazily ONLY** for:
/// 1. Files pulled into the demand frontier, OR
/// 2. Unpulled files whose `FileItemsView` header reports a non-`Doc`/non-`Cfg` attribute or an
///    `ItemKind::Impl` (to verify soundness roots / custom attributes / foreign-type trait impls
///    without ever scanning function bodies!).
pub fn analyze_outlined_modules<'a, 'f, F>(
    files: &[OutlinedModuleInput<'a>],
    entry_items: &[&str],
    demand: DemandMode,
    load_text: F,
    frame: &'f impl Provide<'f, Arena<'f>>,
) -> Option<DemandPlan<'f>>
where
    F: FnMut(usize) -> Option<&'a str>,
{
    let arena = frame.provide();
    with alloc = arena.alloc() {
        analyze_in(files, entry_items, demand, load_text, arena)
    }
}

fn analyze_in<'a, 'f, F>(
    files: &[OutlinedModuleInput<'a>],
    entry_items: &[&str],
    demand: DemandMode,
    mut load_text: F,
    arena: Arena<'f>,
) -> Option<DemandPlan<'f>>
using alloc: Alloc<'_>
where
    F: FnMut(usize) -> Option<&'a str>,
{
    let n = files.len();
    if u32::try_from(n).is_err() {
        return None;
    }
    if n == 0 {
        let Ok(empty) = LazyModuleGraph::build(&[], &[], &[], &[], arena.alloc()) else { return None };
        let Ok(plan) = empty.solve_in(demand, arena) else { return None };
        return Some(plan);
    }

    if demand == DemandMode::AllWorkspace {
        let mut specs = scratch(arena, n)?;
        for f in files.iter() {
            specs.push(ModuleSpec {
                crate_id: f.crate_id,
                file_name: f.file_name,
                is_entry_file: f.is_entry_file,
                has_soundness_root: false,
                has_foreign_implicit_impl: false,
                fail_closed: FailClosedScope::None,
                head_count: f.sig_count,
            });
        }
        let Ok(graph) = LazyModuleGraph::build(specs.as_slice(), &[], &[], &[], arena.alloc()) else { return None };
        let Ok(plan) = graph.solve_in(DemandMode::AllWorkspace, arena) else { return None };
        return Some(plan);
    }

    let mut root_count = 0usize;
    let mut root_names = 0usize;
    let mut child_count = 0usize;
    for file in files {
        child_count = child_count.checked_add(file.child_files.len())?;
        if file.is_crate_root {
            root_count = root_count.checked_add(1)?;
            root_names = root_names.checked_add(1)?.checked_add(file.crate_aliases.len())?;
        }
    }

    // Index files by `Name`, crate roots by crate id/name, and module stems.
    let mut by_file_name = scratch(arena, n)?;
    let mut crate_roots_by_name = scratch(arena, root_names)?;
    let mut crate_root_by_id = scratch(arena, root_count)?;
    let mut mod_by_stem = scratch(arena, n)?;

    for (idx, f) in files.iter().enumerate() {
        by_file_name.push((f.file_name, idx));
        if f.is_crate_root {
            crate_root_by_id.push((f.crate_id.0, idx));
            if !f.crate_name.is_empty() {
                crate_roots_by_name.push((f.crate_name, idx));
            }
            for &alias in f.crate_aliases.iter() {
                if !alias.is_empty() {
                    crate_roots_by_name.push((alias, idx));
                }
            }
        }
        if let Some(stem) = module_stem_from_path(f.path) {
            mod_by_stem.push((stem, idx));
        }
    }
    by_file_name.sort_unstable();
    // Pruning is keyed by file name. Two slots for one name could put it in
    // both the pulled and skipped sets, so decline pruning on ambiguity.
    if by_file_name.iter().zip(by_file_name.iter().skip(1)).any(|(a, b)| a.0 == b.0) {
        return None;
    }
    crate_roots_by_name.sort_unstable();
    crate_roots_by_name.dedup();
    crate_root_by_id.sort_unstable();
    crate_root_by_id.dedup();
    mod_by_stem.sort_unstable();
    mod_by_stem.dedup();

    // Cached lazy text loader.
    let mut texts = scratch(arena, n)?;
    texts.resize(n, None::<&'a str>);
    let mut ensure_text = |idx: usize| -> Option<&'a str> {
        let slot = texts.get_mut(idx)?;
        if slot.is_none() {
            *slot = load_text(idx);
        }
        *slot
    };

    let mut specs = scratch(arena, n)?;
    if u32::try_from(child_count).is_err() {
        return None;
    }
    let mut mod_edges = scratch(arena, child_count)?;
    let mut pulled = scratch(arena, n)?;
    pulled.resize(n, false);
    let mut glob_expanded = scratch(arena, n)?;
    glob_expanded.resize(n, false);
    let mut queue = scratch(arena, n)?;
    let mut glob_queue = scratch(arena, n)?;
    let mut entry_seeded = false;

    // Step 1: O(item headers) scan — seed entry files, soundness roots, `#[macro_export]`,
    // item `MacroCall`, body-nested items (`body_holds_items: true`), custom/proc-macro outer
    // attributes, and blanket/foreign-type trait `impl`s WITHOUT scanning plain unpulled bodies.
    for (idx, f) in files.iter().enumerate() {
        let mut has_soundness_root = false;
        let mut has_foreign_implicit_impl = false;
        if f.is_entry_file {
            entry_seeded = true;
        }

        // Record structural `SubmoduleDecl` edges for every child file.
        for &child_name in f.child_files.iter() {
            let Ok(pos) = by_file_name.binary_search_by_key(&child_name, |&(nm, _)| nm) else {
                // An absent child makes even a fully traversed CSR incomplete.
                return None;
            };
            push_module_edge(idx, by_file_name.get(pos)?.1, EdgeKind::SubmoduleDecl, &mut mod_edges)?;
        }

        let mut needs_attr_check = false;
        let mut has_impl = false;
        // Top-level nominal types ONLY (`Struct`/`Enum`/`Union`, `item.parent.is_none()`):
        // excludes `TypeAlias` and nested types so `type U = u32; impl T for U` or nested collisions
        // never suppress eager pulling.
        let mut local_types: BTreeSet<&'a str, Alloc<'f>> = BTreeSet::new_in(arena.alloc());

        for entry in f.view.items() {
            let item = entry.item;
            match item.detail {
                ItemDetail::Struct | ItemDetail::Enum | ItemDetail::Union
                    if item.parent.is_none() =>
                {
                    let unraw = strip_raw_prefix(entry.name);
                    if !unraw.is_empty() {
                        if local_types.try_insert(unraw).is_err() {
                            return None;
                        }
                    }
                }
                ItemDetail::Impl => {
                    has_impl = true;
                }
                ItemDetail::Fn { body_holds_items: true }
                | ItemDetail::Const { body_holds_items: true }
                | ItemDetail::Static { body_holds_items: true }
                | ItemDetail::MacroRules { exported: true }
                | ItemDetail::Error
                | ItemDetail::Unhandled { .. }
                | ItemDetail::MacroCall { .. } => {
                    // Keep possible hoisted symbols and impls, including items the
                    // outline could not classify (for example, global assembly).
                    has_soundness_root = true;
                }
                ItemDetail::Const { body_holds_items: false } if item.name.is_none() => {
                    has_soundness_root = true;
                }
                ItemDetail::Struct | ItemDetail::Enum | ItemDetail::Union
                | ItemDetail::Trait | ItemDetail::TraitAlias | ItemDetail::TypeAlias
                | ItemDetail::Fn { body_holds_items: false }
                | ItemDetail::Const { body_holds_items: false }
                | ItemDetail::Static { body_holds_items: false }
                | ItemDetail::MacroRules { exported: false }
                | ItemDetail::Mod { .. } | ItemDetail::Use { .. }
                | ItemDetail::ExternCrate { .. } | ItemDetail::ExternBlock { .. }
                | ItemDetail::MacroDef | ItemDetail::Variant { .. } | ItemDetail::Field { .. } => {}
            }
            if !has_soundness_root {
                for attr in f.view.attrs(&item) {
                    if !attr.inner {
                        match attr.kind {
                            AttrKind::MacroExport => {
                                has_soundness_root = true;
                                break;
                            }
                            AttrKind::Doc | AttrKind::Cfg => {}
                            AttrKind::CfgAttr | AttrKind::Path { .. } | AttrKind::Other => {
                                needs_attr_check = true;
                            }
                        }
                    }
                }
            }
        }

        if !f.is_entry_file && !has_soundness_root && (needs_attr_check || has_impl) {
            let Some(text) = ensure_text(idx) else {
                return None;
            };
            for entry in f.view.items() {
                let item = entry.item;
                if needs_attr_check {
                    for attr in f.view.attrs(&item) {
                        if !attr.inner && !matches!(attr.kind, AttrKind::Doc | AttrKind::Cfg)
                            && try_attr_requires_eager_pull(item.checked_in_file(attr.range)?.get(text)?, arena)?
                        {
                            has_soundness_root = true;
                            break;
                        }
                    }
                }
                if !has_soundness_root && !has_foreign_implicit_impl && item.kind() == ItemKind::Impl
                {
                    let sig = item.checked_in_file(item.signature)?.get(text)?;
                    if impl_header_needs_eager_pull(sig, &local_types, arena)? {
                        has_foreign_implicit_impl = true;
                    }
                }
                if has_soundness_root || has_foreign_implicit_impl {
                    break;
                }
            }
        }

        specs.push(ModuleSpec {
            crate_id: f.crate_id,
            file_name: f.file_name,
            is_entry_file: f.is_entry_file,
            has_soundness_root,
            has_foreign_implicit_impl,
            fail_closed: FailClosedScope::None,
            head_count: f.sig_count,
        });

        if f.is_entry_file || has_soundness_root || has_foreign_implicit_impl {
            enqueue_module(idx, &mut pulled, &mut queue)?;
        }
    }

    if !entry_seeded {
        return None;
    }

    // Demand-frontier discovery over ONLY pulled files (building exact `ModuleEdge`s fed into
    // `LazyModuleGraph::build` + `LazyModuleGraph::solve`!).
    let mut mentioned_idents: BTreeSet<&str, Alloc<'f>> = BTreeSet::new_in(arena.alloc());
    for &entry_item in entry_items.iter() {
        if !entry_item.is_empty() {
            if mentioned_idents.try_insert(entry_item).is_err() {
                return None;
            }
        }
    }
    // A deferred alias/inline-module chain contributes segments but no file edge.
    let mut reexports = scratch(arena, root_count)?;
    // `(owner_idx, mod_ident, child_file_idx)`
    let mut declared_children = scratch(arena, child_count)?;
    let mut ident_scratch = scratch::<&'a str>(arena, 0)?;
    let mut macro_call_scratch = scratch::<&'a str>(arena, 0)?;

    let mut q_head = 0usize;
    let mut g_head = 0usize;
    let mut child_scan_len = 0usize;
    let mut reexport_scan_len = 0usize;
    let mut mentions_dirty = true;

    while q_head < queue.len() || g_head < glob_queue.len() || mentions_dirty {
        while q_head < queue.len() {
            let idx = *queue.get(q_head)?;
            q_head = q_head.checked_add(1)?;
            let f = files.get(idx)?;
            let Some(text) = ensure_text(idx) else {
                return None;
            };

            // Pass A: collect ALL `mod child;` declarations (and `#[macro_use] mod`), plus ALL
            // `extern crate foo as bar;` aliases BEFORE inspecting any `use` item (so `pub use
            // m02::f;` preceding `pub mod m02;` always resolves cleanly!).
            let mut matched_children = scratch(arena, f.child_files.len())?;
            matched_children.resize(f.child_files.len(), false);
            let Ok(mut local_mod_map) = Vec::try_with_capacity_in(f.child_files.len(), alloc) else { return None };
            let mut local_crate_aliases = Vec::<(&'a str, usize), _>::new_in(alloc);

            for entry in f.view.items() {
                let item = entry.item;
                match item.detail {
                    ItemDetail::Mod { inline: false, path: path_attr } => {
                        let mod_name = strip_raw_prefix(entry.name);
                        let explicit_path = match path_attr {
                            Some(r) => {
                                let literal = item.checked_in_file(r)?.get(text)?;
                                Some(strip_string_literal_quotes(literal)?)
                            }
                            None => None,
                        };
                        let mut is_macro_use = false;
                        for attr in f.view.attrs(&item) {
                            if !attr.inner && !matches!(attr.kind, AttrKind::Doc | AttrKind::Cfg)
                                && attr_is_macro_use(item.checked_in_file(attr.range)?.get(text)?, arena)?
                            {
                                is_macro_use = true;
                                break;
                            }
                        }
                        let mut matched_any = false;
                        for (ci, &child_name) in f.child_files.iter().enumerate() {
                            let Ok(pos) = by_file_name.binary_search_by_key(&child_name, |&(nm, _)| nm)
                            else {
                                continue;
                            };
                            let child_idx = by_file_name.get(pos)?.1;
                            let child_path = files.get(child_idx)?.path;
                            let is_match = if let Some(exp) = explicit_path {
                                child_path.ends_with(exp)
                            } else {
                                path_matches_mod_ident(child_path, mod_name)
                            };
                            if is_match {
                                *matched_children.get_mut(ci)? = true;
                                matched_any = true;
                                if !mod_name.is_empty() {
                                    if local_mod_map.try_push((mod_name, child_idx)).is_err() {
                                        return None;
                                    }
                                }
                                if is_macro_use {
                                    push_module_edge(idx, child_idx, EdgeKind::MacroCall, &mut mod_edges)?;
                                    enqueue_module(child_idx, &mut pulled, &mut queue)?;
                                    enqueue_module(child_idx, &mut glob_expanded, &mut glob_queue)?;
                                }
                            }
                        }
                        if !matched_any && !mod_name.is_empty() {
                            let candidates = range_in_sorted_by_key(mod_by_stem.as_slice(), mod_name);
                            for &(_, cand) in candidates {
                                if files.get(cand)?.crate_id == f.crate_id {
                                    if local_mod_map.try_push((mod_name, cand)).is_err() {
                                        return None;
                                    }
                                    if is_macro_use {
                                        push_module_edge(idx, cand, EdgeKind::MacroCall, &mut mod_edges)?;
                                        enqueue_module(cand, &mut pulled, &mut queue)?;
                                        enqueue_module(cand, &mut glob_expanded, &mut glob_queue)?;
                                    }
                                }
                            }
                        }
                    }
                    ItemDetail::ExternCrate { rename } => {
                        let ext_name = strip_raw_prefix(entry.name);
                        let alias_name = match rename {
                            Rename::To(r) => Some(strip_raw_prefix(item.checked_in_file(r)?.get(text)?)),
                            Rename::Same | Rename::Underscore => None,
                        };
                        let roots = range_in_sorted_by_key(crate_roots_by_name.as_slice(), ext_name);
                        if let Some(alias) = alias_name.filter(|name| !name.is_empty()) {
                            if local_crate_aliases.try_reserve(roots.len()).is_err() {
                                return None;
                            }
                            local_crate_aliases.extend(roots.iter().map(|&(_, root_idx)| (alias, root_idx)));
                        }
                        for &(_, root_idx) in roots {
                            push_module_edge(idx, root_idx, EdgeKind::ExternCrate, &mut mod_edges)?;
                            enqueue_module(root_idx, &mut pulled, &mut queue)?;
                        }
                    }
                    ItemDetail::Mod { inline: true, .. }
                    | ItemDetail::Fn { .. } | ItemDetail::Struct | ItemDetail::Enum
                    | ItemDetail::Union | ItemDetail::Trait | ItemDetail::TraitAlias
                    | ItemDetail::Impl | ItemDetail::Const { .. } | ItemDetail::Static { .. }
                    | ItemDetail::TypeAlias | ItemDetail::Use { .. } | ItemDetail::ExternBlock { .. }
                    | ItemDetail::MacroRules { .. } | ItemDetail::MacroDef | ItemDetail::MacroCall { .. }
                    | ItemDetail::Variant { .. } | ItemDetail::Field { .. }
                    | ItemDetail::Error | ItemDetail::Unhandled { .. } => {}
                }
            }

            // Publish this file's complete batch, including stem matches and repeated declarations.
            if declared_children.try_reserve(local_mod_map.len()).is_err() {
                return None;
            }
            declared_children.extend_from_iter(local_mod_map.iter().map(|&(name, child)| (idx, name, child)));
            // Keep source order among duplicate bindings, including ambiguous aliases.
            if local_mod_map.try_sort_stable_by(|a, b| a.0.cmp(b.0), alloc).is_err()
                || local_crate_aliases.try_sort_stable_by(|a, b| a.0.cmp(b.0), alloc).is_err()
            {
                return None;
            }

            // Pass B: inspect `use` statements, macro calls, and item bodies/signatures.
            for entry in f.view.items() {
                let item = entry.item;
                if matches!(item.detail, ItemDetail::Use { .. }) {
                    let use_slice = item.range.get(text)?;
                    let is_reexport = !matches!(
                        item.visibility,
                        WrittenVis::Private | WrittenVis::SelfOnly
                    );
                    let mut use_paths = scratch::<UsePathRef<'a, '_>>(arena, 0)?;
                    // The segments borrow source text, which can expire before the plan's arena.
                    parse_use_paths(use_slice, &mut use_paths, Arena::of(arena.bump()))?;
                    for path_ref in use_paths.iter() {
                        if path_ref.is_glob {
                            // Always record all segments in `mentioned_idents` (so enum globs like
                            // `use dep_lib::m02::Color::*;` always pull `m02`!).
                            for &seg in path_ref.segments.iter() {
                                let Ok(inserted) = mentioned_idents.try_insert(seg) else { return None };
                                mentions_dirty |= inserted;
                            }
                            let glob_ctx = GlobResolveCtx {
                                origin_idx: idx,
                                origin_crate: f.crate_id,
                                files,
                                local_mod_map: local_mod_map.as_slice(),
                                local_crate_aliases: local_crate_aliases.as_slice(),
                                crate_roots_by_name: crate_roots_by_name.as_slice(),
                                crate_root_by_id: crate_root_by_id.as_slice(),
                                mod_by_stem: mod_by_stem.as_slice(),
                            };
                            let resolved = pull_glob_targets(
                                path_ref,
                                &glob_ctx,
                                &mut pulled,
                                &mut glob_expanded,
                                &mut queue,
                                &mut glob_queue,
                                &mut mod_edges,
                            )?;
                            if !resolved {
                                // Fail-closed on the owning crate root for unresolved globs
                                // (`use crate::*;`, `use super::*;`, aliased module globs).
                                let spec = specs.get_mut(idx)?;
                                spec.fail_closed = spec.fail_closed.widen(FailClosedScope::Crate);
                                enqueue_module(idx, &mut glob_expanded, &mut glob_queue)?;
                                for &(_, root_idx) in
                                    range_in_sorted_by_u32(crate_root_by_id.as_slice(), f.crate_id.0)
                                {
                                    push_module_edge(idx, root_idx, EdgeKind::GlobImport, &mut mod_edges)?;
                                    enqueue_module(root_idx, &mut pulled, &mut queue)?;
                                    enqueue_module(root_idx, &mut glob_expanded, &mut glob_queue)?;
                                }
                            }
                            continue;
                        }
                        if is_reexport && f.is_crate_root {
                            let exported = path_ref.alias.unwrap_or(path_ref.leaf);
                            if !exported.is_empty() {
                                let seg_slice: &[&'a str] = path_ref.segments;
                                let before = reexports.len();
                                if let Some(target_mod) = path_ref.first_non_kw_mod {
                                    let children = range_in_sorted_by_key(local_mod_map.as_slice(), target_mod);
                                    let roots = range_in_sorted_by_key(crate_roots_by_name.as_slice(), target_mod);
                                    let aliases = range_in_sorted_by_key(local_crate_aliases.as_slice(), target_mod);
                                    let count = children.len().checked_add(aliases.len())?.checked_add(roots.len())?;
                                    if reexports.try_reserve(count).is_err() {
                                        return None;
                                    }
                                    for &(_, target) in children.iter().chain(aliases.iter()).chain(roots.iter()) {
                                        reexports.push((idx, exported, Some(target), seg_slice));
                                    }
                                }
                                if reexports.len() == before {
                                    let children = range_in_sorted_by_key(local_mod_map.as_slice(), path_ref.leaf);
                                    if reexports.try_reserve(children.len().max(1)).is_err() {
                                        return None;
                                    }
                                    for &(_, child_idx) in children {
                                        reexports.push((idx, exported, Some(child_idx), seg_slice));
                                    }
                                }
                                if reexports.len() == before {
                                    // Never drop unlinked crate-root re-exports (e.g. inline
                                    // `mod api { pub mod deep; } pub use api::deep::f;` or alias
                                    // chains `pub use m02 as sub; pub use sub::f;`): expand all
                                    // segments on demand whenever `exported` is mentioned!
                                    reexports.push((idx, exported, None, seg_slice));
                                }
                            }
                        } else {
                            for &seg in path_ref.segments.iter() {
                                let Ok(inserted) = mentioned_idents.try_insert(seg) else { return None };
                                mentions_dirty |= inserted;
                                for &(_, root_idx) in range_in_sorted_by_key(local_crate_aliases.as_slice(), seg) {
                                    push_module_edge(idx, root_idx, EdgeKind::ExplicitUse, &mut mod_edges)?;
                                    enqueue_module(root_idx, &mut pulled, &mut queue)?;
                                }
                                for &(_, root_idx) in
                                    range_in_sorted_by_key(crate_roots_by_name.as_slice(), seg)
                                {
                                    push_module_edge(idx, root_idx, EdgeKind::ExplicitUse, &mut mod_edges)?;
                                    enqueue_module(root_idx, &mut pulled, &mut queue)?;
                                }
                                for &(_, child_idx) in range_in_sorted_by_key(local_mod_map.as_slice(), seg) {
                                    push_module_edge(idx, child_idx, EdgeKind::ExplicitUse, &mut mod_edges)?;
                                    enqueue_module(child_idx, &mut pulled, &mut queue)?;
                                }
                            }
                            if let Some(alias) = path_ref.alias {
                                let Ok(inserted) = mentioned_idents.try_insert(alias) else { return None };
                                mentions_dirty |= inserted;
                            }
                        }
                    }
                }

                // Item-position macro call in a pulled file fails closed on the module.
                if item.kind() == ItemKind::MacroCall {
                    let spec = specs.get_mut(idx)?;
                    spec.fail_closed = spec.fail_closed.widen(FailClosedScope::Module);
                    enqueue_module(idx, &mut glob_expanded, &mut glob_queue)?;
                }

                // Scan identifiers & body macro invocations in non-`mod`/non-`use` top-level items.
                let scan_item = !matches!(
                    item.detail,
                    ItemDetail::Mod { inline: false, .. } | ItemDetail::Use { .. }
                );
                let scan_top = scan_item && item.parent.is_none();
                if scan_top {
                    let slice = item.range.get(text)?;
                    ident_scratch.clear();
                    macro_call_scratch.clear();
                    scan_idents_and_macros_in_slice(
                        slice,
                        &mut ident_scratch,
                        &mut macro_call_scratch,
                    )?;
                    for &ident in ident_scratch.iter() {
                        let Ok(inserted) = mentioned_idents.try_insert(ident) else { return None };
                        mentions_dirty |= inserted;
                        for &(_, root_idx) in range_in_sorted_by_key(local_crate_aliases.as_slice(), ident) {
                            push_module_edge(idx, root_idx, EdgeKind::ExplicitUse, &mut mod_edges)?;
                            enqueue_module(root_idx, &mut pulled, &mut queue)?;
                        }
                        for &(_, root_idx) in
                            range_in_sorted_by_key(crate_roots_by_name.as_slice(), ident)
                        {
                            push_module_edge(idx, root_idx, EdgeKind::ExplicitUse, &mut mod_edges)?;
                            enqueue_module(root_idx, &mut pulled, &mut queue)?;
                        }
                    }
                    // Non-builtin macro invocation inside a pulled item (e.g. `include!()`,
                    // `dep_proc::gen!()`, custom declarative macros): fail closed monotonically.
                    for &mac_name in macro_call_scratch.iter() {
                        if !is_builtin_safe_macro(mac_name) {
                            let scope = if mac_name == "include" {
                                FailClosedScope::Crate
                            } else {
                                FailClosedScope::Module
                            };
                            let spec = specs.get_mut(idx)?;
                            spec.fail_closed = spec.fail_closed.widen(scope);
                            enqueue_module(idx, &mut glob_expanded, &mut glob_queue)?;
                            if scope == FailClosedScope::Crate {
                                for &(_, root_idx) in
                                    range_in_sorted_by_u32(crate_root_by_id.as_slice(), f.crate_id.0)
                                {
                                    push_module_edge(idx, root_idx, EdgeKind::MacroCall, &mut mod_edges)?;
                                    enqueue_module(root_idx, &mut pulled, &mut queue)?;
                                    enqueue_module(root_idx, &mut glob_expanded, &mut glob_queue)?;
                                }
                            }
                        }
                    }
                }
            }

            // Fail-closed: any `child_file` listed by the outline not matched to a `mod`
            // declaration is conservatively pulled immediately.
            for (ci, &child_name) in f.child_files.iter().enumerate() {
                if *matched_children.get(ci)? {
                    continue;
                }
                if let Ok(pos) = by_file_name.binary_search_by_key(&child_name, |&(nm, _)| nm) {
                    let child_idx = by_file_name.get(pos)?.1;
                    push_module_edge(idx, child_idx, EdgeKind::ExplicitUse, &mut mod_edges)?;
                    enqueue_module(child_idx, &mut pulled, &mut queue)?;
                }
            }
        }

        // Expand fail-closed modules recursively through BOTH `child_files` AND owned re-exports!
        while g_head < glob_queue.len() {
            let idx = *glob_queue.get(g_head)?;
            g_head = g_head.checked_add(1)?;
            for &child_name in files.get(idx)?.child_files.iter() {
                if let Ok(pos) = by_file_name.binary_search_by_key(&child_name, |&(nm, _)| nm) {
                    let child_idx = by_file_name.get(pos)?.1;
                    push_module_edge(idx, child_idx, EdgeKind::GlobImport, &mut mod_edges)?;
                    enqueue_module(child_idx, &mut pulled, &mut queue)?;
                    enqueue_module(child_idx, &mut glob_expanded, &mut glob_queue)?;
                }
            }
            for &(owner_idx, _, target_idx, segs) in reexports.iter() {
                if owner_idx == idx {
                    if let Some(target_idx) = target_idx {
                        push_module_edge(idx, target_idx, EdgeKind::GlobImport, &mut mod_edges)?;
                        enqueue_module(target_idx, &mut pulled, &mut queue)?;
                        enqueue_module(target_idx, &mut glob_expanded, &mut glob_queue)?;
                    }
                    for &seg in segs.iter() {
                        let Ok(inserted) = mentioned_idents.try_insert(seg) else { return None };
                        mentions_dirty |= inserted;
                    }
                }
            }
        }

        // Resolve mentioned identifiers against declared child modules & lazy re-exports.
        // Earlier files may already have mentioned a newly declared child.
        // With no new names, visit only declarations added since the last pass.
        if mentions_dirty || child_scan_len != declared_children.len() {
            let start = if mentions_dirty { 0 } else { child_scan_len };
            child_scan_len = declared_children.len();
            for &(owner_idx, mod_ident, child_idx) in declared_children.get(start..)? {
                if mentioned_idents.contains(mod_ident) {
                    push_module_edge(owner_idx, child_idx, EdgeKind::ExplicitUse, &mut mod_edges)?;
                    enqueue_module(child_idx, &mut pulled, &mut queue)?;
                }
            }
        }
        if mentions_dirty || reexport_scan_len != reexports.len() {
            mentions_dirty = false;
            reexport_scan_len = reexports.len();
            for &(owner_idx, exported_ident, target_idx, segs) in reexports.iter() {
                if mentioned_idents.contains(exported_ident) {
                    if let Some(target_idx) = target_idx {
                        push_module_edge(owner_idx, target_idx, EdgeKind::ExplicitUse, &mut mod_edges)?;
                        enqueue_module(target_idx, &mut pulled, &mut queue)?;
                    }
                    for &seg in segs.iter() {
                        let Ok(inserted) = mentioned_idents.try_insert(seg) else { return None };
                        mentions_dirty |= inserted;
                    }
                }
            }
        }
    }

    // Solve the unified CSR `LazyModuleGraph` to produce the canonical `DemandPlan`!
    let Ok(graph) = LazyModuleGraph::build(specs.as_slice(), &[], mod_edges.as_slice(), &[], arena.alloc()) else { return None };
    let Ok(plan) = graph.solve_in(DemandMode::ReachableFromEntry, arena) else { return None };
    Some(plan)
}

// Mark on insertion so even cyclic imports schedule each module once per queue.
fn enqueue_module(idx: usize, seen: &mut [bool], queue: &mut cap::Vec<usize>) -> Option<()> using alloc: Alloc<'_> {
    match enqueue_once(idx, seen, queue) {
        Ok(_) => Some(()),
        Err(ReachabilityError::Incomplete | ReachabilityError::Allocation(_)) => None,
    }
}

fn push_module_edge(
    from: usize,
    to: usize,
    kind: EdgeKind,
    edges: &mut cap::Vec<ModuleEdge>,
) -> Option<()> using alloc: Alloc<'_> {
    if u32::try_from(edges.len().checked_add(1)?).is_err() {
        return None;
    }
    let (Ok(from), Ok(to)) = (u32::try_from(from), u32::try_from(to)) else { return None };
    let edge = ModuleEdge { from: ModuleId(from), to: ModuleId(to), kind };
    if edges.try_push(edge).is_err() {
        return None;
    }
    Some(())
}

struct GlobResolveCtx<'a, 'b> {
    origin_idx: usize,
    origin_crate: CrateId,
    files: &'b [OutlinedModuleInput<'a>],
    local_mod_map: &'b [(&'a str, usize)],
    local_crate_aliases: &'b [(&'a str, usize)],
    crate_roots_by_name: &'b [(&'a str, usize)],
    crate_root_by_id: &'b [(u32, usize)],
    mod_by_stem: &'b [(&'a str, usize)],
}

fn pull_glob_targets<'a, 'f>(
    path_ref: &UsePathRef<'a, 'f>,
    ctx: &GlobResolveCtx<'a, '_>,
    pulled: &mut [bool],
    glob_expanded: &mut [bool],
    queue: &mut cap::Vec<usize>,
    glob_queue: &mut cap::Vec<usize>,
    mod_edges: &mut cap::Vec<ModuleEdge>,
) -> Option<bool> using alloc: Alloc<'_> {
    let mut hit = false;
    let leaf = path_ref.leaf;

    // 1. Check `crate::*` / `super::*` (empty segments after stripping keyword prefix):
    //    always expand the origin crate's root module!
    if path_ref.has_crate_or_super_root && path_ref.segments.is_empty() {
        for &(_, root_idx) in range_in_sorted_by_u32(ctx.crate_root_by_id, ctx.origin_crate.0) {
            hit = true;
            push_module_edge(ctx.origin_idx, root_idx, EdgeKind::GlobImport, mod_edges)?;
            enqueue_module(root_idx, pulled, queue)?;
            enqueue_module(root_idx, glob_expanded, glob_queue)?;
        }
        return Some(hit);
    }

    // 2. Check crate roots & local `extern crate` aliases along the path.
    let mut target_crate: Option<CrateId> = None;
    for &seg in path_ref.segments.iter() {
        let aliases = range_in_sorted_by_key(ctx.local_crate_aliases, seg);
        let roots = range_in_sorted_by_key(ctx.crate_roots_by_name, seg);
        for &(_, root_idx) in aliases.iter().chain(roots.iter()) {
            let candidate = ctx.files.get(root_idx)?.crate_id;
            // A conflicting root must not select a crate by input order.
            if target_crate.is_some_and(|previous| previous != candidate) {
                return None;
            }
            target_crate = Some(candidate);
            enqueue_module(root_idx, pulled, queue)?;
            if seg == leaf {
                hit = true;
                push_module_edge(ctx.origin_idx, root_idx, EdgeKind::GlobImport, mod_edges)?;
                enqueue_module(root_idx, glob_expanded, glob_queue)?;
            }
        }
    }

    // 3. Check ALL path segments (not just `leaf`) against `local_mod_map` and `mod_by_stem`
    //    so both `use dep_lib::big_mod::*;` AND enum globs `use dep_lib::m02::Color::*;` pull
    //    the containing module cleanly.
    let want_crate = target_crate.unwrap_or(ctx.origin_crate);
    for &seg in path_ref.segments.iter() {
        for &(_, child_idx) in range_in_sorted_by_key(ctx.local_mod_map, seg) {
            hit = true;
            push_module_edge(ctx.origin_idx, child_idx, EdgeKind::GlobImport, mod_edges)?;
            enqueue_module(child_idx, pulled, queue)?;
            enqueue_module(child_idx, glob_expanded, glob_queue)?;
        }
        for &(_, cand) in range_in_sorted_by_key(ctx.mod_by_stem, seg) {
            if ctx.files.get(cand)?.crate_id == want_crate {
                hit = true;
                push_module_edge(ctx.origin_idx, cand, EdgeKind::GlobImport, mod_edges)?;
                enqueue_module(cand, pulled, queue)?;
                enqueue_module(cand, glob_expanded, glob_queue)?;
            }
        }
    }

    // 4. Fail-closed on `target_crate`'s root if a cross-crate glob couldn't match a filename
    //    stem (e.g. `#[path = "real.rs"] pub mod alias;` imported as `use dep_lib::alias::*;`).
    if let Some(tc) = target_crate.filter(|_| !hit) {
        for &(_, root_idx) in range_in_sorted_by_u32(ctx.crate_root_by_id, tc.0) {
            hit = true;
            push_module_edge(ctx.origin_idx, root_idx, EdgeKind::GlobImport, mod_edges)?;
            enqueue_module(root_idx, pulled, queue)?;
            enqueue_module(root_idx, glob_expanded, glob_queue)?;
        }
    }

    Some(hit)
}

// ================================================================================================
// Part 2: Barrierless Item/Chunk-Granular Streaming Pipeline (`StreamingCoordinator`)
// ================================================================================================

/// One schedulable item/chunk-granular work unit in [`StreamingCoordinator`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WorkUnit {
    pub id: WorkUnitId,
    pub stage: StreamStage,
    pub item_id: ItemId,
    /// Predicted work weight (bytes / microseconds) for LPT heaviest-first dispatch.
    pub weight: u32,
}

/// Directed producer -> consumer edge (`from` must finish before `to` enters the ready queue).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WorkEdge {
    pub from: WorkUnitId,
    pub to: WorkUnitId,
}

/// Lifecycle status of a work unit inside [`StreamingCoordinator`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum UnitStatus {
    Pending,
    Ready,
    InFlight,
    Done,
}

/// A scheduling graph could not be constructed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CycleError {
    InvalidGraph,
    Cycle,
    Allocation(AllocFailure),
}

impl From<AllocFailure> for CycleError {
    fn from(cause: AllocFailure) -> Self {
        Self::Allocation(cause)
    }
}

/// Exact telemetry captured by [`StreamingCoordinator`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct StreamingMetrics {
    pub sum_stage_cpu_ns: [u64; 4],
    pub stage_first_start_ns: [Option<u64>; 4],
    pub stage_last_end_ns: [u64; 4],
    pub wall_ns: u64,
    /// Number of times a downstream `Heads` or `Bodies` unit started while an earlier-stage
    /// (`Outline`/`Names`/`Heads`) unit was still `Pending`, `Ready`, or `InFlight`.
    pub overlap_events: u32,
}

impl StreamingMetrics {
    /// True cross-stage wall overlap ratio in milli-units:
    /// `sum(stage_wall_span_ns) / total_wall_ns` (`> 1_000` strictly proves stages overlapped in
    /// wall time, independent of single-phase multi-core speedup!).
    pub fn stage_overlap_ratio_milli(self) -> u64 {
        // Four spans may exceed u64 even when their ratio fits comfortably.
        let mut sum_stage_wall = 0u128;
        for (first, last) in self.stage_first_start_ns.iter().zip(self.stage_last_end_ns.iter()) {
            if let Some(start) = first {
                sum_stage_wall += u128::from(last.saturating_sub(*start));
            }
        }
        overlap_ratio_milli(sum_stage_wall, self.wall_ns)
    }
}

/// Barrierless, item/chunk-granular Kahn forward-wake + LPT heaviest-first streaming scheduler
/// (Rule 100: `Max(critical_path)`, never `Sum(phases)`; Partition-Invariance Law).
pub struct StreamingCoordinator<A: Allocator> {
    storage: A,
    units: cap::Vec<WorkUnit>,
    /// Sorted `(WorkUnitId.0, slot_idx)` lookup so arbitrary/permuted `WorkUnitId`s resolve safely.
    id_to_slot: cap::Vec<(u32, u32)>,
    statuses: cap::Vec<UnitStatus>,
    remaining_deps: cap::Vec<usize>,
    critical_height: cap::Vec<u64>,
    forward: Adjacency<u32, A>,
    ready_heap: cap::Vec<u32>,
    unfinished_by_stage: [usize; 4],
    first_start_ns: Option<u64>,
    last_end_ns: u64,
    metrics: StreamingMetrics,
}

impl<A: Allocator> Drop for StreamingCoordinator<A> {
    fn drop(&mut self) {
        replace_linear(&mut self.units, cap::Vec::new()).drop_with_fn(&self.storage, drop);
        replace_linear(&mut self.id_to_slot, cap::Vec::new()).drop_with_fn(&self.storage, drop);
        replace_linear(&mut self.statuses, cap::Vec::new()).drop_with_fn(&self.storage, drop);
        replace_linear(&mut self.remaining_deps, cap::Vec::new()).drop_with_fn(&self.storage, drop);
        replace_linear(&mut self.critical_height, cap::Vec::new()).drop_with_fn(&self.storage, drop);
        replace_linear(&mut self.ready_heap, cap::Vec::new()).drop_with_fn(&self.storage, drop);
    }
}

impl<A: Allocator + Copy> StreamingCoordinator<A> {
    /// Constructs a barrierless [`StreamingCoordinator`] in `O((V + E) log(V + 1))`, mapping arbitrary
    /// [`WorkUnitId`]s cleanly and computing bottom-up critical-path heights for LPT dispatch.
    pub fn new(
        units_in: &[WorkUnit],
        edges_in: &[WorkEdge],
        alloc: A,
    ) -> Result<StreamingCoordinator<A>, CycleError> {
        let n = units_in.len();
        // The heap stores zero-based slots. Reject oversized input before copying it.
        if let Some(last) = n.checked_sub(1) {
            if u32::try_from(last).is_err() {
                return Err(CycleError::InvalidGraph);
            }
        }
        let storage = alloc;
        let erased = Erased::new(storage);
        with alloc = erased.handle() {
            let units = guarded(cap::Vec::try_from_slice(units_in)?, erased.handle());

            let mut id_to_slot = guarded(cap::Vec::try_with_capacity(n)?, erased.handle());
            for (slot, u) in units.iter().enumerate() {
                let Ok(index) = u32::try_from(slot) else { return Err(CycleError::InvalidGraph) };
                id_to_slot.push((u.id.0, index));
            }
            id_to_slot.sort_unstable_by_key(|&(id, _)| id);
            // Two slots sharing an ID cannot be completed independently.
            if id_to_slot.iter().zip(id_to_slot.iter().skip(1)).any(|(a, b)| a.0 == b.0) {
                return Err(CycleError::InvalidGraph);
            }

            let lookup = |id: WorkUnitId| -> Option<u32> {
                let pos = id_to_slot.binary_search_by_key(&id.0, |&(k, _)| k).ok()?;
                Some(id_to_slot.get(pos)?.1)
            };
            let forward = Adjacency::new(
                n,
                edges_in.iter().filter_map(|edge| {
                    Some((usize::try_from(lookup(edge.from)?).ok()?, lookup(edge.to)?))
                }),
                0,
                storage,
            )?;
            // Every edge must resolve once. Dropping an unknown producer would
            // let its consumer run before the dependency was satisfied.
            if forward.values.len() != edges_in.len() {
                return Err(CycleError::InvalidGraph);
            }
            let mut in_degree = guarded(cap::Vec::try_from_elem(0usize, n)?, erased.handle());
            for &to in forward.values.iter() {
                let Ok(slot) = usize::try_from(to) else { return Err(CycleError::InvalidGraph) };
                let degree = in_degree.get_mut(slot).ok_or(CycleError::InvalidGraph)?;
                *degree = degree.checked_add(1).ok_or(CycleError::InvalidGraph)?;
            }

            // Kahn topological sort to detect cycles and compute bottom-up critical heights.
            let mut deg_copy = guarded(cap::Vec::try_from_slice(in_degree.as_slice())?, erased.handle());
            let mut topo = guarded(cap::Vec::try_with_capacity(n)?, erased.handle());
            for (idx, &deg) in deg_copy.iter().enumerate() {
                if deg == 0 {
                    topo.push(idx);
                }
            }
            let mut head = 0usize;
            while let Some(&u) = topo.get(head) {
                head = head.saturating_add(1);
                for &v_u32 in forward.row(u) {
                    let Ok(v) = usize::try_from(v_u32) else { return Err(CycleError::InvalidGraph) };
                    let degree = deg_copy.get_mut(v).ok_or(CycleError::InvalidGraph)?;
                    *degree = degree.checked_sub(1).ok_or(CycleError::InvalidGraph)?;
                    if *degree == 0 {
                        topo.push(v);
                    }
                }
            }
            if topo.len() != n {
                return Err(CycleError::Cycle);
            }

            let mut critical_height = guarded(cap::Vec::try_from_elem(0u64, n)?, erased.handle());
            for &u in topo.iter().rev() {
                let mut max_child = 0u64;
                for &child in forward.row(u) {
                    let Ok(v) = usize::try_from(child) else { return Err(CycleError::InvalidGraph) };
                    max_child = max_child.max(*critical_height.get(v).ok_or(CycleError::InvalidGraph)?);
                }
                let weight = units.get(u).ok_or(CycleError::InvalidGraph)?.weight;
                *critical_height.get_mut(u).ok_or(CycleError::InvalidGraph)? =
                    u64::from(weight).saturating_add(max_child);
            }

            let mut unfinished_by_stage = [0usize; 4];
            let statuses = guarded(cap::Vec::try_from_elem(UnitStatus::Pending, n)?, erased.handle());
            for u in units.iter() {
                let si = u.stage.index();
                let count = unfinished_by_stage.get_mut(si).ok_or(CycleError::InvalidGraph)?;
                *count = count.saturating_add(1);
            }

            let ready_heap = cap::Vec::try_with_capacity(n)?;
            let mut coord = StreamingCoordinator {
                storage,
                units: LinearGuard::dismiss(units),
                id_to_slot: LinearGuard::dismiss(id_to_slot),
                statuses: LinearGuard::dismiss(statuses),
                remaining_deps: LinearGuard::dismiss(in_degree),
                critical_height: LinearGuard::dismiss(critical_height),
                forward,
                ready_heap,
                unfinished_by_stage,
                first_start_ns: None,
                last_end_ns: 0,
                metrics: StreamingMetrics::default(),
            };

            for idx in 0..n {
                if coord.remaining_deps.get(idx) == Some(&0) {
                    *coord.statuses.get_mut(idx).ok_or(CycleError::InvalidGraph)? = UnitStatus::Ready;
                    let Ok(slot) = u32::try_from(idx) else { return Err(CycleError::InvalidGraph) };
                    coord.heap_push(slot);
                }
            }
            Ok(coord)
        }
    }

    #[inline]
    fn slot_of(&self, id: WorkUnitId) -> Option<usize> {
        let pos = self.id_to_slot.binary_search_by_key(&id.0, |&(k, _)| k).ok()?;
        usize::try_from(self.id_to_slot.get(pos)?.1).ok()
    }

    /// Critical-path span `T_∞(G)` (maximum critical height across all units).
    #[cfg(test)]
    pub fn critical_path_span(&self) -> u64 {
        self.critical_height.iter().copied().fold(0u64, u64::max)
    }

    /// Whether every scheduled work unit has completed.
    #[cfg(test)]
    #[inline]
    pub fn is_done(&self) -> bool {
        self.unfinished_by_stage == [0; 4]
    }

    /// Returns the unit metadata for `id`.
    #[cfg(test)]
    #[inline]
    pub fn unit(&self, id: WorkUnitId) -> Option<&WorkUnit> {
        self.slot_of(id).and_then(|slot| self.units.get(slot))
    }

    /// Pops the highest-priority ready unit (LPT heaviest-first critical height) and marks it
    /// `InFlight` at `now_ns`, skipping any slot already marked `InFlight`/`Done`.
    #[cfg(test)]
    pub fn pop_next(&mut self, now_ns: u64) -> Option<WorkUnitId> {
        while let Some(slot_u32) = self.heap_pop() {
            let slot = usize::try_from(slot_u32).unwrap_or(usize::MAX);
            if self.statuses.get(slot) == Some(&UnitStatus::Ready) {
                let id = self.units.get(slot)?.id;
                self.mark_slot_in_flight(slot, now_ns);
                return Some(id);
            }
        }
        None
    }

    /// Marks an externally dispatched work unit `InFlight` at `now_ns` (used by
    /// [`LiveStreamingSession`] when `engine_check::one_phase` dispatches a batch).
    pub fn mark_in_flight(&mut self, id: WorkUnitId, now_ns: u64) {
        let Some(slot) = self.slot_of(id) else { return };
        if matches!(self.statuses.get(slot), Some(UnitStatus::Pending | UnitStatus::Ready)) {
            self.mark_slot_in_flight(slot, now_ns);
        }
    }

    fn mark_slot_in_flight(&mut self, slot: usize, now_ns: u64) {
        let Some(unit) = self.units.get(slot) else { return };
        let si = unit.stage.index();
        let Some(first) = self.metrics.stage_first_start_ns.get_mut(si) else { return };
        let Some(status) = self.statuses.get_mut(slot) else { return };
        *status = UnitStatus::InFlight;
        if self.first_start_ns.is_none() {
            self.first_start_ns = Some(now_ns);
        }
        if first.is_none() {
            *first = Some(now_ns);
        }
        let has_earlier_unfinished = self.unfinished_by_stage.iter().take(si).any(|&count| count > 0);
        if has_earlier_unfinished {
            self.metrics.overlap_events = self.metrics.overlap_events.saturating_add(1);
        }
    }

    /// Marks `id` complete with `cpu_ns` work at wall timestamp `now_ns`, immediately waking all
    /// newly ready downstream consumers (`Names -> Heads`, `Heads -> Bodies`) into the shared LPT
    /// ready heap. Calls `wake` once per newly ready consumer.
    pub fn complete(&mut self, id: WorkUnitId, cpu_ns: u64, now_ns: u64, mut wake: impl FnMut(WorkUnitId)) {
        let Some(u) = self.slot_of(id) else {
            return;
        };
        let Some(status) = self.statuses.get_mut(u) else { return };
        if *status != UnitStatus::InFlight {
            return;
        }
        let Some(unit) = self.units.get(u) else { return };
        let si = unit.stage.index();
        let Some(unfinished) = self.unfinished_by_stage.get_mut(si) else { return };
        let Some(cpu) = self.metrics.sum_stage_cpu_ns.get_mut(si) else { return };
        let Some(end) = self.metrics.stage_last_end_ns.get_mut(si) else { return };
        *status = UnitStatus::Done;
        *unfinished = unfinished.saturating_sub(1);
        *cpu = cpu.saturating_add(cpu_ns);
        *end = (*end).max(now_ns);
        if now_ns > self.last_end_ns {
            self.last_end_ns = now_ns;
        }
        let start = self.first_start_ns.unwrap_or(0);
        self.metrics.wall_ns = self.last_end_ns.saturating_sub(start);

        // Keep each row borrow local so heap updates can borrow the whole coordinator.
        let mut next = 0usize;
        while let Some(&v_u32) = self.forward.row(u).get(next) {
            next = next.saturating_add(1);
            let Ok(v) = usize::try_from(v_u32) else { return };
            let Some(status) = self.statuses.get_mut(v) else { return };
            if *status == UnitStatus::Pending {
                let Some(deps) = self.remaining_deps.get_mut(v) else { return };
                *deps = deps.saturating_sub(1);
                if *deps == 0 {
                    let Some(child) = self.units.get(v) else { return };
                    *status = UnitStatus::Ready;
                    wake(child.id);
                    self.heap_push(v_u32);
                }
            }
        }
    }

    /// Snapshot of exact streaming telemetry.
    pub fn metrics(&self) -> StreamingMetrics {
        self.metrics
    }

    /// Total CPU time across all four stages (`sum_phase_cpu_ns`).
    pub fn sum_phase_cpu_ns(&self) -> u64 {
        self.metrics.sum_stage_cpu_ns.iter().copied().fold(0u64, u64::saturating_add)
    }

    #[inline]
    fn cmp_priority(&self, a: u32, b: u32) -> Ordering {
        let ai = usize::try_from(a).unwrap_or(usize::MAX);
        let bi = usize::try_from(b).unwrap_or(usize::MAX);
        let (Some(ua), Some(ub)) = (self.units.get(ai), self.units.get(bi)) else {
            return a.cmp(&b);
        };
        self.critical_height.get(ai)
            .cmp(&self.critical_height.get(bi))
            .then_with(|| ua.weight.cmp(&ub.weight))
            .then_with(|| ua.stage.priority_rank().cmp(&ub.stage.priority_rank()))
            // Partition-invariant deterministic tie-breaker by `item_id` then `id`.
            .then_with(|| ub.item_id.0.cmp(&ua.item_id.0))
            .then_with(|| ub.id.0.cmp(&ua.id.0))
    }

    fn heap_push(&mut self, slot: u32) {
        let erased = Erased::new(&self.storage);
        with alloc = erased.handle() { self.ready_heap.push(slot); }
        let mut idx = self.ready_heap.len().saturating_sub(1);
        while idx > 0 {
            let parent = idx.saturating_sub(1) / 2;
            let Some(&child_slot) = self.ready_heap.get(idx) else { break };
            let Some(&parent_slot) = self.ready_heap.get(parent) else { break };
            if self.cmp_priority(child_slot, parent_slot) == Ordering::Greater {
                self.ready_heap.as_mut_slice().swap(idx, parent);
                idx = parent;
            } else {
                break;
            }
        }
    }

    #[cfg(test)]
    fn heap_pop(&mut self) -> Option<u32> {
        let top = *self.ready_heap.first()?;
        let last = self.ready_heap.pop()?;
        let new_len = self.ready_heap.len();
        if new_len > 0 {
            *self.ready_heap.get_mut(0)? = last;
            let mut idx = 0usize;
            loop {
                let left = idx.saturating_mul(2).saturating_add(1);
                if left >= new_len {
                    break;
                }
                let right = left.saturating_add(1);
                let mut best = left;
                if right < new_len
                    && self.cmp_priority(*self.ready_heap.get(right)?, *self.ready_heap.get(left)?)
                        == Ordering::Greater
                {
                    best = right;
                }
                if self.cmp_priority(*self.ready_heap.get(best)?, *self.ready_heap.get(idx)?)
                    == Ordering::Greater
                {
                    self.ready_heap.as_mut_slice().swap(idx, best);
                    idx = best;
                } else {
                    break;
                }
            }
        }
        Some(top)
    }
}

/// A plan must fit the work-unit ID space and construct an acyclic graph.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LivePlanError {
    TooManyUnits,
    /// Includes failures to allocate the graph before cycle detection.
    Cycle(CycleError),
}

impl From<AllocFailure> for LivePlanError {
    fn from(cause: AllocFailure) -> Self {
        Self::Cycle(CycleError::Allocation(cause))
    }
}

/// Live production streaming coordinator session driven directly by `engine_check::drive` /
/// `one_phase` (Rule 102: wires [`StreamingCoordinator`] into production with zero bytes added to
/// `Drive`).
pub struct LiveStreamingSession<A: Allocator> {
    storage: A,
    coord: StreamingCoordinator<A>,
    /// Sorted `(Name, WorkUnitId)` lookup for active planned `Names`/`Heads`/`Bodies` tasks.
    name_to_unit: cap::Vec<(Name, WorkUnitId)>,
    heads_while_names_pending: u32,
    bodies_while_upstream_pending: u32,
}

impl<A: Allocator> Drop for LiveStreamingSession<A> {
    fn drop(&mut self) {
        replace_linear(&mut self.name_to_unit, cap::Vec::new()).drop_with_fn(&self.storage, drop);
    }
}

impl<A: Allocator + Copy> LiveStreamingSession<A> {
    /// Builds a live item-granular [`StreamingCoordinator`] over `planned` tasks in `alloc`.
    pub fn from_planned(planned: &[Planned], alloc: A) -> Result<Self, LivePlanError> {
        let storage = alloc;
        let erased = Erased::new(storage);
        with alloc = erased.handle() {
            let mut units = guarded(cap::Vec::<WorkUnit>::new(), erased.handle());
            let mut name_to_unit = guarded(cap::Vec::<(Name, WorkUnitId)>::new(), erased.handle());
            let mut file_heads = guarded(cap::Vec::<(Name, WorkUnitId)>::new(), erased.handle());
            let mut file_bodies = guarded(cap::Vec::<(Name, WorkUnitId)>::new(), erased.handle());

            for task in planned.iter() {
                let stream_stage = match task.phase.stage {
                    Stage::Outlines => StreamStage::Outline,
                    Stage::Names => StreamStage::Names,
                    Stage::Heads => StreamStage::Heads,
                    Stage::Bodies => StreamStage::Bodies,
                    Stage::Units | Stage::Scripts | Stage::Lints => continue,
                };
                let Ok(id_u32) = u32::try_from(units.len()) else {
                    return Err(LivePlanError::TooManyUnits);
                };
                let uid = WorkUnitId(id_u32);
                units.try_push(WorkUnit {
                    id: uid,
                    stage: stream_stage,
                    item_id: ItemId(id_u32),
                    weight: 1,
                }).map_err(|r| r.why)?;
                name_to_unit.try_push((task.name, uid)).map_err(|r| r.why)?;
                match stream_stage {
                    StreamStage::Heads => file_heads.try_push((task.file, uid)).map_err(|r| r.why)?,
                    StreamStage::Bodies => file_bodies.try_push((task.file, uid)).map_err(|r| r.why)?,
                    StreamStage::Outline | StreamStage::Names => {}
                }
            }
            name_to_unit.sort_unstable();
            // The first head of a file must be its earliest planned unit even
            // when the sort implementation reorders equal keys.
            file_heads.sort_unstable();

            // Wire per-file `Heads -> Bodies` item edges (no global crate/phase barrier).
            let mut edges = guarded(cap::Vec::<WorkEdge>::new(), erased.handle());
            for &(file, body_uid) in file_bodies.iter() {
                let lo = file_heads.partition_point(|&(f, _)| f < file);
                let hi = file_heads.partition_point(|&(f, _)| f <= file);
                if let Some(&(_, first_head)) = file_heads.get(lo..hi).and_then(|heads| heads.first()) {
                    edges.try_push(WorkEdge { from: first_head, to: body_uid }).map_err(|r| r.why)?;
                }
            }

            let coord = StreamingCoordinator::new(units.as_slice(), edges.as_slice(), storage)
                .map_err(LivePlanError::Cycle)?;
            Ok(Self {
                coord,
                storage,
                name_to_unit: LinearGuard::dismiss(name_to_unit),
                heads_while_names_pending: 0,
                bodies_while_upstream_pending: 0,
            })
        }
    }

    /// Records the dispatch of a stage wave (`one_phase` before `run_stage`).
    pub fn note_wave_began(
        &mut self,
        stage: Stage,
        entered: &[Task],
        now_ns: u64,
        names_pending: bool,
        heads_pending: bool,
    ) {
        match stage {
            Stage::Heads if names_pending => {
                self.heads_while_names_pending = self.heads_while_names_pending.saturating_add(1);
            }
            Stage::Bodies if names_pending || heads_pending => {
                self.bodies_while_upstream_pending =
                    self.bodies_while_upstream_pending.saturating_add(1);
            }
            Stage::Units
            | Stage::Outlines
            | Stage::Scripts
            | Stage::Names
            | Stage::Heads
            | Stage::Bodies
            | Stage::Lints => {}
        }
        for task in entered.iter() {
            if let Some(uid) = self.planned_unit(task.planned.name) {
                self.coord.mark_in_flight(uid, now_ns);
            }
        }
    }

    /// Records the completion of a stage wave (`one_phase` after `run_stage`), waking downstream
    /// `Heads`/`Bodies` units in [`StreamingCoordinator`].
    pub fn note_wave_ended(&mut self, entered: &[Task], cpu_ns: u64, now_ns: u64) {
        let count = u64::try_from(entered.len()).unwrap_or(u64::MAX).max(1);
        let per_task_cpu = cpu_ns / count;
        for task in entered.iter() {
            if let Some(uid) = self.planned_unit(task.planned.name) {
                self.coord.complete(uid, per_task_cpu, now_ns, |_| {});
            }
        }
    }

    // Binary search may select any equal key. Use the first planned unit
    // consistently for both transitions, including duplicate task names.
    fn planned_unit(&self, name: Name) -> Option<WorkUnitId> {
        let pos = self.name_to_unit.partition_point(|&(key, _)| key < name);
        let &(key, unit) = self.name_to_unit.get(pos)?;
        (key == name).then_some(unit)
    }

    /// Total overlapped waves (`Heads` while `Names` pending + `Bodies` while `Names`/`Heads`
    /// pending), combined with coordinator-observed item-level cross-stage overlap events.
    #[inline]
    pub fn total_overlap_waves(&self) -> u32 {
        let waves = self
            .heads_while_names_pending
            .saturating_add(self.bodies_while_upstream_pending);
        let item_overlaps = self.coord.metrics().overlap_events;
        waves.max(u32::from(item_overlaps > 0))
    }

    /// Stage-level cross-stage wall overlap ratio in milli-units from [`StreamingCoordinator`].
    pub fn stage_overlap_ratio_milli(&self) -> u64 {
        self.coord.metrics().stage_overlap_ratio_milli()
    }

    /// Total phase CPU nanoseconds recorded across all completed units in [`StreamingCoordinator`].
    pub fn recorded_cpu_ns(&self) -> u64 {
        self.coord.sum_phase_cpu_ns()
    }
}

/// Fixed-point milli-units of `sum_phase_cpu_ns / wall_ns` (`1_000` == `1.000x`).
#[inline]
pub fn pipeline_overlap_ratio_milli(sum_phase_cpu_ns: u64, wall_ns: u64) -> u64 {
    overlap_ratio_milli(u128::from(sum_phase_cpu_ns), wall_ns)
}

fn overlap_ratio_milli(total_ns: u128, wall_ns: u64) -> u64 {
    if wall_ns == 0 {
        return 0;
    }
    let scaled = total_ns.saturating_mul(1_000u128);
    let ratio = scaled / u128::from(wall_ns);
    u64::try_from(ratio).unwrap_or(u64::MAX)
}

/// Formats the crisp `.blaze/profile.txt` line for Zig-style lazy demand pull and streaming
/// overlap telemetry.
pub fn format_profile_line(
    counts: LazyDemandCounts,
    ratio_milli: u64,
    stage_overlap_milli: u64,
    overlap_waves: u32,
    into: &mut dyn fmt::Write,
) -> fmt::Result {
    let whole = ratio_milli / 1_000;
    let frac = ratio_milli % 1_000;
    let st_whole = stage_overlap_milli / 1_000;
    let st_frac = stage_overlap_milli % 1_000;
    writeln!(
        into,
        "lazy demand: lazy_modules_pulled={} lazy_modules_skipped={} lazy_heads_skipped={} pipeline_overlap_ratio={whole}.{frac:03} (stage_overlap={st_whole}.{st_frac:03}, overlap_waves={overlap_waves}, fail_closed_globs={}, fail_closed_macros={})",
        counts.lazy_modules_pulled,
        counts.lazy_modules_skipped,
        counts.lazy_heads_skipped,
        counts.fail_closed_globs,
        counts.fail_closed_macros,
    )
}

// ================================================================================================
// Pure Internal Helpers (Zero IO, Zero `as` Casts, Zero Ambient Heap)
// ================================================================================================

fn enqueue_once(
    slot: usize,
    seen: &mut [bool],
    queue: &mut cap::Vec<usize>,
) -> Result<bool, ReachabilityError> using alloc: Alloc<'_> {
    let flag = seen.get_mut(slot).ok_or(ReachabilityError::Incomplete)?;
    if *flag {
        return Ok(false);
    }
    queue.try_push(slot).map_err(|r| r.why)?;
    *flag = true;
    Ok(true)
}

/// Private CSR storage. Offsets count entries in a slice, independently of the u32 ID space.
struct Adjacency<T, A: Allocator> {
    storage: A,
    offsets: cap::Vec<usize>,
    values: cap::Vec<T>,
}

impl<T, A: Allocator> Drop for Adjacency<T, A> {
    fn drop(&mut self) {
        replace_linear(&mut self.offsets, cap::Vec::new()).drop_with_fn(&self.storage, drop);
        replace_linear(&mut self.values, cap::Vec::new()).drop_with_fn(&self.storage, drop);
    }
}

impl<T: Copy, A: Allocator + Copy> Adjacency<T, A> {
    fn new(
        rows: usize,
        edges: impl Iterator<Item = (usize, T)> + Clone,
        empty: T,
        alloc: A,
    ) -> Result<Self, AllocFailure> {
        let storage = alloc;
        let erased = Erased::new(storage);
        with alloc = erased.handle() {
            let mut cursor = guarded(cap::Vec::try_from_elem(0usize, rows)?, erased.handle());
            for (from, _) in edges.clone() {
                if let Some(count) = cursor.get_mut(from) {
                    *count = count.saturating_add(1);
                }
            }
            let mut offsets = guarded(cap::Vec::try_with_capacity(rows.saturating_add(1))?, erased.handle());
            let mut total = 0usize;
            for count in cursor.iter_mut() {
                offsets.push(total);
                let start = total;
                total = total.saturating_add(*count);
                *count = start;
            }
            offsets.push(total);
            let mut values = guarded(cap::Vec::try_from_elem(empty, total)?, erased.handle());
            for (from, value) in edges {
                if let Some(pos) = cursor.get_mut(from) {
                    if let Some(dest) = values.get_mut(*pos) {
                        *dest = value;
                        *pos = pos.saturating_add(1);
                    }
                }
            }
            Ok(Self {
                storage,
                offsets: LinearGuard::dismiss(offsets),
                values: LinearGuard::dismiss(values),
            })
        }
    }

    fn row(&self, slot: usize) -> &[T] {
        let Some(&start) = self.offsets.get(slot) else { return &[] };
        let Some(&end) = self.offsets.get(slot.saturating_add(1)) else { return &[] };
        self.values.get(start..end).unwrap_or_default()
    }
}

#[inline]
fn strip_raw_prefix(word: &str) -> &str {
    word.strip_prefix("r#").unwrap_or(word)
}

#[inline]
fn strip_string_literal_quotes(lit: &str) -> Option<&str> {
    let trimmed = lit.trim();
    if let Some(raw) = trimmed.strip_prefix('r') {
        let (hashes, body) = raw.split_once('"')?;
        if !hashes.bytes().all(|b| b == b'#') {
            return None;
        }
        return body.strip_suffix(hashes)?.strip_suffix('"');
    }
    // An escaped spelling cannot be compared directly with a filesystem path.
    let body = trimmed.strip_prefix('"')?.strip_suffix('"')?;
    (!body.contains('\\')).then_some(body)
}

#[inline]
fn range_in_sorted_by_key<'a, V>(slice: &'a [(&'a str, V)], key: &str) -> &'a [(&'a str, V)] {
    let lo = slice.partition_point(|&(k, _)| k < key);
    let hi = slice.partition_point(|&(k, _)| k <= key);
    slice.get(lo..hi).unwrap_or(&[])
}

#[inline]
fn range_in_sorted_by_u32<V>(slice: &[(u32, V)], key: u32) -> &[(u32, V)] {
    let lo = slice.partition_point(|&(k, _)| k < key);
    let hi = slice.partition_point(|&(k, _)| k <= key);
    slice.get(lo..hi).unwrap_or(&[])
}

fn module_stem_from_path(path: &str) -> Option<&str> {
    let (without_ext, _) = edition::strip_source_ext(path)?;
    let tail = without_ext.rsplit('/').next()?;
    if tail == "mod" {
        let dir = without_ext.strip_suffix("/mod")?;
        dir.rsplit('/').next().filter(|s| !s.is_empty())
    } else if matches!(tail, "lib" | "main") {
        None
    } else if !tail.is_empty() {
        Some(tail)
    } else {
        None
    }
}

fn path_matches_mod_ident(child_path: &str, mod_ident: &str) -> bool {
    if mod_ident.is_empty() {
        return false;
    }
    module_stem_from_path(child_path).is_some_and(|stem| stem == mod_ident)
}

/// Only exclude keywords shared by all editions. Primitive names, contextual
/// keywords like `union` and 2015 identifiers like `async` can name items.
#[inline]
fn is_rust_keyword(ident: &str) -> bool {
    matches!(
        ident,
        "fn" | "let" | "mut" | "if" | "else" | "match" | "for" | "while" | "loop"
            | "return" | "pub" | "crate" | "self" | "super" | "in" | "as" | "where"
            | "struct" | "enum" | "impl" | "trait" | "const" | "static"
            | "type" | "mod" | "use" | "move" | "ref" | "true" | "false" | "unsafe"
            | "break" | "continue" | "extern"
    )
}

/// Passive built-in Rust attributes that NEVER hoist symbols, run proc macros, or register
/// soundness roots on an otherwise unreferenced item. Any other outer attribute fails closed!
#[inline]
fn is_passive_builtin_attr(name: &str, multi_seg: bool) -> bool {
    if multi_seg {
        return false;
    }
    matches!(
        name,
        "allow" | "warn" | "deny" | "forbid" | "expect" | "doc" | "cfg" | "repr" | "inline"
            | "cold" | "must_use" | "track_caller" | "deprecated" | "non_exhaustive"
            | "automatically_derived" | "target_feature" | "path" | "ignore" | "should_panic"
            | "test" | "bench" | "feature" | "recursion_limit" | "type_length_limit"
    )
}

/// Built-in standard `derive` traits that cannot expand arbitrary external module references.
#[inline]
fn is_builtin_derive(name: &str) -> bool {
    matches!(
        name,
        "Clone" | "Copy" | "Debug" | "Default" | "Eq" | "Hash" | "Ord" | "PartialEq"
            | "PartialOrd"
    )
}

/// Standard formatting/assertion/literal macros that never expand arbitrary hidden module paths.
#[inline]
fn is_builtin_safe_macro(name: &str) -> bool {
    matches!(
        name,
        "assert" | "assert_eq" | "assert_ne" | "debug_assert" | "debug_assert_eq"
            | "debug_assert_ne" | "cfg" | "column" | "compile_error" | "concat" | "dbg"
            | "env" | "eprint" | "eprintln" | "file" | "format" | "format_args"
            | "include_bytes" | "include_str" | "line" | "matches" | "module_path"
            | "option_env" | "panic" | "print" | "println" | "stringify" | "todo"
            | "unimplemented" | "unreachable" | "vec" | "write" | "writeln"
    )
}

fn tokenize_non_ws<'a>(
    slice: &'a str,
    tokens: &mut cap::Vec<(TokenKind, &'a str)>,
) -> Option<()> using alloc: Alloc<'_> {
    // The lexer represents each token's byte length in u32.
    if u32::try_from(slice.len()).is_err() {
        return None;
    }
    let mut pos = 0usize;
    for tok in tokenize(slice, FrontmatterAllowed::No, Cpu::BASELINE) {
        let start = pos;
        let Ok(len) = usize::try_from(tok.len) else { return None };
        pos = pos.checked_add(len)?;
        if matches!(
            tok.kind,
            TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. }
        ) {
            continue;
        }
        if tokens.try_push((tok.kind, slice.get(start..pos)?)).is_err() {
            return None;
        }
    }
    Some(())
}

fn attr_inner_tokens<'a>(slice: &'a [(TokenKind, &'a str)]) -> &'a [(TokenKind, &'a str)] {
    let Some(open) = slice.iter().position(|&(k, _)| k == TokenKind::OpenBracket) else {
        return slice;
    };
    let close = slice.iter().rposition(|&(k, _)| k == TokenKind::CloseBracket)
        .unwrap_or(slice.len());
    slice.get(open.saturating_add(1)..close).unwrap_or(&[])
}

fn attr_is_macro_use(attr_text: &str, arena: Arena<'_>) -> Option<bool> {
    let mut tokens = scratch(arena, 0)?;
    with alloc = arena.alloc() { tokenize_non_ws(attr_text, &mut tokens)?; }
    let inner = attr_inner_tokens(tokens.as_slice());
    Some(matches!(inner.first(), Some(&(TokenKind::Ident, "macro_use"))))
}

fn meta_list_requires_eager_pull(tokens: &[(TokenKind, &str)], remaining: u8) -> bool {
    use TokenKind::*;
    // Deeply nested attribute wrappers cannot establish that a file is safe to skip.
    let Some(next) = remaining.checked_sub(1) else { return true };
    let mut depth = 0usize;
    tokens.split(|&(kind, _)| match kind {
        OpenParen | OpenBracket | OpenBrace => {
            depth = depth.saturating_add(1);
            false
        }
        CloseParen | CloseBracket | CloseBrace => {
            depth = depth.saturating_sub(1);
            false
        }
        Comma => depth == 0,
        LineComment { .. } | BlockComment { .. } | Whitespace | Frontmatter { .. } | Ident
            | InvalidIdent | RawIdent | ForcedKeywordIdent | UnknownPrefix
            | UnknownPrefixLifetime | RawLifetime | GuardedStrPrefix | Literal { .. }
            | Lifetime { .. } | Semi | Dot | At | Pound | Tilde | Question | Colon
            | Dollar | Eq | Bang | Lt | Gt | Minus | And | Or | Plus | Star | Slash | Caret
            | Percent | Unknown | Eof => false,
    }).any(|item| meta_item_requires_eager_pull(item, next))
}

fn paren_body<'a>(item: &'a [(TokenKind, &'a str)], open_pos: usize) -> Option<&'a [(TokenKind, &'a str)]> {
    use TokenKind::*;
    if !matches!(item.get(open_pos), Some((TokenKind::OpenParen, _))) {
        return None;
    }
    let tail = item.get(open_pos.checked_add(1)?..)?;
    let mut depth = 1usize;
    for (scan, &(kind, _)) in tail.iter().enumerate() {
        match kind {
            TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace => {
                depth = depth.saturating_add(1);
            }
            TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return tail.get(..scan);
                }
            }
            LineComment { .. } | BlockComment { .. } | Whitespace | Frontmatter { .. } | Ident
                | InvalidIdent | RawIdent | ForcedKeywordIdent | UnknownPrefix | UnknownPrefixLifetime
                | RawLifetime | GuardedStrPrefix | Literal { .. } | Lifetime { .. } | Semi | Comma
                | Dot | At | Pound | Tilde | Question | Colon | Dollar | Eq | Bang | Lt | Gt | Minus
                | And | Or | Plus | Star | Slash | Caret | Percent | Unknown | Eof => {}
        }
    }
    None
}

/// Fail-closed attribute check on unpulled files: returns `true` for ANY soundness root
/// (`#[no_mangle]`, `#[export_name]`, `#[used]`, `#[link_section]`, `#[global_allocator]`,
/// `#[panic_handler]`, `#[alloc_error_handler]`, `#[lang]`, `#[start]`, `#[ctor]`, `#[dtor]`,
/// `#[macro_export]`), ANY custom/proc-macro attribute (`#[my_attr]`, `#[tokio::main]`), ANY
/// non-builtin `#[derive(CustomDerive)]`, or `cfg_attr` / `unsafe(...)` wrapping any of them!
fn meta_item_requires_eager_pull(item: &[(TokenKind, &str)], remaining: u8) -> bool {
    use TokenKind::*;
    if item.is_empty() {
        return false;
    }
    let mut pos = 0usize;
    let mut last_seg: Option<&str> = None;
    let mut multi_seg = false;
    while let Some(&token) = item.get(pos) {
        match token {
            (TokenKind::Ident | TokenKind::RawIdent, word) => {
                last_seg = Some(strip_raw_prefix(word));
                pos = pos.saturating_add(1);
            }
            (TokenKind::Colon, _) => {
                if last_seg.is_some() {
                    multi_seg = true;
                }
                pos = pos.saturating_add(1);
            }
            (LineComment { .. } | BlockComment { .. } | Whitespace | Frontmatter { .. } | InvalidIdent
                | ForcedKeywordIdent | UnknownPrefix | UnknownPrefixLifetime | RawLifetime
                | GuardedStrPrefix | Literal { .. } | Lifetime { .. } | Semi | Comma | Dot | OpenParen
                | CloseParen | OpenBrace | CloseBrace | OpenBracket | CloseBracket | At | Pound
                | Tilde | Question | Dollar | Eq | Bang | Lt | Gt | Minus | And | Or | Plus | Star
                | Slash | Caret | Percent | Unknown | Eof, _) => break,
        }
    }
    let Some(seg) = last_seg else {
        return true;
    };
    if is_passive_builtin_attr(seg, multi_seg) {
        return false;
    }
    if !multi_seg && seg == "derive" {
        let Some(inner) = paren_body(item, pos) else {
            return true;
        };
        // Fail closed if any derive trait is not a built-in std/core derive.
        for segs in inner.split(|&(k, _)| k == TokenKind::Comma) {
            if !segs.is_empty() {
                let last = segs.iter().rev().find_map(|&(k, w)| {
                    matches!(k, TokenKind::Ident | TokenKind::RawIdent)
                        .then_some(strip_raw_prefix(w))
                });
                let has_path = segs.iter().any(|&(k, _)| k == TokenKind::Colon);
                if has_path || !last.is_some_and(is_builtin_derive) {
                    return true;
                }
            }
        }
        return false;
    }
    if !multi_seg && seg == "unsafe" {
        let Some(inner) = paren_body(item, pos) else {
            return true;
        };
        return meta_list_requires_eager_pull(inner, remaining);
    }
    if !multi_seg && seg == "cfg_attr" {
        let Some(inner) = paren_body(item, pos) else {
            return true;
        };
        let mut pdepth = 0usize;
        for (at, &(kind, _)) in inner.iter().enumerate() {
            match kind {
                TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace => {
                    pdepth = pdepth.saturating_add(1);
                }
                TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace => {
                    pdepth = pdepth.saturating_sub(1);
                }
                TokenKind::Comma if pdepth == 0 => {
                    let Some(attrs) = inner.get(at.saturating_add(1)..) else { return true };
                    return meta_list_requires_eager_pull(attrs, remaining);
                }
                LineComment { .. } | BlockComment { .. } | Whitespace | Frontmatter { .. } | Ident
                    | InvalidIdent | RawIdent | ForcedKeywordIdent | UnknownPrefix
                    | UnknownPrefixLifetime | RawLifetime | GuardedStrPrefix | Literal { .. }
                    | Lifetime { .. } | Semi | Comma | Dot | At | Pound | Tilde | Question | Colon
                    | Dollar | Eq | Bang | Lt | Gt | Minus | And | Or | Plus | Star | Slash | Caret
                    | Percent | Unknown | Eof => {}
            }
        }
        return true;
    }
    // Any other attribute (including `no_mangle`, `panic_handler`, `global_allocator`, `lang`,
    // `macro_export`, `used`, custom proc-macro attributes) fails closed and pulls the file!
    true
}

pub fn attr_requires_eager_pull<'f>(attr_text: &str, frame: &'f impl Provide<'f, Arena<'f>>) -> bool {
    try_attr_requires_eager_pull(attr_text, frame.provide()).unwrap_or(true)
}

fn try_attr_requires_eager_pull(attr_text: &str, arena: Arena<'_>) -> Option<bool> {
    let mut tokens = scratch(arena, 0)?;
    with alloc = arena.alloc() { tokenize_non_ws(attr_text, &mut tokens)?; }
    let inner = attr_inner_tokens(tokens.as_slice());
    Some(meta_list_requires_eager_pull(inner, 64))
}

/// Returns `true` when an `impl` header is NOT unambiguously an impl whose head `SelfTy`
/// constructor is an unqualified, non-generic-param top-level local nominal type in `local_types`.
fn impl_header_needs_eager_pull<'a, 'f>(
    sig: &'a str,
    local_types: &BTreeSet<&'a str, Alloc<'f>>,
    arena: Arena<'f>,
) -> Option<bool> {
    use TokenKind::*;
    let mut tokens = scratch(arena, 0)?;
    with alloc = arena.alloc() { tokenize_non_ws(sig, &mut tokens)?; }
    let slice = tokens.as_slice();
    let mut idx = 0usize;
    let mut bracket_depth = 0usize;
    let mut found_impl = false;
    while let Some(&token) = slice.get(idx) {
        match token {
            (TokenKind::OpenBracket, _) => bracket_depth = bracket_depth.saturating_add(1),
            (TokenKind::CloseBracket, _) => bracket_depth = bracket_depth.saturating_sub(1),
            (TokenKind::Ident, "impl") if bracket_depth == 0 => {
                found_impl = true;
                idx = idx.saturating_add(1);
                break;
            }
            (LineComment { .. } | BlockComment { .. } | Whitespace | Frontmatter { .. } | Ident
                | InvalidIdent | RawIdent | ForcedKeywordIdent | UnknownPrefix | UnknownPrefixLifetime
                | RawLifetime | GuardedStrPrefix | Literal { .. } | Lifetime { .. } | Semi | Comma
                | Dot | OpenParen | CloseParen | OpenBrace | CloseBrace | At | Pound | Tilde
                | Question | Colon | Dollar | Eq | Bang | Lt | Gt | Minus | And | Or | Plus | Star
                | Slash | Caret | Percent | Unknown | Eof, _) => {}
        }
        idx = idx.saturating_add(1);
    }
    if !found_impl {
        return Some(true);
    }
    let ends_arrow = |at: usize| {
        at.checked_sub(1)
            .and_then(|prev| slice.get(prev))
            .is_some_and(|&(kind, _)| matches!(kind, TokenKind::Minus | TokenKind::Eq))
    };
    // Collect generic parameter names from `impl<T, U: ...>` so blanket `impl<T> Trait for T`
    // is never confused with a local `struct T;`.
    let mut generic_params = scratch::<&'a str>(arena, 0)?;
    if matches!(slice.get(idx), Some((TokenKind::Lt, _))) {
        let mut depth = 0usize;
        let mut pdepth = 0usize;
        let mut expect_param = true;
        while let Some(&token) = slice.get(idx) {
            match token {
                (TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace, _) => {
                    pdepth = pdepth.saturating_add(1);
                }
                (TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace, _) => {
                    pdepth = pdepth.saturating_sub(1);
                }
                (TokenKind::Lt, _) if pdepth == 0 => {
                    depth = depth.saturating_add(1);
                    if depth == 1 {
                        expect_param = true;
                    }
                }
                (TokenKind::Gt, _) if pdepth == 0 && !ends_arrow(idx) => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        idx = idx.saturating_add(1);
                        break;
                    }
                }
                (TokenKind::Comma, _) if depth == 1 && pdepth == 0 => expect_param = true,
                (TokenKind::Colon | TokenKind::Eq, _) if depth == 1 && pdepth == 0 => {
                    expect_param = false;
                }
                (TokenKind::Ident | TokenKind::RawIdent, word)
                    if depth == 1 && pdepth == 0 && expect_param =>
                {
                    let ident = strip_raw_prefix(word);
                    if ident != "const" {
                        if (with alloc = arena.alloc() { generic_params.try_push(ident) }).is_err() {
                            return None;
                        }
                        expect_param = false;
                    }
                }
                (LineComment { .. } | BlockComment { .. } | Whitespace | Frontmatter { .. } | Ident
                    | InvalidIdent | RawIdent | ForcedKeywordIdent | UnknownPrefix
                    | UnknownPrefixLifetime | RawLifetime | GuardedStrPrefix | Literal { .. }
                    | Lifetime { .. } | Semi | Comma | Dot | At | Pound | Tilde | Question | Colon
                    | Dollar | Eq | Bang | Lt | Gt | Minus | And | Or | Plus | Star | Slash | Caret
                    | Percent | Unknown | Eof, _) => {}
            }
            idx = idx.saturating_add(1);
        }
        if depth != 0 || pdepth != 0 {
            return Some(true);
        }
    }

    let mut for_at: Option<usize> = None;
    let mut head_end = slice.len();
    let mut depth = 0usize;
    for (at, &(kind, word)) in slice.iter().enumerate().skip(idx) {
        match (kind, word) {
            (
                TokenKind::Lt | TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace,
                _,
            ) => depth = depth.saturating_add(1),
            (TokenKind::Gt, _) if !ends_arrow(at) => {
                depth = depth.saturating_sub(1);
            }
            (TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace, _) => {
                depth = depth.saturating_sub(1);
            }
            (TokenKind::Ident, "where") if depth == 0 => {
                head_end = at;
                break;
            }
            (TokenKind::Ident, "for") if depth == 0 && for_at.is_none() => {
                for_at = Some(at);
            }
            (LineComment { .. } | BlockComment { .. } | Whitespace | Frontmatter { .. } | Ident
                | InvalidIdent | RawIdent | ForcedKeywordIdent | UnknownPrefix | UnknownPrefixLifetime
                | RawLifetime | GuardedStrPrefix | Literal { .. } | Lifetime { .. } | Semi | Comma
                | Dot | At | Pound | Tilde | Question | Colon | Dollar | Eq | Bang | Gt | Minus | And
                | Or | Plus | Star | Slash | Caret | Percent | Unknown | Eof, _) => {}
        }
    }
    if depth != 0 {
        return Some(true);
    }

    // `self_slice` starts at the Self type (after `for` for trait impls, or right after `impl<...>`).
    let self_start = for_at.map_or(idx, |f| f.saturating_add(1));
    let self_slice = slice.get(self_start..head_end).unwrap_or(&[]);
    // Only consider `SelfTy` purely local if its head constructor is an unqualified identifier
    // (NOT preceded by `::`, `&`, `*`, `[`, `(`, `dyn`, etc.), NOT a generic parameter, and
    // present in top-level nominal `local_types`!
    let Some(&(TokenKind::Ident | TokenKind::RawIdent, head_word)) = self_slice.first() else {
        return Some(true);
    };
    let is_qualified = matches!(self_slice.get(1), Some(&(TokenKind::Colon, _)));
    if is_qualified {
        return Some(true);
    }
    let head_ident = strip_raw_prefix(head_word);
    if generic_params.iter().any(|&p| p == head_ident) {
        return Some(true);
    }
    Some(!local_types.contains(head_ident))
}

struct UsePathRef<'a, 'f> {
    segments: &'f [&'a str],
    first_non_kw_mod: Option<&'a str>,
    leaf: &'a str,
    alias: Option<&'a str>,
    is_glob: bool,
    has_crate_or_super_root: bool,
}

fn parse_use_paths<'a, 'f>(
    use_slice: &'a str,
    out: &mut cap::Vec<UsePathRef<'a, 'f>>,
    arena: Arena<'f>,
) -> Option<()> {
    use TokenKind::*;
    let mut tokens = scratch(arena, 0)?;
    with alloc = arena.alloc() { tokenize_non_ws(use_slice, &mut tokens)?; }
    let slice = tokens.as_slice();
    let use_pos = slice.iter().position(|&(k, w)| k == TokenKind::Ident && w == "use")?;
    let mut prefix = scratch::<&'a str>(arena, 0)?;
    let mut group_stack = scratch::<usize>(arena, 0)?;
    let mut alias: Option<&'a str> = None;
    let mut saw_as = false;
    let mut saw_star = false;
    let mut seg_pushed_since_split = false;

    // A long shared prefix followed by a wide group can otherwise allocate
    // quadratic scratch. Charge every materialized segment before reserving.
    let mut segments_left = slice.len().checked_mul(16)?;
    let mut flush_path = |prefix: &[&'a str],
                          alias: Option<&'a str>,
                          is_glob: bool,
                          out: &mut cap::Vec<UsePathRef<'a, 'f>>,
                          arena: Arena<'f>| -> Option<()> {
        if prefix.is_empty() && !is_glob {
            return Some(());
        }
        segments_left = segments_left.checked_sub(prefix.len())?;
        let has_crate_or_super_root =
            prefix.first().is_some_and(|&s| matches!(s, "crate" | "super"));
        let Ok(segs) = arena.try_put_slice(prefix) else { return None };
        let mut len = 0usize;
        let mut first_non_kw_mod = None;
        let mut leaf = "";
        for &seg in prefix.iter() {
            // Check the spelling first so r#type and r#as stay ordinary names.
            if !is_rust_keyword(seg) {
                let seg = strip_raw_prefix(seg);
                if first_non_kw_mod.is_none() {
                    first_non_kw_mod = Some(seg);
                }
                leaf = seg;
                *segs.get_mut(len)? = seg;
                len = len.checked_add(1)?;
            }
        }
        let path = UsePathRef {
            segments: segs.get(..len)?,
            first_non_kw_mod,
            leaf,
            alias,
            is_glob,
            has_crate_or_super_root,
        };
        if (with alloc = arena.alloc() { out.try_push(path) }).is_err() {
            return None;
        }
        Some(())
    };

    for &(kind, word) in slice.iter().skip(use_pos.saturating_add(1)) {
        match kind {
            TokenKind::Ident | TokenKind::RawIdent => {
                if saw_as {
                    if word != "_" && !is_rust_keyword(word) {
                        alias = Some(strip_raw_prefix(word));
                    }
                    saw_as = false;
                } else if word == "as" {
                    saw_as = true;
                } else {
                    if (with alloc = arena.alloc() { prefix.try_push(word) }).is_err() {
                        return None;
                    }
                    seg_pushed_since_split = true;
                }
            }
            TokenKind::Star => {
                saw_star = true;
                seg_pushed_since_split = true;
            }
            TokenKind::OpenBrace => {
                if group_stack.len() >= 128 || (with alloc = arena.alloc() { group_stack.try_push(prefix.len()) }).is_err() {
                    return None;
                }
                seg_pushed_since_split = false;
                saw_as = false;
                saw_star = false;
                alias = None;
            }
            TokenKind::Comma => {
                if seg_pushed_since_split || saw_star {
                    flush_path(prefix.as_slice(), alias, saw_star, out, arena)?;
                }
                let base = group_stack.last().copied().unwrap_or(0);
                prefix.truncate(base);
                seg_pushed_since_split = false;
                saw_as = false;
                saw_star = false;
                alias = None;
            }
            TokenKind::CloseBrace => {
                if seg_pushed_since_split || saw_star {
                    flush_path(prefix.as_slice(), alias, saw_star, out, arena)?;
                }
                let base = group_stack.pop()?;
                prefix.truncate(base);
                seg_pushed_since_split = false;
                saw_as = false;
                saw_star = false;
                alias = None;
            }
            TokenKind::Semi => {
                if !group_stack.is_empty() {
                    return None;
                }
                if seg_pushed_since_split || saw_star {
                    flush_path(prefix.as_slice(), alias, saw_star, out, arena)?;
                }
                return Some(());
            }
            LineComment { .. } | BlockComment { .. } | Whitespace | Frontmatter { .. } | InvalidIdent
                | ForcedKeywordIdent | UnknownPrefix | UnknownPrefixLifetime | RawLifetime
                | GuardedStrPrefix | Literal { .. } | Lifetime { .. } | Dot | OpenParen | CloseParen
                | OpenBracket | CloseBracket | At | Pound | Tilde | Question | Colon | Dollar | Eq
                | Bang | Lt | Gt | Minus | And | Or | Plus | Slash | Caret | Percent | Unknown | Eof => {}
        }
    }
    // A truncated import cannot establish that its dependencies are unused.
    None
}

fn scan_idents_and_macros_in_slice<'a>(
    slice: &'a str,
    idents_out: &mut cap::Vec<&'a str>,
    macros_out: &mut cap::Vec<&'a str>,
) -> Option<()> using alloc: Alloc<'_> {
    use TokenKind::*;
    if u32::try_from(slice.len()).is_err() {
        return None;
    }
    let mut pos = 0usize;
    let mut last_ident: Option<&'a str> = None;
    for tok in tokenize(slice, FrontmatterAllowed::No, Cpu::BASELINE) {
        let start = pos;
        let Ok(len) = usize::try_from(tok.len) else { return None };
        pos = pos.checked_add(len)?;
        match tok.kind {
            TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. } => {
                continue;
            }
            TokenKind::Ident => {
                let word = slice.get(start..pos)?;
                if !is_rust_keyword(word) {
                    if idents_out.try_push(word).is_err() {
                        return None;
                    }
                    last_ident = Some(word);
                } else {
                    last_ident = None;
                }
            }
            TokenKind::RawIdent => {
                let unraw = strip_raw_prefix(slice.get(start..pos)?);
                if !unraw.is_empty() {
                    if idents_out.try_push(unraw).is_err() {
                        return None;
                    }
                    last_ident = Some(unraw);
                } else {
                    last_ident = None;
                }
            }
            TokenKind::Bang => {
                if let Some(mac) = last_ident.take() {
                    if macros_out.try_push(mac).is_err() {
                        return None;
                    }
                }
            }
            Frontmatter { .. } | InvalidIdent | ForcedKeywordIdent | UnknownPrefix
                | UnknownPrefixLifetime | RawLifetime | GuardedStrPrefix | Literal { .. }
                | Lifetime { .. } | Semi | Comma | Dot | OpenParen | CloseParen | OpenBrace
                | CloseBrace | OpenBracket | CloseBracket | At | Pound | Tilde | Question | Colon
                | Dollar | Eq | Lt | Gt | Minus | And | Or | Plus | Star | Slash | Caret | Percent
                | Unknown | Eof => {
                last_ident = None;
            }
        }
    }
    Some(())
}

// ================================================================================================
// Causal Rule-23 Unit Tests (100% Pure Sans-IO, Deterministic Virtual Clock)
// ================================================================================================

#[cfg(test)]
mod tests {
    use core::fmt::Write as _;

    use blaze_drive::Tool;
    use blaze_engine::{Phase, Stage, Tools};
    use blaze_ids::ContentId;

    use super::*;

    type TestFrame = Erased<blaze_own::HeapArena>;

    fn test_frame() -> TestFrame {
        Erased::new(blaze_own::HeapArena::new())
    }

    #[test]
    fn nested_and_truncated_attribute_lists() {
        let frame = test_frame();
        assert!(!attr_requires_eager_pull(
            "#[cfg_attr(any(a,b), derive(Clone, Copy), inline)]", &frame,
        ));
        assert!(attr_requires_eager_pull("#[cfg_attr(any(a,b), derive(名称))]", &frame));
        assert!(attr_requires_eager_pull("#[derive(Clone, 名称", &frame));
    }

    #[test]
    fn contextual_names_survive_lazy_head_scans_and_imports() -> Result<(), &'static str> {
        let frame = test_frame();
        let mut idents = scratch(frame.arena(), 0).ok_or("frame scratch")?;
        let mut macros = scratch(frame.arena(), 0).ok_or("frame scratch")?;
        let scanned = with alloc = frame.arena().alloc() {
            scan_idents_and_macros_in_slice("union(async, await, dyn);", &mut idents, &mut macros)
        };
        scanned.ok_or("scan contextual names")?;
        assert_eq!(idents.as_slice(), &["union", "async", "await", "dyn"]);

        let mut paths = scratch(frame.arena(), 0).ok_or("frame scratch")?;
        parse_use_paths("use async::dyn::union as await;", &mut paths, frame.arena())
            .ok_or("parse contextual names")?;
        assert_eq!(paths.len(), 1);
        assert_eq!(paths[0].segments, &["async", "dyn", "union"]);
        assert_eq!(paths[0].alias, Some("await"));
        Ok(())
    }

    fn sig_name(tag: &str) -> Name {
        Name::new(Kind::Signature, ContentId::of("lazy_demand test sig", tag.as_bytes()))
    }

    fn body_name(tag: &str) -> Name {
        Name::new(Kind::BodyCheck, ContentId::of("lazy_demand test body", tag.as_bytes()))
    }

    fn impl_name(tag: &str) -> Name {
        Name::new(Kind::ImplBucket, ContentId::of("lazy_demand test impl", tag.as_bytes()))
    }

    fn file_name(path: &str) -> Name {
        Name::file(path.as_bytes())
    }

    #[test]
    fn sparse_crate_scope_only_pulls_its_members() -> Result<(), &'static str> {
        let frame = test_frame();
        let entry = ModuleSpec {
            crate_id: CrateId(u32::MAX),
            file_name: file_name("main.rs"),
            is_entry_file: true,
            has_soundness_root: false,
            has_foreign_implicit_impl: false,
            fail_closed: FailClosedScope::Crate,
            head_count: 1,
        };
        let child = ModuleSpec { file_name: file_name("child.rs"), is_entry_file: false, ..entry };
        let other = ModuleSpec { crate_id: CrateId(0), file_name: file_name("other.rs"), ..child };
        let graph = LazyModuleGraph::build(&[entry, other, child], &[], &[], &[], &frame).map_err(|_| "graph allocation")?;
        let plan = graph.solve(DemandMode::ReachableFromEntry, &frame).map_err(|_| "demand scratch")?;
        assert_eq!(plan.pulled_modules, &[true, false, true]);
        Ok(())
    }

    #[test]
    fn allocation_refusals_are_distinct_from_graph_errors() {
        let empty = blaze_own::Inline::<0>::new();
        let erased = Erased::new(&empty);
        with alloc = erased.handle() {
            let mut queue = guarded(cap::Vec::new(), erased.handle());
            let mut seen = [false];
            assert!(matches!(
                enqueue_once(0, &mut seen, &mut queue),
                Err(ReachabilityError::Allocation(AllocFailure::Refused { .. }))
            ));
            assert_eq!(seen, [false]);
            assert!(matches!(enqueue_once(1, &mut seen, &mut queue), Err(ReachabilityError::Incomplete)));
        }
        // Even an empty graph needs a terminal CSR offset.
        assert!(matches!(
            LazyModuleGraph::build(&[], &[], &[], &[], &empty),
            Err(AllocFailure::Refused { .. })
        ));
        assert!(matches!(
            StreamingCoordinator::new(&[], &[], &empty),
            Err(CycleError::Allocation(AllocFailure::Refused { .. }))
        ));
    }

    #[test]
    fn work_ids_must_be_unique_and_resolve_every_edge() {
        let frame = test_frame();
        let unit = WorkUnit {
            id: WorkUnitId(u32::MAX),
            stage: StreamStage::Heads,
            item_id: ItemId(0),
            weight: 1,
        };
        let other = WorkUnit { item_id: ItemId(1), ..unit };
        let cycle = WorkEdge { from: unit.id, to: unit.id };
        assert!(matches!(StreamingCoordinator::new(&[unit], &[cycle], &frame), Err(CycleError::Cycle)));
        assert!(matches!(StreamingCoordinator::new(&[unit, other], &[], &frame), Err(CycleError::InvalidGraph)));
        let missing = WorkUnitId(0);
        for edge in [
            WorkEdge { from: missing, to: unit.id },
            WorkEdge { from: unit.id, to: missing },
        ] {
            assert!(matches!(StreamingCoordinator::new(&[unit], &[edge], &frame), Err(CycleError::InvalidGraph)));
        }
    }

    #[test]
    fn invalid_references_and_ambiguous_items_keep_all_modules() -> Result<(), AllocFailure> {
        let frame = test_frame();
        let root = ModuleSpec {
            crate_id: CrateId(0),
            file_name: file_name("main.rs"),
            is_entry_file: true,
            has_soundness_root: false,
            has_foreign_implicit_impl: false,
            fail_closed: FailClosedScope::None,
            head_count: 1,
        };
        let modules = [root, ModuleSpec { file_name: file_name("cold.rs"), is_entry_file: false, ..root }];
        let item = ItemSpec {
            item_id: ItemId(0),
            module_id: ModuleId(0),
            head_name: None,
            is_entry_root: true,
            is_soundness_root: false,
            fail_closed_mod: false,
        };
        let verify = |items: &[ItemSpec], mod_edges: &[ModuleEdge], edges: &[ItemEdge]| -> Result<(), AllocFailure> {
            let graph = LazyModuleGraph::build(&modules, items, mod_edges, edges, &frame)?;
            let plan = graph.solve(DemandMode::ReachableFromEntry, &frame)?;
            assert_eq!(plan.pulled_modules, &[true, true]);
            assert!(plan.pulled_items.iter().all(|&pulled| pulled));
            Ok(())
        };
        verify(&[item, item], &[], &[])?;
        let ambiguous = [ItemSpec { item_id: ItemId(2), ..item }, item, item];
        let graph = LazyModuleGraph::build(&modules, &ambiguous, &[], &[], &frame)?;
        assert_eq!(graph.incremental_cone(&[ItemId(0)], &frame)?, &[ItemId(0), ItemId(2)]);
        verify(&[ItemSpec { module_id: ModuleId(u32::MAX), ..item }], &[], &[])?;
        for (from, to) in [(0, u32::MAX), (u32::MAX, 0)] {
            verify(&[item], &[ModuleEdge {
                from: ModuleId(from),
                to: ModuleId(to),
                kind: EdgeKind::ExternCrate,
            }], &[])?;
            verify(&[item], &[], &[ItemEdge { from: ItemId(from), to: ItemId(to) }])?;
        }
        Ok(())
    }

    #[test]
    fn item_cycles_only_pull_reachable_members() -> Result<(), AllocFailure> {
        let frame = test_frame();
        let module = ModuleSpec {
            crate_id: CrateId(0),
            file_name: file_name("main.rs"),
            is_entry_file: true,
            has_soundness_root: false,
            has_foreign_implicit_impl: false,
            fail_closed: FailClosedScope::None,
            head_count: 4,
        };
        let items = [0, 1, 2, 3].map(|i| ItemSpec {
            item_id: ItemId(i),
            module_id: ModuleId(0),
            head_name: None,
            is_entry_root: i == 0,
            is_soundness_root: false,
            fail_closed_mod: false,
        });
        let edges = [(0, 0), (0, 1), (0, 1), (1, 0), (2, 3), (3, 2)]
            .map(|(from, to)| ItemEdge { from: ItemId(from), to: ItemId(to) });
        let graph = LazyModuleGraph::build(&[module], &items, &[], &edges, &frame)?;
        let plan = graph.solve(DemandMode::ReachableFromEntry, &frame)?;
        assert_eq!(plan.pulled_items, &[true, true, false, false]);
        assert_eq!(graph.incremental_cone(&[ItemId(1)], &frame)?, &[ItemId(0), ItemId(1)]);
        Ok(())
    }

    #[test]
    fn streaming_rejects_disconnected_and_rooted_cycles() {
        let frame = test_frame();
        let units = [0, 1, 2].map(|id| WorkUnit {
            id: WorkUnitId(id),
            stage: StreamStage::Heads,
            item_id: ItemId(id),
            weight: 1,
        });
        let cycle = WorkEdge { from: WorkUnitId(1), to: WorkUnitId(2) };
        let back = WorkEdge { from: cycle.to, to: cycle.from };
        let root = WorkEdge { from: WorkUnitId(0), to: cycle.from };
        assert!(matches!(StreamingCoordinator::new(&units, &[cycle, back], &frame), Err(CycleError::Cycle)));
        assert!(matches!(StreamingCoordinator::new(&units, &[root, cycle, back], &frame), Err(CycleError::Cycle)));
    }

    #[test]
    fn empty_and_parallel_edges_schedule_once() -> Result<(), CycleError> {
        let frame = test_frame();
        let mut empty = StreamingCoordinator::new(&[], &[], &frame)?;
        assert!(empty.is_done());
        assert_eq!(empty.pop_next(0), None);
        assert_eq!(empty.critical_path_span(), 0);

        let a = WorkUnit { id: WorkUnitId(0), stage: StreamStage::Heads, item_id: ItemId(0), weight: u32::MAX };
        let b = WorkUnit { id: WorkUnitId(1), ..a };
        let edge = WorkEdge { from: a.id, to: b.id };
        let mut coord = StreamingCoordinator::new(&[a, b], &[edge, edge], &frame)?;
        assert_eq!(coord.critical_path_span(), 2 * u64::from(u32::MAX));
        assert_eq!(coord.pop_next(0), Some(a.id));
        assert_eq!(coord.pop_next(0), None);
        let mut woken = None;
        coord.complete(a.id, u64::MAX, 1, |child| assert!(woken.replace(child).is_none()));
        assert_eq!(woken, Some(b.id));
        assert_eq!(coord.pop_next(1), Some(b.id));
        coord.complete(b.id, 1, 2, |_| {});
        assert!(coord.is_done());
        assert_eq!(coord.sum_phase_cpu_ns(), u64::MAX);
        Ok(())
    }

    #[test]
    fn overlap_retains_full_stage_spans() {
        let metrics = StreamingMetrics {
            stage_first_start_ns: [Some(0), Some(0), None, None],
            stage_last_end_ns: [u64::MAX, u64::MAX, 0, 0],
            wall_ns: u64::MAX,
            ..StreamingMetrics::default()
        };
        assert_eq!(metrics.stage_overlap_ratio_milli(), 2_000);
    }

    /// Rule-23 Test 1a (Graph Core):
    /// Synthetic 100-module library crate + 1-fn `main()` using only 2 modules:
    /// - Asserts `lazy_modules_skipped >= 95` (exact: 99) and `lazy_heads_skipped > 0` (exact: 199).
    /// - Adds `use big_mod::*;` glob import -> fails closed and pulls `big_mod` AND its submodule!
    /// - Verifies `AllWorkspace` skips 0 modules and 0 heads!
    #[test]
    fn lazy_demand_100_modules_skips_98_and_glob_fails_closed() -> Result<(), &'static str> {
        let frame = test_frame();
        with alloc = frame.arena().alloc() {
            let mut modules = scratch(frame.arena(), 0).ok_or("frame scratch")?;
            let mut items = scratch(frame.arena(), 0).ok_or("frame scratch")?;
            let mut mod_edges = scratch(frame.arena(), 0).ok_or("frame scratch")?;
            let mut item_edges = scratch(frame.arena(), 0).ok_or("frame scratch")?;

            modules.push(ModuleSpec {
                crate_id: CrateId(0),
                file_name: file_name("app/src/main.rs"),
                is_entry_file: true,
                has_soundness_root: false,
                has_foreign_implicit_impl: false,
                fail_closed: FailClosedScope::None,
                head_count: 1,
            });
            items.push(ItemSpec {
                item_id: ItemId(0),
                module_id: ModuleId(0),
                head_name: Some(sig_name("app::main")),
                is_entry_root: true,
                is_soundness_root: false,
                fail_closed_mod: false,
            });

            modules.push(ModuleSpec {
                crate_id: CrateId(1),
                file_name: file_name("dep_lib/src/lib.rs"),
                is_entry_file: false,
                has_soundness_root: false,
                has_foreign_implicit_impl: false,
                fail_closed: FailClosedScope::None,
                head_count: 1,
            });
            mod_edges.push(ModuleEdge {
                from: ModuleId(0),
                to: ModuleId(1),
                kind: EdgeKind::ExternCrate,
            });

            for i in 0u32..100u32 {
                let mid = ModuleId(i + 2);
                let path = blaze_own::text::format(&frame, format_args!("dep_lib/src/m{i:02}.rs"));
                modules.push(ModuleSpec {
                    crate_id: CrateId(1),
                    file_name: file_name(path.as_str()),
                    is_entry_file: false,
                    has_soundness_root: false,
                    has_foreign_implicit_impl: false,
                    fail_closed: FailClosedScope::None,
                    head_count: 2,
                });
                mod_edges.push(ModuleEdge {
                    from: ModuleId(1),
                    to: mid,
                    kind: EdgeKind::SubmoduleDecl,
                });
                let tag = blaze_own::text::format(&frame, format_args!("dep_lib::m{i:02}::f"));
                items.push(ItemSpec {
                    item_id: ItemId(i + 1),
                    module_id: mid,
                    head_name: Some(sig_name(tag.as_str())),
                    is_entry_root: false,
                    is_soundness_root: false,
                    fail_closed_mod: false,
                });
            }
            let big_mod = ModuleId(52);
            let big_mod_child = ModuleId(102);
            modules.push(ModuleSpec {
                crate_id: CrateId(1),
                file_name: file_name("dep_lib/src/m50/sub.rs"),
                is_entry_file: false,
                has_soundness_root: false,
                has_foreign_implicit_impl: false,
                fail_closed: FailClosedScope::None,
                head_count: 3,
            });
            mod_edges.push(ModuleEdge {
                from: big_mod,
                to: big_mod_child,
                kind: EdgeKind::SubmoduleDecl,
            });

            item_edges.push(ItemEdge { from: ItemId(0), to: ItemId(1) });
            item_edges.push(ItemEdge { from: ItemId(0), to: ItemId(2) });

            let graph = LazyModuleGraph::build(
                modules.as_slice(),
                items.as_slice(),
                mod_edges.as_slice(),
                item_edges.as_slice(),
                &frame,
            ).map_err(|_| "graph allocation")?;
            let plan = graph.solve(DemandMode::ReachableFromEntry, &frame).map_err(|_| "demand scratch")?;
            assert!(plan.counts.lazy_modules_skipped >= 95);
            assert_eq!(plan.counts.lazy_modules_pulled, 4);
            assert_eq!(plan.counts.lazy_modules_skipped, 99);
            assert_eq!(plan.counts.lazy_heads_skipped, 98 * 2 + 3);
            assert!(!plan.pulled_modules[usize::try_from(big_mod.0).map_err(|_| "idx")?]);
            assert!(!plan.pulled_modules[usize::try_from(big_mod_child.0).map_err(|_| "idx")?]);

            mod_edges.push(ModuleEdge {
                from: ModuleId(0),
                to: big_mod,
                kind: EdgeKind::GlobImport,
            });
            let glob_graph = LazyModuleGraph::build(
                modules.as_slice(),
                items.as_slice(),
                mod_edges.as_slice(),
                item_edges.as_slice(),
                &frame,
            ).map_err(|_| "graph allocation")?;
            let glob_plan = glob_graph.solve(DemandMode::ReachableFromEntry, &frame).map_err(|_| "demand scratch")?;
            assert!(glob_plan.pulled_modules[usize::try_from(big_mod.0).map_err(|_| "idx")?]);
            assert!(glob_plan.pulled_modules[usize::try_from(big_mod_child.0).map_err(|_| "idx")?]);
            assert!(glob_plan.counts.fail_closed_globs >= 1);
            assert_eq!(glob_plan.counts.lazy_modules_skipped, 97);

            let all_plan = glob_graph.solve(DemandMode::AllWorkspace, &frame).map_err(|_| "demand scratch")?;
            assert_eq!(all_plan.counts.lazy_modules_skipped, 0);
            assert_eq!(all_plan.counts.lazy_heads_skipped, 0);
        }
        Ok(())
    }

    /// Rule-23 Test 1b (Real `FileItemsView` Source Analyzer):
    /// Outlines real Rust source files for a 100-module library crate + `main()` using only 2
    /// modules, plus checks:
    /// - `pub use m03::helper;` BEFORE `pub mod m03;` (declaration-order independence!)
    /// - `use dep_lib::m50::*;` glob import fails closed and pulls `m50.rs`!
    /// - unreferenced modules with plain items are never read from disk!
    #[test]
    fn source_analyzer_100_modules_skips_unreferenced_and_pulls_glob_and_reexports() -> Result<(), &'static str> {
        let frame = test_frame();

        let mut lib_src = blaze_own::String::new_in(&frame);
        // Intentionally write `pub use m03::f03 as reexported_f03;` BEFORE `pub mod m03;`!
        writeln!(lib_src, "pub use m03::f03 as reexported_f03;").map_err(|_| "write test source")?;
        let mut child_names = scratch(frame.arena(), 100).ok_or("frame scratch")?;
        let mut mod_paths = scratch(frame.arena(), 100).ok_or("frame scratch")?;
        let mut mod_srcs = scratch(frame.arena(), 100).ok_or("frame scratch")?;
        with alloc = frame.arena().alloc() {
            for i in 0u32..100u32 {
                writeln!(lib_src, "pub mod m{i:02};").map_err(|_| "write test source")?;
                let p = blaze_own::text::format(&frame, format_args!("dep_lib/src/m{i:02}.rs"));
                let p_str: &str = p.into_bump_str();
                mod_paths.push(p_str);
                child_names.push(file_name(p_str));
                let s = blaze_own::text::format(&frame, format_args!("pub fn f{i:02}() -> u32 {{ {i} }}\n"));
                let s_str: &str = s.into_bump_str();
                mod_srcs.push(s_str);
            }
        }
        let main_two = "use dep_lib::m00::f00;\nfn main() { let _ = f00() + dep_lib::m01::f01(); }\n";
        let main_reexport =
            "use dep_lib::m00::f00;\nfn main() { let _ = f00() + dep_lib::reexported_f03(); }\n";
        let main_glob =
            "use dep_lib::m00::f00;\nuse dep_lib::m50::*;\nfn main() { let _ = f00() + dep_lib::m01::f01(); }\n";

        fn run_case<'f>(
            main_src: &str,
            lib_src: &str,
            mod_paths: &[&str],
            mod_srcs: &[&str],
            child_names: &[Name],
            frame: &'f TestFrame,
        ) -> Result<DemandPlan<'f>, &'static str> {
            let arena_alloc = frame.arena().alloc();
            with alloc = arena_alloc {
                let mut all_paths = scratch(frame.arena(), 102).ok_or("frame scratch")?;
                let mut all_texts = scratch(frame.arena(), 102).ok_or("frame scratch")?;
                all_paths.push("app/src/main.rs");
                all_texts.push(main_src);
                all_paths.push("dep_lib/src/lib.rs");
                all_texts.push(lib_src);
                for i in 0..100 {
                    all_paths.push(mod_paths[i]);
                    all_texts.push(mod_srcs[i]);
                }

                let mut encoded_views = scratch(frame.arena(), 102).ok_or("frame scratch")?;
                for i in 0..102 {
                    let outline = blaze_zir::file_items::outline(
                        all_texts[i],
                        blaze_surface::Edition::E2024,
                        arena_alloc,
                    );
                    let bytes = outline
                        .to_file_items(
                            all_texts[i],
                            ContentId::of("lazy_demand source test", all_texts[i].as_bytes()),
                            arena_alloc,
                        )
                        .map_err(|_| "outline serializes")?;
                    encoded_views.push(bytes);
                }

                let mut inputs = scratch(frame.arena(), 102).ok_or("frame scratch")?;
                for i in 0..102 {
                    let view = FileItemsView::read(&encoded_views[i]).map_err(|_| "view reads")?;
                    let sig_count = u32::try_from(view.len()).unwrap_or(u32::MAX);
                    let children: &[Name] = if i == 1 { child_names } else { &[] };
                    inputs.push(OutlinedModuleInput {
                        file_name: file_name(all_paths[i]),
                        path: all_paths[i],
                        crate_id: if i == 0 { CrateId(0) } else { CrateId(1) },
                        crate_name: if i == 0 { "app" } else { "dep_lib" },
                        crate_aliases: &[],
                        is_entry_file: i == 0,
                        is_crate_root: i == 0 || i == 1,
                        view,
                        child_files: children,
                        sig_count,
                    });
                }

                let mut reads = 0u32;
                let plan = analyze_outlined_modules(
                    inputs.as_slice(),
                    &["main"],
                    DemandMode::ReachableFromEntry,
                    |idx| {
                        reads = reads.saturating_add(1);
                        Some(all_texts[idx])
                    },
                    frame,
                )
                .ok_or("analyze succeeds")?;
                assert!(reads <= 6, "lazy analyzer must not read unreferenced module texts (reads={reads})");
                Ok(plan)
            }
        }

        let plan_two = run_case(
            main_two,
            lib_src.as_str(),
            mod_paths.as_slice(),
            mod_srcs.as_slice(),
            child_names.as_slice(),
            &frame,
        )?;
        assert!(plan_two.counts.lazy_modules_skipped >= 95);
        assert_eq!(plan_two.counts.lazy_modules_skipped, 98);
        assert!(plan_two.counts.lazy_heads_skipped >= 98);
        assert!(plan_two.skipped_module_files.binary_search(&file_name("dep_lib/src/m50.rs")).is_ok());

        let plan_reexport = run_case(
            main_reexport,
            lib_src.as_str(),
            mod_paths.as_slice(),
            mod_srcs.as_slice(),
            child_names.as_slice(),
            &frame,
        )?;
        assert!(
            plan_reexport.pulled_module_files.binary_search(&file_name("dep_lib/src/m03.rs")).is_ok(),
            "`pub use m03::f03 as reexported_f03;` preceding `pub mod m03;` MUST pull m03.rs"
        );
        assert_eq!(plan_reexport.counts.lazy_modules_skipped, 98);

        let plan_glob = run_case(
            main_glob,
            lib_src.as_str(),
            mod_paths.as_slice(),
            mod_srcs.as_slice(),
            child_names.as_slice(),
            &frame,
        )?;
        assert!(
            plan_glob.pulled_module_files.binary_search(&file_name("dep_lib/src/m50.rs")).is_ok(),
            "glob import `use dep_lib::m50::*;` MUST fail closed and pull m50.rs"
        );
        assert_eq!(plan_glob.counts.lazy_modules_skipped, 97);
        assert!(plan_glob.counts.fail_closed_globs >= 1);
        Ok(())
    }

    /// Rule-23 Test 2 (Streaming Overlap — Zero Global Phase Barrier):
    /// 8-crate DAG with 1 slow leaf crate (500ms in `Names`) + 7 independent fast crates (5ms each
    /// in `Names`/`Heads`/`Bodies`).
    /// Asserts ALL 7 fast crates complete `Names -> Heads -> Bodies` BEFORE the slow crate finishes
    /// `Names`, `overlap_events >= 14`, `stage_overlap_ratio_milli > 1000`, and `wall_ns == 540ms`
    /// (`Max(critical_path)`, never `Sum(phases)`!).
    #[test]
    fn streaming_8_crate_dag_fast_crates_finish_bodies_before_slow_leaf_finishes_names() -> Result<(), &'static str> {
        let frame = test_frame();
        let mut units = scratch(frame.arena(), 24).ok_or("frame scratch")?;
        let mut edges = scratch(frame.arena(), 16).ok_or("frame scratch")?;
        let mut durations_ns = scratch(frame.arena(), 24).ok_or("frame scratch")?;

        with alloc = frame.arena().alloc() {
            for c in 0u32..8u32 {
                let base = c * 3;
                let (names_ms, heads_ms, bodies_ms) = if c == 0 {
                    (500u32, 20u32, 20u32)
                } else {
                    (5u32, 5u32, 5u32)
                };
                units.push(WorkUnit {
                    id: WorkUnitId(base),
                    stage: StreamStage::Names,
                    item_id: ItemId(c),
                    weight: names_ms,
                });
                durations_ns.push(u64::from(names_ms) * 1_000_000);
                units.push(WorkUnit {
                    id: WorkUnitId(base + 1),
                    stage: StreamStage::Heads,
                    item_id: ItemId(c),
                    weight: heads_ms,
                });
                durations_ns.push(u64::from(heads_ms) * 1_000_000);
                units.push(WorkUnit {
                    id: WorkUnitId(base + 2),
                    stage: StreamStage::Bodies,
                    item_id: ItemId(c),
                    weight: bodies_ms,
                });
                durations_ns.push(u64::from(bodies_ms) * 1_000_000);

                edges.push(WorkEdge { from: WorkUnitId(base), to: WorkUnitId(base + 1) });
                edges.push(WorkEdge { from: WorkUnitId(base + 1), to: WorkUnitId(base + 2) });
            }
        }
        let mut coord = StreamingCoordinator::new(units.as_slice(), edges.as_slice(), &frame)
            .map_err(|_| "acyclic 8-crate DAG")?;

        const WORKERS: usize = 4;
        let mut worker_slot: [Option<(WorkUnitId, u64, u64)>; WORKERS] = [None; WORKERS];
        let mut done_at_ns = [0u64; 24];
        let mut now_ns = 0u64;

        while !coord.is_done() {
            for slot in worker_slot.iter_mut() {
                if slot.is_some() {
                    continue;
                }
                if let Some(uid) = coord.pop_next(now_ns) {
                    let dur = durations_ns[usize::try_from(uid.0).map_err(|_| "idx")?];
                    *slot = Some((uid, dur, now_ns + dur));
                }
            }
            let next_t = worker_slot
                .iter()
                .filter_map(|s| s.map(|(_, _, end)| end))
                .min()
                .ok_or("at least one worker active")?;
            now_ns = next_t;
            for slot in worker_slot.iter_mut() {
                if let Some((uid, dur, _)) = (*slot).filter(|&(_, _, end)| end <= now_ns) {
                    *slot = None;
                    let mut woken = None;
                    coord.complete(uid, dur, now_ns, |child| {
                        assert!(woken.replace(child).is_none());
                    });
                    assert_eq!(woken, (uid.0 % 3 != 2).then_some(WorkUnitId(uid.0 + 1)));
                    done_at_ns[usize::try_from(uid.0).map_err(|_| "idx")?] = now_ns;
                }
            }
        }

        let slow_names_done = done_at_ns[0];
        assert_eq!(slow_names_done, 500_000_000);
        for c in 1usize..8usize {
            let fast_bodies_done = done_at_ns[c * 3 + 2];
            assert!(
                fast_bodies_done < slow_names_done,
                "fast crate {c} MUST finish Bodies ({fast_bodies_done}ns) BEFORE slow leaf finishes Names ({slow_names_done}ns)"
            );
        }

        let m = coord.metrics();
        assert!(m.overlap_events >= 14);
        assert!(
            m.stage_overlap_ratio_milli() > 1_000,
            "true cross-stage wall overlap MUST exceed 1.000x (got {} milli)",
            m.stage_overlap_ratio_milli()
        );
        let cpu_ratio = pipeline_overlap_ratio_milli(coord.sum_phase_cpu_ns(), m.wall_ns);
        assert!(cpu_ratio > 1_000);
        assert_eq!(m.wall_ns, 540_000_000);
        Ok(())
    }

    /// Rule-23 Test 3 (Store-Key Invariance, Rule 21):
    /// Proves every task kept under `ReachableFromEntry` has byte-for-byte identical
    /// `(Name, source, task.key)` to `AllWorkspace`.
    #[test]
    fn store_keys_under_reachable_from_entry_match_all_workspace_byte_for_byte() -> Result<(), &'static str> {
        let frame = test_frame();
        let tools = Tools([Tool(ContentId([0xA5; 32])); blaze_drive::key::KINDS]);

        let mut modules = scratch(frame.arena(), 0).ok_or("frame scratch")?;
        let mut items = scratch(frame.arena(), 0).ok_or("frame scratch")?;
        let mut planned_all = scratch(frame.arena(), 0).ok_or("frame scratch")?;

        with alloc = frame.arena().alloc() {
            for m in 0u32..10u32 {
                let p = blaze_own::text::format(&frame, format_args!("lib/src/m{m:02}.rs"));
                let fname = file_name(p.as_str());
                let sname = sig_name(p.as_str());
                let bname = body_name(p.as_str());
                let src = ContentId::of("sig source", p.as_bytes());
                modules.push(ModuleSpec {
                    crate_id: CrateId(if m == 0 { 0 } else { 1 }),
                    file_name: fname,
                    is_entry_file: m == 0,
                    has_soundness_root: false,
                    has_foreign_implicit_impl: false,
                    fail_closed: FailClosedScope::None,
                    head_count: 1,
                });
                items.push(ItemSpec {
                    item_id: ItemId(m),
                    module_id: ModuleId(m),
                    head_name: Some(sname),
                    is_entry_root: m == 0,
                    is_soundness_root: false,
                    fail_closed_mod: false,
                });
                planned_all.push(Planned {
                    name: sname,
                    phase: Phase::new(Stage::Heads, 0),
                    source: src,
                    file: fname,
                });
                planned_all.push(Planned {
                    name: bname,
                    phase: Phase::new(Stage::Bodies, 0),
                    source: src,
                    file: fname,
                });
            }
            planned_all.push(Planned {
                name: impl_name("lib"),
                phase: Phase::new(Stage::Heads, 0),
                source: ContentId::of("impl source", b"lib"),
                file: file_name("lib/src/m01.rs"),
            });
        }
        let item_edges = [ItemEdge { from: ItemId(0), to: ItemId(1) }];
        let graph = LazyModuleGraph::build(
            modules.as_slice(),
            items.as_slice(),
            &[],
            &item_edges,
            &frame,
        ).map_err(|_| "graph allocation")?;
        let reach_plan = graph.solve(DemandMode::ReachableFromEntry, &frame).map_err(|_| "demand scratch")?;
        let all_plan = graph.solve(DemandMode::AllWorkspace, &frame).map_err(|_| "demand scratch")?;

        let (kept_reach, skipped_reach) =
            filter_planned_by_demand(&reach_plan, planned_all.as_slice(), &frame).map_err(|_| "demand scratch")?;
        let (kept_all, skipped_all) =
            filter_planned_by_demand(&all_plan, planned_all.as_slice(), &frame).map_err(|_| "demand scratch")?;

        assert_eq!(skipped_reach, 8);
        assert_eq!(skipped_all, 0);

        for task in kept_reach.iter() {
            let matched = kept_all
                .iter()
                .find(|other| other.name == task.name)
                .ok_or("every kept task must exist in AllWorkspace")?;
            assert_eq!(task.phase, matched.phase);
            assert_eq!(task.source, matched.source);
            assert_eq!(task.file, matched.file);
            assert_eq!(
                tools.key(task.name, &task.source).0.0,
                tools.key(matched.name, &matched.source).0.0,
            );
        }
        Ok(())
    }

    /// Rule-23 Test 4 (Causal Partition-Invariance Law):
    /// Compares 1 mega-module/crate (`|C|=1, |F|=1`) vs 20 split modules across 4 crates
    /// (`|C|=4, |F|=20`) with the EXACT SAME 20-item DAG `G_item`.
    /// Proves:
    /// 1. Identical reachable `ItemId` sets AND identical `pulled_head_names`!
    /// 2. Identical minimal `incremental_cone(&[ItemId(7)])` independent of `|C|` and `|F|`!
    /// 3. Identical item-granular `StreamingCoordinator` (driven directly from `plan.pulled_items`)
    ///    dispatch order, critical-path span `T_∞(G_item)`, and 4-worker wall time `T_p`!
    #[test]
    fn partition_invariance_1_mega_module_matches_20_split_modules() -> Result<(), &'static str> {
        let frame = test_frame();

        let item_edges = [
            ItemEdge { from: ItemId(0), to: ItemId(1) },
            ItemEdge { from: ItemId(0), to: ItemId(2) },
            ItemEdge { from: ItemId(0), to: ItemId(3) },
            ItemEdge { from: ItemId(0), to: ItemId(4) },
            ItemEdge { from: ItemId(1), to: ItemId(5) },
            ItemEdge { from: ItemId(2), to: ItemId(6) },
            ItemEdge { from: ItemId(3), to: ItemId(7) },
            ItemEdge { from: ItemId(4), to: ItemId(8) },
            ItemEdge { from: ItemId(9), to: ItemId(10) },
            ItemEdge { from: ItemId(10), to: ItemId(11) },
        ];

        fn build_graph<'f>(split: bool, item_edges: &[ItemEdge], frame: &'f TestFrame) -> Result<LazyModuleGraph<&'f TestFrame>, &'static str> {
            with alloc = frame.arena().alloc() {
                let mut modules = scratch(frame.arena(), 0).ok_or("frame scratch")?;
                let mut items = scratch(frame.arena(), 0).ok_or("frame scratch")?;
                if split {
                    for m in 0u32..20u32 {
                        let p = blaze_own::text::format(frame, format_args!("split/src/m{m:02}.rs"));
                        modules.push(ModuleSpec {
                            crate_id: CrateId(m / 5),
                            file_name: file_name(p.as_str()),
                            is_entry_file: m == 0,
                            has_soundness_root: false,
                            has_foreign_implicit_impl: false,
                            fail_closed: FailClosedScope::None,
                            head_count: 1,
                        });
                    }
                } else {
                    modules.push(ModuleSpec {
                        crate_id: CrateId(0),
                        file_name: file_name("mega/src/main.rs"),
                        is_entry_file: true,
                        has_soundness_root: false,
                        has_foreign_implicit_impl: false,
                        fail_closed: FailClosedScope::None,
                        head_count: 20,
                    });
                }

                for i in 0u32..20u32 {
                    let mid = if split { ModuleId(i) } else { ModuleId(0) };
                    let tag = blaze_own::text::format(frame, format_args!("item_{i:02}"));
                    items.push(ItemSpec {
                        item_id: ItemId(i),
                        module_id: mid,
                        head_name: Some(sig_name(tag.as_str())),
                        is_entry_root: i == 0,
                        is_soundness_root: false,
                        fail_closed_mod: false,
                    });
                }

                LazyModuleGraph::build(
                    modules.as_slice(),
                    items.as_slice(),
                    &[],
                    item_edges,
                    frame,
                ).map_err(|_| "graph allocation")
            }
        }

        fn build_streaming_from_plan<'f>(
            plan: &DemandPlan<'_>,
            item_edges: &[ItemEdge],
            frame: &'f TestFrame,
        ) -> Result<StreamingCoordinator<&'f TestFrame>, &'static str> {
            with alloc = frame.arena().alloc() {
                let mut units = scratch(frame.arena(), 0).ok_or("frame scratch")?;
                let mut edges = scratch(frame.arena(), 0).ok_or("frame scratch")?;
                for (idx, &pulled) in plan.pulled_items.iter().enumerate() {
                    if !pulled {
                        continue;
                    }
                    let i = u32::try_from(idx).map_err(|_| "small")?;
                    let w = 10 + (i % 5) * 3;
                    let base = i * 3;
                    units.push(WorkUnit { id: WorkUnitId(base), stage: StreamStage::Names, item_id: ItemId(i), weight: w });
                    units.push(WorkUnit { id: WorkUnitId(base + 1), stage: StreamStage::Heads, item_id: ItemId(i), weight: w });
                    units.push(WorkUnit { id: WorkUnitId(base + 2), stage: StreamStage::Bodies, item_id: ItemId(i), weight: w * 2 });
                    edges.push(WorkEdge { from: WorkUnitId(base), to: WorkUnitId(base + 1) });
                    edges.push(WorkEdge { from: WorkUnitId(base + 1), to: WorkUnitId(base + 2) });
                }
                for e in item_edges.iter() {
                    let from_idx = usize::try_from(e.from.0).map_err(|_| "idx")?;
                    let to_idx = usize::try_from(e.to.0).map_err(|_| "idx")?;
                    if plan.pulled_items[from_idx] && plan.pulled_items[to_idx] {
                        edges.push(WorkEdge {
                            from: WorkUnitId(e.to.0 * 3 + 1),
                            to: WorkUnitId(e.from.0 * 3 + 2),
                        });
                    }
                }
                StreamingCoordinator::new(units.as_slice(), edges.as_slice(), frame).map_err(|_| "acyclic")
            }
        }

        let mega_graph = build_graph(false, &item_edges, &frame)?;
        let split_graph = build_graph(true, &item_edges, &frame)?;

        let mega_plan = mega_graph.solve(DemandMode::ReachableFromEntry, &frame).map_err(|_| "demand scratch")?;
        let split_plan = split_graph.solve(DemandMode::ReachableFromEntry, &frame).map_err(|_| "demand scratch")?;
        assert_eq!(mega_plan.pulled_items, split_plan.pulled_items);
        assert_eq!(
            mega_plan.pulled_head_names,
            split_plan.pulled_head_names,
            "pulled_head_names MUST be partition-invariant (9 heads in both 1 mega-file and 20 split files)"
        );
        assert_eq!(mega_plan.pulled_head_names.len(), 9);

        let mega_cone = mega_graph.incremental_cone(&[ItemId(7)], &frame).map_err(|_| "demand scratch")?;
        let split_cone = split_graph.incremental_cone(&[ItemId(7)], &frame).map_err(|_| "demand scratch")?;
        assert_eq!(mega_cone, &[ItemId(0), ItemId(3), ItemId(7)]);
        assert_eq!(mega_cone, split_cone);

        let mega_coord = build_streaming_from_plan(&mega_plan, &item_edges, &frame)?;
        let split_coord = build_streaming_from_plan(&split_plan, &item_edges, &frame)?;

        fn sim_run<'f>(
            mut coord: StreamingCoordinator<&'f TestFrame>,
            frame: &'f TestFrame,
            order: &mut cap::Vec<(ItemId, StreamStage)>,
        ) -> Result<(u64, u64), &'static str> {
            let span = coord.critical_path_span();
            let mut slots: [Option<(WorkUnitId, u64, u64)>; 4] = [None; 4];
            let mut now = 0u64;
            while !coord.is_done() {
                for slot in slots.iter_mut() {
                    if slot.is_some() {
                        continue;
                    }
                    if let Some(uid) = coord.pop_next(now) {
                        let u = *coord.unit(uid).ok_or("unit")?;
                        with alloc = frame.arena().alloc() { order.push((u.item_id, u.stage)); }
                        let dur = u64::from(u.weight) * 1_000_000;
                        *slot = Some((uid, dur, now + dur));
                    }
                }
                let next_t = slots.iter().filter_map(|s| s.map(|(_, _, end)| end)).min().ok_or("active")?;
                now = next_t;
                for slot in slots.iter_mut() {
                    if let Some((uid, dur, _)) = (*slot).filter(|&(_, _, end)| end <= now) {
                        *slot = None;
                        coord.complete(uid, dur, now, |_| {});
                    }
                }
            }
            Ok((span, coord.metrics().wall_ns))
        }

        let mut mega_order = scratch(frame.arena(), 0).ok_or("frame scratch")?;
        let mut split_order = scratch(frame.arena(), 0).ok_or("frame scratch")?;
        let (mega_span, mega_wall) = sim_run(mega_coord, &frame, &mut mega_order)?;
        let (split_span, split_wall) = sim_run(split_coord, &frame, &mut split_order)?;
        assert_eq!(mega_span, split_span);
        assert_eq!(mega_wall, split_wall);
        assert_eq!(mega_order.as_slice(), split_order.as_slice());
        Ok(())
    }

    #[test]
    fn profile_line_emits_required_lazy_demand_and_overlap_counters() -> Result<(), &'static str> {
        let frame = test_frame();
        let mut buf = blaze_own::String::new_in(&frame);
        let counts = LazyDemandCounts {
            lazy_modules_pulled: 4,
            lazy_modules_skipped: 98,
            lazy_heads_skipped: 196,
            fail_closed_globs: 1,
            fail_closed_macros: 0,
        };
        let ratio = pipeline_overlap_ratio_milli(3_420_000_000, 1_000_000_000);
        assert_eq!(ratio, 3_420);
        format_profile_line(counts, ratio, 1_850, 7, &mut buf).map_err(|_| "write")?;
        let s = buf.as_str();
        assert!(s.contains("lazy_modules_pulled=4"));
        assert!(s.contains("lazy_modules_skipped=98"));
        assert!(s.contains("lazy_heads_skipped=196"));
        assert!(s.contains("pipeline_overlap_ratio=3.420"));
        assert!(s.contains("stage_overlap=1.850"));
        assert!(s.contains("overlap_waves=7"));
        Ok(())
    }
}
