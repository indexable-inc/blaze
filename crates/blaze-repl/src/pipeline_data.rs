//! Workspace relational data model, Datalog-complete graph combinators (`fixpoint`,
//! `reachable_from`, iterative Tarjan `sccs`), and dual `blaze-tab` / TTY table renderers.
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, zero stored allocators
//! (`CompactVec` / `CompactString` with `DropWith<Alloc<'_>>`).

#![blaze::sans_io]

use core::alloc::Allocator;
use crate::MAX_PREALLOC;
use core::cmp::Ordering;
use core::fmt;

use blaze_data::{Int, Map, Value};
use blaze_own::cap::{BTreeMap, BTreeSet, CompactString, CompactVec, Heap4};
use blaze_own::{Alloc, DropWith, FixedString, replace_linear};
// Value<B> requires allocator-generic storage at the blaze-data boundary.
use blaze_own::{String as DataString, Vec as DataVec};

/// Linear-preserving counterpart to `slice::sort_unstable_by`: permutes elements in place
/// without dropping any element.
#[inline]
pub(crate) fn sort_linear_by<T, F: FnMut(&T, &T) -> Ordering>(
    #[blaze::consumes] slice: &mut [T],
    compare: F,
) {
    slice.sort_unstable_by(compare);
}

/// Maximum workspace crates indexed in one catalog (Rule 18 bounded work).
pub const MAX_CATALOG_CRATES: usize = 4096;

/// Maximum monotone fixpoint iterations before refusing non-termination (Rule 18).
pub const MAX_FIXPOINT_ITERS: usize = 4096;

/// Output presentation format over ONE typed core (dual front-end rule):
/// - [`OutputFormat::Tab`]: token-efficient `blaze-tab` (columnar header once + compact rows,
///   zero ANSI, zero verbose repeated-key JSON) — default for non-TTY `blaze repl`, `blaze eval`,
///   and `blaze_eval` MCP.
/// - [`OutputFormat::Tty`]: clean aligned human table over the exact same typed rows — default
///   for interactive TTY `blaze repl`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum OutputFormat {
    #[default]
    Tab,
    Tty,
}

impl OutputFormat {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Tab => "tab",
            Self::Tty => "tty",
        }
    }

    pub fn parse(s: &str) -> Option<Self> {
        match s {
            "tab" => Some(Self::Tab),
            "tty" => Some(Self::Tty),
            _ => None,
        }
    }
}

/// Metadata for a single workspace crate (zero stored allocator).
#[blaze::linear]
pub struct CrateRecord {
    pub name: CompactString,
    pub path: CompactString,
    pub edition: CompactString,
    pub is_proc_macro: bool,
    pub has_bin: bool,
    pub has_lib: bool,
    pub deps: CompactVec<CompactString>,
}

impl CrateRecord {
    /// Construct a new crate record with owned copies in `alloc`.
    pub fn new_in(
        name: &str,
        path: &str,
        edition: &str,
        is_proc_macro: bool,
        has_bin: bool,
        has_lib: bool,
        deps: &[&str],
    ) -> Self using alloc: Alloc<'_> {
        let mut dep_vec = CompactVec::with_capacity(deps.len().min(MAX_CATALOG_CRATES));
        let mut seen = BTreeSet::new();
        for &d in deps {
            push_unique_ustr(&mut dep_vec, &mut seen, d);
        }
        seen.free();
        Self {
            name: CompactString::from_str(name),
            path: CompactString::from_str(path),
            edition: CompactString::from_str(edition),
            is_proc_macro,
            has_bin,
            has_lib,
            deps: dep_vec,
        }
    }

    /// Deep-clone into `alloc`.
    pub fn clone_in(&self) -> Self using alloc: Alloc<'_> {
        let mut deps = CompactVec::with_capacity(self.deps.len().min(MAX_CATALOG_CRATES));
        for d in self.deps.iter() {
            deps.push(CompactString::from_str(d.as_str()));
        }
        Self {
            name: CompactString::from_str(self.name.as_str()),
            path: CompactString::from_str(self.path.as_str()),
            edition: CompactString::from_str(self.edition.as_str()),
            is_proc_macro: self.is_proc_macro,
            has_bin: self.has_bin,
            has_lib: self.has_lib,
            deps,
        }
    }

    /// Whether this crate directly depends on `dep_name`.
    pub fn depends_on(&self, dep_name: &str) -> bool {
        self.deps.iter().any(|d| d.as_str() == dep_name)
    }

    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.name.free();
        self.path.free();
        self.edition.free();
        self.deps.drop_with_alloc_elems(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for CrateRecord {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        with alloc = alloc { self.free() }
    }
}

impl fmt::Debug for CrateRecord {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CrateRecord")
            .field("name", &self.name.as_str())
            .field("path", &self.path.as_str())
            .field("edition", &self.edition.as_str())
            .field("is_proc_macro", &self.is_proc_macro)
            .field("has_bin", &self.has_bin)
            .field("has_lib", &self.has_lib)
            .field("deps_len", &self.deps.len())
            .finish()
    }
}

/// Indexed workspace package graph with deterministic topological ordering and BLAKE3 fingerprint
/// (zero stored allocator).
#[blaze::linear]
pub struct WorkspaceCatalog {
    crates: CompactVec<CrateRecord>,
    /// Deterministic topological order (dependencies before dependents; alphabetical tie-break).
    topo_order: CompactVec<usize>,
    /// Inverse permutation of the catalog's topological order.
    topo_rank: CompactVec<usize>,
    /// Workspace-internal direct dependency count per crate.
    ws_deps_count: CompactVec<usize>,
    /// Reverse edges shared by Kahn's algorithm and reverse dependency queries.
    dependents: CompactVec<CompactVec<usize>>,
    /// 32-byte BLAKE3 digest over all crate metadata and edges (for `.blzrepl` freshness).
    fingerprint: [u8; 32],
}

impl WorkspaceCatalog {
    /// Construct an empty catalog with zero allocations.
    pub const fn empty() -> Self {
        Self {
            crates: CompactVec::new(),
            topo_order: CompactVec::new(),
            topo_rank: CompactVec::new(),
            ws_deps_count: CompactVec::new(),
            dependents: CompactVec::new(),
            fingerprint: [0u8; 32],
        }
    }

    /// Build an indexed catalog from `crates`, computing deterministic topological order,
    /// direct dep/rdep degrees, and BLAKE3 workspace fingerprint.
    pub fn from_crates(
        mut crates: CompactVec<CrateRecord>,
    ) -> Self using alloc: Alloc<'_> {
        // Canonicalize base ordering by crate name for 100% deterministic indices & fingerprint.
        sort_linear_by(crates.as_mut_slice(), |a, b| a.name.as_str().cmp(b.name.as_str()));

        let n = crates.len().min(MAX_CATALOG_CRATES);
        while crates.len() > n {
            if let Some(extra) = crates.pop() {
                extra.free();
            }
        }

        let mut ws_deps_count = CompactVec::from_elem(0usize, n);
        let mut dependents = CompactVec::with_capacity(n.min(MAX_CATALOG_CRATES));
        for _ in 0..n {
            dependents.push(CompactVec::new());
        }

        // Build in-degree = number of workspace dependencies of crate `i` (so leaves have 0).
        for (i, (krate, degree)) in crates.iter().zip(ws_deps_count.as_mut_slice()).enumerate() {
            for dep in krate.deps.iter() {
                if let Ok(dep_idx) = crates
                    .as_slice()
                    .binary_search_by(|c| c.name.as_str().cmp(dep.as_str()))
                {
                    if dep_idx != i {
                        if let Some(edges) = dependents.as_mut_slice().get_mut(dep_idx) {
                            *degree += 1;
                            edges.push(i);
                        }
                    }
                }
            }
        }

        // Kahn's algorithm with deterministic alphabetical tie-breaking (indices are name-sorted).
        let mut in_degree = ws_deps_count.clone_in();
        let mut ready = Heap4::new();
        for (idx, &degree) in in_degree.iter().enumerate() {
            if degree == 0 {
                ready.push(idx);
            }
        }
        let mut topo_order = CompactVec::with_capacity(n.min(MAX_CATALOG_CRATES));
        let mut topo_rank = CompactVec::from_elem(usize::MAX, n);
        let mut first_unplaced = 0;
        while topo_order.len() < n {
            let chosen = match ready.pop() {
                Some(idx) => idx,
                None => {
                    // Break cycles in alphabetical order without rescanning earlier nodes.
                    while topo_rank.get(first_unplaced).is_some_and(|&rank| rank != usize::MAX) {
                        first_unplaced += 1;
                    }
                    first_unplaced
                }
            };
            let Some(rank) = topo_rank.as_mut_slice().get_mut(chosen) else { break };
            *rank = topo_order.len();
            topo_order.push(chosen);
            for &j in dependents.get(chosen).into_iter().flat_map(|edges| edges.iter()) {
                if topo_rank.get(j) == Some(&usize::MAX) {
                    let Some(degree) = in_degree.as_mut_slice().get_mut(j) else { break };
                    *degree = degree.saturating_sub(1);
                    if *degree == 0 {
                        ready.push(j);
                    }
                }
            }
        }

        ready.free();
        in_degree.free();

        let fingerprint = compute_catalog_fingerprint(crates.as_slice());

        Self { crates, topo_order, topo_rank, ws_deps_count, dependents, fingerprint }
    }

    pub fn len(&self) -> usize {
        self.crates.len()
    }

    pub fn is_empty(&self) -> bool {
        self.crates.is_empty()
    }

    pub fn crates(&self) -> &[CrateRecord] {
        self.crates.as_slice()
    }

    pub fn get(&self, idx: usize) -> Option<&CrateRecord> {
        self.crates.as_slice().get(idx)
    }

    pub fn index_of(&self, name: &str) -> Option<usize> {
        self.crates
            .as_slice()
            .binary_search_by(|c| c.name.as_str().cmp(name))
            .ok()
    }

    pub fn topo_order(&self) -> &[usize] {
        self.topo_order.as_slice()
    }

    pub fn topo_rank(&self, idx: usize) -> usize {
        self.topo_rank.as_slice().get(idx).copied().unwrap_or(usize::MAX)
    }

    pub fn ws_deps_count(&self, idx: usize) -> usize {
        self.ws_deps_count.as_slice().get(idx).copied().unwrap_or(0)
    }

    pub fn ws_rdeps_count(&self, idx: usize) -> usize {
        self.dependents.get(idx).map_or(0, |edges| edges.len())
    }

    pub const fn fingerprint(&self) -> [u8; 32] {
        self.fingerprint
    }

    /// Resolve a slice of workspace-relative changed file paths to matching crate indices.
    pub fn crates_for_changed_files(
        &self,
        files: &[&str],
    ) -> CrateSet using alloc: Alloc<'_> {
        let mut indices = CompactVec::new();
        let mut by_dir = BTreeMap::new();
        // Reverse insertion preserves the first catalog entry for equal paths.
        for (idx, krate) in self.crates.iter().enumerate().rev() {
            let dir = krate.path.as_str().trim_start_matches("./").trim_end_matches('/');
            let _ = by_dir.insert(if dir == "." { "" } else { dir }, idx);
        }
        for &raw in files {
            let mut dir = raw.trim_start_matches("./");
            loop {
                if let Some(&idx) = by_dir.get(dir) {
                    indices.push(idx);
                    break;
                }
                if dir.is_empty() {
                    break;
                }
                dir = dir.rsplit_once('/').map_or("", |(parent, _)| parent);
            }
        }
        by_dir.free();
        CrateSet::from_indices_topo(self, indices)
    }

    /// Deep-clone into `alloc`.
    pub fn clone_in(&self) -> Self using alloc: Alloc<'_> {
        let mut crates = CompactVec::with_capacity(self.crates.len().min(MAX_CATALOG_CRATES));
        for c in self.crates.iter() {
            crates.push(c.clone_in());
        }
        let mut dependents = CompactVec::with_capacity(self.dependents.len().min(MAX_CATALOG_CRATES));
        for edges in self.dependents.iter() {
            dependents.push(edges.clone_in());
        }
        Self {
            crates,
            topo_order: self.topo_order.clone_in(),
            topo_rank: self.topo_rank.clone_in(),
            ws_deps_count: self.ws_deps_count.clone_in(),
            dependents,
            fingerprint: self.fingerprint,
        }
    }

    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.crates.drop_with_alloc_elems(alloc);
        self.topo_order.free();
        self.topo_rank.free();
        self.ws_deps_count.free();
        self.dependents.drop_with_alloc_elems(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for WorkspaceCatalog {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        with alloc = alloc { self.free() }
    }
}

fn compute_catalog_fingerprint(crates: &[CrateRecord]) -> [u8; 32] {
    let mut hasher = blaze_blake3::Hasher::new();
    hasher.update(b"blaze-repl-workspace-catalog-v1\n");
    for c in crates {
        hasher.update(c.name.as_str().as_bytes());
        hasher.update(b"\t");
        hasher.update(c.path.as_str().as_bytes());
        hasher.update(b"\t");
        hasher.update(c.edition.as_str().as_bytes());
        hasher.update(&[u8::from(c.is_proc_macro), u8::from(c.has_bin), u8::from(c.has_lib)]);
        for d in c.deps.iter() {
            hasher.update(b",");
            hasher.update(d.as_str().as_bytes());
        }
        hasher.update(b"\n");
    }
    hasher.finalize()
}

/// First-class typed set of workspace crates in deterministic topological order (zero stored
/// allocator).
#[blaze::linear]
pub struct CrateSet {
    /// Deduplicated catalog indices ordered by `WorkspaceCatalog::topo_rank`.
    indices: CompactVec<usize>,
}

impl CrateSet {
    /// Empty crate set (zero allocations).
    pub const fn empty() -> Self {
        Self { indices: CompactVec::new() }
    }

    /// All workspace crates in deterministic topological order.
    pub fn all(catalog: &WorkspaceCatalog) -> Self using alloc: Alloc<'_> {
        Self { indices: catalog.topo_order.clone_in() }
    }

    /// Normalize a raw list of catalog indices (deduplicate + sort by topological rank).
    pub fn from_indices_topo(
        catalog: &WorkspaceCatalog,
        mut indices: CompactVec<usize>,
    ) -> Self using alloc: Alloc<'_> {
        indices
            .as_mut_slice()
            .sort_unstable_by_key(|&idx| (catalog.topo_rank(idx), idx));
        indices.retain_mut(|idx| *idx < catalog.len());
        indices.dedup();
        if indices.is_empty() {
            indices.clear_and_free();
        }
        Self { indices }
    }

    /// Resolve a slice of package names into a [`CrateSet`] (ignoring names not in `catalog`).
    pub fn from_names(
        catalog: &WorkspaceCatalog,
        names: &[&str],
    ) -> Self using alloc: Alloc<'_> {
        let mut raw = CompactVec::with_capacity(names.len().min(catalog.len()).min(MAX_CATALOG_CRATES));
        // Small inputs already fit the catalog budget; normalize those below.
        let mut seen = BTreeSet::new();
        for &name in names {
            if let Some(idx) = catalog.index_of(name) {
                if names.len() <= catalog.len() || seen.insert(idx) {
                    raw.push(idx);
                }
            }
        }
        seen.free();
        Self::from_indices_topo(catalog, raw)
    }

    pub fn indices(&self) -> &[usize] {
        self.indices.as_slice()
    }

    pub fn len(&self) -> usize {
        self.indices.len()
    }

    pub fn is_empty(&self) -> bool {
        self.indices.is_empty()
    }

    pub fn contains_idx(&self, idx: usize) -> bool {
        self.indices.contains(&idx)
    }

    /// Deep-clone into `alloc`.
    pub fn clone_in(&self) -> Self using alloc: Alloc<'_> {
        Self { indices: self.indices.clone_in() }
    }

    /// Collect package names in deterministic topological order into `alloc`.
    pub fn names_in(
        &self,
        catalog: &WorkspaceCatalog,
    ) -> CompactVec<CompactString> using alloc: Alloc<'_> {
        let mut out = CompactVec::with_capacity(self.indices.len().min(MAX_CATALOG_CRATES));
        for &idx in self.indices.iter() {
            if let Some(krate) = catalog.get(idx) {
                out.push(CompactString::from_str(krate.name.as_str()));
            }
        }
        out
    }

    /// Filter to crates whose name matches glob `pattern` (`*`, `?`, exact).
    pub fn named(
        &self,
        catalog: &WorkspaceCatalog,
        pattern: &str,
    ) -> Self using alloc: Alloc<'_> {
        let mut out = CompactVec::new();
        for &idx in self.indices.iter() {
            if let Some(krate) = catalog.get(idx) {
                if glob_match(pattern, krate.name.as_str()) {
                    out.push(idx);
                }
            }
        }
        Self { indices: out }
    }

    /// Select a single exact package name from this set.
    pub fn package(
        &self,
        catalog: &WorkspaceCatalog,
        name: &str,
    ) -> Self using alloc: Alloc<'_> {
        let mut out = CompactVec::new();
        if let Some(idx) = catalog.index_of(name) {
            if self.contains_idx(idx) {
                out.push(idx);
            }
        }
        Self { indices: out }
    }

    /// Filter by an arbitrary Rust predicate over `(idx, &CrateRecord)`.
    pub fn filter_where(
        &self,
        catalog: &WorkspaceCatalog,
        mut pred: impl FnMut(usize, &CrateRecord) -> bool,
    ) -> Self using alloc: Alloc<'_> {
        let mut out = CompactVec::new();
        for &idx in self.indices.iter() {
            if let Some(krate) = catalog.get(idx) {
                if pred(idx, krate) {
                    out.push(idx);
                }
            }
        }
        Self { indices: out }
    }

    /// Direct 1-hop workspace dependencies of every crate in `self` (building block for `fixpoint`).
    pub fn direct_deps(
        &self,
        catalog: &WorkspaceCatalog,
    ) -> Self using alloc: Alloc<'_> {
        let mut raw = CompactVec::new();
        for &idx in self.indices.iter() {
            if let Some(krate) = catalog.get(idx) {
                for dep in krate.deps.iter() {
                    if let Some(dep_idx) = catalog.index_of(dep.as_str()).filter(|&d| d != idx) {
                        raw.push(dep_idx);
                    }
                }
            }
        }
        Self::from_indices_topo(catalog, raw)
    }

    /// Direct 1-hop reverse dependents of every crate in `self` (building block for `fixpoint`).
    pub fn direct_rdeps(
        &self,
        catalog: &WorkspaceCatalog,
    ) -> Self using alloc: Alloc<'_> {
        let mut raw = CompactVec::new();
        for &idx in self.indices.iter() {
            if let Some(edges) = catalog.dependents.get(idx) {
                raw.extend_from_slice(edges.as_slice());
            }
        }
        Self::from_indices_topo(catalog, raw)
    }

    /// Strict transitive workspace dependencies of `seed_name` (when `Some`) or of `self` (when
    /// `None`), intersected with `self` when `seed_name` is `Some`.
    pub fn deps(
        &self,
        catalog: &WorkspaceCatalog,
        seed_name: Option<&str>,
    ) -> Self using alloc: Alloc<'_> {
        self.transitive(catalog, seed_name, true, false, true)
    }

    /// Strict transitive reverse workspace dependents of `seed_name` (when `Some`) or of `self`
    /// (when `None`), scoped to `self` when `seed_name` is `Some`.
    pub fn rdeps(
        &self,
        catalog: &WorkspaceCatalog,
        seed_name: Option<&str>,
    ) -> Self using alloc: Alloc<'_> {
        self.transitive(catalog, seed_name, false, true, true)
    }

    /// Built-in relations include the seeds and only inspect actual edges.
    pub(crate) fn reachable_workspace(
        &self,
        catalog: &WorkspaceCatalog,
        deps: bool,
        rdeps: bool,
    ) -> Self using alloc: Alloc<'_> {
        self.transitive(catalog, None, deps, rdeps, false)
    }

    fn transitive(
        &self,
        catalog: &WorkspaceCatalog,
        seed_name: Option<&str>,
        deps: bool,
        rdeps: bool,
        strict: bool,
    ) -> Self using alloc: Alloc<'_> {
        let n = catalog.len();
        let mut visited = CompactVec::from_elem(false, n);
        let mut queue = CompactVec::new();
        match seed_name {
            Some(name) => {
                if let Some(idx) = catalog.index_of(name) {
                    if let Some(mark) = visited.as_mut_slice().get_mut(idx) {
                        *mark = true;
                    }
                    queue.push(idx);
                }
            }
            None => {
                for &idx in self.indices.iter() {
                    if let Some(mark) = visited.as_mut_slice().get_mut(idx) {
                        *mark = true;
                        queue.push(idx);
                    }
                }
            }
        }
        // The initial prefix is excluded from strict reachability.
        let seeds = if strict { queue.len() } else { 0 };
        let mut head = 0;
        while let Some(&cur) = queue.get(head) {
            head += 1;
            let mut visit = |idx: usize| {
                if let Some(mark) = visited.as_mut_slice().get_mut(idx).filter(|seen| !**seen) {
                    *mark = true;
                    queue.push(idx);
                }
            };
            if rdeps {
                for &idx in catalog.dependents.get(cur).into_iter().flat_map(|edges| edges.iter()) {
                    visit(idx);
                }
            }
            if deps {
                for dep in catalog.get(cur).into_iter().flat_map(|krate| krate.deps.iter()) {
                    if let Some(idx) = catalog.index_of(dep.as_str()) {
                        visit(idx);
                    }
                }
            }
        }
        for &idx in queue.iter().take(seeds) {
            if let Some(mark) = visited.as_mut_slice().get_mut(idx) {
                *mark = false;
            }
        }
        queue.free();
        let ordered = if seed_name.is_some() { self.indices() } else { catalog.topo_order() };
        let mut indices = CompactVec::new();
        for &idx in ordered {
            if visited.get(idx) == Some(&true) {
                indices.push(idx);
            }
        }
        visited.free();
        Self { indices }
    }

    /// Set union (`self ∪ other`) preserving deterministic topological order.
    pub fn union(
        &self,
        catalog: &WorkspaceCatalog,
        other: &CrateSet,
    ) -> Self using alloc: Alloc<'_> {
        let mut raw = CompactVec::with_capacity(
            self.indices.len().saturating_add(other.indices.len()).min(MAX_CATALOG_CRATES),
        );
        raw.extend_from_slice(self.indices());
        raw.extend_from_slice(other.indices());
        Self::from_indices_topo(catalog, raw)
    }

    /// Set intersection (`self ∩ other`) preserving deterministic topological order.
    pub fn intersect(
        &self,
        other: &CrateSet,
    ) -> Self using alloc: Alloc<'_> {
        self.filter_membership(other, true)
    }

    /// Set difference (`self \ other`, stratified Datalog negation).
    pub fn minus(
        &self,
        other: &CrateSet,
    ) -> Self using alloc: Alloc<'_> {
        self.filter_membership(other, false)
    }

    fn filter_membership(&self, other: &Self, present: bool) -> Self using alloc: Alloc<'_> {
        let mut members = BTreeSet::new();
        for &idx in other.indices() {
            members.insert(idx);
        }
        let mut indices = CompactVec::new();
        for &idx in self.indices() {
            if members.contains(&idx) == present {
                indices.push(idx);
            }
        }
        members.free();
        Self { indices }
    }

    /// Convert this `CrateSet` into a typed structured [`TableValue`] for `.inspect()` / `.table()`.
    pub fn to_table(
        &self,
        catalog: &WorkspaceCatalog,
    ) -> TableValue using alloc: Alloc<'_> {
        let cols = ["name", "path", "edition", "is_proc_macro", "has_bin", "has_lib", "deps", "rdeps"];
        let mut columns = CompactVec::with_capacity(cols.len());
        for c in cols {
            columns.push(CompactString::from_str(c));
        }
        let mut rows = CompactVec::with_capacity(self.indices.len().min(MAX_CATALOG_CRATES));
        for &idx in self.indices.iter() {
            if let Some(krate) = catalog.get(idx) {
                let mut row = CompactVec::with_capacity(cols.len());
                row.push(CellValue::Text(CompactString::from_str(krate.name.as_str())));
                row.push(CellValue::Text(CompactString::from_str(krate.path.as_str())));
                row.push(CellValue::Text(CompactString::from_str(krate.edition.as_str())));
                row.push(CellValue::Bool(krate.is_proc_macro));
                row.push(CellValue::Bool(krate.has_bin));
                row.push(CellValue::Bool(krate.has_lib));
                row.push(CellValue::Int(i64::try_from(catalog.ws_deps_count(idx)).unwrap_or(i64::MAX)));
                row.push(CellValue::Int(i64::try_from(catalog.ws_rdeps_count(idx)).unwrap_or(i64::MAX)));
                rows.push(row);
            }
        }
        TableValue::new(columns, rows)
    }

    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.indices.free();
    }
}

impl<'a> DropWith<Alloc<'a>> for CrateSet {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        with alloc = alloc { self.free() }
    }
}

impl PartialEq for CrateSet {
    fn eq(&self, other: &Self) -> bool {
        self.indices.as_slice() == other.indices.as_slice()
    }
}

impl Eq for CrateSet {}

impl fmt::Debug for CrateSet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CrateSet").field("indices", &self.indices.as_slice()).finish()
    }
}

// ---------------------------------------------------------------------------
// Datalog-complete recursion combinators: fixpoint, reachable_from, Tarjan SCCs
// ---------------------------------------------------------------------------

/// Compute the monotone least fixed point `LFP(seed, step)` over [`CrateSet`]s:
///
/// `acc_0 = seed`
/// `acc_{k+1} = acc_k ∪ step(acc_k)`
///
/// Terminates as soon as `acc_{k+1} == acc_k` (bounded by [`MAX_FIXPOINT_ITERS`]), giving full
/// stratified Datalog recursion (including conditional/filtered reachability and multi-hop rules)
/// directly composable with `.build(...)` / `.test(...)`!
pub fn fixpoint_crates<E>(
    catalog: &WorkspaceCatalog,
    seed: CrateSet,
    mut step: impl FnMut(&CrateSet) -> Result<CrateSet, E>,
) -> Result<CrateSet, E> using alloc: Alloc<'_> {
    let mut acc = seed;
    for _ in 0..MAX_FIXPOINT_ITERS {
        let delta = match step(&acc) {
            Ok(d) => d,
            Err(err) => {
                acc.free();
                return Err(err);
            }
        };
        let next = acc.union(catalog, &delta);
        delta.free();
        let converged = next.indices() == acc.indices();
        acc.free();
        acc = next;
        if converged {
            break;
        }
    }
    Ok(acc)
}

/// Compute transitive reachability from `seed` over an arbitrary binary edge predicate
/// `edge(from_idx, to_idx) -> Result<bool, E>` (full Datalog transitive closure `path(X, Y)`).
///
/// Note: includes `seed` itself plus every node reachable in `>= 1` edge hops.
pub fn reachable_from_edge<E>(
    catalog: &WorkspaceCatalog,
    seed: &CrateSet,
    mut edge: impl FnMut(usize, usize) -> Result<bool, E>,
) -> Result<CrateSet, E> using alloc: Alloc<'_> {
    let n = catalog.len();
    let mut visited = CompactVec::with_capacity(n.min(MAX_CATALOG_CRATES));
    visited.resize(n, false);
    let mut queue = CompactVec::new();

    for &idx in seed.indices() {
        if let Some(mark) = visited.as_mut_slice().get_mut(idx).filter(|seen| !**seen) {
            *mark = true;
            queue.push(idx);
        }
    }

    // An arbitrary predicate may require every pair. Compact the unresolved
    // targets in place so each loop iteration is a necessary predicate call.
    let mut remaining = CompactVec::with_capacity(n.saturating_sub(queue.len()).min(MAX_CATALOG_CRATES));
    for (idx, &seen) in visited.iter().enumerate() {
        if !seen {
            remaining.push(idx);
        }
    }
    visited.free();
    let mut head = 0usize;
    while head < queue.len() && !remaining.is_empty() {
        let Some(&from) = queue.get(head) else { break };
        head += 1;
        let mut kept = 0;
        for i in 0..remaining.len() {
            let Some(&to) = remaining.get(i) else { break };
            match edge(from, to) {
                Ok(true) => queue.push(to),
                Ok(false) => {
                    let Some(slot) = remaining.as_mut_slice().get_mut(kept) else { break };
                    *slot = to;
                    kept += 1;
                }
                Err(err) => {
                    remaining.free();
                    queue.free();
                    return Err(err);
                }
            }
        }
        remaining.truncate(kept);
    }

    remaining.free();
    Ok(CrateSet::from_indices_topo(catalog, queue))
}

/// Iterative Tarjan strongly connected components over the subgraph induced by `subset`.
///
/// Returns a typed [`TableValue`] with columns `scc_id`, `size`, `is_cycle`, `members` (sorted
/// deterministically by SCC member names). Zero recursion — safe for arbitrarily deep graphs.
pub fn tarjan_sccs_table(
    catalog: &WorkspaceCatalog,
    subset: &CrateSet,
) -> TableValue using alloc: Alloc<'_> {
    let n = catalog.len();
    let mut in_subset = CompactVec::with_capacity(n.min(MAX_CATALOG_CRATES));
    in_subset.resize(n, false);
    for &idx in subset.indices() {
        if let Some(member) = in_subset.as_mut_slice().get_mut(idx) {
            *member = true;
        }
    }

    // Build adjacency lists restricted to `subset`.
    let mut adj: CompactVec<CompactVec<usize>> = CompactVec::with_capacity(n.min(MAX_CATALOG_CRATES));
    for (krate, &included) in catalog.crates.iter().zip(in_subset.iter()) {
        let mut neighbors = CompactVec::new();
        if included {
            for dep in krate.deps.iter() {
                if let Some(d_idx) = catalog.index_of(dep.as_str())
                    .filter(|&d| in_subset.get(d) == Some(&true))
                {
                    neighbors.push(d_idx);
                }
            }
        }
        adj.push(neighbors);
    }

    // from_crates caps the graph. Only active nodes need their discovery index.
    const UNSEEN: u16 = u16::MAX;
    const FINISHED: u16 = UNSEEN - 1;
    const _: () = assert!(MAX_CATALOG_CRATES <= 65_534);
    #[derive(Clone, Copy)]
    struct Node {
        index: u16,
        low: u16,
    }
    #[cfg(all(target_pointer_width = "64", not(mblaze)))]
    const _: () = assert!(core::mem::size_of::<Node>() == 4);
    let mut nodes = CompactVec::from_elem(Node { index: UNSEEN, low: 0 }, n);

    let mut tarjan_stack: CompactVec<usize> = CompactVec::new();
    // Explicit DFS call stack: `(node, next_neighbor_pos)`.
    let mut dfs_stack: CompactVec<(usize, usize)> = CompactVec::new();
    let mut next_index: u16 = 0;

    let mut components: CompactVec<CompactVec<usize>> = CompactVec::new();

    for (start, &included) in in_subset.iter().enumerate() {
        let Some(node) = nodes.as_mut_slice().get_mut(start) else { break };
        if !included || node.index != UNSEEN {
            continue;
        }
        *node = Node { index: next_index, low: next_index };
        next_index += 1;
        tarjan_stack.push(start);
        dfs_stack.push((start, 0));

        while let Some(&(v, edge_i)) = dfs_stack.as_slice().last() {
            if let Some(&w) = adj.get(v).and_then(|edges| edges.get(edge_i)) {
                if let Some(top) = dfs_stack.as_mut_slice().last_mut() {
                    top.1 = edge_i + 1;
                }
                let Some(child) = nodes.as_mut_slice().get_mut(w) else { break };
                if child.index == UNSEEN {
                    *child = Node { index: next_index, low: next_index };
                    next_index += 1;
                    tarjan_stack.push(w);
                    dfs_stack.push((w, 0));
                } else if child.index != FINISHED {
                    let index = child.index;
                    if let Some(node) = nodes.as_mut_slice().get_mut(v) {
                        node.low = node.low.min(index);
                    }
                }
            } else {
                let _ = dfs_stack.pop();
                let Some(&node) = nodes.get(v) else { break };
                if let Some(&(parent, _)) = dfs_stack.as_slice().last() {
                    if let Some(parent) = nodes.as_mut_slice().get_mut(parent) {
                        parent.low = parent.low.min(node.low);
                    }
                }
                if node.low == node.index {
                    let mut comp = CompactVec::new();
                    while let Some(w) = tarjan_stack.pop() {
                        if let Some(member) = nodes.as_mut_slice().get_mut(w) {
                            member.index = FINISHED;
                        }
                        comp.push(w);
                        if w == v {
                            break;
                        }
                    }
                    comp.as_mut_slice().sort_unstable();
                    components.push(comp);
                }
            }
        }
    }

    // Build table rows: scc_id, size, is_cycle, members.
    let cols = ["scc_id", "size", "is_cycle", "members"];
    let mut columns = CompactVec::with_capacity(cols.len());
    for c in cols {
        columns.push(CompactString::from_str(c));
    }
    let mut rows = CompactVec::with_capacity(components.len().min(MAX_CATALOG_CRATES));
    for (scc_id, comp) in components.iter().enumerate() {
        let is_cycle = comp.len() > 1
            || comp.first().is_some_and(|&v| adj.get(v).is_some_and(|edges| edges.contains(&v)));
        let mut members = CompactVec::with_capacity(comp.len().min(MAX_CATALOG_CRATES));
        for &idx in comp.iter() {
            if let Some(krate) = catalog.get(idx) {
                members.push(CompactString::from_str(krate.name.as_str()));
            }
        }
        let mut row = CompactVec::with_capacity(4);
        row.push(CellValue::Int(i64::try_from(scc_id).unwrap_or(i64::MAX)));
        row.push(CellValue::Int(i64::try_from(comp.len()).unwrap_or(i64::MAX)));
        row.push(CellValue::Bool(is_cycle));
        row.push(CellValue::List(members));
        rows.push(row);
    }

    components.drop_with_alloc_elems(alloc);
    dfs_stack.free();
    tarjan_stack.free();
    nodes.free();
    adj.drop_with_alloc_elems(alloc);
    in_subset.free();

    TableValue::new(columns, rows)
}

/// Binary dependency relation `(from, to)` over workspace edges incident on `subset`.
pub fn edges_table(
    catalog: &WorkspaceCatalog,
    subset: &CrateSet,
) -> TableValue using alloc: Alloc<'_> {
    let mut columns = CompactVec::with_capacity(2);
    columns.push(CompactString::from_str("from"));
    columns.push(CompactString::from_str("to"));
    let mut rows = CompactVec::new();
    let mut members = CompactVec::from_elem(false, catalog.len());
    for &idx in subset.indices() {
        if let Some(member) = members.as_mut_slice().get_mut(idx) {
            *member = true;
        }
    }
    for &idx in subset.indices() {
        if let Some(krate) = catalog.get(idx) {
            for dep in krate.deps.iter() {
                if catalog.index_of(dep.as_str()).is_some_and(|d| members.get(d) == Some(&true)) {
                    let mut row = CompactVec::with_capacity(2);
                    row.push(CellValue::Text(CompactString::from_str(krate.name.as_str())));
                    row.push(CellValue::Text(CompactString::from_str(dep.as_str())));
                    rows.push(row);
                }
            }
        }
    }
    members.free();
    TableValue::new(columns, rows)
}

// ---------------------------------------------------------------------------
// Typed structured TableValue & dual blaze-tab / TTY renderers
// ---------------------------------------------------------------------------

/// Typed scalar or string-list cell inside a [`TableValue`].
#[blaze::linear]
pub enum CellValue {
    Null,
    Bool(bool),
    Int(i64),
    Float(f64),
    Text(CompactString),
    List(CompactVec<CompactString>),
}

impl CellValue {
    fn join_bytes(&self) -> usize {
        let payload = match self {
            Self::Null | Self::Bool(_) | Self::Int(_) | Self::Float(_) => 0,
            Self::Text(s) => s.len(),
            Self::List(items) => items.iter().fold(0usize, |n, s| {
                n.saturating_add(core::mem::size_of::<CompactString>()).saturating_add(s.len())
            }),
        };
        core::mem::size_of::<Self>().saturating_add(payload)
    }

    pub fn clone_in(&self) -> Self using alloc: Alloc<'_> {
        match self {
            Self::Null => Self::Null,
            Self::Bool(b) => Self::Bool(*b),
            Self::Int(n) => Self::Int(*n),
            Self::Float(n) => Self::Float(*n),
            Self::Text(s) => Self::Text(CompactString::from_str(s.as_str())),
            Self::List(items) => {
                let mut out = CompactVec::with_capacity(items.len().min(MAX_PREALLOC));
                for item in items.iter() {
                    out.push(CompactString::from_str(item.as_str()));
                }
                Self::List(out)
            }
        }
    }

    pub fn to_data_value<B: Allocator + Clone>(&self, alloc: B) -> Value<B> {
        match self {
            Self::Null => Value::Null,
            Self::Bool(b) => Value::Bool(*b),
            Self::Int(n) => Value::Int(Int::from_i64(*n)),
            Self::Float(n) => Value::Float(*n),
            Self::Text(s) => Value::Text(DataString::from_str_in(s.as_str(), alloc)),
            Self::List(items) => {
                let mut out = DataVec::with_capacity_in(items.len().min(MAX_PREALLOC), alloc.clone());
                for item in items.iter() {
                    out.push(Value::Text(DataString::from_str_in(item.as_str(), alloc.clone())));
                }
                Value::List(out)
            }
        }
    }

    pub fn cmp_order(&self, other: &Self) -> Ordering {
        match (self, other) {
            (Self::Null, Self::Null) => Ordering::Equal,
            (Self::Bool(a), Self::Bool(b)) => a.cmp(b),
            (Self::Int(a), Self::Int(b)) => a.cmp(b),
            (Self::Float(a), Self::Float(b)) => canonical_f64(*a).total_cmp(&canonical_f64(*b)),
            (Self::Int(a), Self::Float(b)) => cmp_i64_f64(*a, canonical_f64(*b)),
            (Self::Float(a), Self::Int(b)) => cmp_i64_f64(*b, canonical_f64(*a)).reverse(),
            (Self::Text(a), Self::Text(b)) => a.as_str().cmp(b.as_str()),
            (Self::List(a), Self::List(b)) => {
                for (x, y) in a.iter().zip(b.iter()) {
                    let o = x.as_str().cmp(y.as_str());
                    if o != Ordering::Equal {
                        return o;
                    }
                }
                a.len().cmp(&b.len())
            }
            (Self::Null, Self::Bool(_) | Self::Int(_) | Self::Float(_) | Self::Text(_) | Self::List(_))
            | (Self::Bool(_), Self::Null | Self::Int(_) | Self::Float(_) | Self::Text(_) | Self::List(_))
            | (Self::Int(_) | Self::Float(_), Self::Null | Self::Bool(_) | Self::Text(_) | Self::List(_))
            | (Self::Text(_), Self::Null | Self::Bool(_) | Self::Int(_) | Self::Float(_) | Self::List(_))
            | (Self::List(_), Self::Null | Self::Bool(_) | Self::Int(_) | Self::Float(_) | Self::Text(_)) => {
                self.type_rank().cmp(&other.type_rank())
            }
        }
    }

    const fn type_rank(&self) -> u8 {
        match self {
            Self::Null => 0,
            Self::Bool(_) => 1,
            Self::Int(_) => 2,
            Self::Float(_) => 3,
            Self::Text(_) => 4,
            Self::List(_) => 5,
        }
    }

    pub fn format_plain_in(
        &self,
        out: &mut CompactString,
    ) using alloc: Alloc<'_> {
        match self {
            Self::Null => out.push_str("-"),
            Self::Bool(true) => out.push_str("true"),
            Self::Bool(false) => out.push_str("false"),
            Self::Int(n) => push_i64(out, *n),
            Self::Float(n) => push_f64(out, *n),
            Self::Text(s) => out.push_str(s.as_str()),
            Self::List(items) => {
                out.push('[');
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    out.push_str(item.as_str());
                }
                out.push(']');
            }
        }
    }

    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        match self {
            Self::Null | Self::Bool(_) | Self::Int(_) | Self::Float(_) => {}
            Self::Text(s) => s.free(),
            Self::List(items) => items.drop_with_alloc_elems(alloc),
        }
    }
}

impl<'a> DropWith<Alloc<'a>> for CellValue {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        with alloc = alloc { self.free() }
    }
}

impl PartialEq for CellValue {
    fn eq(&self, other: &Self) -> bool {
        self.cmp_order(other) == Ordering::Equal
    }
}

impl Eq for CellValue {}

impl Ord for CellValue {
    fn cmp(&self, other: &Self) -> Ordering {
        self.cmp_order(other)
    }
}

impl PartialOrd for CellValue {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Debug for CellValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Null => f.write_str("Null"),
            Self::Bool(b) => f.debug_tuple("Bool").field(b).finish(),
            Self::Int(n) => f.debug_tuple("Int").field(n).finish(),
            Self::Float(n) => f.debug_tuple("Float").field(n).finish(),
            Self::Text(s) => f.debug_tuple("Text").field(&s.as_str()).finish(),
            Self::List(l) => f.debug_tuple("List").field(&l.len()).finish(),
        }
    }
}

/// First-class typed columnar table returned by `.inspect()`, `.table()`, `.sccs()`, `.edges()`,
/// `store.usage(...)`, `runs.last()`, `runs.spans()`, `runs.kpis()`, `runs.ab(...)`, and action
/// batch reports.
#[blaze::linear]
pub struct TableValue {
    pub columns: CompactVec<CompactString>,
    pub rows: CompactVec<CompactVec<CellValue>>,
    /// Optional pre-rendered rich TTY view (e.g. `dust`-style inverted shaded bar tree for
    /// `store.usage(...)`). Used only in [`OutputFormat::Tty`] when the table is returned
    /// untransformed; ignored in [`OutputFormat::Tab`] and cleared by row transformations.
    pub tty_view: Option<CompactString>,
    /// Logical query plan steps accumulated across relational pipeline methods for `.explain()`.
    pub plan_steps: CompactVec<CompactString>,
}

impl TableValue {
    /// Construct a plain typed table without a custom TTY view.
    pub const fn new(
        columns: CompactVec<CompactString>,
        rows: CompactVec<CompactVec<CellValue>>,
    ) -> Self {
        Self { columns, rows, tty_view: None, plan_steps: CompactVec::new() }
    }

    /// Construct a typed table carrying a pre-rendered custom TTY visualization.
    pub const fn with_tty_view(
        columns: CompactVec<CompactString>,
        rows: CompactVec<CompactVec<CellValue>>,
        tty_view: Option<CompactString>,
    ) -> Self {
        Self { columns, rows, tty_view, plan_steps: CompactVec::new() }
    }

    /// Append a logical query-plan operator description for `.explain()`.
    pub fn push_plan_step(&mut self, step: &str) using alloc: Alloc<'_> {
        self.plan_steps.push(CompactString::from_str(step));
    }

    /// Copy plan steps from `src` into `self` (preserving upstream lineage across transforms).
    pub fn copy_plan_from(&mut self, src: &Self) using alloc: Alloc<'_> {
        for s in src.plan_steps.iter() {
            self.plan_steps.push(CompactString::from_str(s.as_str()));
        }
    }

    /// Render a crisp Logical vs Optimized query plan summary for `.explain()`.
    pub fn explain_in(&self) -> CompactString using alloc: Alloc<'_> {
        let mut out = CompactString::from_str("== Logical Plan ==\n");
        if self.plan_steps.is_empty() {
            out.push_str("  Scan(table, cols=");
            push_i64(&mut out, i64::try_from(self.columns.len()).unwrap_or(i64::MAX));
            out.push_str(", rows=");
            push_i64(&mut out, i64::try_from(self.rows.len()).unwrap_or(i64::MAX));
            out.push_str(")\n");
        } else {
            for (depth, step) in self.plan_steps.iter().rev().enumerate() {
                push_indent(&mut out, depth + 1);
                out.push_str(step.as_str());
                out.push('\n');
            }
        }
        out.push_str("\n== Optimized Plan (bstd::frame) ==\n");
        // Reorder pure filters before sorts/projects and push projection width down to scan.
        let mut filters = CompactVec::new();
        let mut projects = CompactVec::new();
        let mut sorts = CompactVec::new();
        let mut limits = CompactVec::new();
        let mut others = CompactVec::new();
        let mut scan_line: Option<&str> = None;
        for step in self.plan_steps.iter() {
            let s = step.as_str();
            if s.starts_with("Scan(") {
                scan_line = Some(s);
            } else if s.starts_with("Filter(") {
                filters.push(s);
            } else if s.starts_with("Project(") {
                projects.push(s);
            } else if s.starts_with("Sort(") {
                sorts.push(s);
            } else if s.starts_with("Limit(") {
                limits.push(s);
            } else {
                others.push(s);
            }
        }
        let mut depth = 1usize;
        for &l in limits.iter().rev() {
            push_indent(&mut out, depth);
            out.push_str(l);
            out.push('\n');
            depth += 1;
        }
        for &p in projects.iter().rev() {
            push_indent(&mut out, depth);
            out.push_str(p);
            out.push('\n');
            depth += 1;
        }
        for &s in sorts.iter().rev() {
            push_indent(&mut out, depth);
            out.push_str(s);
            out.push('\n');
            depth += 1;
        }
        for &o in others.iter().rev() {
            push_indent(&mut out, depth);
            out.push_str(o);
            out.push('\n');
            depth += 1;
        }
        if filters.len() > 1 {
            push_indent(&mut out, depth);
            out.push_str("Filter(fused ");
            push_i64(&mut out, i64::try_from(filters.len()).unwrap_or(i64::MAX));
            out.push_str(" pure predicates)\n");
            depth += 1;
        } else if let Some(&f) = filters.as_slice().first() {
            push_indent(&mut out, depth);
            out.push_str(f);
            out.push_str(" [pushed down]\n");
            depth += 1;
        }
        push_indent(&mut out, depth);
        if let Some(scan) = scan_line {
            out.push_str(scan);
        } else {
            out.push_str("Scan(table)");
        }
        out.push_str(" [projected_cols=");
        push_i64(&mut out, i64::try_from(self.columns.len()).unwrap_or(i64::MAX));
        out.push_str(", out_rows=");
        push_i64(&mut out, i64::try_from(self.rows.len()).unwrap_or(i64::MAX));
        out.push_str("]");

        filters.free();
        projects.free();
        sorts.free();
        limits.free();
        others.free();
        out
    }

    pub fn col_index(&self, name: &str) -> Option<usize> {
        self.columns.iter().position(|c| c.as_str() == name)
    }

    pub fn row_count(&self) -> usize {
        self.rows.len()
    }

    pub fn clone_in(&self) -> Self using alloc: Alloc<'_> {
        let mut out = self.clone_rows_in();
        if let Some(old) =
            replace_linear(&mut out.tty_view, self.tty_view.as_ref().map(|v| CompactString::from_str(v.as_str())))
        {
            old.free();
        }
        out
    }

    /// Deep-clone columns and rows without carrying any pre-rendered custom TTY view
    /// (used after `.sort_by`, `.sort_by_desc`, `.take`, etc. alter the rows).
    pub fn clone_rows_in(&self) -> Self using alloc: Alloc<'_> {
        let mut columns = CompactVec::with_capacity(self.columns.len().min(MAX_PREALLOC));
        for c in self.columns.iter() {
            columns.push(CompactString::from_str(c.as_str()));
        }
        let mut rows = CompactVec::with_capacity(self.rows.len().min(MAX_PREALLOC));
        for r in self.rows.iter() {
            let mut row = CompactVec::with_capacity(r.len().min(MAX_PREALLOC));
            for cell in r.iter() {
                row.push(cell.clone_in());
            }
            rows.push(row);
        }
        let mut plan_steps = CompactVec::with_capacity(self.plan_steps.len().min(MAX_PREALLOC));
        for s in self.plan_steps.iter() {
            plan_steps.push(CompactString::from_str(s.as_str()));
        }
        Self { columns, rows, tty_view: None, plan_steps }
    }

    /// Sort by column, breaking ties by ascending row contents in either direction.
    /// Return `false` if the column is absent.
    pub fn sort_by_col(&mut self, col_name: &str, descending: bool) -> bool {
        let Some(col_idx) = self.col_index(col_name) else {
            return false;
        };
        sort_linear_by(self.rows.as_mut_slice(), |a, b| {
            let ca = a.as_slice().get(col_idx);
            let cb = b.as_slice().get(col_idx);
            let ord = match (ca, cb) {
                (Some(x), Some(y)) => x.cmp_order(y),
                (None, None) => Ordering::Equal,
                (None, Some(_)) => Ordering::Less,
                (Some(_), None) => Ordering::Greater,
            };
            let primary = if descending { ord.reverse() } else { ord };
            primary.then_with(|| a.as_slice().cmp(b.as_slice()))
        });
        true
    }

    /// Keep at most the first `limit` rows.
    pub fn take_rows(&mut self, limit: usize) using alloc: Alloc<'_> {
        while self.rows.len() > limit {
            if let Some(row) = self.rows.pop() {
                row.drop_with_alloc_elems(alloc);
            }
        }
    }

    /// Remove duplicate rows (preserving first-seen order).
    pub fn distinct(&self) -> Self using alloc: Alloc<'_> {
        let mut columns = CompactVec::with_capacity(self.columns.len().min(MAX_PREALLOC));
        for c in self.columns.iter() {
            columns.push(CompactString::from_str(c.as_str()));
        }
        let mut rows: CompactVec<CompactVec<CellValue>> = CompactVec::new();
        let mut seen = BTreeSet::new();
        for r in self.rows.iter() {
            if seen.insert(r.as_slice()) {
                let mut row = CompactVec::with_capacity(r.len().min(MAX_PREALLOC));
                for cell in r.iter() {
                    row.push(cell.clone_in());
                }
                rows.push(row);
            }
        }
        seen.free();
        Self::new(columns, rows)
    }

    /// Project a subset of columns by name (rejecting unknown or duplicate column names).
    pub fn project(
        &self,
        col_names: &[&str],
    ) -> Option<Self> using alloc: Alloc<'_> {
        if col_names.len() > self.columns.len() {
            return None;
        }
        let mut col_indices = CompactVec::with_capacity(col_names.len().min(MAX_PREALLOC));
        let mut remaining = BTreeMap::new();
        for (idx, name) in self.columns.iter().enumerate().rev() {
            let _ = remaining.insert(name.as_str(), idx);
        }
        for &name in col_names {
            let Some(idx) = remaining.remove(name) else {
                remaining.free();
                col_indices.free();
                return None;
            };
            col_indices.push(idx);
        }
        remaining.free();
        let mut columns = CompactVec::with_capacity(col_names.len().min(MAX_PREALLOC));
        for &name in col_names {
            columns.push(CompactString::from_str(name));
        }
        let mut rows = CompactVec::with_capacity(self.rows.len().min(MAX_PREALLOC));
        for r in self.rows.iter() {
            let mut row = CompactVec::with_capacity(col_indices.len().min(MAX_PREALLOC));
            for &idx in col_indices.iter() {
                let cell = match r.as_slice().get(idx) {
                    Some(c) => c.clone_in(),
                    None => CellValue::Null,
                };
                row.push(cell);
            }
            rows.push(row);
        }
        col_indices.free();
        Some(Self::new(columns, rows))
    }

    /// Equi-join in input order. Reject missing or ambiguous keys, duplicate
    /// left column names, ragged rows or more than
    /// 64 MiB of projected row data, including repeated names in TAB row maps.
    pub fn equi_join(
        &self,
        other: &TableValue,
        left_col: &str,
        right_col: &str,
    ) -> Option<Self> using alloc: Alloc<'_> {
        let l_idx = self.col_index(left_col)?;
        let r_idx = other.col_index(right_col)?;
        if other.columns.iter().skip(r_idx + 1).any(|name| name.as_str() == right_col)
            || self.rows.iter().any(|r| r.len() != self.columns.len())
            || other.rows.iter().any(|r| r.len() != other.columns.len())
        {
            return None;
        }

        let shared_key = left_col == right_col;
        let right_count = other.columns.len() - usize::from(shared_key);
        let column_count = self.columns.len().checked_add(right_count)?;
        let prefix_count = other.rows.len().checked_add(1)?;
        // A capped initial reserve does not check the final CompactVec length.
        if u32::try_from(column_count).is_err() || u32::try_from(prefix_count).is_err() {
            return None;
        }
        let mut columns = match CompactVec::try_with_capacity(column_count.min(MAX_PREALLOC)) {
            Ok(columns) => columns,
            Err(_) => return None,
        };
        let mut names = BTreeSet::new();
        for c in self.columns.iter() {
            if !names.insert(c.as_str()) {
                // Equal left names would overwrite one another in TAB row maps.
                names.free();
                columns.drop_with_alloc_elems(alloc);
                return None;
            }
            columns.push(CompactString::from_str(c.as_str()));
        }
        // Give each right-hand column a stable slot so the name index borrows
        // the final spelling and never takes ownership of a linear string.
        for _ in 0..right_count {
            columns.push(CompactString::new());
        }
        let pending = columns.as_mut_slice().iter_mut().skip(self.columns.len());
        let mut next_suffix = BTreeMap::new();
        let projected = other.columns.iter().enumerate()
            .filter(|(ri, _)| !shared_key || *ri != r_idx);
        for ((_, c), candidate) in projected.zip(pending) {
            let name = c.as_str();
            if names.insert(name) {
                candidate.push_str(name);
                continue;
            }
            candidate.push_str("right_");
            candidate.push_str(name);
            let prefix_len = candidate.len();
            let mut suffix = next_suffix.get(name).copied().unwrap_or(1usize);
            loop {
                if suffix > 1 {
                    candidate.truncate(prefix_len);
                    candidate.push('_');
                    push_i64(candidate, i64::try_from(suffix).unwrap_or(i64::MAX));
                }
                suffix += 1;
                if !names.contains(candidate.as_str()) {
                    break;
                }
            }
            let _ = next_suffix.insert(name, suffix);
            names.insert(candidate.as_str());
        }
        next_suffix.free();
        names.free();

        // Sort borrowed keys with input positions so ties retain right-table order.
        let mut right = CompactVec::with_capacity(other.rows.len().min(MAX_PREALLOC));
        for (idx, row) in other.rows.iter().enumerate() {
            if let Some(key) = row.get(r_idx) {
                right.push((key, idx, row));
            }
        }
        right.as_mut_slice().sort_unstable_by(|a, b| a.0.cmp(b.0).then(a.1.cmp(&b.1)));
        // Prefix sums price each matching range without expanding the product.
        let mut prefix = match CompactVec::try_with_capacity(prefix_count.min(MAX_PREALLOC)) {
            Ok(prefix) => prefix,
            Err(_) => {
                right.free();
                columns.drop_with_alloc_elems(alloc);
                return None;
            }
        };
        let mut total = 0usize;
        prefix.push(total);
        for &(_, _, row) in right.iter() {
            for (ri, cell) in row.iter().enumerate() {
                if ri != r_idx || !shared_key {
                    total = total.saturating_add(cell.join_bytes());
                }
            }
            prefix.push(total);
        }
        let overhead = columns.iter().fold(
            core::mem::size_of::<CompactVec<CellValue>>(),
            |n, col| n.saturating_add(col.len()),
        );
        let mut budget = 64usize * 1024 * 1024;
        let mut count = 0usize;
        let mut ranges = CompactVec::with_capacity(self.rows.len().min(MAX_PREALLOC));
        for lr in self.rows.iter() {
            let Some(lk) = lr.get(l_idx) else {
                ranges.free();
                prefix.free();
                right.free();
                columns.drop_with_alloc_elems(alloc);
                return None;
            };
            let start = right.partition_point(|(key, _, _)| *key < lk);
            let end = right.partition_point(|(key, _, _)| *key <= lk);
            let left = lr.iter().fold(overhead, |n, c| n.saturating_add(c.join_bytes()));
            let right_cost = prefix.get(end).zip(prefix.get(start))
                .and_then(|(&hi, &lo)| hi.checked_sub(lo))
                .unwrap_or(usize::MAX);
            let cost = left.saturating_mul(end - start).saturating_add(right_cost);
            if total == usize::MAX || cost > budget {
                ranges.free();
                prefix.free();
                right.free();
                columns.drop_with_alloc_elems(alloc);
                return None;
            }
            budget -= cost;
            count += end - start;
            ranges.push((start, end));
        }
        prefix.free();
        let mut rows = CompactVec::with_capacity(count.min(MAX_PREALLOC));
        for (lr, &(start, end)) in self.rows.iter().zip(ranges.iter()) {
            for &(_, _, rr) in right.iter().skip(start).take(end - start) {
                let mut joined = CompactVec::with_capacity(columns.len().min(MAX_PREALLOC));
                for cell in lr.iter() {
                    joined.push(cell.clone_in());
                }
                for (ri, cell) in rr.iter().enumerate() {
                    if ri == r_idx && shared_key {
                        continue;
                    }
                    joined.push(cell.clone_in());
                }
                rows.push(joined);
            }
        }
        ranges.free();
        right.free();
        Some(Self::new(columns, rows))
    }

    /// Convert to `blaze_data::Value::List` of row maps (preserving column order via `blaze-tab`).
    pub fn to_data_value<B: Allocator + Clone>(&self, alloc: B) -> Value<B> {
        let mut list = DataVec::with_capacity_in(self.rows.len().min(MAX_PREALLOC), alloc.clone());
        for r in self.rows.iter() {
            let mut map = Map::with_capacity_in(self.columns.len().min(r.len()).min(MAX_PREALLOC), alloc.clone());
            for (c, cell) in self.columns.iter().zip(r.iter()) {
                map.insert(
                    DataString::from_str_in(c.as_str(), alloc.clone()),
                    cell.to_data_value(alloc.clone()),
                );
            }
            list.push(Value::Map(map));
        }
        Value::List(list)
    }

    /// Render this table in token-efficient `blaze-tab` format (columnar header once + compact
    /// rows, ZERO ANSI codes, ZERO repeated-key JSON).
    pub fn render_tab_in(
        &self,
    ) -> CompactString using alloc: Alloc<'_> {
        if self.rows.is_empty() && !self.columns.is_empty() {
            let mut out = CompactString::from_str("[[");
            for (i, c) in self.columns.iter().enumerate() {
                if i > 0 {
                    out.push(' ');
                }
                push_tab_text(&mut out, c.as_str());
            }
            out.push_str("];]");
            return out;
        }
        let val = self.to_data_value(alloc);
        let opts = blaze_tab::WriteOptions {
            keys: blaze_tab::KeyOrder::Insertion,
            ..blaze_tab::WriteOptions::COMPACT
        };
        match blaze_tab::write_with(&val, opts, alloc) {
            Ok(rendered) => CompactString::from_str(rendered.as_str()),
            Err(_) => CompactString::from_str("\"failed to encode Tab table\""),
        }
    }

    /// Render a clean aligned human table over the exact same typed rows (for interactive TTY).
    pub fn render_tty_table_in(
        &self,
    ) -> CompactString using alloc: Alloc<'_> {
        let ncols = self.columns.len();
        if ncols == 0 {
            return CompactString::from_str("(empty table)");
        }
        // One outlier must not multiply its byte length by every other row.
        // Bound alignment only. Cell and header contents remain intact.
        const MAX_ALIGNMENT: usize = 128;
        let mut widths = CompactVec::with_capacity(ncols.min(MAX_PREALLOC));
        for c in self.columns.iter() {
            widths.push(c.as_str().chars().take(MAX_ALIGNMENT).count());
        }
        let mut formatted_rows: CompactVec<CompactVec<CompactString>> =
            CompactVec::with_capacity(self.rows.len().min(MAX_PREALLOC));
        for r in self.rows.iter() {
            // Keep missing trailing cells implicit until emission on ragged rows.
            let mut frow = CompactVec::with_capacity(ncols.min(r.len()).min(MAX_PREALLOC));
            for (width, cell) in widths.as_mut_slice().iter_mut().zip(r.iter()) {
                let mut s = CompactString::new();
                cell.format_plain_in(&mut s);
                let w = s.as_str().chars().take(MAX_ALIGNMENT).count();
                *width = (*width).max(w);
                frow.push(s);
            }
            formatted_rows.push(frow);
        }

        let mut out = CompactString::new();
        // Header row
        for (i, (c, &width)) in self.columns.iter().zip(widths.iter()).enumerate() {
            if i > 0 {
                out.push_str("  ");
            }
            out.push_str(c.as_str());
            if i + 1 < ncols {
                let pad = width.saturating_sub(c.as_str().chars().count());
                for _ in 0..pad {
                    out.push(' ');
                }
            }
        }
        out.push('\n');
        // Separator rule
        for (i, &w) in widths.iter().enumerate() {
            if i > 0 {
                out.push_str("  ");
            }
            for _ in 0..w {
                out.push('─');
            }
        }
        // Data rows
        if formatted_rows.is_empty() {
            out.push_str("\n(0 rows)");
        } else {
            for r in formatted_rows.iter() {
                out.push('\n');
                for (i, &width) in widths.iter().enumerate() {
                    if i > 0 {
                        out.push_str("  ");
                    }
                    let text = r.as_slice().get(i).map_or("", |cell| cell.as_str());
                    out.push_str(text);
                    if i + 1 < ncols {
                        let pad = width.saturating_sub(text.chars().take(width).count());
                        for _ in 0..pad {
                            out.push(' ');
                        }
                    }
                }
            }
        }

        while let Some(row) = formatted_rows.pop() {
            row.drop_with_alloc_elems(alloc);
        }
        formatted_rows.free();
        widths.free();
        out
    }

    /// Render in the requested [`OutputFormat`] (`Tab` for non-TTY/MCP, `Tty` for interactive TTY).
    pub fn render_in(
        &self,
        format: OutputFormat,
    ) -> CompactString using alloc: Alloc<'_> {
        match format {
            OutputFormat::Tab => self.render_tab_in(),
            OutputFormat::Tty => match &self.tty_view {
                Some(view) => CompactString::from_str(view.as_str()),
                None => self.render_tty_table_in(),
            },
        }
    }

    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.columns.drop_with_alloc_elems(alloc);
        let mut rows = self.rows;
        while let Some(row) = rows.pop() {
            row.drop_with_alloc_elems(alloc);
        }
        rows.free();
        self.tty_view.drop_with(alloc);
        self.plan_steps.drop_with_alloc_elems(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for TableValue {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        with alloc = alloc { self.free() }
    }
}

impl fmt::Debug for TableValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TableValue")
            .field("cols", &self.columns.len())
            .field("rows", &self.rows.len())
            .finish()
    }
}

// ---------------------------------------------------------------------------
// Glob matching & sans-IO Cargo.toml CrateRecord parser
// ---------------------------------------------------------------------------

/// Iterative glob matcher supporting `*` (zero or more chars) and `?` (one UTF-8 char).
pub fn glob_match(pattern: &str, text: &str) -> bool {
    let p = pattern.as_bytes();
    let t = text.as_bytes();
    let (mut pi, mut ti) = (0usize, 0usize);
    let mut resume: Option<core::num::NonZeroUsize> = None;
    let mut star_ti = 0usize;

    while ti < t.len() {
        if p.get(pi) == Some(&b'*') {
            pi += 1;
            resume = core::num::NonZeroUsize::new(pi);
            star_ti = ti;
        } else if p.get(pi) == Some(&b'?') && text.is_char_boundary(ti) {
            pi += 1;
            let ch_len = text.get(ti..).and_then(|s| s.chars().next()).map_or(1, char::len_utf8);
            ti += ch_len;
        } else if p.get(pi) == t.get(ti) {
            pi += 1;
            ti += 1;
        } else if let Some(after_star) = resume {
            pi = after_star.get();
            star_ti += 1;
            ti = star_ti;
        } else {
            return false;
        }
    }
    while p.get(pi) == Some(&b'*') {
        pi += 1;
    }
    pi == p.len()
}

/// Parse `[workspace.package] edition = "..."` from a root `Cargo.toml` (defaults to `"2024"`).
pub fn parse_workspace_edition(root_toml: &str) -> &str {
    let mut in_ws_pkg = false;
    for raw_line in root_toml.lines() {
        let line = strip_toml_comment(raw_line).trim();
        if line.is_empty() {
            continue;
        }
        if let Some(hdr) = line.strip_prefix('[').and_then(|s| s.strip_suffix(']')) {
            in_ws_pkg = hdr.trim() == "workspace.package";
            continue;
        }
        if in_ws_pkg {
            let Some((k, v)) = line.split_once('=') else { continue };
            if k.trim() == "edition" {
                if let Some(ed) = parse_toml_string(v.trim()) {
                    return ed;
                }
            }
        }
    }
    "2024"
}

/// Pure sans-IO parser turning one crate's `Cargo.toml` (+ optional `has_src_lib` / `has_src_main`
/// hints from the filesystem) into a [`CrateRecord`].
pub fn parse_cargo_toml_crate_record(
    dir: &str,
    toml: &str,
    workspace_edition: &str,
    has_src_lib: bool,
    has_src_main: bool,
) -> Option<CrateRecord> using alloc: Alloc<'_> {
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Section {
        Other,
        Package,
        Lib,
        Deps,
        DepSubtable,
    }

    let mut section = Section::Other;
    let mut name: Option<&str> = None;
    let mut edition: &str = "2021";
    let mut is_proc_macro = false;
    let mut has_lib = has_src_lib;
    let mut has_bin = has_src_main;
    let mut deps: CompactVec<CompactString> = CompactVec::new();
    let mut seen = BTreeSet::new();
    let mut subtable_default: Option<&str> = None;
    let mut subtable_renamed = false;

    for raw_line in toml.lines() {
        let line = strip_toml_comment(raw_line).trim();
        if line.is_empty() {
            continue;
        }
        if let Some(inner) = line.strip_prefix('[').and_then(|s| s.strip_suffix(']')) {
            if section == Section::DepSubtable && !subtable_renamed {
                if let Some(dep_name) = subtable_default.take() {
                    push_unique_ustr(&mut deps, &mut seen, dep_name);
                }
            }
            subtable_default = None;
            subtable_renamed = false;

            if let Some(arr_hdr) = inner.strip_prefix('[').and_then(|s| s.strip_suffix(']')) {
                if arr_hdr.trim() == "bin" {
                    has_bin = true;
                }
                section = Section::Other;
                continue;
            }
            let header = inner.trim();
            if header == "package" {
                section = Section::Package;
            } else if header == "lib" {
                has_lib = true;
                section = Section::Lib;
            } else if is_deps_section(header) {
                section = Section::Deps;
            } else if let Some(dep_key) = dep_subtable_name(header) {
                section = Section::DepSubtable;
                subtable_default = Some(dep_key);
            } else {
                section = Section::Other;
            }
            continue;
        }

        let Some((lhs, rhs)) = line.split_once('=') else { continue };
        let key = lhs.trim();
        let val = rhs.trim();

        match section {
            Section::Package => {
                if key == "name" {
                    if let Some(s) = parse_toml_string(val) {
                        name = Some(s);
                    }
                } else if key == "edition" {
                    if let Some(s) = parse_toml_string(val) {
                        edition = s;
                    } else if val.contains("workspace") && val.contains("true") {
                        edition = workspace_edition;
                    }
                } else if key == "edition.workspace" && val == "true" {
                    edition = workspace_edition;
                }
            }
            Section::Lib => {
                if matches!(key, "proc-macro" | "proc_macro") && val == "true" {
                    is_proc_macro = true;
                }
            }
            Section::Deps => {
                let dep_key = key.split('.').next().unwrap_or(key).trim().trim_matches('"');
                if !dep_key.is_empty() {
                    let actual = extract_inline_package_rename(val).unwrap_or(dep_key);
                    push_unique_ustr(&mut deps, &mut seen, actual);
                }
            }
            Section::DepSubtable => {
                if key == "package" {
                    if let Some(actual) = parse_toml_string(val) {
                        push_unique_ustr(&mut deps, &mut seen, actual);
                        subtable_renamed = true;
                    }
                }
            }
            Section::Other => {}
        }
    }

    if section == Section::DepSubtable && !subtable_renamed {
        if let Some(dep_name) = subtable_default {
            push_unique_ustr(&mut deps, &mut seen, dep_name);
        }
    }

    seen.free();
    let Some(pkg_name) = name else {
        deps.drop_with_alloc_elems(alloc);
        return None;
    };

    Some(CrateRecord {
        name: CompactString::from_str(pkg_name),
        path: CompactString::from_str(dir),
        edition: CompactString::from_str(edition),
        is_proc_macro,
        has_bin,
        has_lib,
        deps,
    })
}

fn push_unique_ustr<'a>(
    out: &mut CompactVec<CompactString>,
    seen: &mut BTreeSet<&'a str>,
    name: &'a str,
) using alloc: Alloc<'_> {
    if seen.insert(name) {
        out.push(CompactString::from_str(name));
    }
}

fn strip_toml_comment(line: &str) -> &str {
    let mut in_double = false;
    let mut in_single = false;
    let mut escaped = false;
    for (idx, b) in line.bytes().enumerate() {
        if escaped {
            escaped = false;
            continue;
        }
        if in_double {
            if b == b'\\' {
                escaped = true;
            } else if b == b'"' {
                in_double = false;
            }
        } else if in_single {
            if b == b'\'' {
                in_single = false;
            }
        } else if b == b'"' {
            in_double = true;
        } else if b == b'\'' {
            in_single = true;
        } else if b == b'#' {
            return line.get(..idx).unwrap_or(line);
        }
    }
    line
}

fn parse_toml_string(val: &str) -> Option<&str> {
    if let Some(inner) = val.strip_prefix('"').and_then(|s| s.strip_suffix('"')) {
        return Some(inner);
    }
    if let Some(inner) = val.strip_prefix('\'').and_then(|s| s.strip_suffix('\'')) {
        return Some(inner);
    }
    None
}

fn is_deps_section(header: &str) -> bool {
    matches!(header, "dependencies" | "dev-dependencies" | "build-dependencies")
        || (header.starts_with("target.")
            && (header.ends_with(".dependencies")
                || header.ends_with(".dev-dependencies")
                || header.ends_with(".build-dependencies")))
}

fn dep_subtable_name(header: &str) -> Option<&str> {
    for prefix in ["dependencies.", "dev-dependencies.", "build-dependencies."] {
        if let Some(rest) = header.strip_prefix(prefix) {
            let name = rest.split('.').next().unwrap_or(rest).trim().trim_matches('"');
            if !name.is_empty() {
                return Some(name);
            }
        }
    }
    None
}

fn extract_inline_package_rename(val: &str) -> Option<&str> {
    let (_, after) = val.split_once("package")?;
    let after = after.trim_start();
    let after_eq = after.strip_prefix('=')?.trim_start();
    let quote = after_eq.as_bytes().first().copied()?;
    if quote != b'"' && quote != b'\'' {
        return None;
    }
    let rest = after_eq.get(1..)?;
    let end = rest.find(char::from(quote))?;
    rest.get(..end)
}

/// Emit one text token safe in both column/key and value position.
pub(crate) fn push_tab_text(out: &mut CompactString, key: &str) using alloc: Alloc<'_> {
    if blaze_tab::is_bare_key(key) {
        out.push_str(key);
    } else if blaze_tab::is_bare_value(key) {
        // A colon is valid in bare values but separates keys from values.
        out.push('"');
        out.push_str(key);
        out.push('"');
    } else {
        let text = Value::Text(DataString::from_str_in(key, alloc));
        match blaze_tab::write(&text, alloc) {
            Ok(encoded) => out.push_str(encoded.as_str()),
            Err(_) => out.push_str("\"failed to encode Tab text\""),
        }
    }
}

pub(crate) fn push_i64(
    out: &mut CompactString,
    val: i64,
) using alloc: Alloc<'_> {
    if val < 0 {
        out.push('-');
    }
    let mut n = val.unsigned_abs();
    let mut buf = [0u8; 24];
    let mut i = buf.len();
    for digit in buf.iter_mut().rev() {
        i -= 1;
        *digit = b'0' + u8::try_from(n % 10).unwrap_or_default();
        n /= 10;
        if n == 0 {
            break;
        }
    }
    if let Some(Ok(s)) = buf.get(i..).map(core::str::from_utf8) {
        out.push_str(s);
    }
}

#[inline]
pub(super) fn canonical_f64(v: f64) -> f64 {
    if v == 0.0 {
        0.0
    } else if v.is_nan() {
        f64::NAN
    } else {
        v
    }
}

/// Truncate a finite binary64 toward zero, rejecting out-of-range integers.
pub(super) fn trunc_i64(v: f64) -> Option<i64> {
    let bits = v.to_bits();
    let Ok(biased) = i32::try_from((bits >> 52) & 0x7ff) else { return None };
    let exponent = biased - 1023;
    if exponent < 0 {
        return Some(0);
    }
    if exponent > 63 {
        return None;
    }
    // The implicit leading one sits at bit 52. The largest shift yields 64 bits.
    let significand = i128::from((bits & ((1 << 52) - 1)) | (1 << 52));
    let magnitude = (significand << exponent) >> 52;
    match i64::try_from(if v.is_sign_negative() { -magnitude } else { magnitude }) {
        Ok(value) => Some(value),
        Err(_) => None,
    }
}

/// Exact comparison between `i64` and `f64` without rounding integers above 2^53.
pub(crate) fn cmp_i64_f64(a: i64, b: f64) -> Ordering {
    let Some(truncated) = trunc_i64(b) else {
        return if b < 0.0 { Ordering::Greater } else { Ordering::Less };
    };
    a.cmp(&truncated).then_with(|| {
        // A truncated binary64 is exactly representable, including beyond 2^53.
        let integer = Int::from_i64(truncated).as_f64_exact().unwrap_or(b);
        canonical_f64(integer).total_cmp(&canonical_f64(b))
    })
}

fn push_indent(
    out: &mut CompactString,
    depth: usize,
) using alloc: Alloc<'_> {
    // Deep plans should grow with their operator text, not the sum of depths.
    for _ in 0..depth.min(32) {
        out.push_str("  ");
    }
}

pub(crate) fn push_f64(
    out: &mut CompactString,
    val: f64,
) using alloc: Alloc<'_> {
    use fmt::Write as _;
    // Shortest round-trip decimal, including subnormals with up to 324 fractional digits.
    let mut sb = FixedString::<327>::new();
    if write!(&mut sb, "{val}").is_ok() {
        out.push_str(sb.as_str());
    } else {
        let decimal = blaze_own::text::format(alloc, core::format_args!("{val}"));
        out.push_str(decimal.as_str());
    }
}
