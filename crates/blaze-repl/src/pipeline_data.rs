//! Workspace relational data model, Datalog-complete graph combinators (`fixpoint`,
//! `reachable_from`, iterative Tarjan `sccs`), and dual `blaze-tab` / TTY table renderers.
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, zero stored allocators
//! (`UnmanagedVec<'id, _>` / `UnmanagedString<'id>` + `BrandedAlloc<'id, A>` + `DropWith`).

#![blaze::sans_io]

use core::alloc::Allocator;
use core::cmp::Ordering;
use core::fmt;

use blaze_data::{Int, Map, Value};
use blaze_own::{
    Alloc, BrandedAlloc, DropWith, String, UnmanagedString, UnmanagedVec, Vec, replace_linear,
};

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
pub struct CrateRecord<'id> {
    pub name: UnmanagedString<'id>,
    pub path: UnmanagedString<'id>,
    pub edition: UnmanagedString<'id>,
    pub is_proc_macro: bool,
    pub has_bin: bool,
    pub has_lib: bool,
    pub deps: UnmanagedVec<'id, UnmanagedString<'id>>,
}

impl<'id> CrateRecord<'id> {
    /// Construct a new crate record with owned copies in `alloc`.
    #[expect(clippy::too_many_arguments, reason = "explicit crate metadata constructor")]
    pub fn new_in<A: Allocator>(
        name: &str,
        path: &str,
        edition: &str,
        is_proc_macro: bool,
        has_bin: bool,
        has_lib: bool,
        deps: &[&str],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Self {
        let mut dep_vec = UnmanagedVec::with_capacity_in(alloc, deps.len());
        for &d in deps {
            if !dep_vec.iter().any(|existing: &UnmanagedString<'id>| existing.as_str() == d) {
                dep_vec.push(alloc, UnmanagedString::from_str_in(alloc, d));
            }
        }
        Self {
            name: UnmanagedString::from_str_in(alloc, name),
            path: UnmanagedString::from_str_in(alloc, path),
            edition: UnmanagedString::from_str_in(alloc, edition),
            is_proc_macro,
            has_bin,
            has_lib,
            deps: dep_vec,
        }
    }

    /// Deep-clone into `alloc`.
    pub fn clone_in<A: Allocator>(&self, alloc: &BrandedAlloc<'id, A>) -> Self {
        let mut deps = UnmanagedVec::with_capacity_in(alloc, self.deps.len());
        for d in self.deps.iter() {
            deps.push(alloc, d.clone_in(alloc));
        }
        Self {
            name: self.name.clone_in(alloc),
            path: self.path.clone_in(alloc),
            edition: self.edition.clone_in(alloc),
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
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.name.free(alloc);
        self.path.free(alloc);
        self.edition.free(alloc);
        self.deps.free_elements_with(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for CrateRecord<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

impl fmt::Debug for CrateRecord<'_> {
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
pub struct WorkspaceCatalog<'id> {
    crates: UnmanagedVec<'id, CrateRecord<'id>>,
    /// Deterministic topological order (dependencies before dependents; alphabetical tie-break).
    topo_order: UnmanagedVec<'id, usize>,
    /// Rank of crate `i` inside `topo_order` (`topo_rank[topo_order[r]] == r`).
    topo_rank: UnmanagedVec<'id, usize>,
    /// Workspace-internal direct dependency count per crate.
    ws_deps_count: UnmanagedVec<'id, usize>,
    /// Workspace-internal direct reverse-dependent count per crate.
    ws_rdeps_count: UnmanagedVec<'id, usize>,
    /// 32-byte BLAKE3 digest over all crate metadata and edges (for `.blzrepl` freshness).
    fingerprint: [u8; 32],
}

impl<'id> WorkspaceCatalog<'id> {
    /// Construct an empty catalog with zero allocations.
    pub const fn empty() -> Self {
        Self {
            crates: UnmanagedVec::new(),
            topo_order: UnmanagedVec::new(),
            topo_rank: UnmanagedVec::new(),
            ws_deps_count: UnmanagedVec::new(),
            ws_rdeps_count: UnmanagedVec::new(),
            fingerprint: [0u8; 32],
        }
    }

    /// Build an indexed catalog from `crates`, computing deterministic topological order,
    /// direct dep/rdep degrees, and BLAKE3 workspace fingerprint.
    pub fn from_crates<A: Allocator>(
        mut crates: UnmanagedVec<'id, CrateRecord<'id>>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Self {
        // Canonicalize base ordering by crate name for 100% deterministic indices & fingerprint.
        sort_linear_by(crates.as_mut_slice(), |a, b| a.name.as_str().cmp(b.name.as_str()));

        let n = crates.len().min(MAX_CATALOG_CRATES);
        while crates.len() > n {
            if let Some(extra) = crates.pop() {
                extra.free(alloc);
            }
        }

        let mut ws_deps_count = UnmanagedVec::with_capacity_in(alloc, n);
        let mut ws_rdeps_count = UnmanagedVec::with_capacity_in(alloc, n);
        ws_deps_count.resize(alloc, n, 0usize);
        ws_rdeps_count.resize(alloc, n, 0usize);

        let mut in_degree = UnmanagedVec::with_capacity_in(alloc, n);
        in_degree.resize(alloc, n, 0usize);

        // Build in-degree = number of workspace dependencies of crate `i` (so leaves have 0).
        for i in 0..n {
            for dep in crates[i].deps.iter() {
                if let Ok(dep_idx) = crates
                    .as_slice()
                    .binary_search_by(|c| c.name.as_str().cmp(dep.as_str()))
                {
                    if dep_idx != i {
                        ws_deps_count.as_mut_slice()[i] += 1;
                        ws_rdeps_count.as_mut_slice()[dep_idx] += 1;
                        in_degree.as_mut_slice()[i] += 1;
                    }
                }
            }
        }

        // Kahn's algorithm with deterministic alphabetical tie-breaking (indices are name-sorted).
        let mut placed = UnmanagedVec::with_capacity_in(alloc, n);
        placed.resize(alloc, n, false);
        let mut topo_order = UnmanagedVec::with_capacity_in(alloc, n);
        let mut topo_rank = UnmanagedVec::with_capacity_in(alloc, n);
        topo_rank.resize(alloc, n, 0usize);

        while topo_order.len() < n {
            // Pick smallest-index (alphabetically earliest) unplaced node with in_degree == 0.
            let next = (0..n)
                .find(|&i| !placed[i] && in_degree[i] == 0)
                // Cycle fallback: pick alphabetically earliest unplaced node deterministically.
                .or_else(|| (0..n).find(|&i| !placed[i]));
            let Some(chosen) = next else { break };
            placed.as_mut_slice()[chosen] = true;
            let rank = topo_order.len();
            topo_order.push(alloc, chosen);
            topo_rank.as_mut_slice()[chosen] = rank;

            let chosen_name = crates[chosen].name.as_str();
            for j in 0..n {
                if !placed[j] && crates[j].depends_on(chosen_name) && in_degree[j] > 0 {
                    in_degree.as_mut_slice()[j] -= 1;
                }
            }
        }

        in_degree.free(alloc);
        placed.free(alloc);

        let fingerprint = compute_catalog_fingerprint(crates.as_slice());

        Self { crates, topo_order, topo_rank, ws_deps_count, ws_rdeps_count, fingerprint }
    }

    pub fn len(&self) -> usize {
        self.crates.len()
    }

    pub fn is_empty(&self) -> bool {
        self.crates.is_empty()
    }

    pub fn crates(&self) -> &[CrateRecord<'id>] {
        self.crates.as_slice()
    }

    pub fn get(&self, idx: usize) -> Option<&CrateRecord<'id>> {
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
        self.ws_rdeps_count.as_slice().get(idx).copied().unwrap_or(0)
    }

    pub const fn fingerprint(&self) -> [u8; 32] {
        self.fingerprint
    }

    /// Resolve a slice of workspace-relative changed file paths to matching crate indices.
    pub fn crates_for_changed_files<A: Allocator>(
        &self,
        files: &[&str],
        alloc: &BrandedAlloc<'id, A>,
    ) -> CrateSet<'id> {
        let mut indices = UnmanagedVec::new();
        for &raw in files {
            let file = raw.trim_start_matches("./");
            let mut best: Option<(usize, usize)> = None;
            for (idx, krate) in self.crates.iter().enumerate() {
                let dir = krate.path.as_str().trim_start_matches("./").trim_end_matches('/');
                let matched_len = if dir.is_empty() || dir == "." {
                    Some(0usize)
                } else if file == dir
                    || (file.starts_with(dir) && file.as_bytes().get(dir.len()) == Some(&b'/'))
                {
                    Some(dir.len())
                } else {
                    None
                };
                if let Some(len) = matched_len
                    && best.is_none_or(|(_, best_len)| len > best_len)
                {
                    best = Some((idx, len));
                }
            }
            if let Some((idx, _)) = best && !indices.iter().any(|&x| x == idx) {
                indices.push(alloc, idx);
            }
        }
        CrateSet::from_indices_topo(self, indices, alloc)
    }

    /// Deep-clone into `alloc`.
    pub fn clone_in<A: Allocator>(&self, alloc: &BrandedAlloc<'id, A>) -> Self {
        let mut crates = UnmanagedVec::with_capacity_in(alloc, self.crates.len());
        for c in self.crates.iter() {
            crates.push(alloc, c.clone_in(alloc));
        }
        let mut topo_order = UnmanagedVec::with_capacity_in(alloc, self.topo_order.len());
        for &i in self.topo_order.iter() {
            topo_order.push(alloc, i);
        }
        let mut topo_rank = UnmanagedVec::with_capacity_in(alloc, self.topo_rank.len());
        for &r in self.topo_rank.iter() {
            topo_rank.push(alloc, r);
        }
        let mut ws_deps_count = UnmanagedVec::with_capacity_in(alloc, self.ws_deps_count.len());
        for &d in self.ws_deps_count.iter() {
            ws_deps_count.push(alloc, d);
        }
        let mut ws_rdeps_count = UnmanagedVec::with_capacity_in(alloc, self.ws_rdeps_count.len());
        for &r in self.ws_rdeps_count.iter() {
            ws_rdeps_count.push(alloc, r);
        }
        Self {
            crates,
            topo_order,
            topo_rank,
            ws_deps_count,
            ws_rdeps_count,
            fingerprint: self.fingerprint,
        }
    }

    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.crates.free_elements_with(alloc);
        self.topo_order.free(alloc);
        self.topo_rank.free(alloc);
        self.ws_deps_count.free(alloc);
        self.ws_rdeps_count.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for WorkspaceCatalog<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

fn compute_catalog_fingerprint(crates: &[CrateRecord<'_>]) -> [u8; 32] {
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
pub struct CrateSet<'id> {
    /// Deduplicated catalog indices ordered by `WorkspaceCatalog::topo_rank`.
    indices: UnmanagedVec<'id, usize>,
}

impl<'id> CrateSet<'id> {
    /// Empty crate set (zero allocations).
    pub const fn empty() -> Self {
        Self { indices: UnmanagedVec::new() }
    }

    /// All workspace crates in deterministic topological order.
    pub fn all<A: Allocator>(catalog: &WorkspaceCatalog<'id>, alloc: &BrandedAlloc<'id, A>) -> Self {
        let mut indices = UnmanagedVec::with_capacity_in(alloc, catalog.topo_order.len());
        for &idx in catalog.topo_order.iter() {
            indices.push(alloc, idx);
        }
        Self { indices }
    }

    /// Normalize a raw list of catalog indices (deduplicate + sort by topological rank).
    pub fn from_indices_topo<A: Allocator>(
        catalog: &WorkspaceCatalog<'id>,
        mut indices: UnmanagedVec<'id, usize>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Self {
        indices
            .as_mut_slice()
            .sort_unstable_by_key(|&idx| (catalog.topo_rank(idx), idx));
        let mut deduped = UnmanagedVec::with_capacity_in(alloc, indices.len());
        let mut prev: Option<usize> = None;
        for &idx in indices.iter() {
            if idx < catalog.len() && prev != Some(idx) {
                deduped.push(alloc, idx);
                prev = Some(idx);
            }
        }
        indices.free(alloc);
        Self { indices: deduped }
    }

    /// Resolve a slice of package names into a [`CrateSet`] (ignoring names not in `catalog`).
    pub fn from_names<A: Allocator>(
        catalog: &WorkspaceCatalog<'id>,
        names: &[&str],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Self {
        let mut raw = UnmanagedVec::with_capacity_in(alloc, names.len());
        for &name in names {
            if let Some(idx) = catalog.index_of(name) {
                raw.push(alloc, idx);
            }
        }
        Self::from_indices_topo(catalog, raw, alloc)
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
        self.indices.iter().any(|&i| i == idx)
    }

    /// Deep-clone into `alloc`.
    pub fn clone_in<A: Allocator>(&self, alloc: &BrandedAlloc<'id, A>) -> Self {
        let mut indices = UnmanagedVec::with_capacity_in(alloc, self.indices.len());
        for &idx in self.indices.iter() {
            indices.push(alloc, idx);
        }
        Self { indices }
    }

    /// Collect package names in deterministic topological order into `alloc`.
    pub fn names_in<A: Allocator>(
        &self,
        catalog: &WorkspaceCatalog<'id>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> UnmanagedVec<'id, UnmanagedString<'id>> {
        let mut out = UnmanagedVec::with_capacity_in(alloc, self.indices.len());
        for &idx in self.indices.iter() {
            if let Some(krate) = catalog.get(idx) {
                out.push(alloc, krate.name.clone_in(alloc));
            }
        }
        out
    }

    /// Filter to crates whose name matches glob `pattern` (`*`, `?`, exact).
    pub fn named<A: Allocator>(
        &self,
        catalog: &WorkspaceCatalog<'id>,
        pattern: &str,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Self {
        let mut out = UnmanagedVec::new();
        for &idx in self.indices.iter() {
            if let Some(krate) = catalog.get(idx)
                && glob_match(pattern, krate.name.as_str())
            {
                out.push(alloc, idx);
            }
        }
        Self { indices: out }
    }

    /// Select a single exact package name from this set.
    pub fn package<A: Allocator>(
        &self,
        catalog: &WorkspaceCatalog<'id>,
        name: &str,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Self {
        let mut out = UnmanagedVec::new();
        if let Some(idx) = catalog.index_of(name)
            && self.contains_idx(idx)
        {
            out.push(alloc, idx);
        }
        Self { indices: out }
    }

    /// Filter by an arbitrary Rust predicate over `(idx, &CrateRecord)`.
    pub fn filter_where<A: Allocator>(
        &self,
        catalog: &WorkspaceCatalog<'id>,
        mut pred: impl FnMut(usize, &CrateRecord<'id>) -> bool,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Self {
        let mut out = UnmanagedVec::new();
        for &idx in self.indices.iter() {
            if let Some(krate) = catalog.get(idx)
                && pred(idx, krate)
            {
                out.push(alloc, idx);
            }
        }
        Self { indices: out }
    }

    /// Direct 1-hop workspace dependencies of every crate in `self` (building block for `fixpoint`).
    pub fn direct_deps<A: Allocator>(
        &self,
        catalog: &WorkspaceCatalog<'id>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Self {
        let mut raw = UnmanagedVec::new();
        for &idx in self.indices.iter() {
            if let Some(krate) = catalog.get(idx) {
                for dep in krate.deps.iter() {
                    if let Some(dep_idx) = catalog.index_of(dep.as_str()) && dep_idx != idx {
                        raw.push(alloc, dep_idx);
                    }
                }
            }
        }
        Self::from_indices_topo(catalog, raw, alloc)
    }

    /// Direct 1-hop reverse dependents of every crate in `self` (building block for `fixpoint`).
    pub fn direct_rdeps<A: Allocator>(
        &self,
        catalog: &WorkspaceCatalog<'id>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Self {
        let mut raw = UnmanagedVec::new();
        for (cand_idx, cand) in catalog.crates().iter().enumerate() {
            let depends_on_any = self.indices.iter().any(|&seed_idx| {
                seed_idx != cand_idx
                    && catalog
                        .get(seed_idx)
                        .is_some_and(|s| cand.depends_on(s.name.as_str()))
            });
            if depends_on_any {
                raw.push(alloc, cand_idx);
            }
        }
        Self::from_indices_topo(catalog, raw, alloc)
    }

    /// Strict transitive workspace dependencies of `seed_name` (when `Some`) or of `self` (when
    /// `None`), intersected with `self` when `seed_name` is `Some`.
    pub fn deps<A: Allocator>(
        &self,
        catalog: &WorkspaceCatalog<'id>,
        seed_name: Option<&str>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Self {
        let seeds = match seed_name {
            Some(name) => {
                let mut v = UnmanagedVec::new();
                if let Some(idx) = catalog.index_of(name) {
                    v.push(alloc, idx);
                }
                v
            }
            None => {
                let mut v = UnmanagedVec::with_capacity_in(alloc, self.indices.len());
                for &idx in self.indices.iter() {
                    v.push(alloc, idx);
                }
                v
            }
        };
        let n = catalog.len();
        let mut visited = UnmanagedVec::with_capacity_in(alloc, n);
        visited.resize(alloc, n, false);
        for &seed in seeds.iter() {
            if seed < n {
                visited.as_mut_slice()[seed] = true;
            }
        }
        let mut queue = UnmanagedVec::new();

        for &seed in seeds.iter() {
            if let Some(krate) = catalog.get(seed) {
                for dep in krate.deps.iter() {
                    if let Some(dep_idx) = catalog.index_of(dep.as_str())
                        && dep_idx < n
                        && !visited[dep_idx]
                    {
                        visited.as_mut_slice()[dep_idx] = true;
                        queue.push(alloc, dep_idx);
                    }
                }
            }
        }
        seeds.free(alloc);

        let mut head = 0usize;
        while head < queue.len() {
            let cur = queue[head];
            head += 1;
            if let Some(krate) = catalog.get(cur) {
                for dep in krate.deps.iter() {
                    if let Some(dep_idx) = catalog.index_of(dep.as_str())
                        && dep_idx < n
                        && !visited[dep_idx]
                    {
                        visited.as_mut_slice()[dep_idx] = true;
                        queue.push(alloc, dep_idx);
                    }
                }
            }
        }
        visited.free(alloc);

        if seed_name.is_some() {
            let mut filtered = UnmanagedVec::new();
            for &idx in queue.iter() {
                if self.contains_idx(idx) {
                    filtered.push(alloc, idx);
                }
            }
            queue.free(alloc);
            Self::from_indices_topo(catalog, filtered, alloc)
        } else {
            Self::from_indices_topo(catalog, queue, alloc)
        }
    }

    /// Strict transitive reverse workspace dependents of `seed_name` (when `Some`) or of `self`
    /// (when `None`), scoped to `self` when `seed_name` is `Some`.
    pub fn rdeps<A: Allocator>(
        &self,
        catalog: &WorkspaceCatalog<'id>,
        seed_name: Option<&str>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Self {
        let seeds = match seed_name {
            Some(name) => {
                let mut v = UnmanagedVec::new();
                if let Some(idx) = catalog.index_of(name) {
                    v.push(alloc, idx);
                }
                v
            }
            None => {
                let mut v = UnmanagedVec::with_capacity_in(alloc, self.indices.len());
                for &idx in self.indices.iter() {
                    v.push(alloc, idx);
                }
                v
            }
        };
        let n = catalog.len();
        let mut visited = UnmanagedVec::with_capacity_in(alloc, n);
        visited.resize(alloc, n, false);
        for &seed in seeds.iter() {
            if seed < n {
                visited.as_mut_slice()[seed] = true;
            }
        }
        let mut queue = UnmanagedVec::new();

        for (i, krate) in catalog.crates().iter().enumerate() {
            let dep_on_seed = seeds.iter().any(|&s| {
                s != i && catalog.get(s).is_some_and(|sk| krate.depends_on(sk.name.as_str()))
            });
            if dep_on_seed && !visited[i] {
                visited.as_mut_slice()[i] = true;
                queue.push(alloc, i);
            }
        }
        seeds.free(alloc);

        let mut head = 0usize;
        while head < queue.len() {
            let cur = queue[head];
            head += 1;
            let Some(cur_name) = catalog.get(cur).map(|k| k.name.as_str()) else { continue };
            for (i, krate) in catalog.crates().iter().enumerate() {
                if !visited[i] && krate.depends_on(cur_name) {
                    visited.as_mut_slice()[i] = true;
                    queue.push(alloc, i);
                }
            }
        }
        visited.free(alloc);

        if seed_name.is_some() {
            let mut filtered = UnmanagedVec::new();
            for &idx in queue.iter() {
                if self.contains_idx(idx) {
                    filtered.push(alloc, idx);
                }
            }
            queue.free(alloc);
            Self::from_indices_topo(catalog, filtered, alloc)
        } else {
            Self::from_indices_topo(catalog, queue, alloc)
        }
    }

    /// Set union (`self ∪ other`) preserving deterministic topological order.
    pub fn union<A: Allocator>(
        &self,
        catalog: &WorkspaceCatalog<'id>,
        other: &CrateSet<'id>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Self {
        let mut raw = UnmanagedVec::with_capacity_in(alloc, self.indices.len() + other.indices.len());
        for &i in self.indices.iter() {
            raw.push(alloc, i);
        }
        for &i in other.indices.iter() {
            raw.push(alloc, i);
        }
        Self::from_indices_topo(catalog, raw, alloc)
    }

    /// Set intersection (`self ∩ other`) preserving deterministic topological order.
    pub fn intersect<A: Allocator>(
        &self,
        other: &CrateSet<'id>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Self {
        let mut out = UnmanagedVec::new();
        for &i in self.indices.iter() {
            if other.contains_idx(i) {
                out.push(alloc, i);
            }
        }
        Self { indices: out }
    }

    /// Set difference (`self \ other`, stratified Datalog negation).
    pub fn minus<A: Allocator>(
        &self,
        other: &CrateSet<'id>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Self {
        let mut out = UnmanagedVec::new();
        for &i in self.indices.iter() {
            if !other.contains_idx(i) {
                out.push(alloc, i);
            }
        }
        Self { indices: out }
    }

    /// Convert this `CrateSet` into a typed structured [`TableValue`] for `.inspect()` / `.table()`.
    pub fn to_table<A: Allocator>(
        &self,
        catalog: &WorkspaceCatalog<'id>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> TableValue<'id> {
        let cols = ["name", "path", "edition", "is_proc_macro", "has_bin", "has_lib", "deps", "rdeps"];
        let mut columns = UnmanagedVec::with_capacity_in(alloc, cols.len());
        for c in cols {
            columns.push(alloc, UnmanagedString::from_str_in(alloc, c));
        }
        let mut rows = UnmanagedVec::with_capacity_in(alloc, self.indices.len());
        for &idx in self.indices.iter() {
            if let Some(krate) = catalog.get(idx) {
                let mut row = UnmanagedVec::with_capacity_in(alloc, cols.len());
                row.push(alloc, CellValue::Text(krate.name.clone_in(alloc)));
                row.push(alloc, CellValue::Text(krate.path.clone_in(alloc)));
                row.push(alloc, CellValue::Text(krate.edition.clone_in(alloc)));
                row.push(alloc, CellValue::Bool(krate.is_proc_macro));
                row.push(alloc, CellValue::Bool(krate.has_bin));
                row.push(alloc, CellValue::Bool(krate.has_lib));
                row.push(alloc, CellValue::Int(catalog.ws_deps_count(idx) as i64));
                row.push(alloc, CellValue::Int(catalog.ws_rdeps_count(idx) as i64));
                rows.push(alloc, row);
            }
        }
        TableValue::new(columns, rows)
    }

    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.indices.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for CrateSet<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

impl PartialEq for CrateSet<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.indices.as_slice() == other.indices.as_slice()
    }
}

impl Eq for CrateSet<'_> {}

impl fmt::Debug for CrateSet<'_> {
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
pub fn fixpoint_crates<'id, A: Allocator, E>(
    catalog: &WorkspaceCatalog<'id>,
    seed: CrateSet<'id>,
    mut step: impl FnMut(&CrateSet<'id>) -> Result<CrateSet<'id>, E>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<CrateSet<'id>, E> {
    let mut acc = seed;
    for _ in 0..MAX_FIXPOINT_ITERS {
        let delta = match step(&acc) {
            Ok(d) => d,
            Err(err) => {
                acc.free(alloc);
                return Err(err);
            }
        };
        let next = acc.union(catalog, &delta, alloc);
        delta.free(alloc);
        let converged = next.indices() == acc.indices();
        acc.free(alloc);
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
pub fn reachable_from_edge<'id, A: Allocator, E>(
    catalog: &WorkspaceCatalog<'id>,
    seed: &CrateSet<'id>,
    mut edge: impl FnMut(usize, usize) -> Result<bool, E>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<CrateSet<'id>, E> {
    let n = catalog.len();
    let mut visited = UnmanagedVec::with_capacity_in(alloc, n);
    visited.resize(alloc, n, false);
    let mut queue = UnmanagedVec::new();

    for &idx in seed.indices() {
        if idx < n && !visited[idx] {
            visited.as_mut_slice()[idx] = true;
            queue.push(alloc, idx);
        }
    }

    let mut head = 0usize;
    while head < queue.len() {
        let from = queue[head];
        head += 1;
        for to in 0..n {
            if visited[to] {
                continue;
            }
            match edge(from, to) {
                Ok(true) => {
                    visited.as_mut_slice()[to] = true;
                    queue.push(alloc, to);
                }
                Ok(false) => {}
                Err(err) => {
                    visited.free(alloc);
                    queue.free(alloc);
                    return Err(err);
                }
            }
        }
    }

    visited.free(alloc);
    Ok(CrateSet::from_indices_topo(catalog, queue, alloc))
}

/// Iterative Tarjan strongly connected components over the subgraph induced by `subset`.
///
/// Returns a typed [`TableValue`] with columns `scc_id`, `size`, `is_cycle`, `members` (sorted
/// deterministically by SCC member names). Zero recursion — safe for arbitrarily deep graphs.
pub fn tarjan_sccs_table<'id, A: Allocator>(
    catalog: &WorkspaceCatalog<'id>,
    subset: &CrateSet<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> TableValue<'id> {
    let n = catalog.len();
    let mut in_subset = UnmanagedVec::with_capacity_in(alloc, n);
    in_subset.resize(alloc, n, false);
    for &idx in subset.indices() {
        if idx < n {
            in_subset.as_mut_slice()[idx] = true;
        }
    }

    // Build adjacency lists restricted to `subset`.
    let mut adj: UnmanagedVec<'id, UnmanagedVec<'id, usize>> = UnmanagedVec::with_capacity_in(alloc, n);
    for i in 0..n {
        let mut neighbors = UnmanagedVec::new();
        if in_subset[i] && let Some(krate) = catalog.get(i) {
            for dep in krate.deps.iter() {
                if let Some(d_idx) = catalog.index_of(dep.as_str()) && d_idx < n && in_subset[d_idx] {
                    neighbors.push(alloc, d_idx);
                }
            }
        }
        adj.push(alloc, neighbors);
    }

    let mut index_of: UnmanagedVec<'id, i32> = UnmanagedVec::with_capacity_in(alloc, n);
    let mut lowlink: UnmanagedVec<'id, i32> = UnmanagedVec::with_capacity_in(alloc, n);
    let mut on_stack: UnmanagedVec<'id, bool> = UnmanagedVec::with_capacity_in(alloc, n);
    index_of.resize(alloc, n, -1);
    lowlink.resize(alloc, n, 0);
    on_stack.resize(alloc, n, false);

    let mut tarjan_stack: UnmanagedVec<'id, usize> = UnmanagedVec::new();
    // Explicit DFS call stack: `(node, next_neighbor_pos)`.
    let mut dfs_stack: UnmanagedVec<'id, (usize, usize)> = UnmanagedVec::new();
    let mut next_index: i32 = 0;

    let mut components: UnmanagedVec<'id, UnmanagedVec<'id, usize>> = UnmanagedVec::new();

    for start in 0..n {
        if !in_subset[start] || index_of[start] != -1 {
            continue;
        }
        index_of.as_mut_slice()[start] = next_index;
        lowlink.as_mut_slice()[start] = next_index;
        next_index += 1;
        tarjan_stack.push(alloc, start);
        on_stack.as_mut_slice()[start] = true;
        dfs_stack.push(alloc, (start, 0));

        while let Some(&(v, edge_i)) = dfs_stack.as_slice().last() {
            if edge_i < adj[v].len() {
                let w = adj[v][edge_i];
                if let Some(top) = dfs_stack.as_mut_slice().last_mut() {
                    top.1 = edge_i + 1;
                }
                if index_of[w] == -1 {
                    index_of.as_mut_slice()[w] = next_index;
                    lowlink.as_mut_slice()[w] = next_index;
                    next_index += 1;
                    tarjan_stack.push(alloc, w);
                    on_stack.as_mut_slice()[w] = true;
                    dfs_stack.push(alloc, (w, 0));
                } else if on_stack[w] {
                    let lv = lowlink[v];
                    let iw = index_of[w];
                    if iw < lv {
                        lowlink.as_mut_slice()[v] = iw;
                    }
                }
            } else {
                let _ = dfs_stack.pop();
                if let Some(&(parent, _)) = dfs_stack.as_slice().last() {
                    let lp = lowlink[parent];
                    let lv = lowlink[v];
                    if lv < lp {
                        lowlink.as_mut_slice()[parent] = lv;
                    }
                }
                if lowlink[v] == index_of[v] {
                    let mut comp = UnmanagedVec::new();
                    while let Some(w) = tarjan_stack.pop() {
                        on_stack.as_mut_slice()[w] = false;
                        comp.push(alloc, w);
                        if w == v {
                            break;
                        }
                    }
                    comp.as_mut_slice().sort_unstable();
                    components.push(alloc, comp);
                }
            }
        }
    }

    // Build table rows: scc_id, size, is_cycle, members.
    let cols = ["scc_id", "size", "is_cycle", "members"];
    let mut columns = UnmanagedVec::with_capacity_in(alloc, cols.len());
    for c in cols {
        columns.push(alloc, UnmanagedString::from_str_in(alloc, c));
    }
    let mut rows = UnmanagedVec::with_capacity_in(alloc, components.len());
    for (scc_id, comp) in components.iter().enumerate() {
        let is_cycle = comp.len() > 1
            || (comp.len() == 1 && adj[comp[0]].iter().any(|&d| d == comp[0]));
        let mut members = UnmanagedVec::with_capacity_in(alloc, comp.len());
        for &idx in comp.iter() {
            if let Some(krate) = catalog.get(idx) {
                members.push(alloc, krate.name.clone_in(alloc));
            }
        }
        let mut row = UnmanagedVec::with_capacity_in(alloc, 4);
        row.push(alloc, CellValue::Int(scc_id as i64));
        row.push(alloc, CellValue::Int(comp.len() as i64));
        row.push(alloc, CellValue::Bool(is_cycle));
        row.push(alloc, CellValue::List(members));
        rows.push(alloc, row);
    }

    components.free_elements_with(alloc);
    dfs_stack.free(alloc);
    tarjan_stack.free(alloc);
    on_stack.free(alloc);
    lowlink.free(alloc);
    index_of.free(alloc);
    adj.free_elements_with(alloc);
    in_subset.free(alloc);

    TableValue::new(columns, rows)
}

/// Binary dependency relation `(from, to)` over workspace edges incident on `subset`.
pub fn edges_table<'id, A: Allocator>(
    catalog: &WorkspaceCatalog<'id>,
    subset: &CrateSet<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> TableValue<'id> {
    let mut columns = UnmanagedVec::with_capacity_in(alloc, 2);
    columns.push(alloc, UnmanagedString::from_str_in(alloc, "from"));
    columns.push(alloc, UnmanagedString::from_str_in(alloc, "to"));
    let mut rows = UnmanagedVec::new();
    for &idx in subset.indices() {
        if let Some(krate) = catalog.get(idx) {
            for dep in krate.deps.iter() {
                if let Some(dep_idx) = catalog.index_of(dep.as_str()) && subset.contains_idx(dep_idx) {
                    let mut row = UnmanagedVec::with_capacity_in(alloc, 2);
                    row.push(alloc, CellValue::Text(krate.name.clone_in(alloc)));
                    row.push(alloc, CellValue::Text(dep.clone_in(alloc)));
                    rows.push(alloc, row);
                }
            }
        }
    }
    TableValue::new(columns, rows)
}

// ---------------------------------------------------------------------------
// Typed structured TableValue & dual blaze-tab / TTY renderers
// ---------------------------------------------------------------------------

/// Typed scalar or string-list cell inside a [`TableValue`].
#[blaze::linear]
pub enum CellValue<'id> {
    Null,
    Bool(bool),
    Int(i64),
    Float(f64),
    Text(UnmanagedString<'id>),
    List(UnmanagedVec<'id, UnmanagedString<'id>>),
}

impl<'id> CellValue<'id> {
    pub fn clone_in<A: Allocator>(&self, alloc: &BrandedAlloc<'id, A>) -> Self {
        match self {
            Self::Null => Self::Null,
            Self::Bool(b) => Self::Bool(*b),
            Self::Int(n) => Self::Int(*n),
            Self::Float(n) => Self::Float(*n),
            Self::Text(s) => Self::Text(s.clone_in(alloc)),
            Self::List(items) => {
                let mut out = UnmanagedVec::with_capacity_in(alloc, items.len());
                for item in items.iter() {
                    out.push(alloc, item.clone_in(alloc));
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
            Self::Float(n) => Value::Float(if n.is_finite() { *n } else { 0.0 }),
            Self::Text(s) => Value::Text(String::from_str_in(s.as_str(), alloc)),
            Self::List(items) => {
                let mut out = Vec::with_capacity_in(items.len(), alloc.clone());
                for item in items.iter() {
                    out.push(Value::Text(String::from_str_in(item.as_str(), alloc.clone())));
                }
                Value::List(out)
            }
        }
    }

    pub fn cmp_order(&self, other: &Self) -> Ordering {
        match (self, other) {
            (Self::Null, Self::Null) => Ordering::Equal,
            (Self::Null, _) => Ordering::Less,
            (_, Self::Null) => Ordering::Greater,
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
            (a, b) => a.type_rank().cmp(&b.type_rank()),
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

    pub fn format_plain_in<A: Allocator>(
        &self,
        out: &mut UnmanagedString<'id>,
        alloc: &BrandedAlloc<'id, A>,
    ) {
        match self {
            Self::Null => out.push_str(alloc, "-"),
            Self::Bool(true) => out.push_str(alloc, "true"),
            Self::Bool(false) => out.push_str(alloc, "false"),
            Self::Int(n) => push_i64(out, alloc, *n),
            Self::Float(n) => push_f64(out, alloc, *n),
            Self::Text(s) => out.push_str(alloc, s.as_str()),
            Self::List(items) => {
                out.push(alloc, '[');
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        out.push_str(alloc, ", ");
                    }
                    out.push_str(alloc, item.as_str());
                }
                out.push(alloc, ']');
            }
        }
    }

    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        match self {
            Self::Null | Self::Bool(_) | Self::Int(_) | Self::Float(_) => {}
            Self::Text(s) => s.free(alloc),
            Self::List(items) => items.free_elements_with(alloc),
        }
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for CellValue<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

impl PartialEq for CellValue<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.cmp_order(other) == Ordering::Equal
    }
}

impl Eq for CellValue<'_> {}

impl fmt::Debug for CellValue<'_> {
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
pub struct TableValue<'id> {
    pub columns: UnmanagedVec<'id, UnmanagedString<'id>>,
    pub rows: UnmanagedVec<'id, UnmanagedVec<'id, CellValue<'id>>>,
    /// Optional pre-rendered rich TTY view (e.g. `dust`-style inverted shaded bar tree for
    /// `store.usage(...)`). Used only in [`OutputFormat::Tty`] when the table is returned
    /// untransformed; ignored in [`OutputFormat::Tab`] and cleared by row transformations.
    pub tty_view: Option<UnmanagedString<'id>>,
    /// Logical query plan steps accumulated across relational pipeline methods for `.explain()`.
    pub plan_steps: UnmanagedVec<'id, UnmanagedString<'id>>,
}

impl<'id> TableValue<'id> {
    /// Construct a plain typed table without a custom TTY view.
    pub const fn new(
        columns: UnmanagedVec<'id, UnmanagedString<'id>>,
        rows: UnmanagedVec<'id, UnmanagedVec<'id, CellValue<'id>>>,
    ) -> Self {
        Self { columns, rows, tty_view: None, plan_steps: UnmanagedVec::new() }
    }

    /// Construct a typed table carrying a pre-rendered custom TTY visualization.
    pub const fn with_tty_view(
        columns: UnmanagedVec<'id, UnmanagedString<'id>>,
        rows: UnmanagedVec<'id, UnmanagedVec<'id, CellValue<'id>>>,
        tty_view: Option<UnmanagedString<'id>>,
    ) -> Self {
        Self { columns, rows, tty_view, plan_steps: UnmanagedVec::new() }
    }

    /// Append a logical query-plan operator description for `.explain()`.
    pub fn push_plan_step<A: Allocator>(&mut self, step: &str, alloc: &BrandedAlloc<'id, A>) {
        self.plan_steps.push(alloc, UnmanagedString::from_str_in(alloc, step));
    }

    /// Copy plan steps from `src` into `self` (preserving upstream lineage across transforms).
    pub fn copy_plan_from<A: Allocator>(&mut self, src: &Self, alloc: &BrandedAlloc<'id, A>) {
        for s in src.plan_steps.iter() {
            self.plan_steps.push(alloc, s.clone_in(alloc));
        }
    }

    /// Render a crisp Logical vs Optimized query plan summary for `.explain()`.
    pub fn explain_in<A: Allocator>(&self, alloc: &BrandedAlloc<'id, A>) -> UnmanagedString<'id> {
        let mut out = UnmanagedString::from_str_in(alloc, "== Logical Plan ==\n");
        if self.plan_steps.is_empty() {
            out.push_str(alloc, "  Scan(table, cols=");
            push_i64(&mut out, alloc, self.columns.len() as i64);
            out.push_str(alloc, ", rows=");
            push_i64(&mut out, alloc, self.rows.len() as i64);
            out.push_str(alloc, ")\n");
        } else {
            for (depth, step) in self.plan_steps.iter().rev().enumerate() {
                for _ in 0..=depth {
                    out.push_str(alloc, "  ");
                }
                out.push_str(alloc, step.as_str());
                out.push(alloc, '\n');
            }
        }
        out.push_str(alloc, "\n== Optimized Plan (bstd::frame) ==\n");
        // Reorder pure filters before sorts/projects and push projection width down to scan.
        let mut filters = UnmanagedVec::new();
        let mut projects = UnmanagedVec::new();
        let mut sorts = UnmanagedVec::new();
        let mut limits = UnmanagedVec::new();
        let mut others = UnmanagedVec::new();
        let mut scan_line: Option<&str> = None;
        for step in self.plan_steps.iter() {
            let s = step.as_str();
            if s.starts_with("Scan(") {
                scan_line = Some(s);
            } else if s.starts_with("Filter(") {
                filters.push(alloc, s);
            } else if s.starts_with("Project(") {
                projects.push(alloc, s);
            } else if s.starts_with("Sort(") {
                sorts.push(alloc, s);
            } else if s.starts_with("Limit(") {
                limits.push(alloc, s);
            } else {
                others.push(alloc, s);
            }
        }
        let mut depth = 1usize;
        for &l in limits.iter().rev() {
            push_indent(&mut out, depth, alloc);
            out.push_str(alloc, l);
            out.push(alloc, '\n');
            depth += 1;
        }
        for &p in projects.iter().rev() {
            push_indent(&mut out, depth, alloc);
            out.push_str(alloc, p);
            out.push(alloc, '\n');
            depth += 1;
        }
        for &s in sorts.iter().rev() {
            push_indent(&mut out, depth, alloc);
            out.push_str(alloc, s);
            out.push(alloc, '\n');
            depth += 1;
        }
        for &o in others.iter().rev() {
            push_indent(&mut out, depth, alloc);
            out.push_str(alloc, o);
            out.push(alloc, '\n');
            depth += 1;
        }
        if filters.len() > 1 {
            push_indent(&mut out, depth, alloc);
            out.push_str(alloc, "Filter(fused ");
            push_i64(&mut out, alloc, filters.len() as i64);
            out.push_str(alloc, " pure predicates)\n");
            depth += 1;
        } else if let Some(&f) = filters.as_slice().first() {
            push_indent(&mut out, depth, alloc);
            out.push_str(alloc, f);
            out.push_str(alloc, " [pushed down]\n");
            depth += 1;
        }
        push_indent(&mut out, depth, alloc);
        if let Some(scan) = scan_line {
            out.push_str(alloc, scan);
        } else {
            out.push_str(alloc, "Scan(table)");
        }
        out.push_str(alloc, " [projected_cols=");
        push_i64(&mut out, alloc, self.columns.len() as i64);
        out.push_str(alloc, ", out_rows=");
        push_i64(&mut out, alloc, self.rows.len() as i64);
        out.push_str(alloc, "]");

        filters.free(alloc);
        projects.free(alloc);
        sorts.free(alloc);
        limits.free(alloc);
        others.free(alloc);
        out
    }

    pub fn col_index(&self, name: &str) -> Option<usize> {
        self.columns.iter().position(|c| c.as_str() == name)
    }

    pub fn row_count(&self) -> usize {
        self.rows.len()
    }

    pub fn clone_in<A: Allocator>(&self, alloc: &BrandedAlloc<'id, A>) -> Self {
        let mut out = self.clone_rows_in(alloc);
        if let Some(old) =
            replace_linear(&mut out.tty_view, self.tty_view.as_ref().map(|v| v.clone_in(alloc)))
        {
            old.free(alloc);
        }
        out
    }

    /// Deep-clone columns and rows without carrying any pre-rendered custom TTY view
    /// (used after `.sort_by`, `.sort_by_desc`, `.take`, etc. alter the rows).
    pub fn clone_rows_in<A: Allocator>(&self, alloc: &BrandedAlloc<'id, A>) -> Self {
        let mut columns = UnmanagedVec::with_capacity_in(alloc, self.columns.len());
        for c in self.columns.iter() {
            columns.push(alloc, c.clone_in(alloc));
        }
        let mut rows = UnmanagedVec::with_capacity_in(alloc, self.rows.len());
        for r in self.rows.iter() {
            let mut row = UnmanagedVec::with_capacity_in(alloc, r.len());
            for cell in r.iter() {
                row.push(alloc, cell.clone_in(alloc));
            }
            rows.push(alloc, row);
        }
        let mut plan_steps = UnmanagedVec::with_capacity_in(alloc, self.plan_steps.len());
        for s in self.plan_steps.iter() {
            plan_steps.push(alloc, s.clone_in(alloc));
        }
        Self { columns, rows, tty_view: None, plan_steps }
    }

    /// Sort rows by column `col_name` (ascending or descending), returning `false` if column absent.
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
            if descending { ord.reverse() } else { ord }
        });
        true
    }

    /// Keep at most the first `limit` rows.
    pub fn take_rows<A: Allocator>(&mut self, limit: usize, alloc: &BrandedAlloc<'id, A>) {
        while self.rows.len() > limit {
            if let Some(row) = self.rows.pop() {
                row.free_elements_with(alloc);
            }
        }
    }

    /// Remove duplicate rows (preserving first-seen order).
    pub fn distinct<A: Allocator>(&self, alloc: &BrandedAlloc<'id, A>) -> Self {
        let mut columns = UnmanagedVec::with_capacity_in(alloc, self.columns.len());
        for c in self.columns.iter() {
            columns.push(alloc, c.clone_in(alloc));
        }
        let mut rows: UnmanagedVec<'id, UnmanagedVec<'id, CellValue<'id>>> = UnmanagedVec::new();
        for r in self.rows.iter() {
            let dup = rows.iter().any(|existing| existing.as_slice() == r.as_slice());
            if !dup {
                let mut row = UnmanagedVec::with_capacity_in(alloc, r.len());
                for cell in r.iter() {
                    row.push(alloc, cell.clone_in(alloc));
                }
                rows.push(alloc, row);
            }
        }
        Self::new(columns, rows)
    }

    /// Project a subset of columns by name (rejecting unknown or duplicate column names).
    pub fn project<A: Allocator>(
        &self,
        col_names: &[&str],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Option<Self> {
        let mut col_indices = UnmanagedVec::with_capacity_in(alloc, col_names.len());
        for (pos, &name) in col_names.iter().enumerate() {
            if col_names[..pos].contains(&name) {
                col_indices.free(alloc);
                return None;
            }
            let Some(idx) = self.col_index(name) else {
                col_indices.free(alloc);
                return None;
            };
            col_indices.push(alloc, idx);
        }
        let mut columns = UnmanagedVec::with_capacity_in(alloc, col_names.len());
        for &name in col_names {
            columns.push(alloc, UnmanagedString::from_str_in(alloc, name));
        }
        let mut rows = UnmanagedVec::with_capacity_in(alloc, self.rows.len());
        for r in self.rows.iter() {
            let mut row = UnmanagedVec::with_capacity_in(alloc, col_indices.len());
            for &idx in col_indices.iter() {
                let cell = match r.as_slice().get(idx) {
                    Some(c) => c.clone_in(alloc),
                    None => CellValue::Null,
                };
                row.push(alloc, cell);
            }
            rows.push(alloc, row);
        }
        col_indices.free(alloc);
        Some(Self::new(columns, rows))
    }

    /// Equi-join `self` with `other` on `self[left_col] == other[right_col]` (full relational join!).
    pub fn equi_join<A: Allocator>(
        &self,
        other: &TableValue<'id>,
        left_col: &str,
        right_col: &str,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Option<Self> {
        let l_idx = self.col_index(left_col)?;
        let r_idx = other.col_index(right_col)?;

        let mut columns = UnmanagedVec::with_capacity_in(alloc, self.columns.len() + other.columns.len());
        for c in self.columns.iter() {
            columns.push(alloc, c.clone_in(alloc));
        }
        for (ri, c) in other.columns.iter().enumerate() {
            if ri == r_idx && c.as_str() == left_col {
                continue;
            }
            if columns.iter().any(|existing| existing.as_str() == c.as_str()) {
                let mut candidate = UnmanagedString::from_str_in(alloc, "right_");
                candidate.push_str(alloc, c.as_str());
                let mut suffix = 2usize;
                while columns.iter().any(|existing| existing.as_str() == candidate.as_str()) {
                    candidate.free(alloc);
                    candidate = UnmanagedString::from_str_in(alloc, "right_");
                    candidate.push_str(alloc, c.as_str());
                    candidate.push(alloc, '_');
                    push_i64(&mut candidate, alloc, suffix as i64);
                    suffix += 1;
                }
                columns.push(alloc, candidate);
            } else {
                columns.push(alloc, c.clone_in(alloc));
            }
        }

        let mut rows = UnmanagedVec::new();
        for lr in self.rows.iter() {
            let Some(lk) = lr.as_slice().get(l_idx) else { continue };
            for rr in other.rows.iter() {
                let Some(rk) = rr.as_slice().get(r_idx) else { continue };
                if lk != rk {
                    continue;
                }
                let mut joined = UnmanagedVec::with_capacity_in(alloc, columns.len());
                for cell in lr.iter() {
                    joined.push(alloc, cell.clone_in(alloc));
                }
                for (ri, cell) in rr.iter().enumerate() {
                    if ri == r_idx && other.columns[ri].as_str() == left_col {
                        continue;
                    }
                    joined.push(alloc, cell.clone_in(alloc));
                }
                rows.push(alloc, joined);
            }
        }
        Some(Self::new(columns, rows))
    }

    /// Convert to `blaze_data::Value::List` of row maps (preserving column order via `blaze-tab`).
    pub fn to_data_value<B: Allocator + Clone>(&self, alloc: B) -> Value<B> {
        let mut list = Vec::with_capacity_in(self.rows.len(), alloc.clone());
        for r in self.rows.iter() {
            let mut map = Map::with_capacity_in(self.columns.len(), alloc.clone());
            for (c, cell) in self.columns.iter().zip(r.iter()) {
                map.insert(
                    String::from_str_in(c.as_str(), alloc.clone()),
                    cell.to_data_value(alloc.clone()),
                );
            }
            list.push(Value::Map(map));
        }
        Value::List(list)
    }

    /// Render this table in token-efficient `blaze-tab` format (columnar header once + compact
    /// rows, ZERO ANSI codes, ZERO repeated-key JSON).
    pub fn render_tab_in<A: Allocator + Clone>(
        &self,
        alloc: &BrandedAlloc<'id, A>,
    ) -> UnmanagedString<'id> {
        if self.rows.is_empty() {
            let mut out = UnmanagedString::from_str_in(alloc, "[[");
            for (i, c) in self.columns.iter().enumerate() {
                if i > 0 {
                    out.push(alloc, ' ');
                }
                let s = c.as_str();
                let bare = !s.is_empty()
                    && s.bytes()
                        .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-');
                if bare {
                    out.push_str(alloc, s);
                } else {
                    out.push(alloc, '"');
                    for ch in s.chars() {
                        match ch {
                            '"' => out.push_str(alloc, "\\\""),
                            '\\' => out.push_str(alloc, "\\\\"),
                            '\n' => out.push_str(alloc, "\\n"),
                            '\r' => out.push_str(alloc, "\\r"),
                            '\t' => out.push_str(alloc, "\\t"),
                            other => out.push(alloc, other),
                        }
                    }
                    out.push(alloc, '"');
                }
            }
            out.push_str(alloc, "];]");
            return out;
        }
        let raw_alloc = alloc.alloc().clone();
        let val = self.to_data_value(raw_alloc.clone());
        let erased = blaze_own::Erased::new(&raw_alloc);
        let tab_alloc: Alloc<'_> = erased.handle();
        let opts = blaze_tab::WriteOptions {
            keys: blaze_tab::KeyOrder::Insertion,
            ..blaze_tab::WriteOptions::COMPACT
        };
        match blaze_tab::write_with(&val, opts, tab_alloc) {
            Ok(rendered) => UnmanagedString::from_str_in(alloc, rendered.as_str()),
            Err(_) => self.render_tty_table_in(alloc),
        }
    }

    /// Render a clean aligned human table over the exact same typed rows (for interactive TTY).
    pub fn render_tty_table_in<A: Allocator>(
        &self,
        alloc: &BrandedAlloc<'id, A>,
    ) -> UnmanagedString<'id> {
        let ncols = self.columns.len();
        if ncols == 0 {
            return UnmanagedString::from_str_in(alloc, "(empty table)");
        }
        let mut widths = UnmanagedVec::with_capacity_in(alloc, ncols);
        for c in self.columns.iter() {
            widths.push(alloc, c.as_str().chars().count());
        }
        let mut formatted_rows: UnmanagedVec<'id, UnmanagedVec<'id, UnmanagedString<'id>>> =
            UnmanagedVec::with_capacity_in(alloc, self.rows.len());
        for r in self.rows.iter() {
            let mut frow = UnmanagedVec::with_capacity_in(alloc, ncols);
            for col in 0..ncols {
                let mut s = UnmanagedString::new();
                if let Some(cell) = r.as_slice().get(col) {
                    cell.format_plain_in(&mut s, alloc);
                }
                let w = s.as_str().chars().count();
                if w > widths[col] {
                    widths.as_mut_slice()[col] = w;
                }
                frow.push(alloc, s);
            }
            formatted_rows.push(alloc, frow);
        }

        let mut out = UnmanagedString::new();
        // Header row
        for (i, c) in self.columns.iter().enumerate() {
            if i > 0 {
                out.push_str(alloc, "  ");
            }
            out.push_str(alloc, c.as_str());
            if i + 1 < ncols {
                let pad = widths[i].saturating_sub(c.as_str().chars().count());
                for _ in 0..pad {
                    out.push(alloc, ' ');
                }
            }
        }
        out.push(alloc, '\n');
        // Separator rule
        for (i, &w) in widths.iter().enumerate() {
            if i > 0 {
                out.push_str(alloc, "  ");
            }
            for _ in 0..w {
                out.push(alloc, '─');
            }
        }
        // Data rows
        if formatted_rows.is_empty() {
            out.push_str(alloc, "\n(0 rows)");
        } else {
            for r in formatted_rows.iter() {
                out.push(alloc, '\n');
                for (i, cell) in r.iter().enumerate() {
                    if i > 0 {
                        out.push_str(alloc, "  ");
                    }
                    out.push_str(alloc, cell.as_str());
                    if i + 1 < ncols {
                        let pad = widths[i].saturating_sub(cell.as_str().chars().count());
                        for _ in 0..pad {
                            out.push(alloc, ' ');
                        }
                    }
                }
            }
        }

        for r in formatted_rows.as_mut_slice() {
            while let Some(s) = r.pop() {
                s.free(alloc);
            }
        }
        formatted_rows.free_elements_with(alloc);
        widths.free(alloc);
        out
    }

    /// Render in the requested [`OutputFormat`] (`Tab` for non-TTY/MCP, `Tty` for interactive TTY).
    pub fn render_in<A: Allocator + Clone>(
        &self,
        format: OutputFormat,
        alloc: &BrandedAlloc<'id, A>,
    ) -> UnmanagedString<'id> {
        match format {
            OutputFormat::Tab => self.render_tab_in(alloc),
            OutputFormat::Tty => match &self.tty_view {
                Some(view) => view.clone_in(alloc),
                None => self.render_tty_table_in(alloc),
            },
        }
    }

    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.columns.free_elements_with(alloc);
        let mut rows = self.rows;
        while let Some(row) = rows.pop() {
            row.free_elements_with(alloc);
        }
        rows.free(alloc);
        self.tty_view.drop_with(alloc);
        self.plan_steps.free_elements_with(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for TableValue<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

impl fmt::Debug for TableValue<'_> {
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
    let mut star_pi: Option<usize> = None;
    let mut star_ti = 0usize;

    while ti < t.len() {
        if pi < p.len() && p[pi] == b'*' {
            star_pi = Some(pi);
            pi += 1;
            star_ti = ti;
        } else if pi < p.len() && p[pi] == b'?' && text.is_char_boundary(ti) {
            pi += 1;
            let ch_len = text[ti..].chars().next().map_or(1, char::len_utf8);
            ti += ch_len;
        } else if pi < p.len() && p[pi] == t[ti] {
            pi += 1;
            ti += 1;
        } else if let Some(sp) = star_pi {
            pi = sp + 1;
            star_ti += 1;
            ti = star_ti;
        } else {
            return false;
        }
    }
    while pi < p.len() && p[pi] == b'*' {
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
        if line.starts_with('[') && line.ends_with(']') {
            let hdr = line[1..line.len() - 1].trim();
            in_ws_pkg = hdr == "workspace.package";
            continue;
        }
        if in_ws_pkg
            && let Some((k, v)) = line.split_once('=')
            && k.trim() == "edition"
            && let Some(ed) = parse_toml_string(v.trim())
        {
            return ed;
        }
    }
    "2024"
}

/// Pure sans-IO parser turning one crate's `Cargo.toml` (+ optional `has_src_lib` / `has_src_main`
/// hints from the filesystem) into a [`CrateRecord`].
pub fn parse_cargo_toml_crate_record<'id, A: Allocator>(
    dir: &str,
    toml: &str,
    workspace_edition: &str,
    has_src_lib: bool,
    has_src_main: bool,
    alloc: &BrandedAlloc<'id, A>,
) -> Option<CrateRecord<'id>> {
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
    let mut deps: UnmanagedVec<'id, UnmanagedString<'id>> = UnmanagedVec::new();
    let mut subtable_default: Option<&str> = None;
    let mut subtable_renamed = false;

    for raw_line in toml.lines() {
        let line = strip_toml_comment(raw_line).trim();
        if line.is_empty() {
            continue;
        }
        if line.starts_with('[') && line.ends_with(']') {
            if section == Section::DepSubtable
                && !subtable_renamed
                && let Some(dep_name) = subtable_default.take()
            {
                push_unique_ustr(&mut deps, dep_name, alloc);
            }
            subtable_default = None;
            subtable_renamed = false;

            if line.starts_with("[[") && line.ends_with("]]") {
                let arr_hdr = line[2..line.len() - 2].trim();
                if arr_hdr == "bin" {
                    has_bin = true;
                }
                section = Section::Other;
                continue;
            }
            let header = line[1..line.len() - 1].trim();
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
                    push_unique_ustr(&mut deps, actual, alloc);
                }
            }
            Section::DepSubtable => {
                if key == "package"
                    && let Some(actual) = parse_toml_string(val)
                {
                    push_unique_ustr(&mut deps, actual, alloc);
                    subtable_renamed = true;
                }
            }
            Section::Other => {}
        }
    }

    if section == Section::DepSubtable
        && !subtable_renamed
        && let Some(dep_name) = subtable_default
    {
        push_unique_ustr(&mut deps, dep_name, alloc);
    }

    let Some(pkg_name) = name else {
        deps.free_elements_with(alloc);
        return None;
    };

    Some(CrateRecord {
        name: UnmanagedString::from_str_in(alloc, pkg_name),
        path: UnmanagedString::from_str_in(alloc, dir),
        edition: UnmanagedString::from_str_in(alloc, edition),
        is_proc_macro,
        has_bin,
        has_lib,
        deps,
    })
}

fn push_unique_ustr<'id, A: Allocator>(
    out: &mut UnmanagedVec<'id, UnmanagedString<'id>>,
    name: &str,
    alloc: &BrandedAlloc<'id, A>,
) {
    if !out.iter().any(|s| s.as_str() == name) {
        out.push(alloc, UnmanagedString::from_str_in(alloc, name));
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
            return &line[..idx];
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
    let pos = val.find("package")?;
    let after = val[pos + "package".len()..].trim_start();
    let after_eq = after.strip_prefix('=')?.trim_start();
    let quote = after_eq.as_bytes().first().copied()?;
    if quote != b'"' && quote != b'\'' {
        return None;
    }
    let rest = &after_eq[1..];
    let end = rest.find(char::from(quote))?;
    Some(&rest[..end])
}

pub(crate) fn push_i64<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
    val: i64,
) {
    if val < 0 {
        out.push(alloc, '-');
    }
    let mut n = val.unsigned_abs();
    let mut buf = [0u8; 24];
    let mut i = buf.len();
    loop {
        i -= 1;
        buf[i] = b'0' + (n % 10).to_le_bytes()[0];
        n /= 10;
        if n == 0 {
            break;
        }
    }
    if let Ok(s) = core::str::from_utf8(&buf[i..]) {
        out.push_str(alloc, s);
    }
}

#[inline]
fn canonical_f64(v: f64) -> f64 {
    if v == 0.0 {
        0.0
    } else if v.is_nan() {
        f64::NAN
    } else {
        v
    }
}

/// Exact comparison between `i64` and `f64` without precision-lossy rounding for `|a| > 2^53`.
pub(crate) fn cmp_i64_f64(a: i64, b: f64) -> Ordering {
    if b.is_nan() {
        return Ordering::Less;
    }
    if b < (i64::MIN as f64) {
        return Ordering::Greater;
    }
    if b >= 9_223_372_036_854_775_808.0_f64 {
        return Ordering::Less;
    }
    let b_trunc = b as i64;
    match a.cmp(&b_trunc) {
        Ordering::Equal => (0.0_f64).total_cmp(&(b - (b_trunc as f64))),
        other => other,
    }
}

fn push_indent<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    depth: usize,
    alloc: &BrandedAlloc<'id, A>,
) {
    for _ in 0..depth {
        out.push_str(alloc, "  ");
    }
}

struct StackFmt {
    buf: [u8; 64],
    len: usize,
}

impl StackFmt {
    const fn new() -> Self {
        Self { buf: [0u8; 64], len: 0 }
    }

    fn as_str(&self) -> &str {
        core::str::from_utf8(&self.buf[..self.len]).unwrap_or("")
    }
}

impl fmt::Write for StackFmt {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        let bytes = s.as_bytes();
        let avail = self.buf.len().saturating_sub(self.len);
        let take = bytes.len().min(avail);
        self.buf[self.len..self.len + take].copy_from_slice(&bytes[..take]);
        self.len += take;
        Ok(())
    }
}

pub(crate) fn push_f64<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
    val: f64,
) {
    use fmt::Write as _;
    let mut sb = StackFmt::new();
    let v = if val.is_finite() {
        if val == 0.0 { 0.0 } else { val }
    } else {
        0.0
    };
    let _ = write!(&mut sb, "{v:.2}");
    let text = sb.as_str();
    let trimmed = if text.ends_with(".00") {
        &text[..text.len() - 3]
    } else if text.contains('.') && text.ends_with('0') {
        &text[..text.len() - 1]
    } else {
        text
    };
    out.push_str(alloc, trimmed);
}
