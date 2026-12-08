//! Leaf-first topological DAG scheduler (Kahn forward-wake + LPT heaviest-first frontier),
//! `blocked_by` short-circuit propagation, stable `ClusterId` fingerprinting, and True Blast-Radius
//! cluster ranking (`direct_failures + transitive_blocked_crates`).

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use blaze_hash::fnv1a_64;

use super::{
    CrateSpec, SemVer, SparseIndexCache,
    ledger::{FailKind, PassLayer, crate_id},
    normalize_error_text, semver_matches,
};

/// Zero-cost policy seam (rule 78) enabling planted-bug controls in `blaze-sim` DSTs without
/// adding runtime overhead or dev-dependencies to production code.
pub(crate) trait SchedulerPolicy {
    /// When `true` (planted bug), failed root dependencies do NOT short-circuit or tag
    /// transitive downstream dependents with `blocked_by`.
    const SKIP_BLOCKED_BY_PROPAGATION: bool = false;
}

/// Production scheduler policy.
#[derive(Debug, Clone, Copy, Default)]
pub(crate) struct ShippedSchedulerPolicy;

impl SchedulerPolicy for ShippedSchedulerPolicy {}

/// One crate node in the in-corpus dependency DAG.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct CrateNode {
    pub(crate) id: String,
    pub(crate) weight: u64,
    /// In-corpus dependencies that must pass before this crate runs.
    pub(crate) deps: Vec<String>,
}

/// Dependency DAG across the selected corpus crates.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) struct DepGraph {
    nodes: BTreeMap<String, CrateNode>,
    rdeps: BTreeMap<String, Vec<String>>,
}

impl DepGraph {
    pub(crate) fn new() -> DepGraph {
        DepGraph { nodes: BTreeMap::new(), rdeps: BTreeMap::new() }
    }

    pub(crate) fn add_crate(&mut self, id: String, weight: u64, deps: Vec<String>) {
        self.nodes.insert(id.clone(), CrateNode { id, weight, deps });
    }

    /// Prunes external (out-of-corpus) and self dependencies, deduplicates edges, and builds the
    /// deterministic reverse-dependency adjacency list (`rdeps`).
    pub(crate) fn finalize(&mut self) {
        let valid_ids: BTreeSet<String> = self.nodes.keys().cloned().collect();
        self.rdeps.clear();
        for id in &valid_ids {
            self.rdeps.insert(id.clone(), Vec::new());
        }
        let mut edges: Vec<(String, String)> = Vec::new();
        for (id, node) in &mut self.nodes {
            let mut dedup = BTreeSet::new();
            node.deps.retain(|dep| dep != id && valid_ids.contains(dep) && dedup.insert(dep.clone()));
            for dep in &node.deps {
                edges.push((dep.clone(), id.clone()));
            }
        }
        for (dep, dependent) in edges {
            if let Some(list) = self.rdeps.get_mut(&dep) {
                list.push(dependent);
            }
        }
        for list in self.rdeps.values_mut() {
            list.sort();
            list.dedup();
        }
    }

    pub(crate) fn node(&self, id: &str) -> Option<&CrateNode> {
        self.nodes.get(id)
    }

    pub(crate) fn rdeps_of(&self, id: &str) -> &[String] {
        self.rdeps.get(id).map_or(&[], Vec::as_slice)
    }

    /// Resolves in-corpus dependency edges for `specs` using the sparse crates.io index cache.
    /// Crates whose metadata is unavailable offline gracefully degrade to 0 in-corpus deps.
    pub(crate) fn from_sparse_index(specs: &[CrateSpec], index: &SparseIndexCache) -> DepGraph {
        let mut graph = DepGraph::new();
        // Map lowercase crate name -> candidate in-corpus `(SemVer, id)` entries for matching `req`.
        let mut by_name: BTreeMap<String, Vec<(Option<SemVer>, String)>> = BTreeMap::new();
        for spec in specs {
            let id = crate_id(&spec.name, &spec.version);
            by_name
                .entry(spec.name.to_ascii_lowercase())
                .or_default()
                .push((SemVer::parse(&spec.version), id));
        }

        for spec in specs {
            let id = crate_id(&spec.name, &spec.version);
            let mut deps = Vec::new();
            if spec.project.is_none()
                && let Ok(versions) = index.get(&spec.name)
                && let Some(ver) = versions.iter().find(|v| v.vers == spec.version)
            {
                for dep in &ver.deps {
                    if dep.kind == "dev" || dep.optional {
                        continue;
                    }
                    let dep_lower = dep.package.to_ascii_lowercase();
                    if let Some(candidates) = by_name.get(&dep_lower) {
                        // Only wire an in-corpus dependency edge when an in-corpus version actually
                        // satisfies the crate's semver requirement (never link incompatible versions).
                        let matched = candidates
                            .iter()
                            .filter(|(sv, _)| {
                                sv.as_ref().is_some_and(|s| semver_matches(&dep.req, s))
                            })
                            .max_by(|(a, _), (b, _)| match (a, b) {
                                (Some(sa), Some(sb)) => sa.cmp_ver(sb),
                                _ => std::cmp::Ordering::Equal,
                            });
                        if let Some((_, dep_id)) = matched {
                            deps.push(dep_id.clone());
                        }
                    }
                }
            }
            graph.add_crate(id, spec.estimated_weight.max(1), deps);
        }
        graph.finalize();
        graph
    }
}

/// Computes a stable, deterministic `ClusterId` from `(fail_layer, fail_kind, normalized_signature)`.
///
/// Crate names, file paths, line numbers, hex addresses, hashes, and local identifiers are
/// normalized out so identical compiler bugs hash to the exact same `ClusterId` across runs.
pub(crate) fn compute_cluster_id(
    fail_layer: PassLayer,
    fail_kind: &FailKind,
    normalized_signature: &str,
) -> String {
    let cleaned_sig = normalize_error_text(normalized_signature);
    let prefix = match fail_kind {
        FailKind::CompileError { code: Some(code), .. } => {
            format!("{}-{}", fail_layer.short_tag(), sanitize_tag(code))
        }
        FailKind::CompileError { code: None, .. } => format!("{}-compile", fail_layer.short_tag()),
        FailKind::IcePanic { .. } => format!("{}-ice", fail_layer.short_tag()),
        FailKind::ScopeRefusal { .. } => format!("{}-scope", fail_layer.short_tag()),
        FailKind::FetchError { .. } => "fetch".to_owned(),
        FailKind::PerfAnomaly { slowest_phase, fuel_exhausted: true, .. } => {
            format!("fuel-{}", sanitize_tag(slowest_phase))
        }
        FailKind::PerfAnomaly { slowest_phase, fuel_exhausted: false, .. } => {
            format!("perf-{}", sanitize_tag(slowest_phase))
        }
        FailKind::RssAnomaly { slowest_phase, .. } => {
            format!("rss-{}", sanitize_tag(slowest_phase))
        }
        FailKind::Timeout { slowest_phase, .. } => {
            format!("timeout-{}", sanitize_tag(slowest_phase))
        }
        FailKind::BlockedBy { .. } => "blocked".to_owned(),
        FailKind::None | FailKind::SkippedPlatform => "ok".to_owned(),
    };

    // For perf/rss/timeout anomalies, cluster strictly by `(fail_layer, kind_tag, slowest_phase)`
    // so all crates blowing up in the same compiler phase group into one actionable cluster!
    let hash_input = match fail_kind {
        FailKind::PerfAnomaly { slowest_phase, fuel_exhausted, .. } => format!(
            "{}|{}|{}|fuel={}",
            fail_layer.as_str(),
            fail_kind.tag(),
            sanitize_tag(slowest_phase),
            fuel_exhausted
        ),
        FailKind::RssAnomaly { slowest_phase, .. } | FailKind::Timeout { slowest_phase, .. } => {
            format!("{}|{}|{}", fail_layer.as_str(), fail_kind.tag(), sanitize_tag(slowest_phase))
        }
        FailKind::IcePanic { panic_site, message_template } => {
            let site = normalize_error_text(panic_site);
            let msg = normalize_error_text(message_template);
            format!("{}|ice|{}|{}", fail_layer.as_str(), site, msg)
        }
        FailKind::ScopeRefusal { refusal_tag } => {
            format!("{}|scope|{}", fail_layer.as_str(), normalize_error_text(refusal_tag))
        }
        _ => format!("{}|{}|{}", fail_layer.as_str(), fail_kind.tag(), cleaned_sig),
    };

    let digest = fnv1a_64(hash_input.as_bytes());
    let short_hex = format!("{:08x}", u32::try_from(digest & 0xffff_ffff).unwrap_or(0));
    format!("{prefix}-{short_hex}")
}

fn sanitize_tag(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len().min(24));
    for ch in raw.chars() {
        if out.len() >= 24 {
            break;
        }
        if ch.is_ascii_alphanumeric() {
            out.push(ch.to_ascii_lowercase());
        } else if (ch == '_' || ch == '-') && !out.is_empty() && !out.ends_with('_') {
            out.push('_');
        }
    }
    while out.ends_with('_') {
        out.pop();
    }
    if out.is_empty() { "unknown".to_owned() } else { out }
}

/// Direct failure recorded for a crate that actually ran and failed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct DirectFailure {
    pub(crate) crate_id: String,
    pub(crate) fail_layer: PassLayer,
    pub(crate) fail_kind: FailKind,
    pub(crate) cluster_id: String,
    pub(crate) signature: String,
    pub(crate) elapsed_ms: u64,
}

/// Downstream crate short-circuited without execution because a root dependency failed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct BlockedEntry {
    pub(crate) crate_id: String,
    pub(crate) blocked_by: String,
    pub(crate) root_cluster_id: String,
    pub(crate) root_fail_layer: PassLayer,
}

/// Summary counters produced by `TopoScheduler`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(crate) struct ScheduleStats {
    pub(crate) total_selected: usize,
    pub(crate) prior_passed_skipped: usize,
    pub(crate) executed: usize,
    pub(crate) passed: usize,
    pub(crate) direct_failed: usize,
    pub(crate) blocked_short_circuited: usize,
}

/// Sans-IO leaf-first topological DAG scheduler (Kahn forward-wake + LPT heaviest-first frontier).
pub(crate) struct TopoScheduler<P: SchedulerPolicy = ShippedSchedulerPolicy> {
    graph: DepGraph,
    selected: BTreeSet<String>,
    remaining_deps: BTreeMap<String, usize>,
    ready: Vec<String>,
    in_flight: BTreeSet<String>,
    passed: BTreeSet<String>,
    direct_failures: BTreeMap<String, DirectFailure>,
    blocked: BTreeMap<String, BlockedEntry>,
    prior_passed_skipped: usize,
    executed_count: usize,
    _policy: std::marker::PhantomData<P>,
}

impl<P: SchedulerPolicy> TopoScheduler<P> {
    /// Initializes a bottom-up scheduler over `selected_ids`.
    ///
    /// Crates in `prior_passed` (already at or above target layer from `--frontier` / `--cluster`)
    /// are treated as already satisfied so their dependents unlock immediately without re-running.
    pub(crate) fn new(
        graph: DepGraph,
        selected_ids: &[String],
        prior_passed: &BTreeSet<String>,
    ) -> TopoScheduler<P> {
        let selected: BTreeSet<String> = selected_ids.iter().cloned().collect();
        let mut remaining_deps = BTreeMap::new();
        let mut ready = Vec::new();

        for id in &selected {
            let unsatisfied = graph.node(id).map_or(0, |node| {
                node.deps
                    .iter()
                    .filter(|dep| selected.contains(*dep) && !prior_passed.contains(*dep))
                    .count()
            });
            remaining_deps.insert(id.clone(), unsatisfied);
            if unsatisfied == 0 {
                ready.push(id.clone());
            }
        }

        let mut sched = TopoScheduler {
            graph,
            selected,
            remaining_deps,
            ready,
            in_flight: BTreeSet::new(),
            passed: prior_passed.clone(),
            direct_failures: BTreeMap::new(),
            blocked: BTreeMap::new(),
            prior_passed_skipped: prior_passed.len(),
            executed_count: 0,
            _policy: std::marker::PhantomData,
        };
        sched.sort_ready_lpt();
        sched
    }

    fn weight_of(&self, id: &str) -> u64 {
        self.graph.node(id).map_or(1, |n| n.weight)
    }

    /// Keeps `ready` sorted so `pop()` yields the heaviest-weight crate first (LPT),
    /// breaking ties deterministically by lexicographically smaller crate ID.
    fn sort_ready_lpt(&mut self) {
        let graph = &self.graph;
        self.ready.sort_by(|a, b| {
            let wa = graph.node(a).map_or(1, |n| n.weight);
            let wb = graph.node(b).map_or(1, |n| n.weight);
            wa.cmp(&wb).then_with(|| b.cmp(a))
        });
    }

    /// Claims the next ready crate (all in-corpus dependencies passed, heaviest weight first).
    /// Returns `None` if all remaining crates are in-flight or blocked; breaks any rare metadata
    /// cycle deterministically if no crates are in-flight and unresolved nodes remain.
    pub(crate) fn next_ready(&mut self) -> Option<String> {
        while let Some(id) = self.ready.pop() {
            if self.blocked.contains_key(&id)
                || self.passed.contains(&id)
                || self.direct_failures.contains_key(&id)
                || self.in_flight.contains(&id)
            {
                continue;
            }
            self.in_flight.insert(id.clone());
            self.executed_count += 1;
            return Some(id);
        }

        // Defensive cycle breaker: if nothing is in-flight yet unresolved selected nodes exist,
        // pick the heaviest unresolved node so the scheduler can never deadlock on a cyclic manifest.
        if self.in_flight.is_empty() {
            let next_cyclic = self
                .selected
                .iter()
                .filter(|id| {
                    !self.passed.contains(*id)
                        && !self.direct_failures.contains_key(*id)
                        && !self.blocked.contains_key(*id)
                })
                .max_by(|a, b| {
                    let wa = self.weight_of(a);
                    let wb = self.weight_of(b);
                    wa.cmp(&wb).then_with(|| b.cmp(a))
                })
                .cloned();
            if let Some(id) = next_cyclic {
                self.in_flight.insert(id.clone());
                self.executed_count += 1;
                return Some(id);
            }
        }
        None
    }

    /// Marks `id` as passed and forward-wakes any reverse dependents whose last dep just passed.
    pub(crate) fn mark_passed(&mut self, id: &str) {
        self.in_flight.remove(id);
        self.passed.insert(id.to_owned());
        let rdeps: Vec<String> = self.graph.rdeps_of(id).to_vec();
        let mut woke_any = false;
        for rdep in rdeps {
            if !self.selected.contains(&rdep) || self.blocked.contains_key(&rdep) {
                continue;
            }
            if let Some(rem) = self.remaining_deps.get_mut(&rdep) {
                *rem = rem.saturating_sub(1);
                if *rem == 0
                    && !self.passed.contains(&rdep)
                    && !self.direct_failures.contains_key(&rdep)
                    && !self.in_flight.contains(&rdep)
                {
                    self.ready.push(rdep);
                    woke_any = true;
                }
            }
        }
        if woke_any {
            self.sort_ready_lpt();
        }
    }

    /// Records a direct failure for `id` and (unless `P::SKIP_BLOCKED_BY_PROPAGATION` is set)
    /// immediately short-circuits all transitive downstream dependents, returning the newly
    /// blocked entries so callers can persist them to the ledger immediately.
    pub(crate) fn mark_failed(&mut self, failure: DirectFailure) -> Vec<BlockedEntry> {
        let root_id = failure.crate_id.clone();
        let root_cluster_id = failure.cluster_id.clone();
        let root_fail_layer = failure.fail_layer;
        self.in_flight.remove(&root_id);
        self.direct_failures.insert(root_id.clone(), failure);

        if P::SKIP_BLOCKED_BY_PROPAGATION {
            // Planted-bug mode: treat failure as unlocking downstream crates instead of blocking them,
            // wasting runs on doomed dependents and failing to attribute blocked_by blast radius!
            let rdeps: Vec<String> = self.graph.rdeps_of(&root_id).to_vec();
            let mut woke_any = false;
            for rdep in rdeps {
                if !self.selected.contains(&rdep) {
                    continue;
                }
                if let Some(rem) = self.remaining_deps.get_mut(&rdep) {
                    *rem = rem.saturating_sub(1);
                    if *rem == 0
                        && !self.passed.contains(&rdep)
                        && !self.direct_failures.contains_key(&rdep)
                        && !self.in_flight.contains(&rdep)
                    {
                        self.ready.push(rdep);
                        woke_any = true;
                    }
                }
            }
            if woke_any {
                self.sort_ready_lpt();
            }
            return Vec::new();
        }

        // Normal shipped behavior: BFS over reverse dependents and short-circuit immediately.
        let mut newly_blocked = Vec::new();
        let mut queue = VecDeque::new();
        for rdep in self.graph.rdeps_of(&root_id) {
            queue.push_back(rdep.clone());
        }
        while let Some(dep_id) = queue.pop_front() {
            if !self.selected.contains(&dep_id)
                || self.passed.contains(&dep_id)
                || self.direct_failures.contains_key(&dep_id)
                || self.in_flight.contains(&dep_id)
                || self.blocked.contains_key(&dep_id)
            {
                continue;
            }
            let entry = BlockedEntry {
                crate_id: dep_id.clone(),
                blocked_by: root_id.clone(),
                root_cluster_id: root_cluster_id.clone(),
                root_fail_layer,
            };
            self.blocked.insert(dep_id.clone(), entry.clone());
            newly_blocked.push(entry);
            for next_rdep in self.graph.rdeps_of(&dep_id) {
                queue.push_back(next_rdep.clone());
            }
        }
        // Remove newly blocked crates from the ready queue.
        if !newly_blocked.is_empty() {
            self.ready.retain(|id| !self.blocked.contains_key(id));
        }
        newly_blocked
    }

    pub(crate) fn is_done(&self) -> bool {
        self.in_flight.is_empty()
            && self.selected.iter().all(|id| {
                self.passed.contains(id)
                    || self.direct_failures.contains_key(id)
                    || self.blocked.contains_key(id)
            })
    }

    pub(crate) fn has_in_flight(&self) -> bool {
        !self.in_flight.is_empty()
    }

    pub(crate) fn direct_failures(&self) -> &BTreeMap<String, DirectFailure> {
        &self.direct_failures
    }

    pub(crate) fn blocked_entries(&self) -> &BTreeMap<String, BlockedEntry> {
        &self.blocked
    }

    pub(crate) fn stats(&self) -> ScheduleStats {
        let selected_passed = self.selected.iter().filter(|id| self.passed.contains(*id)).count();
        ScheduleStats {
            total_selected: self.selected.len(),
            prior_passed_skipped: self.prior_passed_skipped,
            executed: self.executed_count,
            passed: selected_passed,
            direct_failed: self.direct_failures.len(),
            blocked_short_circuited: self.blocked.len(),
        }
    }
}

/// Failure cluster ranked by True Blast Radius (`direct_failures + transitive_blocked`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct BlastRadiusCluster {
    pub(crate) rank: usize,
    pub(crate) cluster_id: String,
    pub(crate) fail_layer: PassLayer,
    pub(crate) fail_kind_tag: String,
    pub(crate) slowest_phase: Option<String>,
    pub(crate) signature: String,
    pub(crate) direct_failures: Vec<String>,
    pub(crate) transitive_blocked: Vec<String>,
    pub(crate) blast_radius: usize,
    pub(crate) fastest_example: String,
    pub(crate) repro_path: Option<String>,
}

/// Ranks failure clusters by True Blast Radius = `direct_failures + unique transitive_blocked`.
pub(crate) fn rank_clusters(
    direct_failures: &BTreeMap<String, DirectFailure>,
    blocked: &BTreeMap<String, BlockedEntry>,
    repro_paths: &BTreeMap<String, String>,
) -> Vec<BlastRadiusCluster> {
    struct Accum {
        fail_layer: PassLayer,
        fail_kind_tag: String,
        slowest_phase: Option<String>,
        signature: String,
        direct: Vec<(u64, String)>,
        blocked: BTreeSet<String>,
    }

    let mut groups: BTreeMap<String, Accum> = BTreeMap::new();
    for failure in direct_failures.values() {
        let entry = groups.entry(failure.cluster_id.clone()).or_insert_with(|| Accum {
            fail_layer: failure.fail_layer,
            fail_kind_tag: failure.fail_kind.tag().to_owned(),
            slowest_phase: failure.fail_kind.slowest_phase().map(str::to_owned),
            signature: failure.signature.clone(),
            direct: Vec::new(),
            blocked: BTreeSet::new(),
        });
        entry.direct.push((failure.elapsed_ms, failure.crate_id.clone()));
    }

    for entry in blocked.values() {
        if let Some(acc) = groups.get_mut(&entry.root_cluster_id) {
            acc.blocked.insert(entry.crate_id.clone());
        }
    }

    let mut clusters: Vec<BlastRadiusCluster> = groups
        .into_iter()
        .map(|(cluster_id, mut acc)| {
            acc.direct.sort_by(|(ms_a, id_a), (ms_b, id_b)| {
                ms_a.cmp(ms_b).then_with(|| id_a.len().cmp(&id_b.len())).then_with(|| id_a.cmp(id_b))
            });
            let fastest_example =
                acc.direct.first().map(|(_, id)| id.clone()).unwrap_or_default();
            let direct_failures: Vec<String> = acc.direct.into_iter().map(|(_, id)| id).collect();
            let transitive_blocked: Vec<String> = acc.blocked.into_iter().collect();
            let blast_radius = direct_failures.len() + transitive_blocked.len();
            let repro_path = repro_paths.get(&cluster_id).cloned();
            BlastRadiusCluster {
                rank: 0,
                cluster_id,
                fail_layer: acc.fail_layer,
                fail_kind_tag: acc.fail_kind_tag,
                slowest_phase: acc.slowest_phase,
                signature: acc.signature,
                direct_failures,
                transitive_blocked,
                blast_radius,
                fastest_example,
                repro_path,
            }
        })
        .collect();

    clusters.sort_by(|a, b| {
        b.blast_radius
            .cmp(&a.blast_radius)
            .then_with(|| b.direct_failures.len().cmp(&a.direct_failures.len()))
            .then_with(|| a.cluster_id.cmp(&b.cluster_id))
    });
    for (idx, cluster) in clusters.iter_mut().enumerate() {
        cluster.rank = idx + 1;
    }
    clusters
}
