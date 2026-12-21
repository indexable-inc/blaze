//! Directed inference. Component numbers follow Tarjan's sink-first pop order.
use crate::{
    json::{Value, list, object, of, text},
    model::Model,
    proc,
    types::{DirEdge, DirEdgeKind, Index, Rating, SheafDomain, SheafDomainKind},
};
use std::{
    cmp::{Ordering, Reverse},
    collections::{BTreeMap, BTreeSet, BinaryHeap},
    ops::Range,
};

pub struct Evidence {
    pub mass: Vec<f64>,
    pub risky: Vec<bool>,
}

// Shared enum matches and similar bodies relate peers for sheaf checks.
// Neither establishes a dependency for SCCs, dominators, PPR or FAS.
fn is_causal(kind: DirEdgeKind) -> bool {
    match kind {
        DirEdgeKind::Call | DirEdgeKind::WritesToRead | DirEdgeKind::OwnsField => true,
        DirEdgeKind::MatchesEnum | DirEdgeKind::NearClone => false,
    }
}

fn causal_edges(index: &Index) -> impl Iterator<Item = &DirEdge> {
    index.dir_edges.iter().filter(|e| is_causal(e.kind))
}

pub fn compute_evidence(index: &Index, model: &Model<'_>, ledger: &[Rating]) -> Evidence {
    let mut latest = BTreeMap::new();
    let mut churn = BTreeMap::new();
    for r in ledger {
        latest.insert(r.id.as_str(), r.bug);
        if r.bug && (r.source == "git" || r.source.starts_with("git:")) {
            *churn.entry(r.id.as_str()).or_insert(0usize) += 1;
        }
    }
    let jobs = if index.slices.len() >= 256 {
        std::thread::available_parallelism().map_or(1, usize::from)
    } else {
        1
    };
    let rows = proc::fan_out(jobs, &index.slices, |s| {
        let score = f64::from(model.score(s));
        let label = latest.get(s.id.as_str()).copied();
        let fixes = churn.get(s.id.as_str()).copied().unwrap_or_default();
        // Keep weak posterior evidence below a confirmed bug. A corrected
        // verdict supersedes older positive observations for this slice.
        let m = if label == Some(false) {
            0.0
        } else {
            f64::from(u8::from(label == Some(true)))
                + (score - 0.5).max(0.0)
                + 0.25 * crate::targets::count_score(fixes).ln_1p()
        };
        let r = label.unwrap_or(score >= 0.75);
        (m, r)
    });
    let mut mass = Vec::with_capacity(rows.len());
    let mut risky = Vec::with_capacity(rows.len());
    for (m, r) in rows {
        mass.push(m);
        risky.push(r);
    }
    Evidence { mass, risky }
}

// p must sum to one so redistributing dangling mass preserves probability.
fn pagerank(index: &Index, p: &[f64], alpha: f64, iters: usize) -> Vec<f64> {
    if p.is_empty() || alpha == 1.0 {
        return p.to_vec();
    }
    let mut incoming = vec![0.0; p.len()];
    for e in causal_edges(index) {
        incoming[e.dst] += f64::from(e.weight);
    }
    let scale = 1.0 - alpha;
    let arcs: Vec<(usize, usize, f64)> = causal_edges(index)
        .map(|e| (e.src, e.dst, scale * f64::from(e.weight) / incoming[e.dst]))
        .collect();
    if arcs.is_empty() {
        return p.to_vec();
    }
    let mut r = p.to_vec();
    let mut next = vec![0.0; p.len()];
    for _ in 0..iters {
        let dangling: f64 = r
            .iter()
            .zip(&incoming)
            .filter(|(_, w)| **w == 0.0)
            .map(|(x, _)| x)
            .sum();
        let restart = alpha + scale * dangling;
        for (v, seed) in next.iter_mut().zip(p) {
            *v = restart * seed;
        }
        for &(src, dst, factor) in &arcs {
            next[src] += r[dst] * factor;
        }
        std::mem::swap(&mut r, &mut next);
    }
    r
}

// Explicit DFS frames keep deep call chains off the process stack.
fn tarjan(adj: &[Vec<usize>]) -> (Vec<usize>, Vec<Vec<usize>>) {
    let n = adj.len();
    let mut component = vec![n; n];
    let mut order = vec![n; n];
    let mut low = vec![n; n];
    let mut stack = Vec::new();
    let mut groups = Vec::new();
    let mut clock = 0;
    for start in 0..n {
        if order[start] != n {
            continue;
        }
        let mut dfs = vec![(start, 0usize)];
        while let Some((node, cursor)) = dfs.last_mut() {
            let v = *node;
            if order[v] == n {
                order[v] = clock;
                low[v] = clock;
                clock += 1;
                stack.push(v);
            }
            if let Some(&w) = adj[v].get(*cursor) {
                *cursor += 1;
                if order[w] == n {
                    dfs.push((w, 0));
                } else if component[w] == n {
                    low[v] = low[v].min(order[w]);
                }
                continue;
            }
            dfs.pop();
            if let Some(&(parent, _)) = dfs.last() {
                low[parent] = low[parent].min(low[v]);
            }
            if low[v] == order[v] {
                let mut group = Vec::new();
                while let Some(w) = stack.pop() {
                    component[w] = groups.len();
                    group.push(w);
                    if w == v {
                        break;
                    }
                }
                group.sort_unstable();
                groups.push(group);
            }
        }
    }
    (component, groups)
}

fn intersect(parent: &[usize], mut a: usize, mut b: usize) -> usize {
    while a != b {
        if a < b {
            a = parent[a];
        } else {
            b = parent[b];
        }
    }
    a
}

struct Dag {
    component: Vec<usize>,
    groups: Vec<Vec<usize>>,
    pred: Vec<Vec<usize>>,
    parent: Vec<usize>,
    // Every deletion set is a contiguous interval of this dominator preorder.
    preorder: Vec<usize>,
    span: Vec<Range<usize>>,
}

impl Dag {
    fn new(index: &Index) -> Self {
        let mut adj = vec![Vec::new(); index.slices.len()];
        for e in causal_edges(index) {
            adj[e.src].push(e.dst);
        }
        let (component, groups) = tarjan(&adj);
        let root = groups.len();
        let mut pred = vec![Vec::new(); root];
        for e in causal_edges(index) {
            let (a, b) = (component[e.src], component[e.dst]);
            if a != b {
                pred[b].push(a);
            }
        }
        for row in &mut pred {
            row.sort_unstable();
            row.dedup();
        }
        // Cooper-Harvey-Kennedy. Reverse pop order is topological, so
        // predecessors already have final parents on the first sweep.
        let mut parent = vec![root; root + 1];
        for v in (0..root).rev() {
            let idom = pred[v]
                .iter()
                .copied()
                .reduce(|a, b| intersect(&parent, a, b))
                .unwrap_or(root);
            parent[v] = idom;
        }
        let mut children = vec![Vec::new(); root + 1];
        let mut sizes = vec![0; root + 1];
        for v in 0..root {
            children[parent[v]].push(v);
            sizes[v] += groups[v].len();
            sizes[parent[v]] += sizes[v];
        }
        let mut preorder = Vec::with_capacity(component.len());
        let mut span = vec![0..0; root + 1];
        let mut stack = vec![root];
        while let Some(v) = stack.pop() {
            span[v] = preorder.len()..preorder.len() + sizes[v];
            if v != root {
                preorder.extend_from_slice(&groups[v]);
            }
            stack.extend_from_slice(&children[v]);
        }
        Self {
            component,
            groups,
            pred,
            parent,
            preorder,
            span,
        }
    }

    // Deleting v disconnects precisely its dominated descendants from
    // the original entrypoints. One postorder sum handles all deletions.
    fn deltas(&self, mass: &[f64]) -> Vec<f64> {
        let mut sums = vec![0.0; self.parent.len()];
        for (v, group) in self.groups.iter().enumerate() {
            sums[v] += group.iter().map(|&i| mass[i]).sum::<f64>();
            sums[self.parent[v]] += sums[v];
        }
        sums
    }
}

fn normalized(mut mass: Vec<f64>) -> Vec<f64> {
    let total: f64 = mass.iter().sum();
    if total.is_finite() && total > 0.0 {
        for m in &mut mass {
            *m /= total;
        }
    } else if !mass.is_empty() {
        let uniform = 1.0 / crate::targets::count_score(mass.len());
        mass.fill(uniform);
    }
    mass
}

pub fn origins_with_evidence(
    index: &Index,
    ev: &Evidence,
    alpha: f64,
    iters: usize,
    limit: usize,
) -> Value {
    let dag = Dag::new(index);
    let p = normalized(ev.mass.clone());
    let rank = pagerank(index, &p, alpha, iters);
    let delta = dag.deltas(&p);
    let score = |i: usize| rank[i] + delta[dag.component[i]];
    let mut order: Vec<_> = (0..rank.len()).collect();
    order.sort_by(|&a, &b| score(b).total_cmp(&score(a)));
    object([(
        "origins",
        list(order.into_iter().take(limit).map(|i| {
            let s = &index.slices[i];
            let v = dag.component[i];
            object([
                ("id", text(&s.id)),
                ("name", text(&s.name)),
                ("path", text(&s.path)),
                ("line_start", of(&s.line_start)),
                ("ppr_score", of(&rank[i])),
                ("counterfactual_delta", of(&delta[v])),
                ("combined_score", of(&score(i))),
                ("downstream_affected", of(&(dag.span[v].len() - 1))),
                ("scc_size", of(&dag.groups[v].len())),
            ])
        })),
    )])
}

#[cfg(test)]
pub fn origins(
    index: &Index,
    model: &Model<'_>,
    ledger: &[Rating],
    alpha: f64,
    iters: usize,
    limit: usize,
) -> Value {
    let ev = compute_evidence(index, model, ledger);
    origins_with_evidence(index, &ev, alpha, iters, limit)
}

// Cluster observed symptoms within weakly connected causal components.
// A synthetic LCD signals independent entry paths, never a real edit site.
struct Cluster {
    symptoms: Vec<usize>,
    lcd: usize,
    targets: Vec<usize>,
    joins: Vec<usize>,
    mass: f64,
}

impl Dag {
    fn clusters(&self, evidence: &Evidence) -> Vec<Cluster> {
        let root = self.groups.len();
        let mut neighbors = self.pred.clone();
        for (v, row) in self.pred.iter().enumerate() {
            for &p in row {
                neighbors[p].push(v);
            }
        }
        let mut seen = vec![false; root];
        let mut branch = vec![root; root];
        for v in (0..root).rev() {
            branch[v] = if self.parent[v] == root {
                v
            } else {
                branch[self.parent[v]]
            };
        }
        let mut clusters = Vec::new();
        for start in 0..root {
            if seen[start] {
                continue;
            }
            let mut stack = vec![start];
            let mut symptoms = Vec::new();
            let mut joins = Vec::new();
            while let Some(v) = stack.pop() {
                if std::mem::replace(&mut seen[v], true) {
                    continue;
                }
                stack.extend_from_slice(&neighbors[v]);
                if self.pred[v].len() > 1 {
                    joins.push(v);
                }
                symptoms.extend(
                    self.groups[v]
                        .iter()
                        .copied()
                        .filter(|&i| evidence.risky[i]),
                );
            }
            let Some(lcd) = symptoms
                .iter()
                .map(|&i| self.component[i])
                .reduce(|a, b| intersect(&self.parent, a, b))
            else {
                continue;
            };
            let mass = symptoms.iter().map(|&i| evidence.mass[i]).sum();
            let targets = if lcd != root {
                vec![lcd]
            } else {
                // Rank independent branches by symptom mass and use the
                // deepest common dominator within each selected branch.
                let mut branches = BTreeMap::new();
                for &i in &symptoms {
                    let v = self.component[i];
                    let entry = branches.entry(branch[v]).or_insert((v, 0.0_f64));
                    entry.0 = intersect(&self.parent, entry.0, v);
                    entry.1 += evidence.mass[i];
                }
                let mut choices: Vec<_> = branches.into_values().collect();
                choices.sort_by(|a, b| b.1.total_cmp(&a.1));
                choices.into_iter().take(2).map(|(v, _)| v).collect()
            };
            clusters.push(Cluster {
                symptoms,
                lcd,
                targets,
                joins,
                mass,
            });
        }
        clusters.sort_by(|a, b| b.mass.total_cmp(&a.mass));
        clusters
    }

    fn describe(&self, index: &Index, v: usize) -> Value {
        if v == self.groups.len() {
            return Value::Null;
        }
        let group = &self.groups[v];
        let s = &index.slices[group[0]];
        object([
            ("id", text(&s.id)),
            ("name", text(&s.name)),
            ("path", text(&s.path)),
            ("line_start", of(&s.line_start)),
            (
                "scc_members",
                list(group.iter().map(|&i| text(&index.slices[i].id))),
            ),
        ])
    }

    fn frontier(&self, cluster: &Cluster) -> BTreeSet<usize> {
        let mut frontier = BTreeSet::new();
        for &join in &cluster.joins {
            let row = &self.pred[join];
            for &v in &cluster.targets {
                let dominates = |w: usize| self.span[v].contains(&self.span[w].start);
                if !dominates(join) && row.iter().any(|&p| dominates(p)) {
                    frontier.insert(join);
                }
            }
        }
        frontier
    }
}

// Total float order for deterministic priority queues.
#[derive(Clone, Copy)]
struct Priority(f64);
impl PartialEq for Priority {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}
impl Eq for Priority {}
impl PartialOrd for Priority {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for Priority {
    fn cmp(&self, other: &Self) -> Ordering {
        self.0.total_cmp(&other.0)
    }
}

// Repeatedly put the largest residual outgoing-minus-incoming weight
// first. Removing all backward arcs leaves a topological ordering.
fn breakers<'a>(index: &'a Index, dag: &Dag) -> Vec<&'a DirEdge> {
    let n = index.slices.len();
    let mut incident = vec![Vec::new(); n];
    let mut balance = vec![0.0; n];
    let mut internal = Vec::new();
    for e in causal_edges(index) {
        let v = dag.component[e.src];
        if v != dag.component[e.dst] {
            continue;
        }
        internal.push(e);
        // A loop is backward in every order and contributes no net balance.
        if e.src == e.dst {
            continue;
        }
        let w = f64::from(e.weight);
        balance[e.src] += w;
        balance[e.dst] -= w;
        incident[e.src].push((e.dst, w));
        incident[e.dst].push((e.src, -w));
    }
    let mut pos = vec![n; n];
    for group in dag.groups.iter().filter(|g| g.len() > 1) {
        let mut queue: BTreeSet<_> = group
            .iter()
            .map(|&i| (Priority(balance[i]), Reverse(i)))
            .collect();
        let mut at = 0;
        while let Some((_, Reverse(i))) = queue.pop_last() {
            pos[i] = at;
            at += 1;
            for &(j, change) in &incident[i] {
                if pos[j] != n {
                    continue;
                }
                queue.remove(&(Priority(balance[j]), Reverse(j)));
                balance[j] += change;
                queue.insert((Priority(balance[j]), Reverse(j)));
            }
        }
    }
    internal.retain(|e| pos[e.src] >= pos[e.dst]);
    internal
}

fn advice(size: usize) -> &'static str {
    if size > 1 {
        "using capability"
    } else {
        "proof type or #[blaze::linear] guard"
    }
}

pub fn chokepoints_with_evidence(index: &Index, ev: &Evidence, limit: usize) -> Value {
    let dag = Dag::new(index);
    let clusters = dag.clusters(ev);
    let rows = clusters.iter().take(limit).map(|c| {
        object([
            (
                "symptoms",
                list(c.symptoms.iter().map(|&i| text(&index.slices[i].id))),
            ),
            ("lcd", dag.describe(index, c.lcd)),
            (
                "targets",
                list(c.targets.iter().map(|&v| dag.describe(index, v))),
            ),
            (
                "dominator_frontier",
                list(dag.frontier(c).into_iter().map(|v| dag.describe(index, v))),
            ),
            (
                "recommendation",
                text(advice(c.targets.len().max(dag.groups[c.targets[0]].len()))),
            ),
        ])
    });
    let mut arcs = breakers(index, &dag);
    arcs.sort_unstable_by_key(|e| {
        (
            Reverse(dag.groups[dag.component[e.src]].len()),
            Priority(f64::from(e.weight)),
            e.src,
            e.dst,
            e.kind,
        )
    });
    let arcs = arcs.into_iter().take(limit).map(|e| {
        object([
            ("src", text(&index.slices[e.src].id)),
            ("dst", text(&index.slices[e.dst].id)),
            ("kind", text(&format!("{:?}", e.kind))),
            ("weight", of(&e.weight)),
        ])
    });
    object([
        ("chokepoints", list(rows)),
        ("fas_cycle_breakers", list(arcs)),
    ])
}

#[cfg(test)]
pub fn chokepoints(index: &Index, model: &Model<'_>, ledger: &[Rating], limit: usize) -> Value {
    let ev = compute_evidence(index, model, ledger);
    chokepoints_with_evidence(index, &ev, limit)
}

struct Check<'a> {
    domain: &'a SheafDomain,
    energy: u64,
    recommendation: &'static str,
    sections: BTreeMap<u8, Vec<usize>>,
}

impl Check<'_> {
    // Domain edges form a clique. Group identical sections so each pair
    // of signature classes represents |a|*|b| equal coboundaries.
    fn discrepancies(&self) -> impl Iterator<Item = (u8, u8, u32, u64)> + '_ {
        self.sections.iter().flat_map(move |(&a, left)| {
            self.sections.range((a + 1)..).map(move |(&b, right)| {
                (
                    a,
                    b,
                    (a ^ b).count_ones(),
                    u64::try_from(left.len()).unwrap_or(u64::MAX)
                        .saturating_mul(u64::try_from(right.len()).unwrap_or(u64::MAX)),
                )
            })
        })
    }
}

fn check(domain: &SheafDomain) -> Check<'_> {
    let mut sections = BTreeMap::<u8, Vec<usize>>::new();
    for m in &domain.members {
        sections.entry(m.sig.bits()).or_default().push(m.slice);
    }
    let recommendation = match domain.kind {
        SheafDomainKind::NearClone => "single-canonical-fn",
        SheafDomainKind::Enum => "enum-state",
        SheafDomainKind::Field => {
            if domain
                .members
                .iter()
                .any(|m| !m.sig.resets_on_err || m.sig.holds_lock)
            {
                "linear-guard"
            } else {
                "enum-state"
            }
        }
    };
    let mut result = Check {
        domain,
        energy: 0,
        recommendation,
        sections,
    };
    let energy = result
        .discrepancies()
        .map(|(_, _, delta, n)| u64::from(delta).saturating_mul(n))
        .fold(0u64, u64::saturating_add);
    result.energy = energy;
    result
}

pub fn sheaf_check(index: &Index, limit: usize) -> Value {
    let mut checks: Vec<_> = index.sheaf_domains.iter().map(check).collect();
    checks.sort_by_key(|c| Reverse(c.energy));
    object([(
        "domains",
        list(checks.iter().take(limit).map(|c| {
            let sections = c.sections.iter().map(|(&mask, members)| {
                object([
                    ("mask", of(&u32::from(mask))),
                    (
                        "members",
                        list(members.iter().map(|&i| text(&index.slices[i].id))),
                    ),
                ])
            });
            let edges = c.discrepancies().map(|(a, b, delta, count)| {
                object([
                    ("from_mask", of(&u32::from(a))),
                    ("to_mask", of(&u32::from(b))),
                    ("delta_e", of(&delta)),
                    ("edge_count", of(&count)),
                ])
            });
            object([
                ("kind", text(&format!("{:?}", c.domain.kind))),
                ("label", text(&c.domain.label)),
                ("sections", list(sections)),
                ("discrepancies", list(edges)),
                ("energy", of(&c.energy)),
                // Identity restrictions on the complete graph (no 2-cells).
                // H¹ has one copy of the stalk per independent cycle.
                // A nonzero coboundary contributes energy but is exact.
                ("h1_nonzero", of(&(c.domain.members.len() >= 3))),
                ("recommendation", text(c.recommendation)),
            ])
        })),
    )])
}

struct Action<'a> {
    kind: &'static str,
    target: usize,
    files: BTreeSet<&'a str>,
    cost: usize,
    hits: std::borrow::Cow<'a, [usize]>,
    initial: f64,
    recommendation: &'static str,
}

fn footprint<'a>(
    index: &'a Index,
    ids: &BTreeMap<&str, usize>,
    edits: &[usize],
) -> (BTreeSet<&'a str>, usize) {
    if let &[i] = edits {
        let s = &index.slices[i];
        if s.members.is_empty() {
            let mut files = BTreeSet::new();
            files.insert(s.path.as_str());
            let lines = s.line_end.saturating_sub(s.line_start).saturating_add(1);
            return (files, 1 + lines.saturating_sub(1) / 100);
        }
    }
    let mut files = BTreeSet::new();
    let mut lines = 0usize;
    let mut seen = BTreeSet::new();
    let mut stack = edits.to_vec();
    while let Some(i) = stack.pop() {
        if !seen.insert(i) {
            continue;
        }
        let s = &index.slices[i];
        files.insert(s.path.as_str());
        if s.members.is_empty() {
            lines = lines.saturating_add(s.line_end.saturating_sub(s.line_start).saturating_add(1));
        }
        stack.extend(
            s.members
                .iter()
                .filter_map(|id| ids.get(id.as_str()).copied()),
        );
    }
    let cost = files.len() + lines.saturating_sub(1) / 100;
    (files, cost)
}

fn actions<'a>(index: &'a Index, dag: &'a Dag, evidence: &mut Evidence) -> Vec<Action<'a>> {
    let ids: BTreeMap<_, _> = index
        .slices
        .iter()
        .enumerate()
        .map(|(i, s)| (s.id.as_str(), i))
        .collect();
    // A structural inconsistency is actionable even in a cold repository.
    let mut splits = Vec::new();
    for domain in &index.sheaf_domains {
        let c = check(domain);
        if c.energy > 0 {
            for m in &domain.members {
                evidence.mass[m.slice] += 0.25;
            }
            splits.push((domain, c.recommendation));
        }
    }
    let delta = dag.deltas(&evidence.mass);
    let rank = pagerank(index, &normalized(evidence.mass.clone()), 0.25, 30);
    let chokes: BTreeSet<_> = dag
        .clusters(evidence)
        .into_iter()
        .flat_map(|c| c.targets)
        .collect();
    let mut choices = Vec::new();
    // An SCC is one deletion, even when several members rank as origins.
    // Coalesce coincident LCD and origin interventions.
    for (v, group) in dag.groups.iter().enumerate() {
        if delta[v] == 0.0 {
            continue;
        }
        let (files, cost) = footprint(index, &ids, group);
        let Some(target) = group
            .iter()
            .copied()
            .max_by(|&a, &b| rank[a].total_cmp(&rank[b]))
        else {
            continue;
        };
        let choke = chokes.contains(&v);
        choices.push(Action {
            kind: if choke { "chokepoint" } else { "origin" },
            target,
            files,
            cost,
            initial: delta[v],
            hits: (&dag.preorder[dag.span[v].clone()]).into(),
            recommendation: if choke {
                advice(group.len())
            } else {
                "enforce the invariant at the origin"
            },
        });
    }
    for (domain, recommendation) in splits {
        let hits: Vec<_> = domain.members.iter().map(|m| m.slice).collect();
        let Some(&target) = hits.first() else {
            continue;
        };
        let (files, cost) = footprint(index, &ids, &hits);
        choices.push(Action {
            kind: "sheaf-check",
            target,
            files,
            cost,
            initial: hits.iter().map(|&i| evidence.mass[i]).sum(),
            hits: hits.into(),
            recommendation,
        });
    }
    choices
}

#[derive(Default)]
struct Plan {
    picks: Vec<(usize, f64, usize)>,
    gain: f64,
}

// CELF stores the last evaluated gain as an upper bound. File conflicts
// and unaffordable costs are permanent as the selection grows.
fn greedy(
    actions: &[Action<'_>],
    mass: &[f64],
    mut budget: usize,
    workers: usize,
    weighted: bool,
) -> Plan {
    let mut plan = Plan::default();
    let mut used = BTreeSet::new();
    let mut covered = vec![false; mass.len()];
    let mut remaining = mass.iter().filter(|&&m| m > 0.0).count();
    let key = |i: usize, gain: f64, round: usize| {
        let cost = actions[i].cost;
        let score = if weighted {
            gain / crate::targets::count_score(cost)
        } else {
            gain
        };
        (
            Priority(score),
            Reverse(cost),
            Reverse(i),
            round,
            Priority(gain),
        )
    };
    let mut queue: BinaryHeap<_> = actions
        .iter()
        .enumerate()
        .filter(|(_, a)| a.cost > 0 && a.cost <= budget && a.initial.is_finite() && a.initial > 0.0)
        .map(|(i, a)| key(i, a.initial, 0))
        .collect();
    while remaining > 0 && plan.picks.len() < workers && budget > 0 {
        let Some((_, _, Reverse(i), round, Priority(gain))) = queue.pop() else {
            break;
        };
        let a = &actions[i];
        if a.cost > budget || !used.is_disjoint(&a.files) {
            continue;
        }
        if round != plan.picks.len() {
            let fresh: f64 = a
                .hits
                .iter()
                .filter(|&&j| !covered[j])
                .map(|&j| mass[j])
                .sum();
            if fresh > 0.0 {
                queue.push(key(i, fresh, plan.picks.len()));
            }
            continue;
        }
        let mut count = 0;
        for &j in a.hits.iter() {
            if !covered[j] && mass[j] > 0.0 {
                covered[j] = true;
                count += 1;
            }
        }
        remaining -= count;
        used.extend(a.files.iter().copied());
        budget -= a.cost;
        plan.picks.push((i, gain, count));
        plan.gain += gain;
    }
    plan
}

pub fn cover_with_evidence(
    index: &Index,
    mut ev: Evidence,
    budget: usize,
    max_workers: usize,
) -> Value {
    let dag = Dag::new(index);
    let choices = actions(index, &dag, &mut ev);
    let unit = greedy(&choices, &ev.mass, budget, max_workers, false);
    let weighted = greedy(&choices, &ev.mass, budget, max_workers, true);
    // Arbitrary file conflicts preclude the usual knapsack-only bound.
    let best = if weighted.gain > unit.gain {
        weighted
    } else {
        unit
    };
    let total: f64 = ev.mass.iter().sum();
    let ratio = if total.is_finite() && total > 0.0 {
        (best.gain / total).min(1.0)
    } else {
        0.0
    };
    let mut paths = BTreeSet::new();
    let disjoint = best
        .picks
        .iter()
        .all(|&(i, _, _)| choices[i].files.iter().all(|&path| paths.insert(path)));
    let rows = best
        .picks
        .iter()
        .enumerate()
        .map(|(slot, &(i, gain, count))| {
            let a = &choices[i];
            let s = &index.slices[a.target];
            object([
                ("worker_slot", of(&(slot + 1))),
                ("kind", text(a.kind)),
                ("target_id", text(&s.id)),
                ("target_name", text(&s.name)),
                ("files", list(a.files.iter().copied().map(text))),
                ("marginal_gain", of(&gain)),
                ("cost", of(&a.cost)),
                ("covered_count", of(&count)),
                ("recommendation", text(a.recommendation)),
            ])
        });
    object([
        ("bundles", list(rows)),
        ("total_coverage_ratio", of(&ratio)),
        ("all_files_disjoint", of(&disjoint)),
    ])
}

#[cfg(test)]
pub fn cover(
    index: &Index,
    model: &Model<'_>,
    ledger: &[Rating],
    budget: usize,
    max_workers: usize,
) -> Value {
    let ev = compute_evidence(index, model, ledger);
    cover_with_evidence(index, ev, budget, max_workers)
}

#[cfg(test)]
mod tests {
    use super::{
        Dag, DirEdge, DirEdgeKind, Evidence, Model, Value, chokepoints, chokepoints_with_evidence,
        origins_with_evidence, tarjan, text,
    };

    #[test]
    fn cycle_breakers_rank_by_component_then_weight_before_limiting() -> Result<(), String> {
        let (mut index, _) = crate::graph::build(vec![crate::syntax::parse(
            "a",
            "src/lib.rs",
            "fn a() {} fn b() {} fn c() {}",
        )])?;
        let edge = |src, dst, weight| DirEdge {
            src,
            dst,
            weight,
            kind: crate::types::DirEdgeKind::Call,
        };
        index.dir_edges = vec![
            edge(0, 0, 0.1),
            edge(1, 2, 1.0),
            edge(2, 1, 0.5),
            edge(1, 1, 0.25),
        ];
        let result = chokepoints(&index, &Model::new(&[]), &[], 1);
        let arcs = result
            .get("fas_cycle_breakers")
            .and_then(Value::as_list)
            .ok_or("fas_cycle_breakers")?;
        assert_eq!(arcs.len(), 1);
        assert_eq!(arcs[0].get("weight").and_then(Value::as_f64), Some(0.25));
        Ok(())
    }

    #[test]
    fn near_clone_edges_are_excluded_from_scc_dominators_ppr_and_fas() -> Result<(), String> {
        check_independent_chains(DirEdgeKind::NearClone)
    }

    #[test]
    fn enum_matches_are_excluded_from_scc_dominators_ppr_and_fas() -> Result<(), String> {
        check_independent_chains(DirEdgeKind::MatchesEnum)
    }

    fn check_independent_chains(kind: DirEdgeKind) -> Result<(), String> {
        let (mut index, _) = crate::graph::build(vec![crate::syntax::parse(
            "a",
            "src/lib.rs",
            "fn a() {} fn b() {} fn c() {} fn d() {}",
        )])?;
        index.dir_edges = vec![
            DirEdge {
                src: 0,
                dst: 1,
                kind: DirEdgeKind::Call,
                weight: 1.0,
            },
            DirEdge {
                src: 2,
                dst: 3,
                kind: DirEdgeKind::Call,
                weight: 1.0,
            },
            // Bidirectional peer links must leave both call chains independent.
            DirEdge {
                src: 0,
                dst: 2,
                kind,
                weight: 0.85,
            },
            DirEdge {
                src: 2,
                dst: 0,
                kind,
                weight: 0.85,
            },
            DirEdge {
                src: 1,
                dst: 3,
                kind,
                weight: 0.85,
            },
            DirEdge {
                src: 3,
                dst: 1,
                kind,
                weight: 0.85,
            },
        ];
        let dag = Dag::new(&index);
        assert_eq!(dag.groups.len(), 4);
        assert!(dag.groups.iter().all(|g| g.len() == 1));
        for (caller, callee) in [(0, 1), (2, 3)] {
            assert_eq!(dag.parent[dag.component[caller]], dag.groups.len());
            assert_eq!(dag.parent[dag.component[callee]], dag.component[caller]);
        }
        let ev = Evidence {
            mass: vec![0.0, 1.0, 0.0, 0.0],
            risky: vec![false, true, false, false],
        };
        let ranked = origins_with_evidence(&index, &ev, 0.25, 30, 4);
        let rows = ranked
            .get("origins")
            .and_then(Value::as_list)
            .ok_or("origins")?;
        for row in rows {
            assert_eq!(row.get("scc_size").and_then(Value::as_i64), Some(1));
            let name = row.get("name").and_then(Value::as_str).ok_or("name")?;
            let ppr = row.get("ppr_score").and_then(Value::as_f64).ok_or("ppr_score")?;
            if matches!(name, "c" | "d") {
                assert_eq!(ppr, 0.0);
            } else {
                assert!(ppr > 0.0);
            }
        }
        let chokes = chokepoints_with_evidence(&index, &ev, 10);
        assert!(
            chokes
                .get("fas_cycle_breakers").and_then(Value::as_list).ok_or("fas_cycle_breakers")?
                .is_empty()
        );
        let clusters = chokes
            .get("chokepoints")
            .and_then(Value::as_list)
            .ok_or("chokepoints")?;
        assert_eq!(clusters.len(), 1);
        assert_eq!(
            clusters[0].get("lcd").and_then(|v| v.get("name")),
            Some(&text("b"))
        );
        Ok(())
    }

    #[test]
    fn deep_chain_and_back_edge_use_explicit_frames() {
        let n = 65_536;
        let mut adj = vec![Vec::new(); n];
        for (i, row) in adj.iter_mut().enumerate().take(n - 1) {
            row.push(i + 1);
        }
        let (component, groups) = tarjan(&adj);
        assert_eq!(groups.len(), n);
        assert!(component.windows(2).all(|pair| pair[0] > pair[1]));
        adj[n - 1].push(0);
        let (component, groups) = tarjan(&adj);
        assert_eq!(groups.len(), 1);
        assert_eq!(groups[0].len(), n);
        assert!(component.iter().all(|&v| v == 0));
    }
}
