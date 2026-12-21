//! Deterministic replay, retrieval and review planning over immutable slices.

use std::collections::{BTreeMap, BTreeSet};

use crate::{
    features::{EMBED_DIM, MOTIF_DIM, MOTIF_NAMES, SKETCH_DIM, prior, score_f32},
    types::{Index, Rating, Slice, SliceKind},
};

type Vector = [f32; EMBED_DIM];

fn cosine(a: &Vector, b: &Vector) -> f32 {
    // Inputs are unit vectors. Independent accumulators keep this scan cheap.
    let mut lanes = [0.0; 8];
    for (x, y) in a.chunks_exact(8).zip(b.chunks_exact(8)) {
        for i in 0..8 {
            lanes[i] += x[i] * y[i];
        }
    }
    let dot = lanes.iter().sum::<f32>();
    if dot.is_finite() {
        dot.clamp(-1.0, 1.0)
    } else {
        0.0
    }
}

type Inverse = [[f64; MOTIF_DIM]; MOTIF_DIM];

fn mul(a: &Inverse, x: &[impl Copy + Into<f64>]) -> [f64; MOTIF_DIM] {
    // The inverse is symmetric. Traverse just the contiguous rows for
    // nonzero motifs, even after the inverse itself becomes dense.
    let mut out = [0.0; MOTIF_DIM];
    for (row, &v) in a.iter().zip(x) {
        let v: f64 = v.into();
        if v == 0.0 {
            continue;
        }
        for (dst, &entry) in out.iter_mut().zip(row) {
            *dst += v * entry;
        }
    }
    out
}

const MAX_PROTOTYPES: usize = 8;
const PROTOTYPE_THRESHOLD: f32 = 0.85;

// Compress large label sets into at most MAX_PROTOTYPES unit centroids so
// Model::score runs in O(192) instead of scanning every ledger vector.
fn compress_prototypes(mut items: Vec<(Vector, f32)>) -> Vec<(Vector, f32)> {
    if items.len() <= MAX_PROTOTYPES {
        items.sort_by(|a, b| b.1.total_cmp(&a.1));
        return items;
    }
    struct Cluster {
        sum: Vector,
        center: Vector,
        max_conf: f32,
    }
    let mut clusters: Vec<Cluster> = Vec::with_capacity(MAX_PROTOTYPES);
    for (vec, conf) in items {
        let mut best = 0;
        let mut sim = f32::NEG_INFINITY;
        for (j, c) in clusters.iter().enumerate() {
            let s = cosine(&c.center, &vec);
            if s > sim {
                sim = s;
                best = j;
            }
        }
        if clusters.is_empty() || (sim < PROTOTYPE_THRESHOLD && clusters.len() < MAX_PROTOTYPES) {
            let mut sum = [0.0; EMBED_DIM];
            for (dst, &v) in sum.iter_mut().zip(&vec) {
                *dst = v * conf;
            }
            let mut center = [0.0; EMBED_DIM];
            let norm = sum
                .iter()
                .map(|&v| f64::from(v).powi(2))
                .sum::<f64>()
                .sqrt();
            if norm.is_finite() && norm > 0.0 {
                for (dst, &v) in center.iter_mut().zip(&sum) {
                    *dst = score_f32(f64::from(v) / norm);
                }
            }
            clusters.push(Cluster {
                sum,
                center,
                max_conf: conf,
            });
        } else {
            let c = &mut clusters[best];
            for (dst, &v) in c.sum.iter_mut().zip(&vec) {
                *dst += v * conf;
            }
            let norm = c
                .sum
                .iter()
                .map(|&v| f64::from(v).powi(2))
                .sum::<f64>()
                .sqrt();
            if norm.is_finite() && norm > 0.0 {
                for (dst, &v) in c.center.iter_mut().zip(&c.sum) {
                    *dst = score_f32(f64::from(v) / norm);
                }
            } else {
                c.center.fill(0.0);
            }
            c.max_conf = c.max_conf.max(conf);
        }
    }
    let mut out: Vec<_> = clusters
        .into_iter()
        .map(|c| (c.center, c.max_conf))
        .collect();
    out.sort_by(|a, b| b.1.total_cmp(&a.1));
    out
}

pub struct Model<'a> {
    labels: BTreeMap<&'a str, &'a Rating>,
    pos_prototypes: Vec<(Vector, f32)>,
    neg_prototypes: Vec<(Vector, f32)>,
    inverse: Inverse,
    precision: [f64; SKETCH_DIM],
    weights: [f64; EMBED_DIM],
    decay: f32,
}

fn confidence(label: &Rating) -> f32 {
    if label.source.starts_with("git:") && !label.bug {
        0.2
    } else {
        1.0
    }
}

impl<'a> Model<'a> {
    pub fn new(labels: &'a [Rating]) -> Self {
        // Only the latest judgment per ID contributes. Sorting before replay
        // fixes the order of all floating point operations.
        let labels: BTreeMap<_, _> = labels
            .iter()
            .filter(|r| r.vector.iter().all(|v| v.is_finite()))
            .map(|r| (r.id.as_str(), r))
            .collect();
        let mut inverse = [[0.0; MOTIF_DIM]; MOTIF_DIM];
        for (i, row) in inverse.iter_mut().enumerate() {
            row[i] = 1.0;
        }
        let mut precision = [1.0; SKETCH_DIM];
        let mut b = [0.0; EMBED_DIM];
        let mut mass = 0.0_f64;
        let mut pos_vectors = Vec::new();
        let mut neg_vectors = Vec::new();
        for label in labels.values() {
            let conf = confidence(label);
            if label.bug {
                pos_vectors.push((label.vector, conf));
            } else {
                neg_vectors.push((label.vector, conf));
            }
            let w = f64::from(conf);
            mass += w;
            let y = if label.bug { w } else { -w };
            let x = &label.vector;
            for (dst, &v) in b.iter_mut().zip(x) {
                *dst += y * f64::from(v);
            }
            // Sherman-Morrison for A <- A + w x x^T on the dense block.
            let u = mul(&inverse, x);
            // A starts positive definite. Roundoff must never turn the
            // nonnegative quadratic form into a denominator below one.
            let variance: f64 = u.iter().zip(x).map(|(&a, &b)| a * f64::from(b)).sum();
            let factor = w / (1.0 + w * variance.max(0.0));
            for (row, &v) in inverse.iter_mut().zip(&u) {
                if v == 0.0 {
                    continue;
                }
                for (entry, &z) in row.iter_mut().zip(&u) {
                    *entry -= factor * (v * z);
                }
            }
            for (p, &v) in precision.iter_mut().zip(&x[MOTIF_DIM..]) {
                let v = f64::from(v);
                *p += w * v * v;
            }
        }
        let mut weights = [0.0; EMBED_DIM];
        weights[..MOTIF_DIM].copy_from_slice(&mul(&inverse, &b));
        for i in 0..SKETCH_DIM {
            weights[MOTIF_DIM + i] = b[MOTIF_DIM + i] / precision[i];
        }
        let pos_prototypes = compress_prototypes(pos_vectors);
        let neg_prototypes = compress_prototypes(neg_vectors);
        Self {
            labels,
            pos_prototypes,
            neg_prototypes,
            inverse,
            precision,
            weights,
            decay: score_f32((1.0 + mass / 32.0).sqrt().recip()),
        }
    }

    pub fn score(&self, slice: &Slice) -> f32 {
        let x = &slice.vector;
        let cold = (prior(&slice.counts) - 0.5) * 4.0 * self.decay;
        // The initial inverse is I.
        if self.labels.is_empty() {
            let norm = cosine(x, x).sqrt();
            return 1.0 / (1.0 + (-(cold + 1.5 * 0.25 * norm)).exp());
        }
        let mean: f64 = self
            .weights
            .iter()
            .zip(x)
            .map(|(&w, &v)| w * f64::from(v))
            .sum();
        let mut variance: f64 = mul(&self.inverse, x)
            .iter()
            .zip(x)
            .map(|(&a, &b)| a * f64::from(b))
            .sum();
        for (&v, &p) in x[MOTIF_DIM..].iter().zip(&self.precision) {
            let v = f64::from(v);
            variance += v * v / p;
        }
        let mut positive = 0.0_f32;
        for (vec, conf) in &self.pos_prototypes {
            if *conf <= positive {
                break;
            }
            let similarity = cosine(x, vec).max(0.0) * *conf;
            if similarity > positive {
                positive = similarity;
            }
        }
        let mut negative = 0.0_f32;
        for (vec, conf) in &self.neg_prototypes {
            if *conf <= negative {
                break;
            }
            let similarity = cosine(x, vec).max(0.0) * *conf;
            if similarity > negative {
                negative = similarity;
            }
        }
        let ucb = mean + 0.25 * variance.max(0.0).sqrt();
        let evidence = positive * positive - negative * negative;
        let logit = cold + 1.5 * score_f32(ucb) + evidence;
        if !logit.is_finite() {
            return 0.5;
        }
        // exp overflows f32 for sufficiently negative logits.
        if logit < -88.0 {
            return logit.exp();
        }
        1.0 / (1.0 + (-logit).exp())
    }

    pub fn next(&self, index: &Index, limit: usize, top_m: usize) -> Vec<(usize, f32)> {
        if limit == 0 || top_m == 0 {
            return Vec::new();
        }
        let mut candidates: Vec<_> = index
            .slices
            .iter()
            .enumerate()
            .filter(|(_, s)| !self.labels.contains_key(s.id.as_str()))
            .map(|(i, s)| (i, self.score(s)))
            .collect();
        rank(index, &mut candidates);
        candidates.truncate(top_m);
        greedy_dpp(index, &candidates, limit)
    }

    pub fn siblings(
        &self,
        index: &Index,
        query: &str,
        limit: usize,
    ) -> Result<Vec<(usize, f32)>, String> {
        let found = index.slices.iter().position(|s| s.id == query);
        let vector = found
            .map(|i| &index.slices[i].vector)
            .or_else(|| self.labels.get(query).map(|r| &r.vector))
            .ok_or_else(|| format!("unknown slice ID {query}"))?;
        Ok(sibling_hits(index, found, query, vector, limit))
    }

    pub fn siblings_at(
        &self,
        index: &Index,
        location: &str,
        limit: usize,
    ) -> Result<Vec<(usize, f32)>, String> {
        let i = locate(index, location)?;
        let s = &index.slices[i];
        Ok(sibling_hits(index, Some(i), &s.id, &s.vector, limit))
    }
}

fn sibling_hits(
    index: &Index,
    found: Option<usize>,
    query: &str,
    vector: &Vector,
    limit: usize,
) -> Vec<(usize, f32)> {
    let origin = found.map(|i| &index.slices[i]);
    let mut neighbors = BTreeSet::new();
    if let Some(i) = found {
        for &(a, b, _) in &index.edges {
            if a == i {
                neighbors.insert(b);
            } else if b == i {
                neighbors.insert(a);
            }
        }
    }
    let mask = motif_mask(vector);
    let mut hits = Vec::new();
    for (i, s) in index.slices.iter().enumerate() {
        // A bundle containing the seed is a second view of the seed.
        if origin.is_some_and(|o| {
            o.id == s.id
                || o.members.contains(&s.id)
                || s.members.contains(&o.id)
                || o.members.iter().any(|id| s.members.contains(id))
        }) {
            continue;
        }
        let other = motif_mask(&s.vector);
        let union = (mask | other).count_ones();
        let jaccard = if union == 0 {
            1.0
        } else {
            score_f32(f64::from((mask & other).count_ones()) / f64::from(union))
        };
        let same_kind = origin.map_or_else(
            || query.starts_with("bundle-") == (s.kind == SliceKind::CoupledBundle),
            |o| s.kind == o.kind,
        );
        let bonus =
            if same_kind { 0.06 } else { 0.0 } + if neighbors.contains(&i) { 0.01 } else { 0.0 };
        hits.push((i, 0.78 * cosine(vector, &s.vector) + 0.15 * jaccard + bonus));
    }
    rank(index, &mut hits);
    hits.truncate(limit);
    hits
}

fn motif_mask(vector: &Vector) -> u64 {
    let mut mask = 0;
    for (i, &v) in vector[..MOTIF_DIM].iter().enumerate() {
        if v != 0.0 {
            mask |= 1_u64 << i;
        }
    }
    mask
}

fn locate(index: &Index, query: &str) -> Result<usize, String> {
    let (file, number) = query
        .rsplit_once(':')
        .ok_or_else(|| format!("expected file:line, got {query}"))?;
    let line = number
        .parse::<usize>()
        .map_err(|e| format!("invalid line: {e}"))?;
    let file = file.strip_prefix("./").unwrap_or(file);
    if file.is_empty() || line == 0 {
        return Err(format!("invalid file:line {query}"));
    }
    // Resolve the path before considering ranges. An exact project-relative
    // path beats a longer file with the same suffix, even outside a function.
    let mut path: Option<&str> = None;
    let mut specificity = 0;
    let mut ambiguous = false;
    for s in &index.slices {
        if s.kind != SliceKind::Fn {
            continue;
        }
        let candidate = s.path.as_str();
        if candidate == file {
            path = Some(candidate);
            ambiguous = false;
            break;
        }
        let score = if file
            .strip_suffix(candidate)
            .is_some_and(|p| p.ends_with('/'))
        {
            candidate.len()
        } else if candidate
            .strip_suffix(file)
            .is_some_and(|p| p.ends_with('/'))
        {
            file.len()
        } else {
            continue;
        };
        if score > specificity {
            specificity = score;
            path = Some(candidate);
            ambiguous = false;
        } else if score == specificity && path != Some(candidate) {
            ambiguous = true;
        }
    }
    if ambiguous {
        return Err(format!("ambiguous file:line {query}"));
    }
    index
        .slices
        .iter()
        .enumerate()
        .filter(|(_, s)| {
            s.kind == SliceKind::Fn
                && Some(s.path.as_str()) == path
                && (s.line_start..=s.line_end).contains(&line)
        })
        .min_by_key(|&(_, s)| (s.line_end - s.line_start, &s.id))
        .map(|(i, _)| i)
        .ok_or_else(|| format!("no slice at {query}"))
}

fn rank(index: &Index, scores: &mut [(usize, f32)]) {
    scores.sort_unstable_by(|&(a, x), &(b, y)| {
        y.total_cmp(&x)
            .then_with(|| index.slices[a].id.cmp(&index.slices[b].id))
    });
}

// Incremental Cholesky on L = diag(q) (X X^T + eps I) diag(q).
// Each residual is a determinant ratio, so the selected pivot maximizes
// the exact greedy marginal. The small independent term keeps duplicates
// selectable after all genuinely diverse directions have been exhausted.
fn greedy_dpp(index: &Index, pool: &[(usize, f32)], limit: usize) -> Vec<(usize, f32)> {
    let kernel = |i: usize, j: usize| {
        let (a, q) = pool[i];
        let (b, r) = pool[j];
        let x = &index.slices[a].vector;
        let y = &index.slices[b].vector;
        let dot: f64 = x
            .iter()
            .zip(y)
            .map(|(&u, &v)| f64::from(u) * f64::from(v))
            .sum();
        let jitter = if i == j { 1e-5 } else { 0.0 };
        f64::from(q) * f64::from(r) * (dot + jitter)
    };
    let mut diagonal: Vec<_> = (0..pool.len()).map(|i| kernel(i, i)).collect();
    let mut columns: Vec<Vec<f64>> = Vec::new();
    let mut chosen = Vec::new();
    for _ in 0..limit.min(pool.len()) {
        let mut best = 0.0;
        let mut pivot = 0;
        for (i, &value) in diagonal.iter().enumerate() {
            if value.is_finite() && value > best {
                best = value;
                pivot = i;
            }
        }
        if best <= 0.0 {
            break;
        }
        chosen.push(pool[pivot]);
        diagonal[pivot] = -1.0;
        let mut column = vec![0.0; pool.len()];
        for (i, d) in diagonal.iter_mut().enumerate() {
            if *d > 0.0 {
                let projection: f64 = columns.iter().map(|c| c[pivot] * c[i]).sum();
                let v = (kernel(i, pivot) - projection) / best.sqrt();
                column[i] = v;
                *d -= v * v;
            }
        }
        columns.push(column);
    }
    chosen
}

pub struct ClusterSummary {
    pub cluster_id: String,
    pub size: usize,
    pub bug_score: f32,
    pub bug_count: usize,
    pub not_bug_count: usize,
    pub top_motifs: Vec<&'static str>,
    pub nearest_confirmed_bug: Option<String>,
    pub representatives: Vec<String>,
}

struct Prototype {
    sum: Vector,
    center: Vector,
    members: Vec<usize>,
}

impl Prototype {
    fn new() -> Self {
        Self {
            sum: [0.0; EMBED_DIM],
            center: [0.0; EMBED_DIM],
            members: Vec::new(),
        }
    }

    fn add(&mut self, i: usize, x: &Vector) {
        self.members.push(i);
        for (total, &v) in self.sum.iter_mut().zip(x) {
            *total += v;
        }
        let norm = self.sum.iter().map(|v| v * v).sum::<f32>().sqrt();
        if norm.is_finite() && norm > 0.0 {
            for (v, &total) in self.center.iter_mut().zip(&self.sum) {
                *v = total / norm;
            }
        } else {
            self.center.fill(0.0);
        }
    }
}

impl Model<'_> {
    pub fn clusters(
        &self,
        index: &Index,
        threshold: f32,
        max_clusters: usize,
    ) -> Vec<ClusterSummary> {
        if max_clusters == 0 || !threshold.is_finite() {
            return Vec::new();
        }
        let mut order: Vec<_> = (0..index.slices.len()).collect();
        order.sort_unstable_by_key(|&i| &index.slices[i].id);
        let mut groups: Vec<Prototype> = Vec::new();
        for i in order {
            let x = &index.slices[i].vector;
            let mut best = 0;
            let mut similarity = f32::NEG_INFINITY;
            for (j, group) in groups.iter().enumerate() {
                let score = cosine(&group.center, x);
                if score > similarity {
                    similarity = score;
                    best = j;
                }
            }
            // At capacity, merge the incoming singleton into the nearest
            // centroid even when it misses the normal admission threshold.
            if groups.is_empty() || (similarity < threshold && groups.len() < max_clusters) {
                best = groups.len();
                groups.push(Prototype::new());
            }
            groups[best].add(i, x);
        }
        let mut summaries: Vec<_> = groups.iter().map(|g| self.summarize(index, g)).collect();
        summaries.sort_by(|a, b| {
            b.bug_score
                .total_cmp(&a.bug_score)
                .then_with(|| a.cluster_id.cmp(&b.cluster_id))
        });
        summaries
    }

    fn summarize(&self, index: &Index, group: &Prototype) -> ClusterSummary {
        let mut bug_count = 0;
        let mut not_bug_count = 0;
        let mut score = 0.0_f64;
        let mut totals = [0_u64; MOTIF_DIM];
        let mut reps = Vec::new();
        for &i in &group.members {
            let s = &index.slices[i];
            score += f64::from(self.score(s));
            if let Some(r) = self.labels.get(s.id.as_str()) {
                if r.bug {
                    bug_count += 1;
                } else {
                    not_bug_count += 1;
                }
            }
            for (n, &count) in totals.iter_mut().zip(&s.counts) {
                *n = n.saturating_add(u64::from(count));
            }
            reps.push((i, cosine(&s.vector, &group.center)));
        }
        rank(index, &mut reps);
        let mut motifs: Vec<_> = (0..MOTIF_DIM).filter(|&i| totals[i] > 0).collect();
        motifs.sort_by_key(|&i| std::cmp::Reverse(totals[i]));
        let nearest_confirmed_bug = self
            .labels
            .values()
            .filter(|r| r.bug)
            .map(|r| (r, cosine(&r.vector, &group.center)))
            .max_by(|a, b| a.1.total_cmp(&b.1))
            .map(|(r, _)| r.id.clone());
        ClusterSummary {
            cluster_id: format!("cluster-{}", index.slices[group.members[0]].id),
            size: group.members.len(),
            bug_score: score_f32(score / crate::targets::count_score(group.members.len())),
            bug_count,
            not_bug_count,
            top_motifs: motifs.into_iter().take(5).map(|i| MOTIF_NAMES[i]).collect(),
            nearest_confirmed_bug,
            representatives: reps
                .iter()
                .take(3)
                .map(|&(i, _)| index.slices[i].id.clone())
                .collect(),
        }
    }
}

#[derive(Default)]
pub struct Bundle {
    pub members: Vec<usize>,
    pub risk: f32,
    pub seam: bool,
    pub loc: usize,
    /// Zero-based, half-open excerpt lines for a fragmented singleton.
    pub range: Option<std::ops::Range<usize>>,
}

impl Bundle {
    fn push(&mut self, i: usize, risk: f32, loc: usize) {
        self.members.push(i);
        self.risk = self.risk.max(risk);
        self.loc = self.loc.saturating_add(loc);
    }
}

impl Model<'_> {
    pub fn partition(&self, index: &Index, max_bundle_loc: usize) -> Vec<Bundle> {
        let max_bundle_loc = max_bundle_loc.max(1);
        let mut modules = BTreeMap::new();
        let mut metrics = Vec::with_capacity(index.slices.len());
        for (i, s) in index.slices.iter().enumerate() {
            modules
                .entry((&s.krate, &s.path, &s.module))
                .or_insert_with(Vec::new)
                .push(i);
            // Count actual review text. A coupled excerpt might skip many
            // unrelated lines or even cross source files.
            let lines = usize::try_from(s.code_lines).unwrap_or(usize::MAX);
            metrics.push((self.score(s), lines.max(1)));
        }
        let mut result = Vec::new();
        for mut members in modules.into_values() {
            members.sort_unstable_by_key(|&i| {
                let s = &index.slices[i];
                (s.line_start, &s.id)
            });
            let mut bundle = Bundle::default();
            for i in members {
                let (risk, loc) = metrics[i];
                if !bundle.members.is_empty() && loc > max_bundle_loc.saturating_sub(bundle.loc) {
                    result.push(std::mem::take(&mut bundle));
                }
                if loc > max_bundle_loc {
                    for start in (0..loc).step_by(max_bundle_loc) {
                        let end = start.saturating_add(max_bundle_loc).min(loc);
                        result.push(Bundle {
                            members: vec![i],
                            risk,
                            seam: false,
                            loc: end - start,
                            range: Some(start..end),
                        });
                    }
                } else {
                    bundle.push(i, risk, loc);
                }
            }
            if !bundle.members.is_empty() {
                result.push(bundle);
            }
        }
        for &(a, b) in &index.seams {
            let (Some(&(risk_a, loc_a)), Some(&(risk_b, loc_b))) = (metrics.get(a), metrics.get(b))
            else {
                continue;
            };
            let mut pair = Bundle {
                seam: true,
                ..Bundle::default()
            };
            pair.push(a, risk_a, loc_a);
            pair.push(b, risk_b, loc_b);
            result.push(pair);
        }
        result.sort_by(|a, b| b.risk.total_cmp(&a.risk));
        result
    }
}

#[cfg(test)]
mod tests {
    use super::{
        EMBED_DIM, Index, MAX_PROTOTYPES, MOTIF_DIM, Model, Prototype, Rating, Slice, SliceKind,
        cosine, greedy_dpp, locate,
    };

    fn sample(id: &str, path: &str) -> Slice {
        Slice {
            id: id.into(),
            kind: SliceKind::Fn,
            krate: id.into(),
            path: path.into(),
            module: String::new(),
            name: id.into(),
            line_start: 1,
            line_end: 3,
            code_offset: 0,
            code_len: 5,
            code_lines: 3,
            members: Vec::new(),
            counts: [0; MOTIF_DIM],
            vector: [0.0; EMBED_DIM],
        }
    }

    #[test]
    fn partition_skips_invalid_seams_without_dropping_valid_bundles() {
        let index = Index {
            slices: vec![sample("a", "a.rs"), sample("b", "b.rs")],
            seams: vec![(usize::MAX, 0), (0, 2), (0, 1)],
            ..Index::default()
        };
        let bundles = Model::new(&[]).partition(&index, usize::MAX);
        assert_eq!(bundles.len(), 3);
        assert!(bundles.iter().any(|b| b.seam && b.members == [0, 1]));
    }

    #[test]
    fn exact_path_precedes_suffix_and_queries_are_typed() {
        let index = Index {
            slices: vec![sample("a", "pkg/src/lib.rs"), sample("b", "src/lib.rs")],
            ..Index::default()
        };
        let model = Model::new(&[]);
        assert_eq!(locate(&index, "src/lib.rs:1"), Ok(1));
        assert_eq!(locate(&index, "/root/pkg/src/lib.rs:3"), Ok(0));
        assert!(locate(&index, "lib.rs:1").is_err());
        assert!(model.siblings_at(&index, "b", 1).is_err());
        assert!(model.siblings(&index, "src/lib.rs:1", 1).is_err());
        assert_eq!(
            model.siblings_at(&index, "./src/lib.rs:1", 1),
            model.siblings(&index, "b", 1)
        );
    }

    #[test]
    fn zero_directions_and_degenerate_kernels() {
        let index = Index {
            slices: vec![sample("a", "a.rs"), sample("b", "b.rs")],
            ..Index::default()
        };
        let pool = [(0, 1.0), (1, 1.0)];
        assert!(greedy_dpp(&index, &pool, 0).is_empty());
        assert!(greedy_dpp(&index, &[(0, 0.0), (1, 0.0)], 2).is_empty());
        assert_eq!(greedy_dpp(&index, &pool, 3), pool);
        let mut group = Prototype::new();
        let mut x = [0.0; EMBED_DIM];
        x[0] = 1.0;
        group.add(0, &x);
        x[0] = -1.0;
        group.add(1, &x);
        assert_eq!(cosine(&group.center, &x), 0.0);
    }

    #[test]
    fn repeated_direction_matches_ridge_solution() {
        let mut vector = [0.0; EMBED_DIM];
        vector[0] = 1.0;
        let labels: Vec<_> = (0..1024)
            .map(|i| Rating {
                id: i.to_string(),
                bug: true,
                class: String::new(),
                note: String::new(),
                source: String::new(),
                time: String::new(),
                vector,
            })
            .collect();
        let model = Model::new(&labels);
        assert!((model.inverse[0][0] - 1.0 / 1025.0).abs() < 1e-12);
        assert!((model.weights[0] - 1024.0 / 1025.0).abs() < 1e-12);
        assert!(model.pos_prototypes.len() <= MAX_PROTOTYPES);
    }

    #[test]
    fn prototype_compression_bounds_scoring_work_and_preserves_separation() {
        let mut labels = Vec::new();
        for i in 0..512 {
            let mut pos = [0.0; EMBED_DIM];
            pos[i % 16] = 1.0;
            labels.push(Rating {
                id: format!("pos-{i}"),
                bug: true,
                class: String::new(),
                note: String::new(),
                source: "git:abc".into(),
                time: String::new(),
                vector: pos,
            });
            let mut neg = [0.0; EMBED_DIM];
            neg[16 + (i % 16)] = 1.0;
            labels.push(Rating {
                id: format!("neg-{i}"),
                bug: false,
                class: String::new(),
                note: String::new(),
                source: "git:abc".into(),
                time: String::new(),
                vector: neg,
            });
        }
        let model = Model::new(&labels);
        assert!(model.pos_prototypes.len() <= MAX_PROTOTYPES);
        assert!(model.neg_prototypes.len() <= MAX_PROTOTYPES);
        let mut pos_slice = sample("p", "p.rs");
        pos_slice.vector[0] = 1.0;
        let mut neg_slice = sample("n", "n.rs");
        neg_slice.vector[16] = 1.0;
        assert!(model.score(&pos_slice) > model.score(&neg_slice));
    }
}
