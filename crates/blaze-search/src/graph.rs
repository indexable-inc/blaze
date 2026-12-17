//! Sparse directed entity authority graph with bounded co-change ingestion,
//! deterministic PageRank, and seed-biased Personalized PageRank.

use core::alloc::Allocator;

use blaze_own::cap::{self, BrandedVec};
use blaze_own::{Alloc, BrandedAlloc, DropWith, Erased, LinearGuard, Vec, replace_linear};

use crate::model::{DocId, Edge, EdgeKind};
use crate::{narrow, u64_to_f64};

/// Default upper bound on documents linked pairwise by [`EntityGraph::add_cochange_group`]
/// so a massive refactor commit cannot cause $O(N^2)$ edge blowup.
pub const MAX_COCHANGE_GROUP: usize = 32;

// The dense rank, next, teleport and outgoing-weight arrays share a 256 MiB budget.
const MAX_RANK_DOCS: usize = (256 * 1024 * 1024)
    / (core::mem::size_of::<f32>() + 3 * core::mem::size_of::<f64>());

// Even at d = 0.999, the initial error contracts to less than 1e-28
// after this many steps. A roundoff cycle must not run forever.
const MAX_RANK_ITERS: usize = 65_536;

/// Log-compressed authority contribution `ln(1 + max(0, pagerank))` for ranking fusion.
#[inline]
pub fn authority_boost(pagerank: f32) -> f32 {
    let clamped = if pagerank.is_finite() && pagerank > 0.0 {
        pagerank
    } else {
        0.0
    };
    blaze_math::lnf(1.0 + clamped)
}

/// Sparse directed weighted relationship graph over [`DocId`]s.
pub struct EntityGraph<A: Allocator + Clone> {
    edges: cap::Vec<Edge>,
    // Keep the cache with the public, replaceable graph. The same edges can
    // yield different ranks for different document counts.
    pub(crate) authority: cap::Vec<f32>,
    pub(crate) authority_doc_count: Option<usize>,
    max_cochange_group: usize,
    alloc: A,
}

impl<A: Allocator + Clone> Drop for EntityGraph<A> {
    fn drop(&mut self) {
        let storage = Erased::new(&self.alloc);
        replace_linear(&mut self.authority, cap::Vec::new()).drop_with(storage.handle());
        replace_linear(&mut self.edges, cap::Vec::new()).drop_with(storage.handle());
    }
}

impl<A: Allocator + Clone> EntityGraph<A> {
    /// Creates an empty graph in `alloc`.
    pub fn new_in(alloc: A) -> Self {
        Self {
            edges: cap::Vec::new(),
            authority: cap::Vec::new(),
            authority_doc_count: None,
            max_cochange_group: MAX_COCHANGE_GROUP,
            alloc,
        }
    }

    /// Configures the maximum pairwise group size accepted by [`add_cochange_group`](Self::add_cochange_group).
    #[inline]
    pub fn set_max_cochange_group(&mut self, cap: usize) {
        self.max_cochange_group = cap;
    }

    /// Number of directed edges currently stored.
    #[inline]
    pub fn edge_count(&self) -> usize {
        self.edges.len()
    }

    /// Borrowed view of all directed edges.
    #[inline]
    pub fn edges(&self) -> &[Edge] {
        self.edges.as_slice()
    }

    /// Removes all edges.
    #[inline]
    pub fn clear(&mut self) {
        self.authority_doc_count = None;
        self.edges.clear();
    }

    /// Adds a directed edge, ignoring self-loops and non-positive or non-finite weights.
    pub fn add_edge(&mut self, edge: Edge) {
        if edge.src == edge.dst || !edge.weight.is_finite() || edge.weight <= 0.0 {
            return;
        }
        self.authority_doc_count = None;
        let storage = Erased::new(&self.alloc);
        with alloc = storage.handle() { self.edges.push(edge); }
    }

    /// Links every distinct pair in `docs` with bidirectional [`EdgeKind::CoChange`] edges.
    ///
    /// Bounded to `self.max_cochange_group` (default [`MAX_COCHANGE_GROUP`]) so a single huge
    /// commit or session cannot cause quadratic edge blowup.
    pub fn add_cochange_group(&mut self, docs: &[DocId], weight: f32) {
        if docs.len() < 2 || !weight.is_finite() || weight <= 0.0 || self.max_cochange_group < 2 {
            return;
        }
        let capped = docs.get(..docs.len().min(self.max_cochange_group)).unwrap_or(&[]);
        let storage = Erased::new(&self.alloc);
        let mut peers_in_group = LinearGuard::new(cap::Vec::<DocId>::new(), |v| v.drop_with(storage.handle()));
        with alloc = storage.handle() { peers_in_group.extend_from_slice(capped); }
        peers_in_group.as_mut_slice().sort_unstable();
        peers_in_group.dedup();
        let n = peers_in_group.len();
        if n < 2 {
            return;
        }
        // Divide by the peer count before rounding the finite result to edge precision.
        let peers = u64_to_f64(u64::try_from(n - 1).unwrap_or(u64::MAX));
        let pair_weight = narrow(f64::from(weight) / peers);
        if pair_weight == 0.0 {
            return;
        }
        self.authority_doc_count = None;
        for (i, &src) in peers_in_group.iter().enumerate() {
            for &dst in peers_in_group.iter().skip(i + 1) {
                let edge = Edge { src, dst, kind: EdgeKind::CoChange, weight: pair_weight };
                with alloc = storage.handle() {
                    self.edges.extend_from_slice(&[edge, Edge { src: dst, dst: src, ..edge }]);
                }
            }
        }
    }

    /// Computes deterministic global PageRank over `0..doc_count`, normalized so the mean
    /// authority across all documents is `1.0`. Returns an empty vector if the count
    /// would require over 256 MiB of dense working arrays.
    pub fn compute_pagerank(
        &self,
        doc_count: usize,
        damping: f32,
        max_iters: usize,
        eps: f32,
    ) -> Vec<f32, A> {
        if doc_count == 0 || doc_count > MAX_RANK_DOCS {
            return Vec::new_in(self.alloc.clone());
        }
        let mut result = Vec::from_elem_in(0.0, doc_count, self.alloc.clone());
        BrandedAlloc::scope(&self.alloc, |cx| {
            self.rank(result.as_mut_slice(), &[], damping, max_iters, eps, cx);
        });
        result
    }

    pub(crate) fn refresh_authority(&mut self, count: usize, damping: f32, iters: usize, eps: f32) {
        let storage = Erased::new(&self.alloc);
        let ranks = with alloc = storage.handle() {
            self.personalized_pagerank(count, &[], damping, iters, eps)
        };
        replace_linear(&mut self.authority, ranks).drop_with(storage.handle());
        self.authority_doc_count = Some(count);
    }

    /// Computes deterministic seed-biased Personalized PageRank over `0..doc_count`,
    /// normalized so the mean authority across all documents is `1.0`.
    ///
    /// When `seeds` is empty (or has zero valid positive weight), falls back to uniform
    /// teleportation (standard PageRank). Returns an empty vector if the count
    /// would require over 256 MiB of dense working arrays.
    pub fn personalized_pagerank(
        &self,
        doc_count: usize,
        seeds: &[(DocId, f32)],
        damping: f32,
        max_iters: usize,
        eps: f32,
    ) -> cap::Vec<f32> using alloc: Alloc<'_> {
        if doc_count == 0 || doc_count > MAX_RANK_DOCS {
            return cap::Vec::new();
        }
        let mut result = cap::Vec::from_elem(0.0, doc_count);
        BrandedAlloc::scope(&self.alloc, |cx| {
            self.rank(result.as_mut_slice(), seeds, damping, max_iters, eps, cx);
        });
        result
    }

    fn rank(
        &self,
        result: &mut [f32],
        seeds: &[(DocId, f32)],
        damping: f32,
        max_iters: usize,
        eps: f32,
        cx: &BrandedAlloc<'_, &A>,
    ) {
        let doc_count = result.len();

        let d = if damping.is_finite() {
            damping.clamp(0.0, 0.999)
        } else {
            0.85
        };
        let tol = if eps.is_finite() && eps > 0.0 { eps } else { 1e-6 };
        let n = f64::from(u32::try_from(doc_count).unwrap_or(u32::MAX));
        let inv_n = 1.0 / n;

        // Repeated finite f32 weights can overflow before normalization.
        let mut teleport = LinearGuard::new(
            BrandedVec::from_elem_in(cx, 0.0f64, doc_count),
            |v| v.drop_with(cx),
        );
        let mut seed_sum = 0.0f64;
        for &(doc_id, w) in seeds {
            if w.is_finite() && w > 0.0 {
                if let Some(slot) = teleport.get_mut(doc_id.index()) {
                    *slot += f64::from(w);
                    seed_sum += f64::from(w);
                }
            }
        }
        if seed_sum > 0.0 {
            let inv_seed = 1.0 / seed_sum;
            for slot in teleport.iter_mut() {
                *slot *= inv_seed;
            }
        } else {
            for slot in teleport.iter_mut() {
                *slot = inv_n;
            }
        }

        // Compute outgoing weight sum per document.
        let mut out_sum = LinearGuard::new(
            BrandedVec::from_elem_in(cx, 0.0f64, doc_count),
            |v| v.drop_with(cx),
        );
        for edge in self.edges.iter() {
            let s = edge.src.index();
            let t = edge.dst.index();
            if s < doc_count && t < doc_count && s != t && edge.weight.is_finite() && edge.weight > 0.0 {
                if let Some(slot) = out_sum.get_mut(s) {
                    *slot += f64::from(edge.weight);
                }
            }
        }

        result.fill(narrow(inv_n));
        // Round once per destination. Rounding after every parallel edge can
        // lose the entire contribution of a large group of light edges.
        let mut next = LinearGuard::new(
            BrandedVec::from_elem_in(cx, 0.0f64, doc_count),
            |v| v.drop_with(cx),
        );
        for _ in 0..max_iters.min(MAX_RANK_ITERS) {
            let mut dangling_mass = 0.0f64;
            for (&r, &os) in result.iter().zip(out_sum.iter()) {
                if os <= 0.0 {
                    dangling_mass += f64::from(r);
                }
            }

            let base_scale = (1.0 - f64::from(d)) + f64::from(d) * dangling_mass;
            for (dst_slot, &tp) in next.iter_mut().zip(teleport.iter()) {
                *dst_slot = base_scale * tp;
            }

            for edge in self.edges.iter() {
                let s = edge.src.index();
                let t = edge.dst.index();
                if s < doc_count && t < doc_count && s != t && edge.weight.is_finite() && edge.weight > 0.0 {
                    let os = out_sum.get(s).copied().unwrap_or(0.0);
                    let src_rank = result.get(s).copied().unwrap_or(0.0);
                    if os > 0.0 {
                        if let Some(dst_slot) = next.get_mut(t) {
                            *dst_slot += f64::from(d) * f64::from(src_rank) * (f64::from(edge.weight) / os);
                        }
                    }
                }
            }

            let mut diff = 0.0f64;
            for (slot, &new_val) in result.iter_mut().zip(next.iter()) {
                let rounded = narrow(new_val);
                diff += blaze_math::abs(f64::from(rounded) - f64::from(*slot));
                *slot = rounded;
            }
            if diff < f64::from(tol) {
                break;
            }
        }

        // Normalize so mean authority across all documents equals 1.0.
        let total_mass: f64 = result.iter().map(|&v| f64::from(v)).sum();
        if total_mass > 0.0 {
            let scale = n / total_mass;
            for slot in result.iter_mut() {
                *slot = narrow(f64::from(*slot) * scale);
            }
        } else {
            result.fill(1.0);
        }
    }
}
