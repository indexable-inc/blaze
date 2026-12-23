//! Density-ordered C³ clustering with a byte-distance ExtTSP objective.
//! Chain boundaries have zero affinity during clustering. Splitting a chain
//! must pay for any locality lost inside it. All distances use caller end
//! and callee entry, so a forward fallthrough has distance zero.

#![no_std]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

use blaze_own::Alloc;
use blaze_own::cap::Vec as CapVec;
use core::cmp::Ordering;

const FORWARD_DIST: u64 = 4096;
const BACKWARD_DIST: u64 = 2048;
const PAGE_DIST: u64 = 16384;
/// Keep a chain within one Apple Silicon page worth of code.
pub const MAX_CHAIN_BYTES: u64 = PAGE_DIST;
/// Maximum number of functions in a chain, including zero-sized functions.
pub const MAX_CHAIN_LEN: usize = 128;
const SPLIT_LIMIT: usize = 8;
const END: usize = usize::MAX;

/// A directed call count. Endpoints index the original function array.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CallEdge {
    pub caller: u32,
    pub callee: u32,
    pub weight: u64,
}

/// Fixed-point locality reward. The short-range term starts at four
/// times the page term, with extra rewards for a cache line and adjacency.
pub fn exttsp_edge_score(dist: u64, forward: bool, weight: u64) -> u128 {
    let window = if forward { FORWARD_DIST } else { BACKWARD_DIST };
    let near = window.saturating_sub(dist).strict_mul((4 * PAGE_DIST).strict_div(window));
    let line = 64u64.saturating_sub(dist).strict_mul(PAGE_DIST / 64);
    let adjacent = if dist == 0 { 10 * PAGE_DIST } else { 0 };
    // The four terms total at most 16 * PAGE_DIST, so even u64::MAX weight fits in u128.
    let score = adjacent.strict_add(line).strict_add(near).strict_add(PAGE_DIST.saturating_sub(dist));
    u128::from(weight).strict_mul(u128::from(score))
}

fn index(id: u32) -> usize {
    // Unrepresentable IDs are out of range for every slice.
    usize::try_from(id).unwrap_or(END)
}

// Stable counting passes keep even a multigraph with arbitrarily many
// copies of a single call linear in input size. Duplicate weights saturate at u64::MAX.
// Each edge occupies one bucket, so bucket counts, prefix sums, write cursors
// and the compacted length are all bounded by the input length.
fn counting_pass(src: &[CallEdge], dst: &mut [CallEdge], counts: &mut [usize], by_caller: bool) -> Option<()> {
    let key = |e: CallEdge| index(if by_caller { e.caller } else { e.callee });
    counts.fill(0);
    for &e in src {
        let count = counts.get_mut(key(e))?;
        *count = count.checked_add(1)?;
    }
    let mut start = 0usize;
    for count in counts.iter_mut() {
        let len = *count;
        *count = start;
        start = start.checked_add(len)?;
    }
    for &e in src {
        let cursor = counts.get_mut(key(e))?;
        *dst.get_mut(*cursor)? = e;
        *cursor = cursor.checked_add(1)?;
    }
    Some(())
}

fn canonical(n: usize, edges: &[CallEdge], sorted: &mut CapVec<CallEdge>) -> bool using alloc: Alloc<'_> {
    let valid = |e: &CallEdge| {
        e.weight > 0 && e.caller != e.callee && index(e.caller) < n && index(e.callee) < n
    };
    let count = edges.iter().filter(|&e| valid(e)).count();
    if count == 0 {
        return true;
    }
    if sorted.try_reserve_exact(count).is_err() {
        return false;
    }
    for &e in edges {
        if valid(&e) {
            sorted.push(e);
        }
    }
    if sorted.len() < 2 {
        return true;
    }
    let Ok(mut tmp) = CapVec::try_from_slice(sorted) else { return false };
    let Ok(mut counts) = CapVec::try_from_elem(0usize, n) else {
        tmp.free();
        return false;
    };
    let complete = counting_pass(sorted, &mut tmp, &mut counts, false).is_some()
        && counting_pass(&tmp, sorted, &mut counts, true).is_some();
    counts.free();
    tmp.free();
    if !complete {
        return false;
    }
    let mut len = 0usize;
    for i in 0..sorted.len() {
        let Some(&e) = sorted.get(i) else { return false };
        if let Some(j) = len.checked_sub(1) {
            let Some(prev) = sorted.get_mut(j) else { return false };
            if prev.caller == e.caller && prev.callee == e.callee {
                prev.weight = prev.weight.saturating_add(e.weight);
                continue;
            }
        }
        let Some(slot) = sorted.get_mut(len) else { return false };
        *slot = e;
        // len <= i < sorted.len().
        len = len.strict_add(1);
    }
    sorted.truncate(len);
    true
}

fn reward(from: u64, to: u64, weight: u64) -> u128 {
    exttsp_edge_score(from.abs_diff(to), from <= to, weight)
}

/// Score a permutation of the functions, including calls across chain boundaries.
/// Include any alignment padding in the sizes. Invalid permutations or unavailable scratch space earn zero.
pub fn exttsp_score(sizes: &[u32], order: &[u32], edges: &[CallEdge]) -> u128 using alloc: Alloc<'_> {
    // At most u32::MAX bodies of u32::MAX bytes keep every end below
    // u64::MAX, which remains available as the unvisited sentinel.
    if sizes.len() < 2 || sizes.len() != order.len() || u32::try_from(sizes.len()).is_err() {
        return 0;
    }
    let Ok(mut offsets) = CapVec::try_from_elem(u64::MAX, sizes.len()) else { return 0 };
    let mut cursor = 0u64;
    for &id in order {
        let i = index(id);
        let (Some(slot), Some(&size)) = (offsets.get_mut(i), sizes.get(i)) else {
            offsets.free();
            return 0;
        };
        if *slot != u64::MAX {
            offsets.free();
            return 0;
        }
        *slot = cursor;
        cursor = cursor.saturating_add(u64::from(size));
    }
    let mut calls = CapVec::new();
    let mut score = 0u128;
    if canonical(sizes.len(), edges, &mut calls) {
        for e in calls.iter() {
            let u = index(e.caller);
            let (Some(&start), Some(&size), Some(&to)) =
                (offsets.get(u), sizes.get(u), offsets.get(index(e.callee)))
            else {
                score = 0;
                break;
            };
            let end = start.saturating_add(u64::from(size));
            score = score.saturating_add(reward(end, to, e.weight));
        }
    }
    calls.free();
    offsets.free();
    score
}

#[derive(Clone, Copy)]
struct Node {
    owner: usize,
    next: usize,
    offset: u64,
    rank: usize,
    incident: usize,
}

#[derive(Clone, Copy)]
struct Chain {
    head: usize,
    len: usize,
    bytes: u64,
    weight: u128,
}

// The representative is always the lowest original index. A static chain
// can count both endpoints of every directed pair among u32::MAX nodes,
// but each member contributes fewer than 2^33 counts of at most u64::MAX.
// Thus the 128-member sum fits in u128 even when a cross product does not.
fn density(chains: &[Chain], a: usize, b: usize) -> Ordering {
    let (Some(x), Some(y)) = (chains.get(a), chains.get(b)) else {
        // Invalid indices sort after every valid representative.
        return a.cmp(&b);
    };
    let xb = u128::from(x.bytes.max(1));
    let yb = u128::from(y.bytes.max(1));
    let cmp = match (y.weight.checked_mul(xb), x.weight.checked_mul(yb)) {
        (Some(left), Some(right)) => left.cmp(&right),
        (None, Some(_)) => Ordering::Greater,
        (Some(_), None) => Ordering::Less,
        // Compare integer parts first. Both remainders are smaller than
        // their u64 divisors, so their cross products always fit.
        (None, None) => y.weight.strict_div(yb)
            .cmp(&x.weight.strict_div(xb))
            .then_with(|| y.weight.strict_rem(yb).strict_mul(xb).cmp(&x.weight.strict_rem(xb).strict_mul(yb))),
    };
    cmp.then_with(|| a.cmp(&b))
}

#[derive(Clone, Copy)]
struct Links {
    outgoing: usize,
    incoming: usize,
    cross: usize,
}

struct Graph<'a> {
    sizes: &'a [u32],
    edges: &'a [CallEdge],
    nodes: &'a mut [Node],
    chains: &'a mut [Chain],
    links: &'a mut [Links],
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Orientation {
    Forward,
    Reverse,
    SplitA(usize),
    SplitB(usize),
}

impl Graph<'_> {
    // Bucket crossing edges by the other representative. Each crossing
    // edge occurs exactly once in this walk, including calls into A.
    fn neighbors(&mut self, a: usize, heads: &mut [usize], touched: &mut CapVec<usize>) -> Option<()> using alloc: Alloc<'_> {
        touched.clear();
        let mut i = self.chains.get(a)?.head;
        while i != END {
            let mut k = self.nodes.get(i)?.incident;
            while k != END {
                let e = self.edges.get(k)?;
                let (other, next) = if index(e.caller) == i {
                    (index(e.callee), self.links.get(k)?.outgoing)
                } else {
                    (index(e.caller), self.links.get(k)?.incoming)
                };
                let b = self.nodes.get(other)?.owner;
                if a != b && self.chains.get(b)?.weight > 0 {
                    let head = heads.get_mut(b)?;
                    if *head == END {
                        touched.push(b);
                    }
                    self.links.get_mut(k)?.cross = *head;
                    *head = k;
                }
                k = next;
            }
            i = self.nodes.get(i)?.next;
        }
        Some(())
    }

    // Insert B before member rank in A. The two endpoint cuts preserve
    // all internal distances. Rank disambiguates zero-sized members.
    fn crossing(&self, b: usize, rank: usize, cut: u64, mut k: usize) -> Option<u128> {
        let position = |i: usize| -> Option<u64> {
            let node = self.nodes.get(i)?;
            Some(if node.owner == b {
                cut.saturating_add(node.offset)
            } else if node.rank >= rank {
                node.offset.saturating_add(self.chains.get(b)?.bytes)
            } else {
                node.offset
            })
        };
        // A join spans at most 128 members with one canonical edge per
        // directed pair, so gain and split loss each fit in u128.
        let mut gain = 0u128;
        while k != END {
            let e = self.edges.get(k)?;
            let u = index(e.caller);
            let end = position(u)?.saturating_add(u64::from(*self.sizes.get(u)?));
            gain = gain.saturating_add(reward(end, position(index(e.callee))?, e.weight));
            k = self.links.get(k)?.cross;
        }
        Some(gain)
    }

    // Only internal edges straddling the cut can lose reward. Look them up
    // directly rather than rescanning a potentially unbounded hub fan-in.
    fn split_loss(&self, a: usize, rank: usize, inserted: u64) -> Option<u128> {
        let mut loss = 0u128;
        let mut u = self.chains.get(a)?.head;
        while u != END {
            let from = self.nodes.get(u)?.offset.saturating_add(u64::from(*self.sizes.get(u)?));
            let left = self.nodes.get(u)?.rank < rank;
            let mut v = self.chains.get(a)?.head;
            while v != END {
                if left != (self.nodes.get(v)?.rank < rank) {
                    let edge = self.edges.binary_search_by_key(&(u, v), |e| (index(e.caller), index(e.callee)));
                    if let Ok(k) = edge {
                        let weight = self.edges.get(k)?.weight;
                        let to = self.nodes.get(v)?.offset;
                        let (new_from, new_to) = if left {
                            (from, to.saturating_add(inserted))
                        } else {
                            (from.saturating_add(inserted), to)
                        };
                        let after = reward(new_from, new_to, weight);
                        loss = loss.saturating_add(reward(from, to, weight).saturating_sub(after));
                    }
                }
                v = self.nodes.get(v)?.next;
            }
            u = self.nodes.get(u)?.next;
        }
        Some(loss)
    }

    fn best_join(&self, a: usize, b: usize, first: usize) -> Option<(u128, Orientation)> {
        let mut gain = self.crossing(b, self.chains.get(a)?.len, self.chains.get(a)?.bytes, first)?;
        let mut how = Orientation::Forward;
        let reverse = self.crossing(a, self.chains.get(b)?.len, self.chains.get(b)?.bytes, first)?;
        if reverse > gain {
            gain = reverse;
            how = Orientation::Reverse;
        }
        for (outer, inner) in [(a, b), (b, a)] {
            let chain = self.chains.get(outer)?;
            if chain.len > SPLIT_LIMIT {
                continue;
            }
            let mut right = self.nodes.get(chain.head)?.next;
            while right != END {
                let node = self.nodes.get(right)?;
                let cross = self.crossing(inner, node.rank, node.offset, first)?;
                if cross > gain {
                    let loss = self.split_loss(outer, node.rank, self.chains.get(inner)?.bytes)?;
                    let net = cross.saturating_sub(loss);
                    if net > gain {
                        gain = net;
                        how = if outer == a { Orientation::SplitA(node.rank) } else { Orientation::SplitB(node.rank) };
                    }
                }
                right = node.next;
            }
        }
        Some((gain, how))
    }

    // Splice two disjoint lists without copying any member. Retire exactly
    // one root, then refresh ownership and offsets over the bounded result.
    fn join(&mut self, a: usize, b: usize, how: Orientation) -> Option<()> {
        let (outer, inner, rank) = match how {
            Orientation::Forward => (a, b, self.chains.get(a)?.len),
            Orientation::Reverse => (b, a, self.chains.get(b)?.len),
            Orientation::SplitA(r) => (a, b, r),
            Orientation::SplitB(r) => (b, a, r),
        };
        let x = *self.chains.get(outer)?;
        let y = *self.chains.get(inner)?;
        let mut left = x.head;
        for _ in 1..rank {
            left = self.nodes.get(left)?.next;
        }
        let mut tail = y.head;
        while self.nodes.get(tail)?.next != END {
            tail = self.nodes.get(tail)?.next;
        }
        let suffix = self.nodes.get(left)?.next;
        self.nodes.get_mut(tail)?.next = suffix;
        self.nodes.get_mut(left)?.next = y.head;
        let root = a.min(b);
        self.chains.get_mut(a.max(b))?.len = 0;
        // Candidate selection proved both sums fit the chain limits.
        let merged_len = x.len.checked_add(y.len)?;
        *self.chains.get_mut(root)? = Chain {
            head: x.head,
            len: merged_len,
            bytes: x.bytes.checked_add(y.bytes)?,
            weight: x.weight.checked_add(y.weight)?,
        };
        let mut offset = 0u64;
        let mut i = x.head;
        for rank in 0..merged_len {
            let node = self.nodes.get_mut(i)?;
            node.owner = root;
            node.rank = rank;
            node.offset = offset;
            offset = offset.saturating_add(u64::from(*self.sizes.get(i)?));
            i = node.next;
        }
        (i == END).then_some(())
    }

    fn layout(
        &mut self,
        profile: bool,
        page_cap: u64,
        heads: &mut [usize],
        touched: &mut CapVec<usize>,
        hot: &mut CapVec<usize>,
        order: &mut CapVec<u32>,
    ) -> Option<()> using alloc: Alloc<'_> {
        for (k, e) in self.edges.iter().enumerate() {
            let u = index(e.caller);
            let v = index(e.callee);
            *self.links.get_mut(k)? = Links {
                outgoing: self.nodes.get(u)?.incident,
                incoming: self.nodes.get(v)?.incident,
                cross: END,
            };
            self.nodes.get_mut(u)?.incident = k;
            self.nodes.get_mut(v)?.incident = k;
            if !profile {
                for i in [u, v] {
                    let chain = self.chains.get_mut(i)?;
                    chain.weight = chain.weight.checked_add(u128::from(e.weight))?;
                }
            }
        }
        for (i, chain) in self.chains.iter().enumerate() {
            if chain.weight > 0 {
                hot.push(i);
            }
        }
        hot.sort_unstable_by(|&a, &b| density(self.chains, a, b));
        for &i in hot.iter() {
            let a = self.nodes.get(i)?.owner;
            let x = *self.chains.get(a)?;
            if x.len >= MAX_CHAIN_LEN || x.bytes > page_cap {
                continue;
            }
            self.neighbors(a, heads, touched)?;
            let mut best = (0u128, END, Orientation::Forward);
            for &b in touched.iter() {
                let head = heads.get_mut(b)?;
                let first = *head;
                *head = END;
                let y = self.chains.get(b)?;
                if y.bytes > page_cap.strict_sub(x.bytes) || y.len > MAX_CHAIN_LEN.strict_sub(x.len) {
                    continue;
                }
                let (gain, how) = self.best_join(a, b, first)?;
                if gain > best.0 || (gain == best.0 && (b, how) < (best.1, best.2)) {
                    best = (gain, b, how);
                }
            }
            if best.0 > 0 {
                self.join(a, best.1, best.2)?;
            }
        }
        hot.retain_mut(|i| self.chains.get(*i).is_some_and(|chain| chain.len != 0));
        hot.sort_unstable_by(|&a, &b| density(self.chains, a, b));
        for &root in hot.iter() {
            let chain = self.chains.get(root)?;
            let mut i = chain.head;
            for _ in 0..chain.len {
                let node = self.nodes.get(i)?;
                if order.len() >= self.sizes.len() {
                    return None;
                }
                let Ok(id) = u32::try_from(i) else { return None };
                order.push(id);
                i = node.next;
            }
            if i != END {
                return None;
            }
        }
        for (i, chain) in self.chains.iter().enumerate() {
            if chain.weight == 0 {
                if order.len() >= self.sizes.len() {
                    return None;
                }
                let Ok(id) = u32::try_from(i) else { return None };
                order.push(id);
            }
        }
        (order.len() == self.sizes.len()).then_some(())
    }
}

/// Return original indices in physical code order. Missing counts are zero.
/// Returns an empty order if the function count exceeds u32 or allocation fails.
/// Duplicate edge counts saturate at u64::MAX.
/// With no profile, weighted in-degree plus out-degree estimates frequency.
/// Isolated unprofiled functions retain their original relative order.
///
/// Each hot function gets one turn in initial density order. At most 128
/// such turns can visit any one member's incidence list, since chains only
/// grow. Each split probes constant-many pairs in the sorted simple graph.
/// Thus clustering costs O(E log V) plus O(V log V) for density ordering,
/// with O(V + E) space. Cold functions never enter a merge.
pub fn order_functions(sizes: &[u32], hotness: &[u64], edges: &[CallEdge]) -> CapVec<u32> using alloc: Alloc<'_> {
    order_functions_with_cap(sizes, hotness, edges, MAX_CHAIN_BYTES)
}

/// Order functions as in [`order_functions`], limiting merges to the target
/// page size clamped to 4096 through [`MAX_CHAIN_BYTES`] bytes.
pub fn order_functions_with_cap(
    sizes: &[u32],
    hotness: &[u64],
    edges: &[CallEdge],
    page: u64,
) -> CapVec<u32> using alloc: Alloc<'_> {
    let page_cap = page.clamp(4096, MAX_CHAIN_BYTES);
    let n = sizes.len();
    let Ok(count) = u32::try_from(n) else { return CapVec::new() };
    let Ok(mut order) = CapVec::try_with_capacity(n) else { return CapVec::new() };
    if n < 2 {
        if n == 1 {
            order.push(0);
        }
        return order;
    }
    let mut calls = CapVec::new();
    if !canonical(n, edges, &mut calls) {
        calls.free();
        order.free();
        return CapVec::new();
    }
    let profile = hotness.iter().take(n).any(|&w| w != 0);
    if !profile && calls.is_empty() {
        for id in 0..count {
            order.push(id);
        }
        calls.free();
        return order;
    }
    let mut nodes = CapVec::new();
    let mut chains = CapVec::new();
    let mut links = CapVec::new();
    let mut hot = CapVec::new();
    let mut heads = CapVec::new();
    let mut touched = CapVec::new();
    // Reserve all scratch before clustering. Each representative appears
    // at most once in hot. Each distinct neighbor needs a crossing edge.
    let complete = if nodes.try_reserve_exact(n).is_err()
        || chains.try_reserve_exact(n).is_err()
        || links.try_resize(calls.len(), Links { outgoing: END, incoming: END, cross: END }).is_err()
        || hot.try_reserve_exact(n).is_err()
        || heads.try_resize(n, END).is_err()
        || touched.try_reserve_exact(n.min(calls.len())).is_err()
    {
        false
    } else {
        for (i, &bytes) in sizes.iter().enumerate() {
            nodes.push(Node { owner: i, next: END, offset: 0, rank: 0, incident: END });
            chains.push(Chain {
                head: i,
                len: 1,
                bytes: u64::from(bytes),
                weight: u128::from(hotness.get(i).copied().unwrap_or(0)),
            });
        }
        let mut graph = Graph { sizes, edges: &calls, nodes: &mut nodes, chains: &mut chains, links: &mut links };
        graph.layout(profile, page_cap, &mut heads, &mut touched, &mut hot, &mut order).is_some()
    };
    touched.free();
    heads.free();
    links.free();
    calls.free();
    hot.free();
    chains.free();
    nodes.free();
    if complete {
        order
    } else {
        order.free();
        CapVec::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn edge(caller: u32, callee: u32, weight: u64) -> CallEdge {
        CallEdge { caller, callee, weight }
    }

    fn permutation(order: &[u32], n: usize) using alloc: Alloc<'_> {
        assert_eq!(order.len(), n);
        let mut sorted = CapVec::from_slice(order);
        sorted.sort_unstable();
        for (i, &id) in sorted.iter().enumerate() {
            assert_eq!(index(id), i);
        }
        sorted.free();
    }

    #[test]
    fn locality_rewards_adjacency_direction_and_page_reach() {
        let score = |dist, forward| exttsp_edge_score(dist, forward, u64::MAX);
        assert!(score(0, true) > 2 * score(1, true));
        assert!(score(63, true) > score(64, true));
        assert!(score(BACKWARD_DIST, true) > score(BACKWARD_DIST, false));
        assert!(score(FORWARD_DIST, true) > score(PAGE_DIST - 1, true));
        assert_eq!(score(PAGE_DIST - 1, false), u128::from(u64::MAX));
        assert_eq!(score(PAGE_DIST, true), 0);
        assert_eq!(score(u64::MAX, false), 0);
    }

    #[test]
    fn score_uses_caller_end_and_callee_entry_in_both_directions() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            // Physical ranges are 2: 0..32, 0: 32..32, 3: 32..96, 1: 96..112.
            let sizes = [0, 16, 32, 64];
            let order = [2, 0, 3, 1];
            let calls = [
                edge(2, 1, 3), edge(1, 2, 5), edge(2, 1, 4),
                edge(2, 0, 1), edge(0, 3, u64::MAX), edge(0, 3, 1),
                edge(0, 0, 8), edge(0, 4, 9),
            ];
            let expected = exttsp_edge_score(64, true, 7)
                + exttsp_edge_score(112, false, 5)
                + exttsp_edge_score(0, true, 1)
                + exttsp_edge_score(0, true, u64::MAX);
            assert_eq!(exttsp_score(&sizes, &order, &calls), expected);
        }
    }

    #[test]
    fn scoring_rejects_invalid_orders_and_preserves_wide_offsets() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let sizes = [u32::MAX, 1, 64, 64];
            let calls = [edge(2, 3, 7)];
            assert_eq!(exttsp_score(&sizes, &[0, 1, 2, 3], &calls), exttsp_edge_score(0, true, 7));
            // Exactly 4 GiB between caller end and callee entry.
            assert_eq!(exttsp_score(&sizes, &[2, 0, 1, 3], &calls), 0);
            assert_eq!(exttsp_score(&sizes, &[2, 3, 0], &calls), 0);
            assert_eq!(exttsp_score(&sizes, &[2, 3, 0, 1, 0], &calls), 0);
            assert_eq!(exttsp_score(&sizes, &[2, 3, 0, 0], &calls), 0);
            assert_eq!(exttsp_score(&sizes, &[2, 3, 0, u32::MAX], &calls), 0);
        }
    }

    #[test]
    fn only_in_range_profile_counts_override_static_calls() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let single = order_functions(&[0], &[u64::MAX], &[]);
            assert_eq!(single.as_slice(), &[0]);
            single.free();
            let calls = [edge(2, 0, 1)];
            let short = order_functions(&[64; 3], &[0, 9], &calls);
            assert_eq!(short.as_slice(), &[1, 0, 2]);
            short.free();
            let extra = order_functions(&[64; 3], &[0, 0, 0, 9], &calls);
            assert_eq!(extra.as_slice(), &[2, 0, 1]);
            extra.free();
        }
    }

    #[test]
    fn identity_dense_disconnected_and_extreme_inputs() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let invalid = [edge(0, 0, 7), edge(0, 1, 0), edge(99, 2, 3), edge(1, u32::MAX, 1)];
            for n in 0..=5 {
                let order = order_functions(&[0; 5][..n], &[], &invalid);
                permutation(&order, n);
                assert_eq!(order.as_slice(), &[0, 1, 2, 3, 4][..n]);
                order.free();
            }
            let mut dense = CapVec::from_slice(&invalid);
            for u in 0..12 {
                for v in 0..12 {
                    dense.push(edge(u, v, u64::MAX));
                    dense.push(edge(u, v, 1));
                }
            }
            for sizes in [[0; 14], [u32::MAX; 14], [64; 14]] {
                let order = order_functions(&sizes, &[], &dense);
                permutation(&order, sizes.len());
                assert_eq!(&order[12..], &[12, 13]);
                order.free();
            }
            dense.free();
            let order = order_functions(&[0, 32, 0, 32], &[1, 2, 1, 3], &[]);
            assert_eq!(order.as_slice(), &[0, 2, 3, 1]);
            order.free();
        }
    }

    #[test]
    fn static_and_profiled_paths_improve_score_and_pack_hot_code() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            // A parser loop and a second independent call path interleaved
            // with large, cold bodies. Only the profile marks node 7 cold
            // when the rare error path is present.
            let cold = 1024 * 1024;
            let sizes = [256, cold, 512, cold, 128, cold, 256, cold, 256];
            let naive = [0, 1, 2, 3, 4, 5, 6, 7, 8];
            let calls = [edge(0, 2, 90), edge(2, 4, 80), edge(4, 2, 15), edge(6, 8, 40), edge(2, 7, 1)];
            for profiled in [false, true] {
                let profile = [100, 0, 90, 0, 80, 0, 40, 0, 40];
                let counts = if profiled { &profile[..] } else { &[] };
                let edges = if profiled { &calls[..] } else { &calls[..4] };
                let order = order_functions(&sizes, counts, edges);
                permutation(&order, sizes.len());
                assert_eq!(&order[5..], &[1, 3, 5, 7]);
                let bytes: u64 = order[..5].iter().map(|&id| u64::from(sizes[index(id)])).sum();
                assert!(bytes < 2 * 1024 * 1024);
                assert!(order.windows(3).any(|w| w == [0, 2, 4]));
                assert!(order.windows(2).any(|w| w == [6, 8]));
                assert!(exttsp_score(&sizes, &order, edges) > exttsp_score(&sizes, &naive, edges));
                order.free();
            }
        }
    }

    #[test]
    fn duplicate_counts_and_ties_are_independent_of_input_order() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let sizes = [64; 6];
            let mut raw = [
                edge(2, 3, 4), edge(0, 2, 2), edge(0, 1, 5), edge(0, 2, 3),
                edge(1, 3, 4), edge(1, 1, 90), edge(4, 77, 9), edge(5, 4, 0),
            ];
            let unique = [edge(0, 1, 5), edge(0, 2, 5), edge(1, 3, 4), edge(2, 3, 4)];
            for weights in [[0; 6], [9, 8, 8, 7, 0, 0]] {
                let expected = order_functions(&sizes, &weights, &unique);
                let score = exttsp_score(&sizes, &expected, &unique);
                for _ in 0..2 {
                    for _ in 0..raw.len() {
                        raw.rotate_left(1);
                        let order = order_functions(&sizes, &weights, &raw);
                        assert_eq!(order.as_slice(), expected.as_slice());
                        assert_eq!(exttsp_score(&sizes, &order, &raw), score);
                        order.free();
                    }
                    raw.reverse();
                }
                expected.free();
            }
        }
    }

    #[test]
    fn distinct_maximum_calls_keep_the_hub_denser_than_its_leaves() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            // Oversized singletons isolate density ordering from merging.
            let calls = [edge(0, 2, u64::MAX), edge(0, 2, 1), edge(2, 1, u64::MAX)];
            let order = order_functions(&[u32::MAX; 4], &[], &calls);
            assert_eq!(order.as_slice(), &[2, 0, 1, 3]);
            order.free();
        }
    }

    #[test]
    fn density_compares_overflowing_products_without_losing_remainders() {
        let bytes = u64::from(u32::MAX);
        let weight = (1u128 << 96) + (1u128 << 65);
        let x = Chain { head: 0, len: 1, bytes, weight };
        let y = Chain { head: 1, weight: weight + 1, ..x };
        let z = Chain { head: 2, weight: 1, ..x };
        let chains = [x, y, z];
        assert_eq!(density(&chains, 0, 1), Ordering::Greater);
        assert_eq!(density(&chains, 1, 2), Ordering::Less);
        assert_eq!(density(&chains, 2, 1), Ordering::Greater);
    }

    #[test]
    fn empty_singleton_and_zero_byte_cycle_ignore_invalid_calls() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let calls = [
                edge(0, 1, u64::MAX), edge(1, 2, u64::MAX), edge(2, 0, u64::MAX),
                edge(0, 0, u64::MAX), edge(u32::MAX, 0, 1), edge(2, 3, 0),
            ];
            let inputs: [&[u32]; 2] = [&[], &[0]];
            for sizes in inputs {
                let order = order_functions(sizes, &[u64::MAX; 2], &calls);
                permutation(&order, sizes.len());
                assert_eq!(exttsp_score(sizes, &order, &calls), 0);
                order.free();
            }
            let order = order_functions(&[0; 4], &[], &calls);
            permutation(&order, 4);
            assert_eq!(order.last(), Some(&3));
            assert_eq!(exttsp_score(&[0; 4], &order, &calls), 3 * exttsp_edge_score(0, true, u64::MAX));
            order.free();
        }
    }

    #[test]
    fn cap_reverse_and_split_account_for_lost_adjacency() -> Result<(), core::num::TryFromIntError> {
        let half = u32::try_from(MAX_CHAIN_BYTES / 2)?;
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            // A colder caller moves first only if the target page can fit both.
            for (page, size, expected) in [
                (0, 2048, [1, 0]),
                (0, 4096, [0, 1]),
                (4096, 4096, [0, 1]),
                (8192, 4096, [1, 0]),
                (u64::MAX, 8192, [1, 0]),
                (u64::MAX, 8193, [0, 1]),
            ] {
                let order = order_functions_with_cap(&[size; 2], &[2, 1], &[edge(1, 0, 1)], page);
                assert_eq!(order.as_slice(), &expected);
                order.free();
            }
            for extra in [0, 1] {
                let sizes = [half, half, half + extra];
                let order = order_functions(&sizes, &[100, 40, 1], &[edge(2, 0, 10)]);
                // At the cap the colder caller moves in front of its callee.
                // A single byte more leaves all three in density order.
                let expected = if extra == 0 { [2, 0, 1] } else { [0, 1, 2] };
                assert_eq!(order.as_slice(), &expected);
                order.free();
            }
            let sizes = [64; 3];
            for direct in [10, 100] {
                let edges = [edge(0, 2, direct), edge(0, 1, 9), edge(1, 2, 9)];
                let order = order_functions(&sizes, &[3, 2, 1], &edges);
                // First merge is [0, 2]. Inserting 1 must beat both end joins.
                if direct == 10 {
                    assert_eq!(order.as_slice(), &[0, 1, 2]);
                    for end_join in [[0, 2, 1], [1, 0, 2]] {
                        assert!(exttsp_score(&sizes, &order, &edges) > exttsp_score(&sizes, &end_join, &edges));
                    }
                } else {
                    assert!(order.windows(2).any(|w| w == [0, 2]));
                }
                order.free();
            }
        }
        Ok(())
    }
}
