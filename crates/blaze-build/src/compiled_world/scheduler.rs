//! The caller drives time and execution. Each completion visits only its outgoing edges.

use alloc::vec::Vec;
use core::alloc::Allocator;
use core::cmp::Reverse;
use core::fmt;

use blaze_own::cap::{Heap4, Vec as CapVec};
use blaze_own::{CachePadded, Erased};

use super::NodeId;
use crate::u32_to_usize;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PriorityMode {
    Lpt,
    CriticalPathLpt,
}

/// Reachable work always outranks ready cold work. Cold work can
/// still use idle workers when all reachable work is blocked or in flight.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ScheduleMode<'a> {
    All,
    ReachableFirst { roots: &'a [NodeId] },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SchedulerError {
    UnknownNode(NodeId),
    NodeLimit,
    NotInFlight(NodeId),
    CriticalPathOverflow(NodeId),
    CycleDetected,
}

impl fmt::Display for SchedulerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnknownNode(id) => write!(f, "unknown DAG node {}", id.0),
            Self::NodeLimit => f.write_str("DAG count exceeds u32"),
            Self::NotInFlight(id) => write!(f, "DAG node {} is not in flight", id.0),
            Self::CriticalPathOverflow(id) => {
                write!(f, "critical path at node {} exceeds u64 nanoseconds", id.0)
            }
            Self::CycleDetected => f.write_str("dependency graph contains a cycle"),
        }
    }
}

impl core::error::Error for SchedulerError {}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct WakeReport {
    pub newly_ready: usize,
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum State {
    Pending,
    InFlight,
    Complete,
}

struct CriticalPath {
    weight_ns: u64,
    staged: u64,
    rank: u32,
}

struct Node {
    priority: u64,
    // One-based head of the outgoing edges appended after construction.
    head: usize,
    remaining: usize,
    // Valid while pending with no remaining prerequisites.
    heap_index: u32,
    state: State,
    reachable: bool,
}

impl Node {
    fn new(weight_ns: u64) -> Self {
        Self {
            priority: weight_ns,
            head: 0,
            remaining: 0,
            heap_index: 0,
            state: State::Pending,
            reachable: false,
        }
    }
}

fn edge_range(offsets: &[usize], id: NodeId) -> Result<core::ops::Range<usize>, SchedulerError> {
    let Some(&[start, end, ..]) = offsets.get(u32_to_usize(id.0)..) else {
        return Err(SchedulerError::UnknownNode(id));
    };
    Ok(start..end)
}

pub struct DagBuilder<A: Allocator + Copy> {
    alloc: A,
    nodes: CapVec<Node>,
    edges: CapVec<(NodeId, NodeId)>,
    limit_exceeded: bool,
}

impl<A: Allocator + Copy> Drop for DagBuilder<A> {
    fn drop(&mut self) {
        let erased = Erased::new(self.alloc);
        with alloc = erased.handle() {
            self.nodes.clear_and_free();
            self.edges.clear_and_free();
        }
    }
}

impl<A: Allocator + Copy> DagBuilder<A> {
    pub fn new_in(alloc: A) -> Self {
        Self { alloc, nodes: CapVec::new(), edges: CapVec::new(), limit_exceeded: false }
    }

    /// Exhaustion returns a reserved invalid ID and causes construction to fail with NodeLimit.
    pub fn add_node(&mut self, weight_ns: u64) -> NodeId {
        let index = u32::try_from(self.nodes.len()).unwrap_or(u32::MAX);
        if index == u32::MAX {
            self.limit_exceeded = true;
            return NodeId(index);
        }
        let id = NodeId(index);
        let erased = Erased::new(self.alloc);
        with alloc = erased.handle() { self.nodes.push(Node::new(weight_ns)); }
        id
    }

    /// Both endpoints must already exist. Parallel edges are counted independently.
    pub fn add_edge(&mut self, from: NodeId, to: NodeId) -> Result<(), SchedulerError> {
        if self.limit_exceeded {
            return Err(SchedulerError::NodeLimit);
        }
        if u32_to_usize(from.0) >= self.nodes.len() {
            return Err(SchedulerError::UnknownNode(from));
        }
        let child = self.nodes.get_mut(u32_to_usize(to.0)).ok_or(SchedulerError::UnknownNode(to))?;
        let erased = Erased::new(self.alloc);
        with alloc = erased.handle() { self.edges.push((from, to)); }
        child.remaining += 1;
        Ok(())
    }

    pub fn build_scheduler(
        self,
        mode: PriorityMode,
    ) -> Result<KahnLptScheduler<A>, SchedulerError> {
        self.build_scheduler_with_mode(mode, ScheduleMode::All)
    }

    pub fn build_scheduler_with_mode(
        mut self,
        priority: PriorityMode,
        schedule: ScheduleMode<'_>,
    ) -> Result<KahnLptScheduler<A>, SchedulerError> {
        if self.limit_exceeded {
            return Err(SchedulerError::NodeLimit);
        }
        let erased = Erased::new(self.alloc);
        let alloc = erased.handle();
        let all = matches!(schedule, ScheduleMode::All);
        // Install the owner before the first fallible step so every exit frees
        // the partially initialized columns. The builder retains only the edges.
        let mut scheduler = KahnLptScheduler {
            alloc: self.alloc,
            all,
            priority,
            paths: CapVec::new(),
            extra: CapVec::new(),
            nodes: core::mem::replace(&mut self.nodes, CapVec::new()),
            offsets: CapVec::new(),
            targets: CapVec::new(),
            starts: CapVec::new(),
            prerequisites: CapVec::new(),
            work: CapVec::new(),
            dispatch: CachePadded::new(Dispatch {
                ready: CapVec::new(),
                reachable_remaining: 0,
                completed: 0,
                in_flight: 0,
            }),
        };
        let KahnLptScheduler {
            nodes, paths, starts, prerequisites, offsets, targets, dispatch, work, ..
        } = &mut scheduler;
        let n = nodes.len();
        let edges = &self.edges;
        if priority == PriorityMode::CriticalPathLpt {
            with alloc = alloc {
                paths.extend_from_iter(nodes.iter().map(|node| CriticalPath {
                    weight_ns: node.priority, staged: 0, rank: 0,
                }));
            }
        }
        if let ScheduleMode::ReachableFirst { roots } = schedule {
            for &root in roots {
                let node = nodes.get_mut(u32_to_usize(root.0)).ok_or(SchedulerError::UnknownNode(root))?;
                node.reachable = true;
            }
            with alloc = alloc { work.reserve(n); }
        }
        // Both demand promotion and critical-path increases walk backwards.
        if !all || priority == PriorityMode::CriticalPathLpt {
            with alloc = alloc {
                starts.reserve(n + 1);
                let mut end = 0;
                for node in nodes.iter() {
                    end += node.remaining;
                    starts.push(end);
                }
                starts.push(end);
                prerequisites.resize(edges.len(), NodeId(0));
            }
            for &(from, to) in edges.iter() {
                let cursor = starts.get_mut(u32_to_usize(to.0)).ok_or(SchedulerError::UnknownNode(to))?;
                *cursor = cursor.checked_sub(1).ok_or(SchedulerError::UnknownNode(to))?;
                *prerequisites.get_mut(*cursor).ok_or(SchedulerError::UnknownNode(to))? = from;
            }
        }
        with alloc = alloc { offsets.resize(n + 1, 0usize); }
        for &(from, _) in edges.iter() {
            *offsets.get_mut(u32_to_usize(from.0)).ok_or(SchedulerError::UnknownNode(from))? += 1;
        }
        // Inclusive ends become CSR starts as each adjacency list fills backwards.
        let mut end = 0;
        for count in offsets.iter_mut() {
            end += *count;
            *count = end;
        }
        with alloc = alloc { targets.resize(edges.len(), NodeId(0)); }
        for &(from, to) in edges.iter() {
            let cursor = offsets.get_mut(u32_to_usize(from.0)).ok_or(SchedulerError::UnknownNode(from))?;
            *cursor = cursor.checked_sub(1).ok_or(SchedulerError::UnknownNode(from))?;
            *targets.get_mut(*cursor).ok_or(SchedulerError::UnknownNode(from))? = to;
        }
        drop(self);

        // Validate the entire DAG before releasing any work, including disconnected roots.
        // Reuse the topological queue's initial prefix as the runtime ready heap.
        let ready = &mut dispatch.ready;
        with alloc = alloc { ready.reserve_exact(n); }
        for (root, node) in nodes.iter_mut().enumerate() {
            if node.remaining == 0 {
                node.heap_index = u32::try_from(ready.len()).map_err(|_| SchedulerError::NodeLimit)?;
                let id = NodeId(u32::try_from(root).map_err(|_| SchedulerError::NodeLimit)?);
                with alloc = alloc { ready.push(id); }
            }
        }
        let roots = ready.len();
        let mut next = 0;
        while let Some(&id) = ready.get(next) {
            let children = targets.get(edge_range(offsets, id)?).ok_or(SchedulerError::UnknownNode(id))?;
            for &to in children {
                let child = nodes.get_mut(u32_to_usize(to.0)).ok_or(SchedulerError::UnknownNode(to))?;
                child.remaining = child.remaining.checked_sub(1).ok_or(SchedulerError::UnknownNode(to))?;
                if child.remaining == 0 {
                    with alloc = alloc { ready.push(to); }
                }
            }
            next += 1;
        }
        if next != n {
            return Err(SchedulerError::CycleDetected);
        }

        // Reverse topological order finalizes both bottom levels and the
        // prerequisite closure in one pass, even for overlapping roots.
        let mut reachable_remaining = 0;
        for (rank, &id) in ready.iter().enumerate().rev() {
            let i = u32_to_usize(id.0);
            let mut longest = 0;
            let mut reachable = all || nodes.get(i).ok_or(SchedulerError::UnknownNode(id))?.reachable;
            let children = targets.get(edge_range(offsets, id)?).ok_or(SchedulerError::UnknownNode(id))?;
            for &to in children {
                let child = nodes.get_mut(u32_to_usize(to.0)).ok_or(SchedulerError::UnknownNode(to))?;
                child.remaining += 1;
                longest = longest.max(child.priority);
                reachable |= child.reachable;
            }
            let node = nodes.get_mut(i).ok_or(SchedulerError::UnknownNode(id))?;
            node.reachable = reachable;
            if reachable {
                reachable_remaining += 1;
            }
            if priority == PriorityMode::CriticalPathLpt {
                paths.get_mut(i).ok_or(SchedulerError::UnknownNode(id))?.rank =
                    u32::try_from(rank).map_err(|_| SchedulerError::NodeLimit)?;
                node.priority = node
                    .priority
                    .checked_add(longest)
                    .ok_or(SchedulerError::CriticalPathOverflow(id))?;
            }
        }
        ready.truncate(roots);
        dispatch.reachable_remaining = reachable_remaining;
        let mut parent = roots / 2;
        while parent > 0 {
            parent -= 1;
            scheduler.sift_down(parent).ok_or(SchedulerError::NodeLimit)?;
        }
        Ok(scheduler)
    }
}

/// The ready heap stores IDs. Monotone priority increases only need a sift up.
/// The initial outgoing CSR stays in place as new edges are appended.
pub struct KahnLptScheduler<A: Allocator + Copy> {
    alloc: A,
    all: bool,
    priority: PriorityMode,
    paths: CapVec<CriticalPath>,
    extra: CapVec<(NodeId, usize)>,
    nodes: CapVec<Node>,
    offsets: CapVec<usize>,
    targets: CapVec<NodeId>,
    starts: CapVec<usize>,
    prerequisites: CapVec<NodeId>,
    work: CapVec<NodeId>,
    dispatch: CachePadded<Dispatch>,
}

// One owner polls and completes work. Keep its heap header and counts together,
// isolated from adjacent schedulers without widening the per-node arrays.
struct Dispatch {
    ready: CapVec<NodeId>,
    reachable_remaining: u32,
    completed: usize,
    in_flight: usize,
}

impl<A: Allocator + Copy> Drop for KahnLptScheduler<A> {
    fn drop(&mut self) {
        let erased = Erased::new(self.alloc);
        with alloc = erased.handle() {
            self.paths.clear_and_free();
            self.extra.clear_and_free();
            self.nodes.clear_and_free();
            self.offsets.clear_and_free();
            self.targets.clear_and_free();
            self.starts.clear_and_free();
            self.prerequisites.clear_and_free();
            self.work.clear_and_free();
            self.dispatch.ready.clear_and_free();
        }
    }
}

impl<A: Allocator + Copy> KahnLptScheduler<A> {
    /// Append a sink. Repeated prerequisites count once, completed ones are satisfied.
    /// All dependencies must already exist, so admission cannot introduce a cycle.
    /// Validation and path arithmetic finish before any graph or heap change.
    pub fn add_node_with_deps(
        &mut self,
        weight_ns: u64,
        deps: &[NodeId],
        reachable: bool,
    ) -> Result<NodeId, SchedulerError> {
        if self.nodes.len() >= u32_to_usize(u32::MAX) {
            return Err(SchedulerError::NodeLimit);
        }
        for &dep in deps {
            if u32_to_usize(dep.0) >= self.nodes.len() {
                return Err(SchedulerError::UnknownNode(dep));
            }
        }
        let id = NodeId(u32::try_from(self.nodes.len()).map_err(|_| SchedulerError::NodeLimit)?);
        let erased = Erased::new(self.alloc);
        if self.priority == PriorityMode::CriticalPathLpt {
            if weight_ns != 0 {
                self.raise_priorities(deps, weight_ns)?;
            }
            with alloc = erased.handle() { self.paths.push(CriticalPath { weight_ns, staged: 0, rank: id.0 }); }
        }
        let mut node = Node::new(weight_ns);
        for &dep in deps {
            let parent = self.nodes.get_mut(u32_to_usize(dep.0)).ok_or(SchedulerError::UnknownNode(dep))?;
            // This sink is the most recent target on every list it has joined.
            if parent.state == State::Complete
                || (parent.head != 0 && self.extra.get(parent.head - 1).ok_or(SchedulerError::UnknownNode(dep))?.0 == id)
            {
                continue;
            }
            with alloc = erased.handle() { self.extra.push((id, parent.head)); }
            parent.head = self.extra.len();
            node.remaining += 1;
            if !self.starts.is_empty() {
                with alloc = erased.handle() { self.prerequisites.push(dep); }
            }
        }
        if !self.starts.is_empty() {
            with alloc = erased.handle() { self.starts.push(self.prerequisites.len()); }
        }
        with alloc = erased.handle() { self.offsets.push(self.targets.len()); }
        node.reachable = self.all || reachable;
        if node.reachable {
            self.dispatch.reachable_remaining += 1;
        }
        let ready = node.remaining == 0;
        with alloc = erased.handle() { self.nodes.push(node); }
        if ready {
            self.wake(id)?;
        } else if !self.all && reachable {
            with alloc = erased.handle() { self.work.push(id); }
            self.promote_ancestors()?;
        }
        Ok(id)
    }

    // Process changed nodes in reverse topological order. All contributing children
    // precede their parent, so even a diamond queues each increased node just once.
    // Zero is a free scratch sentinel because every staged priority strictly grows.
    fn raise_priorities(&mut self, deps: &[NodeId], weight_ns: u64) -> Result<(), SchedulerError> {
        let erased = Erased::new(self.alloc);
        let mut queue = crate::guarded::guard(Heap4::new(), erased.handle());
        let mut parents = deps;
        let mut tail = weight_ns;
        loop {
            for &id in parents {
                let node = self.nodes.get(u32_to_usize(id.0)).ok_or(SchedulerError::UnknownNode(id))?;
                if node.state == State::Complete {
                    continue;
                }
                let path = self.paths.get_mut(u32_to_usize(id.0)).ok_or(SchedulerError::UnknownNode(id))?;
                let Some(candidate) = path.weight_ns.checked_add(tail) else {
                    while let Some(touched) = self.work.pop() {
                        self.paths.get_mut(u32_to_usize(touched.0))
                            .ok_or(SchedulerError::UnknownNode(touched))?.staged = 0;
                    }
                    return Err(SchedulerError::CriticalPathOverflow(id));
                };
                if candidate > node.priority && candidate > path.staged {
                    if path.staged == 0 {
                        with alloc = erased.handle() {
                            queue.0.push(Reverse((path.rank, id)));
                            self.work.push(id);
                        }
                    }
                    path.staged = candidate;
                }
            }
            let Some(Reverse((_, id))) = queue.0.pop() else { break };
            let i = u32_to_usize(id.0);
            tail = self.paths.get(i).ok_or(SchedulerError::UnknownNode(id))?.staged;
            parents = if self.nodes.get(i).ok_or(SchedulerError::UnknownNode(id))?.remaining == 0 {
                &[]
            } else {
                self.prerequisites.get(edge_range(&self.starts, id)?)
                    .ok_or(SchedulerError::UnknownNode(id))?
            };
        }
        while let Some(id) = self.work.pop() {
            let node = self.nodes.get_mut(u32_to_usize(id.0)).ok_or(SchedulerError::UnknownNode(id))?;
            node.priority = core::mem::take(
                &mut self.paths.get_mut(u32_to_usize(id.0)).ok_or(SchedulerError::UnknownNode(id))?.staged,
            );
            if node.state == State::Pending && node.remaining == 0 {
                let index = u32_to_usize(node.heap_index);
                self.sift_up(index).ok_or(SchedulerError::NodeLimit)?;
            }
        }
        Ok(())
    }

    /// Membership persists after completion. Unknown IDs are outside the closure.
    pub fn is_reachable(&self, node: NodeId) -> bool {
        match self.nodes.get(u32_to_usize(node.0)) {
            Some(entry) => entry.reachable,
            None => false,
        }
    }

    /// Includes reachable work already in flight.
    pub fn reachable_remaining(&self) -> u32 {
        self.dispatch.reachable_remaining
    }

    fn promote(&mut self, id: NodeId) -> Result<(), SchedulerError> {
        let node = self.nodes.get_mut(u32_to_usize(id.0)).ok_or(SchedulerError::UnknownNode(id))?;
        if node.reachable || node.state == State::Complete {
            return Ok(());
        }
        node.reachable = true;
        self.dispatch.reachable_remaining += 1;
        if node.remaining != 0 {
            let erased = Erased::new(self.alloc);
            with alloc = erased.handle() { self.work.push(id); }
        } else if node.state == State::Pending {
            let index = u32_to_usize(node.heap_index);
            self.sift_up(index).ok_or(SchedulerError::NodeLimit)?;
        }
        Ok(())
    }

    /// Return the number of newly reachable unfinished nodes. Mark on enqueue
    /// so shared prerequisites and parallel edges never duplicate work.
    pub fn promote_demand_root(&mut self, root: NodeId) -> Result<u32, SchedulerError> {
        let before = self.dispatch.reachable_remaining;
        self.promote(root)?;
        self.promote_ancestors()?;
        Ok(self.dispatch.reachable_remaining - before)
    }

    fn promote_ancestors(&mut self) -> Result<(), SchedulerError> {
        while let Some(id) = self.work.pop() {
            for edge in edge_range(&self.starts, id)? {
                let &from = self.prerequisites.get(edge).ok_or(SchedulerError::UnknownNode(id))?;
                self.promote(from)?;
            }
        }
        Ok(())
    }

    fn higher(&self, a: usize, b: usize) -> Option<bool> {
        let left = self.dispatch.ready.get(a)?.0;
        let right = self.dispatch.ready.get(b)?.0;
        let x = self.nodes.get(u32_to_usize(left))?;
        let y = self.nodes.get(u32_to_usize(right))?;
        if x.reachable != y.reachable {
            return Some(x.reachable);
        }
        Some(x.priority > y.priority || (x.priority == y.priority && left < right))
    }

    fn swap_ready(&mut self, a: usize, b: usize) -> Option<()> {
        let ready = &mut self.dispatch.ready;
        let left = *ready.get(a)?;
        let right = *ready.get(b)?;
        let (Ok(i), Ok(j)) = (u32::try_from(a), u32::try_from(b)) else { return None };
        self.nodes.get_mut(u32_to_usize(right.0))?.heap_index = i;
        self.nodes.get_mut(u32_to_usize(left.0))?.heap_index = j;
        ready.swap(a, b);
        Some(())
    }

    fn sift_down(&mut self, mut parent: usize) -> Option<()> {
        while parent < self.dispatch.ready.len() / 2 {
            let mut child = 2 * parent + 1;
            if child + 1 < self.dispatch.ready.len() && self.higher(child + 1, child)? {
                child += 1;
            }
            if !self.higher(child, parent)? {
                break;
            }
            self.swap_ready(parent, child)?;
            parent = child;
        }
        Some(())
    }

    fn wake(&mut self, id: NodeId) -> Result<(), SchedulerError> {
        let child = self.dispatch.ready.len();
        let node = self.nodes.get_mut(u32_to_usize(id.0)).ok_or(SchedulerError::UnknownNode(id))?;
        node.heap_index = u32::try_from(child).map_err(|_| SchedulerError::NodeLimit)?;
        let erased = Erased::new(self.alloc);
        with alloc = erased.handle() { self.dispatch.ready.push(id); }
        self.sift_up(child).ok_or(SchedulerError::NodeLimit)
    }

    fn sift_up(&mut self, mut child: usize) -> Option<()> {
        while child > 0 {
            let parent = (child - 1) / 2;
            if !self.higher(child, parent)? {
                break;
            }
            self.swap_ready(child, parent)?;
            child = parent;
        }
        Some(())
    }

    pub fn poll_ready(&mut self) -> Option<NodeId> {
        if self.dispatch.ready.is_empty() {
            return None;
        }
        let id = self.dispatch.ready.remove_swap(0);
        if let Some(&first) = self.dispatch.ready.first() {
            self.nodes.get_mut(u32_to_usize(first.0))?.heap_index = 0;
            self.sift_down(0)?;
        }
        self.nodes.get_mut(u32_to_usize(id.0))?.state = State::InFlight;
        self.dispatch.in_flight += 1;
        Some(id)
    }

    pub fn complete(&mut self, node: NodeId) -> Result<WakeReport, SchedulerError> {
        let i = u32_to_usize(node.0);
        let entry = self.nodes.get_mut(i).ok_or(SchedulerError::UnknownNode(node))?;
        if entry.state != State::InFlight {
            return Err(SchedulerError::NotInFlight(node));
        }
        entry.state = State::Complete;
        if entry.reachable {
            self.dispatch.reachable_remaining -= 1;
        }
        self.dispatch.in_flight -= 1;
        self.dispatch.completed += 1;
        let before = self.dispatch.ready.len();
        let mut head = entry.head;
        while head != 0 {
            let &(to, next) = self.extra.get(head - 1).ok_or(SchedulerError::UnknownNode(node))?;
            self.release_edge(to)?;
            head = next;
        }
        for edge in edge_range(&self.offsets, node)? {
            let &to = self.targets.get(edge).ok_or(SchedulerError::UnknownNode(node))?;
            self.release_edge(to)?;
        }
        Ok(WakeReport { newly_ready: self.dispatch.ready.len() - before })
    }

    fn release_edge(&mut self, to: NodeId) -> Result<(), SchedulerError> {
        let child = self.nodes.get_mut(u32_to_usize(to.0)).ok_or(SchedulerError::UnknownNode(to))?;
        child.remaining = child.remaining.checked_sub(1).ok_or(SchedulerError::UnknownNode(to))?;
        if child.remaining == 0 {
            self.wake(to)?;
        }
        Ok(())
    }

    pub fn is_finished(&self) -> bool {
        self.dispatch.completed == self.nodes.len()
    }

    pub fn completed_count(&self) -> usize {
        self.dispatch.completed
    }

    pub fn in_flight_count(&self) -> usize {
        self.dispatch.in_flight
    }

    pub fn ready_count(&self) -> usize {
        self.dispatch.ready.len()
    }

    pub fn total_nodes(&self) -> usize {
        self.nodes.len()
    }

    pub fn check_progress(&self) -> Result<(), SchedulerError> {
        if self.dispatch.ready.is_empty() && self.dispatch.in_flight == 0 && !self.is_finished() {
            return Err(SchedulerError::CycleDetected);
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ChunkItem {
    pub item_id: u32,
    pub byte_start: u32,
    pub byte_len: u32,
    pub weight: u64,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ItemChunk {
    pub first_item_idx: u32,
    pub item_count: u32,
    pub byte_start: u32,
    pub byte_end: u32,
    pub total_weight: u64,
}

/// Pack consecutive source-ordered items up to both limits. An overweight item
/// occupies a chunk alone. Byte ends are exclusive. A zero item limit or a count
/// or span outside u32 returns an empty plan, never a partial partition.
pub fn split_top_level_chunks<A: Allocator + Copy>(
    items: &[ChunkItem],
    target_weight: u64,
    max_items_per_chunk: u32,
    alloc: A,
) -> Vec<ItemChunk, A> {
    let mut chunks = Vec::new_in(alloc);
    if max_items_per_chunk == 0 || u32::try_from(items.len()).is_err() {
        return chunks;
    }
    // Source order constrains starts, not ends. An enclosing item may
    // extend beyond every later item in its chunk.
    let end_of = |item: &ChunkItem| item.byte_start.checked_add(item.byte_len);
    let mut first_item_idx = 0;
    let mut remaining = items;
    while let Some((first, rest)) = remaining.split_first() {
        remaining = rest;
        let Some(mut byte_end) = end_of(first) else { return Vec::new_in(alloc) };
        let mut item_count = 1;
        let mut weight = first.weight;
        while let Some((next, rest)) = remaining.split_first() {
            if item_count == max_items_per_chunk || weight > target_weight || next.weight > target_weight - weight {
                break;
            }
            weight += next.weight;
            let Some(end) = end_of(next) else { return Vec::new_in(alloc) };
            byte_end = byte_end.max(end);
            item_count += 1;
            remaining = rest;
        }
        chunks.push(ItemChunk {
            first_item_idx,
            item_count,
            byte_start: first.byte_start,
            byte_end,
            total_weight: weight,
        });
        first_item_idx += item_count;
    }
    chunks
}
