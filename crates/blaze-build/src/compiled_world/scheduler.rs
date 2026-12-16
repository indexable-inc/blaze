//! The caller drives time and execution. Each completion visits only its outgoing edges.

use core::alloc::Allocator;
use core::cmp::Reverse;
use core::fmt;

use blaze_own::{CachePadded, Heap4};

use super::NodeId;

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

pub struct DagBuilder<A: Allocator + Copy> {
    nodes: Vec<Node, A>,
    edges: Vec<(NodeId, NodeId), A>,
}

impl<A: Allocator + Copy> DagBuilder<A> {
    pub fn new_in(alloc: A) -> Self {
        Self { nodes: Vec::new_in(alloc), edges: Vec::new_in(alloc) }
    }

    pub fn add_node(&mut self, weight_ns: u64) -> NodeId {
        assert!(self.nodes.len() < u32::MAX as usize, "DAG count exceeds u32");
        let id = NodeId(self.nodes.len() as u32);
        self.nodes.push(Node::new(weight_ns));
        id
    }

    /// Both endpoints must already exist. Parallel edges are counted independently.
    pub fn add_edge(&mut self, from: NodeId, to: NodeId) -> Result<(), SchedulerError> {
        if from.0 as usize >= self.nodes.len() {
            return Err(SchedulerError::UnknownNode(from));
        }
        if to.0 as usize >= self.nodes.len() {
            return Err(SchedulerError::UnknownNode(to));
        }
        self.edges.push((from, to));
        self.nodes[to.0 as usize].remaining += 1;
        Ok(())
    }

    pub fn build_scheduler(
        self,
        mode: PriorityMode,
    ) -> Result<KahnLptScheduler<A>, SchedulerError> {
        self.build_scheduler_with_mode(mode, ScheduleMode::All)
    }

    pub fn build_scheduler_with_mode(
        self,
        priority: PriorityMode,
        schedule: ScheduleMode<'_>,
    ) -> Result<KahnLptScheduler<A>, SchedulerError> {
        let Self { mut nodes, edges } = self;
        let alloc = *nodes.allocator();
        let n = nodes.len();
        let mut starts = Vec::new_in(alloc);
        let mut prerequisites = Vec::new_in(alloc);
        let mut work = Vec::new_in(alloc);
        let all = matches!(schedule, ScheduleMode::All);
        let mut paths = Vec::new_in(alloc);
        if priority == PriorityMode::CriticalPathLpt {
            paths.reserve(n);
            for node in &nodes {
                paths.push(CriticalPath { weight_ns: node.priority, staged: 0, rank: 0 });
            }
        }
        if let ScheduleMode::ReachableFirst { roots } = schedule {
            for &root in roots {
                let node = nodes.get_mut(root.0 as usize).ok_or(SchedulerError::UnknownNode(root))?;
                node.reachable = true;
            }
            work.reserve(n);
        }
        // Both demand promotion and critical-path increases walk backwards.
        if !all || priority == PriorityMode::CriticalPathLpt {
            starts.reserve(n + 1);
            let mut end = 0;
            for node in &nodes {
                end += node.remaining;
                starts.push(end);
            }
            starts.push(end);
            prerequisites.resize(edges.len(), NodeId(0));
            for &(from, to) in &edges {
                let cursor = &mut starts[to.0 as usize];
                *cursor -= 1;
                prerequisites[*cursor] = from;
            }
        }
        let mut offsets = Vec::with_capacity_in(n + 1, alloc);
        offsets.resize(n + 1, 0usize);
        for &(from, _) in &edges {
            offsets[from.0 as usize] += 1;
        }
        // Inclusive ends become CSR starts as each adjacency list fills backwards.
        for i in 1..=n {
            let previous = offsets[i - 1];
            offsets[i] += previous;
        }
        let mut targets = Vec::with_capacity_in(edges.len(), alloc);
        targets.resize(edges.len(), NodeId(0));
        for &(from, to) in &edges {
            let cursor = &mut offsets[from.0 as usize];
            *cursor -= 1;
            targets[*cursor] = to;
        }
        drop(edges);

        // Validate the entire DAG before releasing any work, including disconnected roots.
        // Reuse the topological queue's initial prefix as the runtime ready heap.
        let mut ready = Vec::with_capacity_in(n, alloc);
        let mut root = 0;
        while root < n {
            if nodes[root].remaining == 0 {
                nodes[root].heap_index = ready.len() as u32;
                ready.push(NodeId(root as u32));
            }
            root += 1;
        }
        let roots = ready.len();
        let mut next = 0;
        while next < ready.len() {
            let i = ready[next].0 as usize;
            for &to in &targets[offsets[i]..offsets[i + 1]] {
                let child = &mut nodes[to.0 as usize];
                child.remaining -= 1;
                if child.remaining == 0 {
                    ready.push(to);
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
        while next > 0 {
            next -= 1;
            let id = ready[next];
            let i = id.0 as usize;
            let mut longest = 0;
            let mut reachable = all || nodes[i].reachable;
            for &to in &targets[offsets[i]..offsets[i + 1]] {
                let child = &mut nodes[to.0 as usize];
                child.remaining += 1;
                longest = longest.max(child.priority);
                reachable |= child.reachable;
            }
            nodes[i].reachable = reachable;
            if reachable {
                reachable_remaining += 1;
            }
            if priority == PriorityMode::CriticalPathLpt {
                paths[i].rank = next as u32;
                nodes[i].priority = nodes[i]
                    .priority
                    .checked_add(longest)
                    .ok_or(SchedulerError::CriticalPathOverflow(id))?;
            }
        }
        ready.truncate(roots);
        let mut scheduler = KahnLptScheduler {
            all,
            priority,
            paths,
            extra: Vec::new_in(alloc),
            nodes,
            offsets,
            targets,
            starts,
            prerequisites,
            work,
            dispatch: CachePadded::new(Dispatch {
                ready,
                reachable_remaining,
                completed: 0,
                in_flight: 0,
            }),
        };
        let mut parent = roots / 2;
        while parent > 0 {
            parent -= 1;
            scheduler.sift_down(parent);
        }
        Ok(scheduler)
    }
}

/// The ready heap stores IDs. Monotone priority increases only need a sift up.
/// The initial outgoing CSR stays in place as new edges are appended.
pub struct KahnLptScheduler<A: Allocator + Copy> {
    all: bool,
    priority: PriorityMode,
    paths: Vec<CriticalPath, A>,
    extra: Vec<(NodeId, usize), A>,
    nodes: Vec<Node, A>,
    offsets: Vec<usize, A>,
    targets: Vec<NodeId, A>,
    starts: Vec<usize, A>,
    prerequisites: Vec<NodeId, A>,
    work: Vec<NodeId, A>,
    dispatch: CachePadded<Dispatch<A>>,
}

// One owner polls and completes work. Keep its heap header and counts together,
// isolated from adjacent schedulers without widening the per-node arrays.
struct Dispatch<A: Allocator + Copy> {
    ready: Vec<NodeId, A>,
    reachable_remaining: u32,
    completed: usize,
    in_flight: usize,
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
        if self.nodes.len() >= u32::MAX as usize {
            return Err(SchedulerError::NodeLimit);
        }
        for &dep in deps {
            if dep.0 as usize >= self.nodes.len() {
                return Err(SchedulerError::UnknownNode(dep));
            }
        }
        let id = NodeId(self.nodes.len() as u32);
        if self.priority == PriorityMode::CriticalPathLpt {
            if weight_ns != 0 {
                self.raise_priorities(deps, weight_ns)?;
            }
            self.paths.push(CriticalPath { weight_ns, staged: 0, rank: id.0 });
        }
        let mut node = Node::new(weight_ns);
        for &dep in deps {
            let parent = &mut self.nodes[dep.0 as usize];
            // This sink is the most recent target on every list it has joined.
            if parent.state == State::Complete
                || (parent.head != 0 && self.extra[parent.head - 1].0 == id)
            {
                continue;
            }
            self.extra.push((id, parent.head));
            parent.head = self.extra.len();
            node.remaining += 1;
            if !self.starts.is_empty() {
                self.prerequisites.push(dep);
            }
        }
        if !self.starts.is_empty() {
            self.starts.push(self.prerequisites.len());
        }
        self.offsets.push(self.targets.len());
        node.reachable = self.all || reachable;
        if node.reachable {
            self.dispatch.reachable_remaining += 1;
        }
        self.nodes.push(node);
        if self.nodes[id.0 as usize].remaining == 0 {
            self.wake(id);
        } else if !self.all && reachable {
            self.work.push(id);
            self.promote_ancestors();
        }
        Ok(id)
    }

    // Process changed nodes in reverse topological order. All contributing children
    // precede their parent, so even a diamond queues each increased node just once.
    // Zero is a free scratch sentinel because every staged priority strictly grows.
    fn raise_priorities(&mut self, deps: &[NodeId], weight_ns: u64) -> Result<(), SchedulerError> {
        let mut queue = Heap4::new_in(*self.nodes.allocator());
        let mut parents = deps;
        let mut tail = weight_ns;
        loop {
            for &id in parents {
                let node = &self.nodes[id.0 as usize];
                if node.state == State::Complete {
                    continue;
                }
                let path = &mut self.paths[id.0 as usize];
                let Some(candidate) = path.weight_ns.checked_add(tail) else {
                    while let Some(touched) = self.work.pop() {
                        self.paths[touched.0 as usize].staged = 0;
                    }
                    return Err(SchedulerError::CriticalPathOverflow(id));
                };
                if candidate > node.priority && candidate > path.staged {
                    if path.staged == 0 {
                        queue.push(Reverse((path.rank, id)));
                        self.work.push(id);
                    }
                    path.staged = candidate;
                }
            }
            let Some(Reverse((_, id))) = queue.pop() else { break };
            let i = id.0 as usize;
            tail = self.paths[i].staged;
            parents = if self.nodes[i].remaining == 0 {
                &[]
            } else {
                &self.prerequisites[self.starts[i]..self.starts[i + 1]]
            };
        }
        while let Some(id) = self.work.pop() {
            let node = &mut self.nodes[id.0 as usize];
            node.priority = core::mem::take(&mut self.paths[id.0 as usize].staged);
            if node.state == State::Pending && node.remaining == 0 {
                let index = node.heap_index as usize;
                self.sift_up(index);
            }
        }
        Ok(())
    }

    /// Membership persists after completion. Unknown IDs are outside the closure.
    pub fn is_reachable(&self, node: NodeId) -> bool {
        match self.nodes.get(node.0 as usize) {
            Some(entry) => entry.reachable,
            None => false,
        }
    }

    /// Includes reachable work already in flight.
    pub fn reachable_remaining(&self) -> u32 {
        self.dispatch.reachable_remaining
    }

    fn promote(&mut self, id: NodeId) {
        let node = &mut self.nodes[id.0 as usize];
        if node.reachable || node.state == State::Complete {
            return;
        }
        node.reachable = true;
        self.dispatch.reachable_remaining += 1;
        if node.remaining != 0 {
            self.work.push(id);
        } else if node.state == State::Pending {
            let index = node.heap_index as usize;
            self.sift_up(index);
        }
    }

    /// Return the number of newly reachable unfinished nodes. Mark on enqueue
    /// so shared prerequisites and parallel edges never duplicate work.
    pub fn promote_demand_root(&mut self, root: NodeId) -> Result<u32, SchedulerError> {
        if root.0 as usize >= self.nodes.len() {
            return Err(SchedulerError::UnknownNode(root));
        }
        let before = self.dispatch.reachable_remaining;
        self.promote(root);
        self.promote_ancestors();
        Ok(self.dispatch.reachable_remaining - before)
    }

    fn promote_ancestors(&mut self) {
        while let Some(id) = self.work.pop() {
            let i = id.0 as usize;
            for edge in self.starts[i]..self.starts[i + 1] {
                let from = self.prerequisites[edge];
                self.promote(from);
            }
        }
    }

    fn higher(&self, a: usize, b: usize) -> bool {
        let left = self.dispatch.ready[a].0;
        let right = self.dispatch.ready[b].0;
        let x = &self.nodes[left as usize];
        let y = &self.nodes[right as usize];
        if x.reachable != y.reachable {
            return x.reachable;
        }
        x.priority > y.priority || (x.priority == y.priority && left < right)
    }

    fn swap_ready(&mut self, a: usize, b: usize) {
        self.dispatch.ready.swap(a, b);
        self.nodes[self.dispatch.ready[a].0 as usize].heap_index = a as u32;
        self.nodes[self.dispatch.ready[b].0 as usize].heap_index = b as u32;
    }

    fn sift_down(&mut self, mut parent: usize) {
        while parent < self.dispatch.ready.len() / 2 {
            let mut child = 2 * parent + 1;
            if child + 1 < self.dispatch.ready.len() && self.higher(child + 1, child) {
                child += 1;
            }
            if !self.higher(child, parent) {
                break;
            }
            self.swap_ready(parent, child);
            parent = child;
        }
    }

    fn wake(&mut self, id: NodeId) {
        let child = self.dispatch.ready.len();
        self.nodes[id.0 as usize].heap_index = child as u32;
        self.dispatch.ready.push(id);
        self.sift_up(child);
    }

    fn sift_up(&mut self, mut child: usize) {
        while child > 0 {
            let parent = (child - 1) / 2;
            if !self.higher(child, parent) {
                break;
            }
            self.swap_ready(child, parent);
            child = parent;
        }
    }

    pub fn poll_ready(&mut self) -> Option<NodeId> {
        if self.dispatch.ready.is_empty() {
            return None;
        }
        let id = self.dispatch.ready.swap_remove(0);
        if !self.dispatch.ready.is_empty() {
            self.nodes[self.dispatch.ready[0].0 as usize].heap_index = 0;
            self.sift_down(0);
        }
        self.nodes[id.0 as usize].state = State::InFlight;
        self.dispatch.in_flight += 1;
        Some(id)
    }

    pub fn complete(&mut self, node: NodeId) -> Result<WakeReport, SchedulerError> {
        let i = node.0 as usize;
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
        let mut head = self.nodes[i].head;
        while head != 0 {
            let (to, next) = self.extra[head - 1];
            self.release_edge(to);
            head = next;
        }
        for edge in self.offsets[i]..self.offsets[i + 1] {
            self.release_edge(self.targets[edge]);
        }
        Ok(WakeReport { newly_ready: self.dispatch.ready.len() - before })
    }

    fn release_edge(&mut self, to: NodeId) {
        let child = &mut self.nodes[to.0 as usize];
        child.remaining -= 1;
        if child.remaining == 0 {
            self.wake(to);
        }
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
/// occupies a chunk alone. Byte ends are exclusive, and all spans must fit u32.
pub fn split_top_level_chunks<A: Allocator + Copy>(
    items: &[ChunkItem],
    target_weight: u64,
    max_items_per_chunk: u32,
    alloc: A,
) -> Vec<ItemChunk, A> {
    assert!(max_items_per_chunk != 0, "chunk item limit must be positive");
    assert!(u32::try_from(items.len()).is_ok(), "chunk input exceeds u32 item space");
    let mut chunks = Vec::new_in(alloc);
    // Source order constrains starts, not ends. An enclosing item may
    // extend beyond every later item in its chunk.
    let end_of = |item: &ChunkItem| {
        item.byte_start.checked_add(item.byte_len).expect("chunk exceeds u32 span")
    };
    let mut first_item_idx = 0;
    let mut remaining = items;
    while let Some((first, rest)) = remaining.split_first() {
        remaining = rest;
        let mut byte_end = end_of(first);
        let mut item_count = 1;
        let mut weight = first.weight;
        while let Some((next, rest)) = remaining.split_first() {
            if item_count == max_items_per_chunk || weight > target_weight || next.weight > target_weight - weight {
                break;
            }
            weight += next.weight;
            byte_end = byte_end.max(end_of(next));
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
