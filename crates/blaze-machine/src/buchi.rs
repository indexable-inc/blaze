//! Iterative Nested-DFS Büchi fair-liveness verifier operating directly over [`MachineGraph`]
//! (`crates/blaze-machine/src/graph.rs`, Rule 30: zero duplicate graph types).
//!
//! Pure `#![no_std]`, `#![forbid(unsafe_code)]`, zero heap allocation, zero recursion, zero
//! `core::fmt`, zero `as` casts, strictly bounded by [`MAX_GRAPH_STATES`] (Rule 18
//! `bounded-progress`).
//!
//! ## Property Verified
//!
//! Given a [`MachineGraph`] and [`LivenessSpec`] (marked request/wait states `R`, accepting /
//! completion states `A`, and fairness rules `F`), verifies the LTL response property:
//!
//! > **`G(R => F (A | Terminal))` under fairness `F`**
//!
//! Every fair infinite execution starting at `graph.entry` that enters any state in `R` must
//! eventually reach an accepting state in `A` (or terminate via `Done`/`Fail`/`Abandon`).
//!
//! ## Algorithm (2-Phase Product + Fairness Fixpoint + Iterative Nested-DFS)
//!
//! 1. **2-phase reachability (`Searching -> Tracking`):** iterative BFS from `(entry, Searching)`
//!    computes every non-accepting state reachable after entering a marked request state `r in R`
//!    without passing through `A`.
//! 2. **Fairness exclusion fixpoint:** computes `fair_excluded[u]` (iterated at most `n` passes)
//!    for [`FairnessRule::StrongEdge`] compassion constraints — any state whose fair progress edge
//!    always exits the non-excluded SCC (into `A`, a terminal, or a state that cannot return to
//!    `from`) cannot lie on any fair infinite bad cycle.
//! 3. **Iterative Nested-DFS (Courcoubetis–Vardi–Wolper–Yannakakis / Schwoon–Esparza):** runs an
//!    explicit-stack outer **Blue DFS** over the fairness-admissible `Tracking` subgraph; in
//!    post-order of each Blue frame, launches an explicit-stack inner **Red DFS** searching for a
//!    fair cycle back to the seed or an active Blue-stack ancestor (respecting
//!    [`FairnessRule::WeakState`] justice against pure self-loops).
//! 4. **Minimal lasso extraction:** on violation, iterative BFS extracts the shortest prefix from
//!    `entry` through a trigger request state into the cycle and the shortest fair cycle, returning
//!    [`LassoCounterexample`] with an independent [`LassoCounterexample::verify`] oracle. On
//!    success, mints [`LivenessProof`].

use crate::fixed::FixedVec;
use crate::graph::{EdgeKind, MAX_GRAPH_STATES, MachineGraph, StateId, StateNode};
use crate::planted::{NoPlant, Planted, Plants};

const NONE_U16: u16 = u16::MAX;
const PROD_CAP: usize = MAX_GRAPH_STATES * 2;

/// Fairness assumption ruling out unfair starvation/livelock cycles.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FairnessRule {
    /// Strong fairness (compassion) on an outgoing progress edge `(from, label)`: any infinite
    /// cycle visiting `from` infinitely often must traverse an edge from `from` carrying `label`.
    StrongEdge { from: StateId, label: &'static str },
    /// Weak fairness (justice) on `state`: a pure self-loop staying solely at `state` is unfair
    /// whenever `state` has an outgoing escape edge to another state or terminal (`Done`/`Fail`/`Abandon`).
    WeakState { state: StateId },
}

/// Büchi fair-liveness specification over a [`MachineGraph`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LivenessSpec<'a> {
    /// Marked request/wait states whose liveness obligation (`F accepting`) must be discharged.
    /// When empty, every reachable non-accepting state is monitored.
    pub request_states: &'a [StateId],
    /// Accepting/completion states that discharge pending request/wait obligations.
    pub accepting_states: &'a [StateId],
    /// Fairness constraints excluding unfair infinite cycles.
    pub fairness: &'a [FairnessRule],
    /// Whether `EdgeKind::CancelCleanup` transitions are included in the monitored transition
    /// system (default `false`: normal progress is verified over `EdgeKind::Ask` alone so a
    /// livelock cannot hide behind an uninvoked cancel edge).
    pub include_cancel_edges: bool,
}

impl<'a> LivenessSpec<'a> {
    /// Creates a specification monitoring `request_states` toward `accepting_states` with no
    /// fairness assumptions and normal `Ask` transitions only.
    #[inline]
    pub const fn new(request_states: &'a [StateId], accepting_states: &'a [StateId]) -> Self {
        Self {
            request_states,
            accepting_states,
            fairness: &[],
            include_cancel_edges: false,
        }
    }

    /// Creates a specification with explicit [`FairnessRule`] constraints.
    #[inline]
    pub const fn with_fairness(
        request_states: &'a [StateId],
        accepting_states: &'a [StateId],
        fairness: &'a [FairnessRule],
    ) -> Self {
        Self {
            request_states,
            accepting_states,
            fairness,
            include_cancel_edges: false,
        }
    }
}

/// Minimal lasso counterexample witnessing a fair violation of `G(request => F accepting)`:
/// the infinite run `prefix ++ cycle ++ cycle ++ ...` starts at `graph.entry`, enters
/// `trigger_state`, and loops forever in `cycle` without ever visiting an accepting state while
/// obeying all fairness rules.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct LassoCounterexample {
    /// The marked request/wait state whose liveness obligation is starved.
    pub trigger_state: StateId,
    /// Shortest path from `graph.entry` up to (but not including) `cycle[0]`.
    pub prefix: FixedVec<StateId, MAX_GRAPH_STATES>,
    /// Non-empty shortest fair cycle `[c_0, ..., c_{k-1}]` containing zero accepting states.
    pub cycle: FixedVec<StateId, MAX_GRAPH_STATES>,
}

impl LassoCounterexample {
    /// Independent counterexample oracle: confirms every step in `prefix` and `cycle` is a valid
    /// transition of `graph`, `prefix` starts at `graph.entry` and enters `trigger_state` without
    /// discharging it before `cycle`, `cycle` contains zero accepting states, and `cycle` obeys
    /// every [`FairnessRule`] in `spec`.
    pub fn verify(&self, graph: &MachineGraph<'_>, spec: &LivenessSpec<'_>) -> bool {
        let cycle = self.cycle.as_slice();
        if cycle.is_empty() {
            return false;
        }
        let prefix = self.prefix.as_slice();

        // 1. Verify start state is `graph.entry`.
        let start = if let Some(&first) = prefix.first() { first } else { cycle[0] };
        if start != graph.entry {
            return false;
        }

        // 2. Verify all consecutive prefix edges and `prefix.last() -> cycle[0]`.
        for w in prefix.windows(2) {
            if !has_monitored_edge(graph, w[0], w[1], spec.include_cancel_edges) {
                return false;
            }
        }
        if let Some(&last_pre) = prefix.last()
            && !has_monitored_edge(graph, last_pre, cycle[0], spec.include_cancel_edges)
        {
            return false;
        }

        // 3. Verify all cycle edges `c_i -> c_{(i+1) % k}`.
        for i in 0..cycle.len() {
            let next = cycle[(i + 1) % cycle.len()];
            if !has_monitored_edge(graph, cycle[i], next, spec.include_cancel_edges) {
                return false;
            }
        }

        // 4. Verify `trigger_state` is a marked request state, is entered along `prefix ++ cycle`,
        //    no accepting state appears after the trigger entry, and no cycle state is accepting.
        if !spec.request_states.is_empty() && !spec.request_states.contains(&self.trigger_state) {
            return false;
        }
        for &c in cycle {
            if spec.accepting_states.contains(&c) {
                return false;
            }
        }
        let mut trigger_active = false;
        for &s in prefix {
            if spec.accepting_states.contains(&s) {
                trigger_active = false;
            }
            if s == self.trigger_state && !spec.accepting_states.contains(&s) {
                trigger_active = true;
            }
        }
        for &c in cycle {
            if c == self.trigger_state {
                trigger_active = true;
            }
        }
        if !trigger_active {
            return false;
        }

        // 5. Verify all fairness rules on `cycle`.
        for rule in spec.fairness {
            match *rule {
                FairnessRule::StrongEdge { from, label } => {
                    if cycle.contains(&from) {
                        let mut rule_enabled = false;
                        for e in graph.edges {
                            if e.from == from && e.label == label {
                                rule_enabled = true;
                                break;
                            }
                        }
                        if rule_enabled {
                            let mut taken_in_cycle = false;
                            for i in 0..cycle.len() {
                                if cycle[i] == from {
                                    let next = cycle[(i + 1) % cycle.len()];
                                    let matched = graph.edges.iter().any(|e| {
                                        e.from == from
                                            && e.label == label
                                            && edge_target(e.kind, spec.include_cancel_edges)
                                                == Some(next)
                                    });
                                    if matched {
                                        taken_in_cycle = true;
                                        break;
                                    }
                                }
                            }
                            if !taken_in_cycle {
                                return false;
                            }
                        }
                    }
                }
                FairnessRule::WeakState { state } => {
                    if cycle.len() == 1
                        && cycle[0] == state
                        && state_has_escape_edge(graph, state, spec.include_cancel_edges)
                    {
                        return false;
                    }
                }
            }
        }

        true
    }
}

/// Proof token minted exclusively by [`verify_buchi_liveness`] (and [`verify_buchi_liveness_with`]
/// under `NoPlant`) certifying that no fair starving cycle exists.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LivenessProof {
    states_explored: u16,
    blue_visits: u16,
    red_visits: u16,
    request_states_monitored: u16,
    accepting_states_count: u16,
    fairness_rules_count: u16,
}

impl LivenessProof {
    #[inline]
    pub const fn states_explored(&self) -> u16 {
        self.states_explored
    }

    #[inline]
    pub const fn blue_visits(&self) -> u16 {
        self.blue_visits
    }

    #[inline]
    pub const fn red_visits(&self) -> u16 {
        self.red_visits
    }

    #[inline]
    pub const fn request_states_monitored(&self) -> u16 {
        self.request_states_monitored
    }

    #[inline]
    pub const fn accepting_states_count(&self) -> u16 {
        self.accepting_states_count
    }

    #[inline]
    pub const fn fairness_rules_count(&self) -> u16 {
        self.fairness_rules_count
    }
}

/// Typed error returned by [`verify_buchi_liveness`] on invalid graph/spec or liveness violation.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum BuchiError {
    TooManyStates { count: usize, max: usize },
    DuplicateStateId(StateId),
    InvalidEntry(StateId),
    InvalidEdgeSource(StateId),
    InvalidEdgeTarget { from: StateId, to: StateId },
    InvalidSpecState(StateId),
    InvalidTerminalState(StateId),
    TransitionFromTerminalState(StateId),
    DeadNonTerminalState(StateId),
    LivenessViolation(LassoCounterexample),
}

/// Planted-bug seam for [`verify_buchi_liveness_with`] controls (Rules 43 & 53).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BuchiPlant {
    /// Planted bug: skip the inner Red DFS cycle search, causing Nested-DFS to miss livelock and
    /// starvation cycles and falsely return `Ok(LivenessProof)`.
    SkipRedDfs,
    /// Planted bug: ignore all [`FairnessRule`] constraints, causing Nested-DFS to reject fair
    /// machines with spurious unfair cycles.
    IgnoreFairness,
}

impl Plants for BuchiPlant {}

#[inline]
fn find_state_idx(states: &[StateNode], id: StateId) -> Option<usize> {
    states.iter().position(|s| s.id == id)
}

#[inline]
fn to_u16(val: usize) -> Option<u16> {
    u16::try_from(val).ok()
}

#[inline]
fn edge_target(kind: EdgeKind, include_cancel: bool) -> Option<StateId> {
    match kind {
        EdgeKind::Ask { to } => Some(to),
        EdgeKind::CancelCleanup { to } if include_cancel => Some(to),
        EdgeKind::CancelCleanup { .. }
        | EdgeKind::Done
        | EdgeKind::Fail
        | EdgeKind::Abandon => None,
    }
}

fn has_monitored_edge(
    graph: &MachineGraph<'_>,
    from: StateId,
    to: StateId,
    include_cancel: bool,
) -> bool {
    graph
        .edges
        .iter()
        .any(|e| e.from == from && edge_target(e.kind, include_cancel) == Some(to))
}

fn state_has_escape_edge(graph: &MachineGraph<'_>, state: StateId, include_cancel: bool) -> bool {
    for e in graph.edges {
        if e.from != state {
            continue;
        }
        match e.kind {
            EdgeKind::Done | EdgeKind::Fail | EdgeKind::Abandon => return true,
            EdgeKind::Ask { to } if to != state => return true,
            EdgeKind::CancelCleanup { to } if include_cancel && to != state => return true,
            _ => {}
        }
    }
    false
}

/// Verifies Büchi fair liveness of `graph` against `spec` with zero planted bugs.
#[inline]
pub fn verify_buchi_liveness(
    graph: &MachineGraph<'_>,
    spec: &LivenessSpec<'_>,
) -> Result<LivenessProof, BuchiError> {
    verify_buchi_liveness_with_terminals_planted(graph, spec, &[], NoPlant)
}

/// Verifies Büchi fair liveness of `graph` against `spec` through the [`Planted`] seam.
#[inline]
pub fn verify_buchi_liveness_with<P: Planted<BuchiPlant>>(
    graph: &MachineGraph<'_>,
    spec: &LivenessSpec<'_>,
    plant: P,
) -> Result<LivenessProof, BuchiError> {
    verify_buchi_liveness_with_terminals_planted(graph, spec, &[], plant)
}

/// Verifies Büchi fair liveness of `graph` with explicit absorbing `terminal_states`:
/// refuses any transition leaving a `terminal state`, treats every `terminal state` as accepting,
/// refuses reachable dead non-terminal states, and proves no fair starving cycle exists.
#[inline]
pub fn verify_buchi_liveness_with_terminals(
    graph: &MachineGraph<'_>,
    spec: &LivenessSpec<'_>,
    terminal_states: &[StateId],
) -> Result<LivenessProof, BuchiError> {
    verify_buchi_liveness_with_terminals_planted(graph, spec, terminal_states, NoPlant)
}

/// Verifies Büchi fair liveness with absorbing `terminal_states` through the [`Planted`] seam.
pub fn verify_buchi_liveness_with_terminals_planted<P: Planted<BuchiPlant>>(
    graph: &MachineGraph<'_>,
    spec: &LivenessSpec<'_>,
    terminal_states: &[StateId],
    plant: P,
) -> Result<LivenessProof, BuchiError> {
    let n = graph.states.len();
    if n > MAX_GRAPH_STATES {
        return Err(BuchiError::TooManyStates { count: n, max: MAX_GRAPH_STATES });
    }
    for (i, state) in graph.states.iter().enumerate() {
        if let Some(rest) = graph.states.get(i + 1..)
            && rest.iter().any(|other| other.id == state.id)
        {
            return Err(BuchiError::DuplicateStateId(state.id));
        }
    }
    let Some(entry_idx) = find_state_idx(graph.states, graph.entry) else {
        return Err(BuchiError::InvalidEntry(graph.entry));
    };

    let mut is_terminal = [false; MAX_GRAPH_STATES];
    for &tid in terminal_states {
        let Some(idx) = find_state_idx(graph.states, tid) else {
            return Err(BuchiError::InvalidTerminalState(tid));
        };
        is_terminal[idx] = true;
    }

    for edge in graph.edges {
        let Some(src_idx) = find_state_idx(graph.states, edge.from) else {
            return Err(BuchiError::InvalidEdgeSource(edge.from));
        };
        if is_terminal[src_idx] {
            return Err(BuchiError::TransitionFromTerminalState(edge.from));
        }
        if let EdgeKind::Ask { to } | EdgeKind::CancelCleanup { to } = edge.kind
            && find_state_idx(graph.states, to).is_none()
        {
            return Err(BuchiError::InvalidEdgeTarget { from: edge.from, to });
        }
    }

    // Build dense state flags for request/accepting/fairness sets.
    let mut is_accepting = is_terminal;
    for &id in spec.accepting_states {
        let Some(idx) = find_state_idx(graph.states, id) else {
            return Err(BuchiError::InvalidSpecState(id));
        };
        is_accepting[idx] = true;
    }

    let mut is_request = [false; MAX_GRAPH_STATES];
    if spec.request_states.is_empty() {
        for idx in 0..n {
            if !is_accepting[idx] {
                is_request[idx] = true;
            }
        }
    } else {
        for &id in spec.request_states {
            let Some(idx) = find_state_idx(graph.states, id) else {
                return Err(BuchiError::InvalidSpecState(id));
            };
            is_request[idx] = true;
        }
    }

    let mut weak_fair_escape = [false; MAX_GRAPH_STATES];
    let use_fairness = !plant.has(BuchiPlant::IgnoreFairness);
    for rule in spec.fairness {
        match *rule {
            FairnessRule::StrongEdge { from, .. } => {
                if find_state_idx(graph.states, from).is_none() {
                    return Err(BuchiError::InvalidSpecState(from));
                }
            }
            FairnessRule::WeakState { state } => {
                let Some(idx) = find_state_idx(graph.states, state) else {
                    return Err(BuchiError::InvalidSpecState(state));
                };
                if use_fairness && state_has_escape_edge(graph, state, spec.include_cancel_edges) {
                    weak_fair_escape[idx] = true;
                }
            }
        }
    }

    // -----------------------------------------------------------------------
    // Pass 1: 2-phase reachability (`Searching` = 0..n, `Tracking` = n..2n).
    // Computes `tracking_reachable[u]` + shortest product parent links for minimal prefix.
    // -----------------------------------------------------------------------
    let mut prod_visited = [false; PROD_CAP];
    let mut prod_parent = [NONE_U16; PROD_CAP];
    let mut prod_queue: FixedVec<u16, PROD_CAP> = FixedVec::new();

    if let Some(entry_u16) = to_u16(entry_idx) {
        prod_visited[entry_idx] = true;
        let _ = prod_queue.push(entry_u16);
    }

    let mut q_head = 0usize;
    while q_head < prod_queue.len() {
        let p_u16 = prod_queue.as_slice()[q_head];
        let p = usize::from(p_u16);
        q_head += 1;

        let in_tracking = p >= n;
        let u = if in_tracking { p - n } else { p };
        let u_id = graph.states[u].id;

        if !in_tracking && is_request[u] && !is_accepting[u] {
            let track_p = n + u;
            if !prod_visited[track_p] {
                prod_visited[track_p] = true;
                prod_parent[track_p] = p_u16;
                if let Some(tp_u16) = to_u16(track_p) {
                    let _ = prod_queue.push(tp_u16);
                }
            }
        }

        for edge in graph.edges {
            if edge.from != u_id {
                continue;
            }
            let Some(to_id) = edge_target(edge.kind, spec.include_cancel_edges) else {
                continue;
            };
            let Some(v) = find_state_idx(graph.states, to_id) else {
                continue;
            };
            if in_tracking {
                if is_accepting[v] {
                    continue;
                }
                let next_p = n + v;
                if !prod_visited[next_p] {
                    prod_visited[next_p] = true;
                    prod_parent[next_p] = p_u16;
                    if let Some(np_u16) = to_u16(next_p) {
                        let _ = prod_queue.push(np_u16);
                    }
                }
            } else if !prod_visited[v] {
                prod_visited[v] = true;
                prod_parent[v] = p_u16;
                if let Some(v_u16) = to_u16(v) {
                    let _ = prod_queue.push(v_u16);
                }
            }
        }
    }

    let mut states_explored: u16 = 0;
    let mut request_monitored: u16 = 0;
    let mut tracking_reachable = [false; MAX_GRAPH_STATES];
    for u in 0..n {
        if prod_visited[u] {
            states_explored = states_explored.saturating_add(1);
            if is_request[u] {
                request_monitored = request_monitored.saturating_add(1);
            }
            if !terminal_states.is_empty()
                && !is_accepting[u]
                && !graph.states[u].loop_state
                && !graph.edges.iter().any(|e| e.from == graph.states[u].id)
            {
                return Err(BuchiError::DeadNonTerminalState(graph.states[u].id));
            }
        }
        if prod_visited[n + u] {
            tracking_reachable[u] = true;
        }
    }

    // -----------------------------------------------------------------------
    // Pass 2: Fairness exclusion fixpoint for `StrongEdge` compassion rules.
    // A state `from` is excluded from fair bad cycles iff it is accepting OR a `StrongEdge`
    // enabled at `from` has NO target that can return to `from` inside `!excluded`.
    // -----------------------------------------------------------------------
    let mut fair_excluded = is_accepting;
    if use_fairness && !spec.fairness.is_empty() {
        for _ in 0..n {
            let mut changed = false;
            for rule in spec.fairness {
                let FairnessRule::StrongEdge { from, label } = *rule else {
                    continue;
                };
                let Some(from_idx) = find_state_idx(graph.states, from) else {
                    continue;
                };
                if fair_excluded[from_idx] {
                    continue;
                }
                let mut rule_enabled = false;
                let mut can_cycle_via_fair_edge = false;
                for edge in graph.edges {
                    if edge.from != from || edge.label != label {
                        continue;
                    }
                    rule_enabled = true;
                    if let Some(to_id) = edge_target(edge.kind, spec.include_cancel_edges)
                        && let Some(to_idx) = find_state_idx(graph.states, to_id)
                        && !fair_excluded[to_idx]
                        && can_reach_in_allowed(
                            graph,
                            to_idx,
                            from_idx,
                            &fair_excluded,
                            spec.include_cancel_edges,
                        )
                    {
                        can_cycle_via_fair_edge = true;
                        break;
                    }
                }
                if rule_enabled && !can_cycle_via_fair_edge {
                    fair_excluded[from_idx] = true;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
    }

    // -----------------------------------------------------------------------
    // Pass 3: Iterative Nested-DFS (Blue DFS + post-order Red DFS) strictly over the
    // fairness-admissible `Tracking` subgraph (`tracking_reachable && !fair_excluded`).
    // -----------------------------------------------------------------------
    let mut blue_visited = [false; MAX_GRAPH_STATES];
    let mut on_blue_stack = [false; MAX_GRAPH_STATES];
    let mut red_visited = [false; MAX_GRAPH_STATES];

    let mut blue_visits: u16 = 0;
    let mut red_visits: u16 = 0;

    // Explicit iterative stacks: `(state_idx, next_edge_idx)` (zero recursion!).
    let mut blue_stack: FixedVec<(u16, usize), MAX_GRAPH_STATES> = FixedVec::new();
    let mut red_stack: FixedVec<(u16, usize), MAX_GRAPH_STATES> = FixedVec::new();

    for root in 0..n {
        if !tracking_reachable[root] || fair_excluded[root] || blue_visited[root] {
            continue;
        }
        let Some(root_u16) = to_u16(root) else {
            continue;
        };
        blue_visited[root] = true;
        on_blue_stack[root] = true;
        blue_visits = blue_visits.saturating_add(1);
        let _ = blue_stack.push((root_u16, 0));

        while let Some(&(u_u16, edge_cursor)) = blue_stack.last() {
            let u = usize::from(u_u16);
            let u_id = graph.states[u].id;
            let mut advanced = false;
            let mut next_cursor = edge_cursor;

            while next_cursor < graph.edges.len() {
                let edge = graph.edges[next_cursor];
                next_cursor += 1;
                if edge.from != u_id {
                    continue;
                }
                let Some(to_id) = edge_target(edge.kind, spec.include_cancel_edges) else {
                    continue;
                };
                let Some(v) = find_state_idx(graph.states, to_id) else {
                    continue;
                };
                if fair_excluded[v] || !tracking_reachable[v] {
                    continue;
                }
                if !blue_visited[v] {
                    if let Some(top) = blue_stack.as_mut_slice().last_mut() {
                        top.1 = next_cursor;
                    }
                    blue_visited[v] = true;
                    on_blue_stack[v] = true;
                    blue_visits = blue_visits.saturating_add(1);
                    if let Some(v_u16) = to_u16(v) {
                        let _ = blue_stack.push((v_u16, 0));
                    }
                    advanced = true;
                    break;
                }
            }

            if advanced {
                continue;
            }

            // Blue DFS post-order for `seed = u`: run iterative inner Red DFS searching for a
            // fair cycle closing on `u` (or an active Blue-stack ancestor).
            if !plant.has(BuchiPlant::SkipRedDfs) {
                red_stack.clear();
                let _ = red_stack.push((u_u16, 0));

                while let Some(&(r_u16, r_cursor)) = red_stack.last() {
                    let r = usize::from(r_u16);
                    let r_id = graph.states[r].id;
                    let mut r_advanced = false;
                    let mut r_next = r_cursor;

                    while r_next < graph.edges.len() {
                        let edge = graph.edges[r_next];
                        r_next += 1;
                        if edge.from != r_id {
                            continue;
                        }
                        let Some(to_id) = edge_target(edge.kind, spec.include_cancel_edges) else {
                            continue;
                        };
                        let Some(v) = find_state_idx(graph.states, to_id) else {
                            continue;
                        };
                        if fair_excluded[v] {
                            continue;
                        }
                        // Weak fairness justice: skip a pure self-loop `r -> r` when `r` has an
                        // escape edge; any length >= 2 cycle through `r` still closes with `r != v`.
                        if v == r && weak_fair_escape[r] {
                            continue;
                        }
                        if v == u || on_blue_stack[v] {
                            let lasso = build_minimal_lasso(
                                graph,
                                spec,
                                v,
                                n,
                                &prod_parent,
                                &fair_excluded,
                                &weak_fair_escape,
                                use_fairness,
                            );
                            return Err(BuchiError::LivenessViolation(lasso));
                        }
                        if !red_visited[v] {
                            if let Some(top) = red_stack.as_mut_slice().last_mut() {
                                top.1 = r_next;
                            }
                            red_visited[v] = true;
                            red_visits = red_visits.saturating_add(1);
                            if let Some(v_u16) = to_u16(v) {
                                let _ = red_stack.push((v_u16, 0));
                            }
                            r_advanced = true;
                            break;
                        }
                    }

                    if !r_advanced {
                        let _ = red_stack.pop();
                    }
                }
                red_visited[u] = true;
            }

            on_blue_stack[u] = false;
            let _ = blue_stack.pop();
        }
    }

    Ok(LivenessProof {
        states_explored,
        blue_visits,
        red_visits,
        request_states_monitored: request_monitored,
        accepting_states_count: to_u16(spec.accepting_states.len()).unwrap_or(0),
        fairness_rules_count: if use_fairness {
            to_u16(spec.fairness.len()).unwrap_or(0)
        } else {
            0
        },
    })
}

fn can_reach_in_allowed(
    graph: &MachineGraph<'_>,
    start: usize,
    goal: usize,
    excluded: &[bool; MAX_GRAPH_STATES],
    include_cancel: bool,
) -> bool {
    if excluded[start] || excluded[goal] {
        return false;
    }
    if start == goal {
        return true;
    }
    let mut visited = [false; MAX_GRAPH_STATES];
    let mut queue: FixedVec<u16, MAX_GRAPH_STATES> = FixedVec::new();
    visited[start] = true;
    if let Some(s_u16) = to_u16(start) {
        let _ = queue.push(s_u16);
    }
    let mut qh = 0usize;
    while qh < queue.len() {
        let u = usize::from(queue.as_slice()[qh]);
        qh += 1;
        let u_id = graph.states[u].id;
        for edge in graph.edges {
            if edge.from != u_id {
                continue;
            }
            let Some(to_id) = edge_target(edge.kind, include_cancel) else {
                continue;
            };
            let Some(v) = find_state_idx(graph.states, to_id) else {
                continue;
            };
            if excluded[v] || visited[v] {
                continue;
            }
            if v == goal {
                return true;
            }
            visited[v] = true;
            if let Some(v_u16) = to_u16(v) {
                let _ = queue.push(v_u16);
            }
        }
    }
    false
}

fn shortest_path_in_allowed(
    graph: &MachineGraph<'_>,
    start: usize,
    goal: usize,
    excluded: &[bool; MAX_GRAPH_STATES],
    include_cancel: bool,
) -> Option<FixedVec<usize, MAX_GRAPH_STATES>> {
    let mut visited = [false; MAX_GRAPH_STATES];
    let mut parent = [NONE_U16; MAX_GRAPH_STATES];
    let mut queue: FixedVec<u16, MAX_GRAPH_STATES> = FixedVec::new();
    visited[start] = true;
    let s_u16 = to_u16(start)?;
    let _ = queue.push(s_u16);
    let mut found = start == goal;
    let mut qh = 0usize;
    while !found && qh < queue.len() {
        let u_u16 = queue.as_slice()[qh];
        let u = usize::from(u_u16);
        qh += 1;
        let u_id = graph.states[u].id;
        for edge in graph.edges {
            if edge.from != u_id {
                continue;
            }
            let Some(to_id) = edge_target(edge.kind, include_cancel) else {
                continue;
            };
            let Some(v) = find_state_idx(graph.states, to_id) else {
                continue;
            };
            if excluded[v] || visited[v] {
                continue;
            }
            visited[v] = true;
            parent[v] = u_u16;
            if v == goal {
                found = true;
                break;
            }
            if let Some(v_u16) = to_u16(v) {
                let _ = queue.push(v_u16);
            }
        }
    }
    if !found {
        return None;
    }
    let mut rev: FixedVec<usize, MAX_GRAPH_STATES> = FixedVec::new();
    let mut cur = goal;
    let mut steps = 0usize;
    while steps < MAX_GRAPH_STATES {
        let _ = rev.push(cur);
        if cur == start {
            break;
        }
        let p = parent[cur];
        if p == NONE_U16 {
            return None;
        }
        cur = usize::from(p);
        steps += 1;
    }
    let mut path: FixedVec<usize, MAX_GRAPH_STATES> = FixedVec::new();
    while let Some(node) = rev.pop() {
        let _ = path.push(node);
    }
    Some(path)
}

#[allow(clippy::too_many_arguments)]
fn build_minimal_lasso(
    graph: &MachineGraph<'_>,
    spec: &LivenessSpec<'_>,
    cycle_entry: usize,
    n: usize,
    prod_parent: &[u16; PROD_CAP],
    fair_excluded: &[bool; MAX_GRAPH_STATES],
    weak_fair_escape: &[bool; MAX_GRAPH_STATES],
    use_fairness: bool,
) -> LassoCounterexample {
    // 1. Reconstruct shortest prefix from `(entry, Searching)` to `(cycle_entry, Tracking)`.
    let mut rev_prod: FixedVec<usize, PROD_CAP> = FixedVec::new();
    let mut cur = n + cycle_entry;
    let mut steps = 0usize;
    while steps < PROD_CAP {
        let _ = rev_prod.push(cur);
        let p = prod_parent[cur];
        if p == NONE_U16 {
            break;
        }
        cur = usize::from(p);
        steps += 1;
    }

    let mut prefix: FixedVec<StateId, MAX_GRAPH_STATES> = FixedVec::new();
    let mut trigger_state = graph.states[cycle_entry].id;
    let mut saw_tracking = false;
    let mut last_pushed_state: Option<usize> = None;

    // Collect deduplicated state sequence `[entry, ..., cycle_entry]`, skipping the zero-step
    // phase switch `(u, Searching) -> (u, Tracking)`, then drop the trailing `cycle_entry` since
    // `cycle[0]` already begins at `cycle_entry`.
    while let Some(p) = rev_prod.pop() {
        let in_tracking = p >= n;
        let s_idx = if in_tracking { p - n } else { p };
        if in_tracking && !saw_tracking {
            saw_tracking = true;
            trigger_state = graph.states[s_idx].id;
        }
        if last_pushed_state != Some(s_idx) {
            let _ = prefix.push(graph.states[s_idx].id);
            last_pushed_state = Some(s_idx);
        }
    }
    let _ = prefix.pop();

    // 2. Extract shortest fair cycle starting and ending at `cycle_entry` inside `!fair_excluded`.
    let mut cycle_indices: FixedVec<usize, MAX_GRAPH_STATES> = FixedVec::new();
    let entry_id = graph.states[cycle_entry].id;

    // Check length-1 self-loop first when permitted by weak fairness.
    let self_loop_allowed = !weak_fair_escape[cycle_entry]
        && has_monitored_edge(graph, entry_id, entry_id, spec.include_cancel_edges);
    if self_loop_allowed {
        let _ = cycle_indices.push(cycle_entry);
    } else {
        // BFS from every non-excluded neighbor `w` of `cycle_entry` back to `cycle_entry`.
        let mut visited = [false; MAX_GRAPH_STATES];
        let mut parent = [NONE_U16; MAX_GRAPH_STATES];
        let mut queue: FixedVec<u16, MAX_GRAPH_STATES> = FixedVec::new();
        let entry_u16 = to_u16(cycle_entry).unwrap_or(0);

        for edge in graph.edges {
            if edge.from != entry_id {
                continue;
            }
            let Some(to_id) = edge_target(edge.kind, spec.include_cancel_edges) else {
                continue;
            };
            let Some(w) = find_state_idx(graph.states, to_id) else {
                continue;
            };
            if fair_excluded[w] || (w == cycle_entry && weak_fair_escape[cycle_entry]) {
                continue;
            }
            if !visited[w] {
                visited[w] = true;
                parent[w] = entry_u16;
                if let Some(w_u16) = to_u16(w) {
                    let _ = queue.push(w_u16);
                }
            }
        }

        let mut hit_prev: Option<usize> = None;
        let mut qh = 0usize;
        while hit_prev.is_none() && qh < queue.len() {
            let u_u16 = queue.as_slice()[qh];
            let u = usize::from(u_u16);
            qh += 1;
            let u_id = graph.states[u].id;
            for edge in graph.edges {
                if edge.from != u_id {
                    continue;
                }
                let Some(to_id) = edge_target(edge.kind, spec.include_cancel_edges) else {
                    continue;
                };
                let Some(v) = find_state_idx(graph.states, to_id) else {
                    continue;
                };
                if fair_excluded[v] {
                    continue;
                }
                if v == cycle_entry {
                    hit_prev = Some(u);
                    break;
                }
                if !visited[v] {
                    visited[v] = true;
                    parent[v] = u_u16;
                    if let Some(v_u16) = to_u16(v) {
                        let _ = queue.push(v_u16);
                    }
                }
            }
        }

        if let Some(mut cur_node) = hit_prev {
            let mut rev_cyc: FixedVec<usize, MAX_GRAPH_STATES> = FixedVec::new();
            let mut guard = 0usize;
            while guard < MAX_GRAPH_STATES {
                let _ = rev_cyc.push(cur_node);
                if cur_node == cycle_entry {
                    break;
                }
                let p = parent[cur_node];
                if p == NONE_U16 {
                    break;
                }
                cur_node = usize::from(p);
                guard += 1;
            }
            while let Some(idx) = rev_cyc.pop() {
                let _ = cycle_indices.push(idx);
            }
        } else {
            let _ = cycle_indices.push(cycle_entry);
        }
    }

    // 3. If a `StrongEdge` rule targets an in-subgraph state and `from` lies on `cycle_indices`
    //    without traversing `(from, label)`, splice in the shortest fair detour `from -> to ~~> from`.
    if use_fairness {
        for rule in spec.fairness {
            let FairnessRule::StrongEdge { from, label } = *rule else {
                continue;
            };
            let Some(from_idx) = find_state_idx(graph.states, from) else {
                continue;
            };
            let Some(pos_in_cyc) = cycle_indices.as_slice().iter().position(|&x| x == from_idx)
            else {
                continue;
            };
            let cyc_len = cycle_indices.len();
            let mut already_taken = false;
            for i in 0..cyc_len {
                if cycle_indices.as_slice()[i] == from_idx {
                    let next_id = graph.states[cycle_indices.as_slice()[(i + 1) % cyc_len]].id;
                    let matched = graph.edges.iter().any(|e| {
                        e.from == from
                            && e.label == label
                            && edge_target(e.kind, spec.include_cancel_edges) == Some(next_id)
                    });
                    if matched {
                        already_taken = true;
                        break;
                    }
                }
            }
            if already_taken {
                continue;
            }
            // Find an allowed target `to_idx` of `(from, label)` with a return path to `from_idx`.
            let mut detour: Option<FixedVec<usize, MAX_GRAPH_STATES>> = None;
            for edge in graph.edges {
                if edge.from != from || edge.label != label {
                    continue;
                }
                if let Some(to_id) = edge_target(edge.kind, spec.include_cancel_edges)
                    && let Some(to_idx) = find_state_idx(graph.states, to_id)
                    && !fair_excluded[to_idx]
                    && let Some(ret) = shortest_path_in_allowed(
                        graph,
                        to_idx,
                        from_idx,
                        fair_excluded,
                        spec.include_cancel_edges,
                    )
                {
                    detour = Some(ret);
                    break;
                }
            }
            if let Some(ret_path) = detour {
                let mut rebuilt: FixedVec<usize, MAX_GRAPH_STATES> = FixedVec::new();
                for (i, &node) in cycle_indices.as_slice().iter().enumerate() {
                    let _ = rebuilt.push(node);
                    if i == pos_in_cyc {
                        for &step in ret_path.as_slice() {
                            let _ = rebuilt.push(step);
                        }
                    }
                }
                cycle_indices = rebuilt;
            }
        }
    }

    let mut cycle: FixedVec<StateId, MAX_GRAPH_STATES> = FixedVec::new();
    for &idx in cycle_indices.as_slice() {
        let _ = cycle.push(graph.states[idx].id);
    }

    LassoCounterexample { trigger_state, prefix, cycle }
}
