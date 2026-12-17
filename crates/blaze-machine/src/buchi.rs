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
//! 4. **Bounded lasso extraction:** on violation, iterative BFS extracts the shortest prefix from
//!    `entry` through a trigger request state into the cycle and a cycle extended with fair detours, returning
//!    [`LassoCounterexample`] with an independent [`LassoCounterexample::verify`] oracle. On
//!    success, mints [`LivenessProof`].

use crate::fixed::FixedVec;
use crate::graph::{EdgeKind, MAX_GRAPH_STATES, MachineGraph, StateId, StateNode};
use crate::planted::{NoPlant, Planted, Plants};

const NONE_U16: u16 = u16::MAX;
const PROD_CAP: usize = MAX_GRAPH_STATES * 2;
// Every worklist enqueues each dense index at most once. Even the largest product
// index must fit below the sentinel used by parent links.
const _: () = assert!(PROD_CAP <= 65_535);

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

/// Lasso counterexample witnessing a fair violation of `G(request => F accepting)`:
/// the infinite run `prefix ++ cycle ++ cycle ++ ...` starts at `graph.entry`, enters
/// `trigger_state`, and loops forever in `cycle` without ever visiting an accepting state while
/// obeying all fairness rules.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct LassoCounterexample {
    /// The marked request/wait state whose liveness obligation is starved.
    pub trigger_state: StateId,
    /// Shortest path from `graph.entry` up to (but not including) `cycle[0]`.
    pub prefix: FixedVec<StateId, MAX_GRAPH_STATES>,
    /// Non-empty fair cycle `[c_0, ..., c_{k-1}]` containing zero accepting states.
    pub cycle: FixedVec<StateId, MAX_GRAPH_STATES>,
}

impl LassoCounterexample {
    /// Independent counterexample oracle: confirms every step in `prefix` and `cycle` is a valid
    /// transition of `graph`, `prefix` starts at `graph.entry` and enters `trigger_state` without
    /// discharging it before `cycle`, `cycle` contains zero accepting states, and `cycle` obeys
    /// every [`FairnessRule`] in `spec`.
    pub fn verify(&self, graph: &MachineGraph<'_>, spec: &LivenessSpec<'_>) -> bool {
        let cycle = self.cycle.as_slice();
        // Matching raw edge IDs alone could certify a cycle through undeclared states.
        if cycle.is_empty() || validate_inputs(graph, spec, None, true).is_err() {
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
        if let Some(&last_pre) = prefix.last() {
            if !has_monitored_edge(graph, last_pre, cycle[0], spec.include_cancel_edges) {
                return false;
            }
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
                            if e.from == from && e.label == label
                                && monitored(e.kind, spec.include_cancel_edges)
                            {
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
                    if cycle.iter().all(|&id| id == state)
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
    /// A starving cycle exists but the fixed-size witness cannot hold its expansion.
    WitnessLimit,
    SpecCountOverflow { accepting: usize, fairness: usize },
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

// Terminal outcomes enable fairness even though they have no successor state.
fn monitored(kind: EdgeKind, include_cancel: bool) -> bool {
    match kind {
        EdgeKind::CancelCleanup { .. } => include_cancel,
        EdgeKind::Ask { .. } | EdgeKind::Done | EdgeKind::Fail | EdgeKind::Abandon => true,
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
            EdgeKind::Ask { .. } | EdgeKind::CancelCleanup { .. } => {}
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
    verify_liveness(graph, spec, None, NoPlant)
}

/// Verifies Büchi fair liveness of `graph` against `spec` through the [`Planted`] seam.
#[inline]
pub fn verify_buchi_liveness_with<P: Planted<BuchiPlant>>(
    graph: &MachineGraph<'_>,
    spec: &LivenessSpec<'_>,
    plant: P,
) -> Result<LivenessProof, BuchiError> {
    verify_liveness(graph, spec, None, plant)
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
    verify_liveness(graph, spec, Some(terminal_states), plant)
}

struct LivenessInputs {
    entry_idx: usize,
    is_terminal: [bool; MAX_GRAPH_STATES],
    is_accepting: [bool; MAX_GRAPH_STATES],
    is_request: [bool; MAX_GRAPH_STATES],
    weak_fair_escape: [bool; MAX_GRAPH_STATES],
    accepting_states_count: u16,
    fairness_rules_count: u16,
}

fn validate_inputs(
    graph: &MachineGraph<'_>,
    spec: &LivenessSpec<'_>,
    terminal_states: Option<&[StateId]>,
    use_fairness: bool,
) -> Result<LivenessInputs, BuchiError> {
    let n = graph.states.len();
    let accepting = spec.accepting_states.len();
    let fairness = spec.fairness.len();
    let (Some(accepting_states_count), Some(fairness_rules_count)) =
        (to_u16(accepting), to_u16(fairness))
    else {
        return Err(BuchiError::SpecCountOverflow { accepting, fairness });
    };
    if n > MAX_GRAPH_STATES {
        return Err(BuchiError::TooManyStates { count: n, max: MAX_GRAPH_STATES });
    }
    for (i, state) in graph.states.iter().enumerate() {
        if graph.states[i + 1..].iter().any(|other| other.id == state.id) {
            return Err(BuchiError::DuplicateStateId(state.id));
        }
    }
    let Some(entry_idx) = find_state_idx(graph.states, graph.entry) else {
        return Err(BuchiError::InvalidEntry(graph.entry));
    };

    let mut is_terminal = [false; MAX_GRAPH_STATES];
    for &tid in terminal_states.unwrap_or(&[]) {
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
        if let EdgeKind::Ask { to } | EdgeKind::CancelCleanup { to } = edge.kind {
            if find_state_idx(graph.states, to).is_none() {
                return Err(BuchiError::InvalidEdgeTarget { from: edge.from, to });
            }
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

    Ok(LivenessInputs {
        entry_idx,
        is_terminal,
        is_accepting,
        is_request,
        weak_fair_escape,
        accepting_states_count,
        fairness_rules_count,
    })
}

fn verify_liveness<P: Planted<BuchiPlant>>(
    graph: &MachineGraph<'_>,
    spec: &LivenessSpec<'_>,
    terminal_states: Option<&[StateId]>,
    plant: P,
) -> Result<LivenessProof, BuchiError> {
    let n = graph.states.len();
    let use_fairness = !plant.has(BuchiPlant::IgnoreFairness);
    let LivenessInputs {
        entry_idx,
        is_terminal,
        is_accepting,
        is_request,
        weak_fair_escape,
        accepting_states_count,
        fairness_rules_count,
    } = validate_inputs(graph, spec, terminal_states, use_fairness)?;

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
            if terminal_states.is_some()
                && !is_terminal[u]
                && !graph.edges.iter().any(|e| {
                    e.from == graph.states[u].id && monitored(e.kind, spec.include_cancel_edges)
                })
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
                let mut attempted = [false; MAX_GRAPH_STATES];
                for edge in graph.edges {
                    if edge.from != from || edge.label != label {
                        continue;
                    }
                    if !monitored(edge.kind, spec.include_cancel_edges) {
                        continue;
                    }
                    rule_enabled = true;
                    let Some(to_id) = edge_target(edge.kind, spec.include_cancel_edges) else {
                        continue;
                    };
                    let Some(to_idx) = find_state_idx(graph.states, to_id) else {
                        return Err(BuchiError::InvalidEdgeTarget { from, to: to_id });
                    };
                    if attempted[to_idx] {
                        continue;
                    }
                    attempted[to_idx] = true;
                    if shortest_path_in_allowed(
                        graph, to_idx, from_idx, &fair_excluded, spec.include_cancel_edges,
                    ).is_some() {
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
                            let lasso = build_lasso(
                                graph,
                                spec,
                                v,
                                &prod_parent,
                                &fair_excluded,
                                &weak_fair_escape,
                                use_fairness,
                            )?;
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
        accepting_states_count,
        fairness_rules_count: if use_fairness { fairness_rules_count } else { 0 },
    })
}

fn shortest_path_in_allowed(
    graph: &MachineGraph<'_>,
    start: usize,
    goal: usize,
    excluded: &[bool; MAX_GRAPH_STATES],
    include_cancel: bool,
) -> Option<FixedVec<usize, MAX_GRAPH_STATES>> {
    if excluded[start] || excluded[goal] {
        return None;
    }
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

fn build_lasso(
    graph: &MachineGraph<'_>,
    spec: &LivenessSpec<'_>,
    cycle_entry: usize,
    prod_parent: &[u16; PROD_CAP],
    fair_excluded: &[bool; MAX_GRAPH_STATES],
    weak_fair_escape: &[bool; MAX_GRAPH_STATES],
    use_fairness: bool,
) -> Result<LassoCounterexample, BuchiError> {
    let n = graph.states.len();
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

    // Collect deduplicated state sequence `[entry, ..., cycle_entry]`, skipping the zero-step
    // phase switch and the trailing `cycle_entry` since
    // `cycle[0]` already begins at `cycle_entry`.
    while let Some(p) = rev_prod.pop() {
        let in_tracking = p >= n;
        let s_idx = if in_tracking { p - n } else { p };
        if in_tracking && !saw_tracking {
            saw_tracking = true;
            trigger_state = graph.states[s_idx].id;
        }
        if p == n + cycle_entry {
            break;
        }
        if !in_tracking && rev_prod.last() == Some(&(n + p)) {
            continue;
        }
        prefix.push(graph.states[s_idx].id).map_err(|_| BuchiError::WitnessLimit)?;
    }

    // 2. Extract shortest base cycle starting and ending at `cycle_entry` inside `!fair_excluded`.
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
        let entry_u16 = to_u16(cycle_entry).ok_or(BuchiError::WitnessLimit)?;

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
            return Err(BuchiError::WitnessLimit);
        }
    }

    // A detour may introduce sources whose rules appeared earlier. Each splice preserves
    // every prior edge and adds at least one step, so capacity bounds the fixpoint.
    for _ in 0..=MAX_GRAPH_STATES {
        if !use_fairness {
            break;
        }
        let old_len = cycle_indices.len();
        for rule in spec.fairness {
            let FairnessRule::StrongEdge { from, label } = *rule else {
                continue;
            };
            let nodes = cycle_indices.as_slice();
            let Some(pos) = nodes.iter().position(|&idx| graph.states[idx].id == from) else {
                continue;
            };
            let mut detour = None;
            let mut taken = false;
            let mut attempted = [false; MAX_GRAPH_STATES];
            for edge in graph.edges {
                if edge.from != from || edge.label != label {
                    continue;
                }
                let Some(to) = edge_target(edge.kind, spec.include_cancel_edges) else {
                    continue;
                };
                let Some(target) = find_state_idx(graph.states, to) else {
                    return Err(BuchiError::InvalidEdgeTarget { from, to });
                };
                if attempted[target] {
                    continue;
                }
                attempted[target] = true;
                if nodes.iter().enumerate().any(|(i, &idx)| {
                    idx == nodes[pos] && nodes[(i + 1) % nodes.len()] == target
                }) {
                    taken = true;
                    break;
                }
                if detour.is_none() {
                    detour = shortest_path_in_allowed(
                        graph, target, nodes[pos], fair_excluded, spec.include_cancel_edges,
                    );
                }
            }
            if taken {
                continue;
            }
            if let Some(path) = detour {
                let mut rebuilt: FixedVec<usize, MAX_GRAPH_STATES> = FixedVec::new();
                for (i, &node) in nodes.iter().enumerate() {
                    rebuilt.push(node).map_err(|_| BuchiError::WitnessLimit)?;
                    if i == pos {
                        for &step in path.as_slice() {
                            rebuilt.push(step).map_err(|_| BuchiError::WitnessLimit)?;
                        }
                    }
                }
                cycle_indices = rebuilt;
            }
        }
        if cycle_indices.len() == old_len {
            break;
        }
    }

    let mut cycle: FixedVec<StateId, MAX_GRAPH_STATES> = FixedVec::new();
    for &idx in cycle_indices.as_slice() {
        cycle.push(graph.states[idx].id).map_err(|_| BuchiError::WitnessLimit)?;
    }

    Ok(LassoCounterexample { trigger_state, prefix, cycle })
}
