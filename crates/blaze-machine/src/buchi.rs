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
use self::BuchiError::WitnessLimit;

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
        let Some(&entry) = cycle.first() else {
            return false;
        };
        if validate_inputs(graph, spec, None, true).is_err() {
            return false;
        }
        let prefix = self.prefix.as_slice();

        // 1. Verify start state is `graph.entry`.
        let start = prefix.first().copied().unwrap_or(entry);
        if start != graph.entry {
            return false;
        }

        // 2. Verify all consecutive prefix edges and `prefix.last() -> cycle[0]`.
        for (&from, &to) in prefix.iter().zip(prefix.iter().skip(1).chain(cycle)) {
            if !has_monitored_edge(graph, from, to, spec.include_cancel_edges) {
                return false;
            }
        }

        // 3. Verify all cycle edges `c_i -> c_{(i+1) % k}`.
        for (&from, &next) in cycle_edges(cycle) {
            if !has_monitored_edge(graph, from, next, spec.include_cancel_edges) {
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
                            for (&state, &next) in cycle_edges(cycle) {
                                if state == from {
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
    /// A fixed-size witness, worklist or parent link cannot hold the search.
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
fn cycle_edges<T>(nodes: &[T]) -> impl Iterator<Item = (&T, &T)> {
    nodes.iter().zip(nodes.iter().cycle().skip(1))
}

// Worklist entries also serve as parent links. Reserve the sentinel even
// if the graph bound grows beyond the current product capacity.
fn dense_index(val: usize) -> Result<u16, BuchiError> {
    match u16::try_from(val) {
        Ok(NONE_U16) | Err(_) => Err(WitnessLimit),
        Ok(index) => Ok(index),
    }
}

// A failed push has exactly one cause. The rejected value is a copy of
// search state, never an outstanding resource or an independent error.
fn witness_full<T: Copy>(_: crate::Full<T>) -> BuchiError {
    WitnessLimit
}

fn read<T: Copy>(items: &[T], index: usize) -> Result<T, BuchiError> {
    items.get(index).copied().ok_or(WitnessLimit)
}

fn mark(flags: &mut [bool], index: usize) -> Result<bool, BuchiError> {
    let slot = flags.get_mut(index).ok_or(WitnessLimit)?;
    Ok(!core::mem::replace(slot, true))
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
    let (Ok(accepting_states_count), Ok(fairness_rules_count)) =
        (u16::try_from(accepting), u16::try_from(fairness))
    else {
        return Err(BuchiError::SpecCountOverflow { accepting, fairness });
    };
    if n > MAX_GRAPH_STATES {
        return Err(BuchiError::TooManyStates { count: n, max: MAX_GRAPH_STATES });
    }
    let mut states = graph.states.iter();
    while let Some(state) = states.next() {
        if states.as_slice().iter().any(|other| other.id == state.id) {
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
        mark(&mut is_terminal, idx)?;
    }

    for edge in graph.edges {
        let Some(src_idx) = find_state_idx(graph.states, edge.from) else {
            return Err(BuchiError::InvalidEdgeSource(edge.from));
        };
        if read(&is_terminal, src_idx)? {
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
        mark(&mut is_accepting, idx)?;
    }

    let mut is_request = [false; MAX_GRAPH_STATES];
    if spec.request_states.is_empty() {
        for (request, accepting) in is_request.iter_mut().zip(is_accepting.iter()).take(n) {
            *request = !*accepting;
        }
    } else {
        for &id in spec.request_states {
            let Some(idx) = find_state_idx(graph.states, id) else {
                return Err(BuchiError::InvalidSpecState(id));
            };
            mark(&mut is_request, idx)?;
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
                    mark(&mut weak_fair_escape, idx)?;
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

    mark(&mut prod_visited, entry_idx)?;
    prod_queue.push(dense_index(entry_idx)?).map_err(witness_full)?;

    let mut q_head = 0usize;
    while let Some(&p_u16) = prod_queue.as_slice().get(q_head) {
        let p = usize::from(p_u16);
        q_head = q_head.strict_add(1);

        let in_tracking = p >= n;
        let u = if in_tracking { p.abs_diff(n) } else { p };
        let u_id = read(graph.states, u)?.id;

        if !in_tracking && read(&is_request, u)? && !read(&is_accepting, u)? {
            let track_p = n.checked_add(u).ok_or(WitnessLimit)?;
            if mark(&mut prod_visited, track_p)? {
                *prod_parent.get_mut(track_p).ok_or(WitnessLimit)? = p_u16;
                prod_queue.push(dense_index(track_p)?).map_err(witness_full)?;
            }
        }

        for edge in graph.edges {
            if edge.from != u_id {
                continue;
            }
            let Some(to_id) = edge_target(edge.kind, spec.include_cancel_edges) else {
                continue;
            };
            let v = find_state_idx(graph.states, to_id)
                .ok_or(BuchiError::InvalidEdgeTarget { from: u_id, to: to_id })?;
            if in_tracking && read(&is_accepting, v)? {
                continue;
            }
            let next_p = if in_tracking { n.checked_add(v).ok_or(WitnessLimit)? } else { v };
            if mark(&mut prod_visited, next_p)? {
                *prod_parent.get_mut(next_p).ok_or(WitnessLimit)? = p_u16;
                prod_queue.push(dense_index(next_p)?).map_err(witness_full)?;
            }
        }
    }

    let mut states_explored: u16 = 0;
    let mut request_monitored: u16 = 0;
    let tracking_reachable = prod_visited.get(n..).ok_or(WitnessLimit)?;
    for (u, state) in graph.states.iter().enumerate() {
        if read(&prod_visited, u)? {
            states_explored = states_explored.saturating_add(1);
            if read(&is_request, u)? {
                request_monitored = request_monitored.saturating_add(1);
            }
            if terminal_states.is_some()
                && !read(&is_terminal, u)?
                && !graph.edges.iter().any(|e| {
                    e.from == state.id && monitored(e.kind, spec.include_cancel_edges)
                })
            {
                return Err(BuchiError::DeadNonTerminalState(state.id));
            }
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
                let from_idx = find_state_idx(graph.states, from)
                    .ok_or(BuchiError::InvalidSpecState(from))?;
                if read(&fair_excluded, from_idx)? {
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
                    if !mark(&mut attempted, to_idx)? {
                        continue;
                    }
                    if shortest_path_in_allowed(
                        graph, to_idx, from_idx, &fair_excluded, spec.include_cancel_edges,
                    )?.is_some() {
                        can_cycle_via_fair_edge = true;
                        break;
                    }
                }
                if rule_enabled && !can_cycle_via_fair_edge {
                    mark(&mut fair_excluded, from_idx)?;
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
        if !read(tracking_reachable, root)? || read(&fair_excluded, root)?
            || !mark(&mut blue_visited, root)?
        {
            continue;
        }
        mark(&mut on_blue_stack, root)?;
        blue_visits = blue_visits.saturating_add(1);
        blue_stack.push((dense_index(root)?, 0)).map_err(witness_full)?;

        while let Some(&(u_u16, edge_cursor)) = blue_stack.last() {
            let u = usize::from(u_u16);
            let u_id = read(graph.states, u)?.id;
            let mut advanced = false;
            let mut next_cursor = edge_cursor;

            while let Some(edge) = graph.edges.get(next_cursor) {
                next_cursor = next_cursor.strict_add(1);
                if edge.from != u_id {
                    continue;
                }
                let Some(to_id) = edge_target(edge.kind, spec.include_cancel_edges) else {
                    continue;
                };
                let v = find_state_idx(graph.states, to_id)
                    .ok_or(BuchiError::InvalidEdgeTarget { from: u_id, to: to_id })?;
                if read(&fair_excluded, v)? || !read(tracking_reachable, v)? {
                    continue;
                }
                if mark(&mut blue_visited, v)? {
                    blue_stack.as_mut_slice().last_mut().ok_or(WitnessLimit)?.1 = next_cursor;
                    mark(&mut on_blue_stack, v)?;
                    blue_visits = blue_visits.saturating_add(1);
                    blue_stack.push((dense_index(v)?, 0)).map_err(witness_full)?;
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
                red_stack.push((u_u16, 0)).map_err(witness_full)?;

                while let Some(&(r_u16, r_cursor)) = red_stack.last() {
                    let r = usize::from(r_u16);
                    let r_id = read(graph.states, r)?.id;
                    let mut r_advanced = false;
                    let mut r_next = r_cursor;

                    while let Some(edge) = graph.edges.get(r_next) {
                        r_next = r_next.strict_add(1);
                        if edge.from != r_id {
                            continue;
                        }
                        let Some(to_id) = edge_target(edge.kind, spec.include_cancel_edges) else {
                            continue;
                        };
                        let v = find_state_idx(graph.states, to_id)
                            .ok_or(BuchiError::InvalidEdgeTarget { from: r_id, to: to_id })?;
                        if read(&fair_excluded, v)? {
                            continue;
                        }
                        // Weak fairness justice: skip a pure self-loop `r -> r` when `r` has an
                        // escape edge; any length >= 2 cycle through `r` still closes with `r != v`.
                        if v == r && read(&weak_fair_escape, r)? {
                            continue;
                        }
                        if v == u || read(&on_blue_stack, v)? {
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
                        if mark(&mut red_visited, v)? {
                            red_stack.as_mut_slice().last_mut().ok_or(WitnessLimit)?.1 = r_next;
                            red_visits = red_visits.saturating_add(1);
                            red_stack.push((dense_index(v)?, 0)).map_err(witness_full)?;
                            r_advanced = true;
                            break;
                        }
                    }

                    if !r_advanced {
                        let _ = red_stack.pop().ok_or(WitnessLimit)?;
                    }
                }
                mark(&mut red_visited, u)?;
            }

            *on_blue_stack.get_mut(u).ok_or(WitnessLimit)? = false;
            let _ = blue_stack.pop().ok_or(WitnessLimit)?;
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
) -> Result<Option<FixedVec<usize, MAX_GRAPH_STATES>>, BuchiError> {
    if read(excluded, start)? || read(excluded, goal)? {
        return Ok(None);
    }
    let mut visited = [false; MAX_GRAPH_STATES];
    let mut parent = [NONE_U16; MAX_GRAPH_STATES];
    let mut queue: FixedVec<u16, MAX_GRAPH_STATES> = FixedVec::new();
    mark(&mut visited, start)?;
    queue.push(dense_index(start)?).map_err(witness_full)?;
    let mut found = start == goal;
    let mut qh = 0usize;
    while !found && qh < queue.len() {
        let u_u16 = read(queue.as_slice(), qh)?;
        let u = usize::from(u_u16);
        qh = qh.strict_add(1);
        let u_id = read(graph.states, u)?.id;
        for edge in graph.edges {
            if edge.from != u_id {
                continue;
            }
            let Some(to_id) = edge_target(edge.kind, include_cancel) else {
                continue;
            };
            let v = find_state_idx(graph.states, to_id)
                .ok_or(BuchiError::InvalidEdgeTarget { from: u_id, to: to_id })?;
            if read(excluded, v)? || !mark(&mut visited, v)? {
                continue;
            }
            *parent.get_mut(v).ok_or(WitnessLimit)? = u_u16;
            if v == goal {
                found = true;
                break;
            }
            queue.push(dense_index(v)?).map_err(witness_full)?;
        }
    }
    if !found {
        return Ok(None);
    }
    let mut rev: FixedVec<usize, MAX_GRAPH_STATES> = FixedVec::new();
    let mut cur = goal;
    loop {
        rev.push(cur).map_err(witness_full)?;
        if cur == start {
            break;
        }
        let p = read(&parent, cur)?;
        if p == NONE_U16 {
            return Err(WitnessLimit);
        }
        cur = usize::from(p);
    }
    rev.as_mut_slice().reverse();
    Ok(Some(rev))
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
    let tracking_entry = n.checked_add(cycle_entry).ok_or(WitnessLimit)?;
    let mut cur = tracking_entry;
    loop {
        rev_prod.push(cur).map_err(witness_full)?;
        let p = read(prod_parent, cur)?;
        if p == NONE_U16 {
            break;
        }
        cur = usize::from(p);
    }

    let mut prefix: FixedVec<StateId, MAX_GRAPH_STATES> = FixedVec::new();
    let entry_id = read(graph.states, cycle_entry)?.id;
    let mut trigger_state = entry_id;
    let mut saw_tracking = false;

    // Collect deduplicated state sequence `[entry, ..., cycle_entry]`, skipping the zero-step
    // phase switch and the trailing `cycle_entry` since
    // `cycle[0]` already begins at `cycle_entry`.
    while let Some(p) = rev_prod.pop() {
        let in_tracking = p >= n;
        let s_idx = if in_tracking { p.abs_diff(n) } else { p };
        if in_tracking && !saw_tracking {
            saw_tracking = true;
            trigger_state = read(graph.states, s_idx)?.id;
        }
        if p == tracking_entry {
            break;
        }
        if !in_tracking && rev_prod.last() == Some(&n.checked_add(p).ok_or(WitnessLimit)?) {
            continue;
        }
        prefix.push(read(graph.states, s_idx)?.id).map_err(witness_full)?;
    }

    // 2. Extract shortest base cycle starting and ending at `cycle_entry` inside `!fair_excluded`.
    let mut cycle_indices: FixedVec<usize, MAX_GRAPH_STATES> = FixedVec::new();

    // Check length-1 self-loop first when permitted by weak fairness.
    let weak_escape = read(weak_fair_escape, cycle_entry)?;
    let self_loop_allowed = !weak_escape
        && has_monitored_edge(graph, entry_id, entry_id, spec.include_cancel_edges);
    if self_loop_allowed {
        cycle_indices.push(cycle_entry).map_err(witness_full)?;
    } else {
        // BFS from every non-excluded neighbor `w` of `cycle_entry` back to `cycle_entry`.
        let mut visited = [false; MAX_GRAPH_STATES];
        let mut parent = [NONE_U16; MAX_GRAPH_STATES];
        let mut queue: FixedVec<u16, MAX_GRAPH_STATES> = FixedVec::new();
        let entry_u16 = dense_index(cycle_entry)?;

        for edge in graph.edges {
            if edge.from != entry_id {
                continue;
            }
            let Some(to_id) = edge_target(edge.kind, spec.include_cancel_edges) else {
                continue;
            };
            let w = find_state_idx(graph.states, to_id)
                .ok_or(BuchiError::InvalidEdgeTarget { from: entry_id, to: to_id })?;
            if read(fair_excluded, w)? || (w == cycle_entry && weak_escape) {
                continue;
            }
            if mark(&mut visited, w)? {
                *parent.get_mut(w).ok_or(WitnessLimit)? = entry_u16;
                queue.push(dense_index(w)?).map_err(witness_full)?;
            }
        }

        let mut hit_prev: Option<usize> = None;
        let mut qh = 0usize;
        while hit_prev.is_none() && qh < queue.len() {
            let u_u16 = read(queue.as_slice(), qh)?;
            let u = usize::from(u_u16);
            qh = qh.strict_add(1);
            let u_id = read(graph.states, u)?.id;
            for edge in graph.edges {
                if edge.from != u_id {
                    continue;
                }
                let Some(to_id) = edge_target(edge.kind, spec.include_cancel_edges) else {
                    continue;
                };
                let v = find_state_idx(graph.states, to_id)
                    .ok_or(BuchiError::InvalidEdgeTarget { from: u_id, to: to_id })?;
                if read(fair_excluded, v)? {
                    continue;
                }
                if v == cycle_entry {
                    hit_prev = Some(u);
                    break;
                }
                if mark(&mut visited, v)? {
                    *parent.get_mut(v).ok_or(WitnessLimit)? = u_u16;
                    queue.push(dense_index(v)?).map_err(witness_full)?;
                }
            }
        }

        let mut cur_node = hit_prev.ok_or(WitnessLimit)?;
        loop {
            cycle_indices.push(cur_node).map_err(witness_full)?;
            if cur_node == cycle_entry {
                break;
            }
            cur_node = usize::from(read(&parent, cur_node)?);
        }
        cycle_indices.as_mut_slice().reverse();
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
            let source = find_state_idx(graph.states, from)
                .ok_or(BuchiError::InvalidSpecState(from))?;
            let Some(pos) = nodes.iter().position(|&idx| idx == source) else {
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
                if !mark(&mut attempted, target)? {
                    continue;
                }
                if cycle_edges(nodes).any(|(&a, &b)| a == source && b == target) {
                    taken = true;
                    break;
                }
                if detour.is_none() {
                    detour = shortest_path_in_allowed(
                        graph, target, source, fair_excluded, spec.include_cancel_edges,
                    )?;
                }
            }
            if taken {
                continue;
            }
            if let Some(path) = detour {
                let mut rebuilt: FixedVec<usize, MAX_GRAPH_STATES> = FixedVec::new();
                for (i, &node) in nodes.iter().enumerate() {
                    rebuilt.push(node).map_err(witness_full)?;
                    if i == pos {
                        for &step in path.as_slice() {
                            rebuilt.push(step).map_err(witness_full)?;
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
        cycle.push(read(graph.states, idx)?.id).map_err(witness_full)?;
    }

    Ok(LassoCounterexample { trigger_state, prefix, cycle })
}
