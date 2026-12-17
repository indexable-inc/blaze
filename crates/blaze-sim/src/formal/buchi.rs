//! Generalized & standard Büchi liveness automata with iterative nested-DFS lasso detection.
//!
//! Pure `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]` liveness model checker:
//!
//! - Represents both standard Büchi automata (`acceptance_sets == 1`) and transition/state
//!   Generalized Büchi Automata (TGBA/GBA, `acceptance_sets` in `1..=64`) with automatic
//!   product-space degeneralization (`counter ∈ 0..=acceptance_sets`, accepting iff
//!   `counter == acceptance_sets`).
//! - Runs an **explicit iterative Courcoubetis-Vardi-Wolper (CVW) Nested-DFS** (with the
//!   Schwoon-Esparza on-stack early cycle detection optimization, zero recursion) over the
//!   product graph of any [`TransitionSystem`] and negation [`BuchiAutomaton`].
//! - Distinguishes genuine progress (`LivenessOutcome::Holds`) from starvation/livelock lassos
//!   (`LivenessOutcome::Violated(LassoCounterexample { prefix, cycle })`).
//! - Provides ready-made negation automata for `G(req -> F resp)`, weakly-fair
//!   `(∧_i GF fair_i) -> G(req -> F resp)`, and `GF p`, plus [`check_trace_lasso`] for direct
//!   lasso checking over recorded DST traces.
//! - Zero stored allocators (`CompactVec` + `Alloc` + `DropWith`), zero `core::fmt`,
//!   zero `as` casts.

#![blaze::sans_io]

use blaze_own::{Alloc, DropWith, LinearGuard, cap::CompactVec};

/// Maximum number of atomic propositions in one [`PropMask`].
pub const MAX_PROPS: u8 = 64;

/// Maximum number of generalized Büchi acceptance sets supported (`u64` mask).
pub const MAX_ACCEPTANCE_SETS: u8 = 64;

/// Bitmask of atomic propositions holding in a system state.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct PropMask(u64);

impl PropMask {
    /// No propositions hold.
    pub const EMPTY: PropMask = PropMask(0);

    /// Wraps a raw 64-bit proposition mask.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn from_bits(bits: u64) -> PropMask {
        PropMask(bits)
    }

    /// Underlying 64-bit mask.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn bits(self) -> u64 {
        self.0
    }

    /// Singleton mask for proposition index `bit` (`0..64`).
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub fn bit(bit: u8) -> Result<PropMask, BuchiError> {
        if bit >= MAX_PROPS {
            return Err(BuchiError::PropBitOutOfRange { bit });
        }
        Ok(PropMask(1u64.wrapping_shl(u32::from(bit))))
    }

    /// Union `self | other`.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn union(self, other: PropMask) -> PropMask {
        PropMask(self.0 | other.0)
    }

    /// Whether all bits in `other` are set in `self`.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn contains(self, other: PropMask) -> bool {
        (self.0 & other.0) == other.0
    }
}

/// Propositional guard on a Büchi automaton transition: `required ⊆ props` and
/// `forbidden ∩ props == ∅`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct PropGuard {
    /// Atomic propositions that MUST hold.
    pub required: PropMask,
    /// Atomic propositions that MUST NOT hold.
    pub forbidden: PropMask,
}

impl PropGuard {
    /// Unconditional guard satisfied by every state.
    pub const TRUE: PropGuard = PropGuard { required: PropMask::EMPTY, forbidden: PropMask::EMPTY };

    /// Constructs a guard requiring `required` and forbidding `forbidden`.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn new(required: PropMask, forbidden: PropMask) -> PropGuard {
        PropGuard { required, forbidden }
    }

    /// Evaluates this guard against `props`.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn matches(self, props: PropMask) -> bool {
        (props.0 & self.required.0) == self.required.0 && (props.0 & self.forbidden.0) == 0
    }
}

/// State identifier inside a [`BuchiAutomaton`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct BuchiState(pub u16);

/// One directed transition in a [`BuchiAutomaton`].
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct BuchiTransition {
    /// Source Büchi state.
    pub from: BuchiState,
    /// Propositional guard evaluated on the current system state.
    pub guard: PropGuard,
    /// Target Büchi state.
    pub to: BuchiState,
    /// Bitmask of generalized acceptance sets satisfied by taking this transition (bit `k` = `F_k`).
    pub accept_mask: u64,
}

/// Construction or runtime error in the Büchi liveness engine.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum BuchiError {
    /// `acceptance_sets` exceeded [`MAX_ACCEPTANCE_SETS`].
    TooManyAcceptanceSets { count: u8, max: u8 },
    /// A proposition bit index was `>= 64`.
    PropBitOutOfRange { bit: u8 },
    /// Referenced a [`BuchiState`] outside `0..state_count`.
    InvalidState { state: BuchiState, state_count: u16 },
    /// Automaton state table exceeded `u16::MAX`.
    TooManyStates,
    /// The trace has no state at the requested start of its repeating cycle.
    InvalidLoopStart { loop_start: usize, trace_len: usize },
    /// The trace check reached an exploration limit before returning a verdict.
    BoundExceeded { product_states: usize, transitions: usize },
    /// Underlying explicit allocator refused growth.
    AllocFailure,
}

/// Explicit zero-stored-allocator Generalized/Standard Büchi Automaton (TGBA/GBA/NBA).
#[blaze::linear]
pub struct BuchiAutomaton {
    state_count: u16,
    acceptance_sets: u8,
    initial_states: CompactVec<BuchiState>,
    state_accept_masks: CompactVec<u64>,
    transitions: CompactVec<BuchiTransition>,
}

impl BuchiAutomaton {
    /// Creates an empty Büchi automaton with `acceptance_sets` generalized acceptance conditions
    /// (`1` for standard Büchi, `2..=64` for Generalized Büchi, `0` for all-accepting).
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn new(acceptance_sets: u8) -> Result<BuchiAutomaton, BuchiError> {
        if acceptance_sets > MAX_ACCEPTANCE_SETS {
            return Err(BuchiError::TooManyAcceptanceSets {
                count: acceptance_sets,
                max: MAX_ACCEPTANCE_SETS,
            });
        }
        Ok(BuchiAutomaton {
            state_count: 0,
            acceptance_sets,
            initial_states: CompactVec::new(),
            state_accept_masks: CompactVec::new(),
            transitions: CompactVec::new(),
        })
    }

    /// Adds a state with state-level acceptance mask `accept_mask`, returning its [`BuchiState`].
    pub fn add_state(
        &mut self,
        accept_mask: u64,
        is_initial: bool,
    ) -> Result<BuchiState, BuchiError> using alloc: Alloc<'_> {
        if self.state_count == u16::MAX {
            return Err(BuchiError::TooManyStates);
        }
        let id = BuchiState(self.state_count);
        self.state_accept_masks
            .try_push(accept_mask)
            .map_err(|_| BuchiError::AllocFailure)?;
        if is_initial {
            if self.initial_states.try_push(id).is_err() {
                let _ = self.state_accept_masks.pop();
                return Err(BuchiError::AllocFailure);
            }
        }
        self.state_count += 1;
        Ok(id)
    }

    /// Adds a guarded transition `from --(guard, accept_mask)--> to`.
    pub fn add_transition(
        &mut self,
        from: BuchiState,
        guard: PropGuard,
        to: BuchiState,
        accept_mask: u64,
    ) -> Result<(), BuchiError> using alloc: Alloc<'_> {
        if from.0 >= self.state_count {
            return Err(BuchiError::InvalidState { state: from, state_count: self.state_count });
        }
        if to.0 >= self.state_count {
            return Err(BuchiError::InvalidState { state: to, state_count: self.state_count });
        }
        self.transitions
            .try_push(BuchiTransition { from, guard, to, accept_mask })
            .map_err(|_| BuchiError::AllocFailure)
    }

    /// Builds the 2-state negation Büchi automaton for the response liveness property
    /// `G(req -> F resp)` — i.e., accepts iff `F(req && G !resp)` (some request is never answered).
    pub fn negate_always_eventually_response(
        req_bit: u8,
        resp_bit: u8,
    ) -> Result<BuchiAutomaton, BuchiError> using alloc: Alloc<'_> {
        let req = PropMask::bit(req_bit)?;
        let resp = PropMask::bit(resp_bit)?;

        let mut aut = LinearGuard::new(
            BuchiAutomaton::new(1)?,
            move |a: BuchiAutomaton| a.drop_with(alloc),
        );
        let q_wait = aut.add_state(0, true)?;
        let q_starved = aut.add_state(1u64 << 0, false)?;

        aut.add_transition(q_wait, PropGuard::TRUE, q_wait, 0)?;
        aut.add_transition(q_wait, PropGuard::new(req, resp), q_starved, 0)?;
        aut.add_transition(q_starved, PropGuard::new(PropMask::EMPTY, resp), q_starved, 1u64 << 0)?;

        Ok(LinearGuard::dismiss(aut))
    }

    /// Builds a 2-state Generalized Büchi Automaton (TGBA) for the negation of weakly-fair
    /// response `(∧_i GF fair_i) -> G(req -> F resp)`: accepts iff `F(req && G !resp)` holds while
    /// EVERY fairness proposition in `fair_bits` still occurs infinitely often.
    pub fn negate_weakly_fair_response(
        req_bit: u8,
        resp_bit: u8,
        fair_bits: &[u8],
    ) -> Result<BuchiAutomaton, BuchiError> using alloc: Alloc<'_> {
        let req = PropMask::bit(req_bit)?;
        let resp = PropMask::bit(resp_bit)?;
        let fair_len = u8::try_from(fair_bits.len()).map_err(|_| {
            BuchiError::TooManyAcceptanceSets {
                count: MAX_ACCEPTANCE_SETS,
                max: MAX_ACCEPTANCE_SETS,
            }
        })?;
        let total_sets = fair_len.checked_add(1).ok_or(BuchiError::TooManyAcceptanceSets {
            count: MAX_ACCEPTANCE_SETS,
            max: MAX_ACCEPTANCE_SETS,
        })?;
        if total_sets > MAX_ACCEPTANCE_SETS {
            return Err(BuchiError::TooManyAcceptanceSets {
                count: total_sets,
                max: MAX_ACCEPTANCE_SETS,
            });
        }

        let mut aut = LinearGuard::new(
            BuchiAutomaton::new(total_sets)?,
            move |a: BuchiAutomaton| a.drop_with(alloc),
        );
        let q_wait = aut.add_state(0, true)?;
        // `q_starved` satisfies acceptance set `0` (`F_0`: permanently unanswered request).
        let q_starved = aut.add_state(1u64 << 0, false)?;

        aut.add_transition(q_wait, PropGuard::TRUE, q_wait, 0)?;
        aut.add_transition(q_wait, PropGuard::new(req, resp), q_starved, 0)?;
        // Base self-loop in `q_starved` when `!resp` holds (satisfies `F_0`).
        aut.add_transition(
            q_starved,
            PropGuard::new(PropMask::EMPTY, resp),
            q_starved,
            1u64 << 0,
        )?;

        // Each fairness bit gets a self-loop marking its own acceptance set.
        for (i, &bit) in fair_bits.iter().enumerate() {
            let fair_mask = PropMask::bit(bit)?;
            let set_idx = u32::try_from(i + 1).map_err(|_| BuchiError::TooManyAcceptanceSets {
                count: total_sets,
                max: MAX_ACCEPTANCE_SETS,
            })?;
            aut.add_transition(
                q_starved,
                PropGuard::new(fair_mask, resp),
                q_starved,
                (1u64 << 0) | (1u64 << set_idx),
            )?;
        }

        Ok(LinearGuard::dismiss(aut))
    }

    /// Builds the 2-state negation Büchi automaton for `GF prop` (accepts iff `FG !prop`).
    pub fn negate_always_eventually(
        prop_bit: u8,
    ) -> Result<BuchiAutomaton, BuchiError> using alloc: Alloc<'_> {
        let prop = PropMask::bit(prop_bit)?;
        let mut aut = LinearGuard::new(
            BuchiAutomaton::new(1)?,
            move |a: BuchiAutomaton| a.drop_with(alloc),
        );
        let q0 = aut.add_state(0, true)?;
        let q1 = aut.add_state(1u64 << 0, false)?;
        aut.add_transition(q0, PropGuard::TRUE, q0, 0)?;
        aut.add_transition(q0, PropGuard::new(PropMask::EMPTY, prop), q1, 0)?;
        aut.add_transition(q1, PropGuard::new(PropMask::EMPTY, prop), q1, 1u64 << 0)?;
        Ok(LinearGuard::dismiss(aut))
    }

    /// Number of states in this automaton.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn state_count(&self) -> u16 {
        self.state_count
    }

    /// Number of generalized acceptance sets (`1` for standard Büchi).
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn acceptance_sets(&self) -> u8 {
        self.acceptance_sets
    }

    /// Computes the next degeneralization counter given current `counter` and effective acceptance
    /// bitmask `eff_acc`. Product states with `counter == self.acceptance_sets` are accepting.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    fn advance_counter(&self, counter: u8, eff_acc: u64) -> u8 {
        let k = self.acceptance_sets;
        if k == 0 {
            return 0;
        }
        let base = if counter == k { 0 } else { counter };
        if (eff_acc & 1u64.wrapping_shl(u32::from(base))) != 0 {
            base.wrapping_add(1)
        } else {
            base
        }
    }
}

impl<'a> DropWith<Alloc<'a>> for BuchiAutomaton {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let BuchiAutomaton {
            state_count: _,
            acceptance_sets: _,
            initial_states,
            state_accept_masks,
            transitions,
        } = self;
        let _g2 = LinearGuard::new(transitions, move |v| v.drop_with(alloc));
        let _g1 = LinearGuard::new(state_accept_masks, move |v| v.drop_with(alloc));
        initial_states.drop_with(alloc);
    }
}

/// Finite-state system checked against a negation [`BuchiAutomaton`].
pub trait TransitionSystem {
    /// Snapshotable finite system state.
    type State: Clone + Eq;

    /// Initial system state.
    fn initial_state(&self) -> Self::State;

    /// Atomic propositions holding in `state`.
    fn propositions(&self, state: &Self::State) -> PropMask;

    /// Appends all direct successor states of `state` into `out`.
    fn successors(
        &self,
        state: &Self::State,
        out: &mut CompactVec<Self::State>,
    ) -> Result<(), BuchiError> using alloc: Alloc<'_>;
}

/// Explicit exploration bounds for [`check_liveness`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct BuchiConfig {
    /// Maximum number of product-automaton states `(sys_state, buchi_state, acc_counter)`.
    pub max_product_states: usize,
    /// Maximum number of product edges explored.
    pub max_transitions: usize,
}

impl BuchiConfig {
    /// Sensible bounded defaults (`65_536` product states, `262_144` product edges).
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn new() -> BuchiConfig {
        BuchiConfig { max_product_states: 65_536, max_transitions: 262_144 }
    }
}

impl Default for BuchiConfig {
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    fn default() -> BuchiConfig {
        BuchiConfig::new()
    }
}

/// Concrete lasso counterexample (`prefix + repeating_cycle`) violating a liveness property.
#[blaze::linear]
pub struct LassoCounterexample<S> {
    /// Finite stem from the initial state to the entry of `cycle`.
    pub prefix: CompactVec<S>,
    /// Non-empty repeating cycle `c_0 -> c_1 -> ... -> c_{m-1} -> c_0` visiting every acceptance
    /// set of the negation automaton infinitely often (starvation / livelock loop).
    pub cycle: CompactVec<S>,
    /// Total product states explored before finding this lasso.
    pub states_explored: usize,
}

impl<'a, S> DropWith<Alloc<'a>> for LassoCounterexample<S> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let LassoCounterexample { prefix, cycle, states_explored: _ } = self;
        let _g = LinearGuard::new(cycle, move |v| v.drop_with(alloc));
        prefix.drop_with(alloc);
    }
}

/// Outcome of [`check_liveness`].
#[blaze::linear]
pub enum LivenessOutcome<S> {
    /// No accepting lasso exists in the product automaton: the liveness property holds!
    Holds { product_states: usize, transitions: usize },
    /// Found a concrete accepting lasso counterexample (`prefix + cycle`).
    Violated(LassoCounterexample<S>),
    /// Exploration halted cleanly at [`BuchiConfig`] limits without finding a lasso.
    BoundExceeded { product_states: usize, transitions: usize },
}

impl<'a, S> DropWith<Alloc<'a>> for LivenessOutcome<S> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        match self {
            LivenessOutcome::Holds { .. } | LivenessOutcome::BoundExceeded { .. } => {}
            LivenessOutcome::Violated(lasso) => lasso.drop_with(alloc),
        }
    }
}

#[derive(Clone, PartialEq, Eq)]
struct ProdState<S> {
    sys: S,
    buchi: BuchiState,
    acc_counter: u8,
}

#[derive(Clone, Copy)]
struct EdgeRange {
    start: usize,
    end: usize,
    expanded: bool,
}

#[derive(Clone, Copy)]
struct DfsEntry {
    node: usize,
    edge_cursor: usize,
}

#[blaze::linear]
struct ProductGraph<S> {
    states: CompactVec<ProdState<S>>,
    edge_ranges: CompactVec<EdgeRange>,
    edges: CompactVec<usize>,
    blue_visited: CompactVec<u8>,
    on_blue_stack: CompactVec<u8>,
    red_visited: CompactVec<u8>,
    blue_stack: CompactVec<DfsEntry>,
    red_stack: CompactVec<DfsEntry>,
    sys_succ_scratch: CompactVec<S>,
}

impl<S> ProductGraph<S> {
    const fn new() -> ProductGraph<S> {
        ProductGraph {
            states: CompactVec::new(),
            edge_ranges: CompactVec::new(),
            edges: CompactVec::new(),
            blue_visited: CompactVec::new(),
            on_blue_stack: CompactVec::new(),
            red_visited: CompactVec::new(),
            blue_stack: CompactVec::new(),
            red_stack: CompactVec::new(),
            sys_succ_scratch: CompactVec::new(),
        }
    }
}

impl<'a, S> DropWith<Alloc<'a>> for ProductGraph<S> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let ProductGraph {
            states,
            edge_ranges,
            edges,
            blue_visited,
            on_blue_stack,
            red_visited,
            blue_stack,
            red_stack,
            sys_succ_scratch,
        } = self;
        let _g8 = LinearGuard::new(sys_succ_scratch, move |v| v.drop_with(alloc));
        let _g7 = LinearGuard::new(red_stack, move |v| v.drop_with(alloc));
        let _g6 = LinearGuard::new(blue_stack, move |v| v.drop_with(alloc));
        let _g5 = LinearGuard::new(red_visited, move |v| v.drop_with(alloc));
        let _g4 = LinearGuard::new(on_blue_stack, move |v| v.drop_with(alloc));
        let _g3 = LinearGuard::new(blue_visited, move |v| v.drop_with(alloc));
        let _g2 = LinearGuard::new(edges, move |v| v.drop_with(alloc));
        let _g1 = LinearGuard::new(edge_ranges, move |v| v.drop_with(alloc));
        states.drop_with(alloc);
    }
}

impl<S> ProductGraph<S> {
    fn intern(
        &mut self,
        cand: ProdState<S>,
        max_states: usize,
    ) -> Result<Option<usize>, BuchiError> using alloc: Alloc<'_>
    where
        S: Eq,
    {
        if let Some(i) = self.states.as_slice().iter().position(|state| state == &cand) {
            return Ok(Some(i));
        }
        if self.states.len() >= max_states {
            return Ok(None);
        }
        let id = self.states.len();
        self.states
            .try_push(cand)
            .map_err(|_| BuchiError::AllocFailure)?;
        self.edge_ranges
            .try_push(EdgeRange { start: 0, end: 0, expanded: false })
            .map_err(|_| BuchiError::AllocFailure)?;
        self.blue_visited
            .try_push(0)
            .map_err(|_| BuchiError::AllocFailure)?;
        self.on_blue_stack
            .try_push(0)
            .map_err(|_| BuchiError::AllocFailure)?;
        self.red_visited
            .try_push(0)
            .map_err(|_| BuchiError::AllocFailure)?;
        Ok(Some(id))
    }

    // An out-of-bounds traversal cannot establish a liveness verdict.
    fn bound_error(&self) -> BuchiError {
        BuchiError::BoundExceeded {
            product_states: self.states.len(),
            transitions: self.edges.len(),
        }
    }

    /// Lazily materializes all product outgoing edges of `node` on first visit.
    /// Returns `Ok(false)` if `config` bounds were exceeded.
    fn ensure_expanded<T: TransitionSystem<State = S>>(
        &mut self,
        node: usize,
        system: &T,
        automaton: &BuchiAutomaton,
        config: BuchiConfig,
    ) -> Result<bool, BuchiError> using alloc: Alloc<'_>
    where
        S: Clone + Eq,
    {
        let bounds = self.bound_error();
        if self.edge_ranges.as_slice().get(node).ok_or(bounds)?.expanded {
            return Ok(true);
        }

        let state = self.states.as_slice().get(node).ok_or(bounds)?;
        let sys_state = state.sys.clone();
        let buchi_state = state.buchi;
        let acc_counter = state.acc_counter;
        let props = system.propositions(&sys_state);
        let state_acc = *automaton.state_accept_masks.as_slice()
            .get(usize::from(buchi_state.0))
            .ok_or(BuchiError::InvalidState {
                state: buchi_state,
                state_count: automaton.state_count,
            })?;

        self.sys_succ_scratch.clear();
        system.successors(&sys_state, &mut self.sys_succ_scratch)?;

        let edge_start = self.edges.len();
        for tr in automaton.transitions.as_slice() {
            if tr.from == buchi_state && tr.guard.matches(props) {
                let eff_acc = state_acc | tr.accept_mask;
                let next_counter = automaton.advance_counter(acc_counter, eff_acc);
                let mut si = 0usize;
                while si < self.sys_succ_scratch.len() {
                    if self.edges.len() >= config.max_transitions {
                        return Ok(false);
                    }
                    let next_sys = self.sys_succ_scratch.as_slice().get(si).ok_or(bounds)?.clone();
                    let Some(target_id) = self.intern(
                        ProdState { sys: next_sys, buchi: tr.to, acc_counter: next_counter },
                        config.max_product_states,
                    )?
                    else {
                        return Ok(false);
                    };
                    self.edges
                        .try_push(target_id)
                        .map_err(|_| BuchiError::AllocFailure)?;
                    si += 1;
                }
            }
        }
        let edge_end = self.edges.len();
        *self.edge_ranges.as_mut_slice().get_mut(node).ok_or(bounds)? =
            EdgeRange { start: edge_start, end: edge_end, expanded: true };
        Ok(true)
    }

    fn build_lasso(
        &self,
        cycle_entry: usize,
    ) -> Result<LassoCounterexample<S>, BuchiError> using alloc: Alloc<'_>
    where
        S: Clone,
    {
        let blue = self.blue_stack.as_slice();
        let bounds = self.bound_error();
        let entry_pos = blue.iter().position(|entry| entry.node == cycle_entry).ok_or(bounds)?;
        let mut prefix = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<S>| v.drop_with(alloc),
        );
        for entry in blue.iter().take(entry_pos) {
            let state = self.states.as_slice().get(entry.node).ok_or(bounds)?;
            prefix.try_push(state.sys.clone()).map_err(|_| BuchiError::AllocFailure)?;
        }

        // The two DFS paths share the accepting seed. Include it only on the blue path.
        let (_, red_tail) = self.red_stack.as_slice().split_first().ok_or(bounds)?;
        let mut cycle = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<S>| v.drop_with(alloc),
        );
        for entry in blue.iter().skip(entry_pos).chain(red_tail.iter()) {
            let state = self.states.as_slice().get(entry.node).ok_or(bounds)?;
            cycle.try_push(state.sys.clone()).map_err(|_| BuchiError::AllocFailure)?;
        }

        Ok(LassoCounterexample {
            prefix: LinearGuard::dismiss(prefix),
            cycle: LinearGuard::dismiss(cycle),
            states_explored: self.states.len(),
        })
    }
}

/// Model-checks `system` against the **negation** Büchi automaton `neg_property` via iterative
/// Courcoubetis-Vardi-Wolper Nested-DFS (with Schwoon-Esparza on-stack early detection).
///
/// Returns [`LivenessOutcome::Holds`] iff no accepting lasso exists, or
/// [`LivenessOutcome::Violated`] with a concrete `prefix + cycle` starvation/livelock lasso.
pub fn check_liveness<T: TransitionSystem>(
    system: &T,
    neg_property: &BuchiAutomaton,
    config: BuchiConfig,
) -> Result<LivenessOutcome<T::State>, BuchiError> using alloc: Alloc<'_> {
    let mut graph = LinearGuard::new(
        ProductGraph::<T::State>::new(),
        move |g: ProductGraph<T::State>| g.drop_with(alloc),
    );

    let init_sys = system.initial_state();
    for &buchi in neg_property.initial_states.as_slice() {
        let Some(root_id) = graph.intern(
            ProdState { sys: init_sys.clone(), buchi, acc_counter: 0 },
            config.max_product_states,
        )?
        else {
            return Ok(LivenessOutcome::BoundExceeded {
                product_states: graph.states.len(),
                transitions: graph.edges.len(),
            });
        };

        let bounds = graph.bound_error();
        if *graph.blue_visited.as_slice().get(root_id).ok_or(bounds)? != 0 {
            continue;
        }

        if !graph.ensure_expanded(root_id, system, neg_property, config)? {
            return Ok(LivenessOutcome::BoundExceeded {
                product_states: graph.states.len(),
                transitions: graph.edges.len(),
            });
        }
        *graph.blue_visited.as_mut_slice().get_mut(root_id).ok_or(bounds)? = 1;
        *graph.on_blue_stack.as_mut_slice().get_mut(root_id).ok_or(bounds)? = 1;
        let root_start = graph.edge_ranges.as_slice().get(root_id).ok_or(bounds)?.start;
        graph
            .blue_stack
            .try_push(DfsEntry { node: root_id, edge_cursor: root_start })
            .map_err(|_| BuchiError::AllocFailure)?;

        // Outer iterative Blue DFS.
        while let Some(&DfsEntry { node: u, edge_cursor: cursor }) =
            graph.blue_stack.as_slice().last()
        {
            let bounds = graph.bound_error();
            let range = *graph.edge_ranges.as_slice().get(u).ok_or(bounds)?;

            if cursor < range.end {
                let v = *graph.edges.as_slice().get(cursor).ok_or(bounds)?;
                graph.blue_stack.as_mut_slice().last_mut().ok_or(bounds)?.edge_cursor = cursor + 1;
                if *graph.blue_visited.as_slice().get(v).ok_or(bounds)? == 0 {
                    if !graph.ensure_expanded(v, system, neg_property, config)? {
                        return Ok(LivenessOutcome::BoundExceeded {
                            product_states: graph.states.len(),
                            transitions: graph.edges.len(),
                        });
                    }
                    *graph.blue_visited.as_mut_slice().get_mut(v).ok_or(bounds)? = 1;
                    *graph.on_blue_stack.as_mut_slice().get_mut(v).ok_or(bounds)? = 1;
                    let v_start = graph.edge_ranges.as_slice().get(v).ok_or(bounds)?.start;
                    graph
                        .blue_stack
                        .try_push(DfsEntry { node: v, edge_cursor: v_start })
                        .map_err(|_| BuchiError::AllocFailure)?;
                }
                continue;
            }

            // Post-order of Blue DFS: if `u` is accepting (`acc_counter == acceptance_sets`),
            // launch the iterative inner Red DFS before popping `u` off the Blue stack.
            let state = graph.states.as_slice().get(u).ok_or(bounds)?;
            if state.acc_counter == neg_property.acceptance_sets {
                graph.red_stack.clear();
                graph
                    .red_stack
                    .try_push(DfsEntry { node: u, edge_cursor: range.start })
                    .map_err(|_| BuchiError::AllocFailure)?;

                while let Some(&DfsEntry { node: ru, edge_cursor: rcur }) =
                    graph.red_stack.as_slice().last()
                {
                    let bounds = graph.bound_error();
                    let rrange = *graph.edge_ranges.as_slice().get(ru).ok_or(bounds)?;

                    if rcur < rrange.end {
                        let rv = *graph.edges.as_slice().get(rcur).ok_or(bounds)?;
                        let top = graph.red_stack.as_mut_slice().last_mut().ok_or(bounds)?;
                        top.edge_cursor = rcur + 1;

                        // Schwoon-Esparza optimization: any edge from Red DFS back to ANY node
                        // currently on the Blue stack closes an accepting cycle passing through `u`!
                        if *graph.on_blue_stack.as_slice().get(rv).ok_or(bounds)? != 0 {
                            let lasso = LinearGuard::new(
                                graph.build_lasso(rv)?,
                                move |l: LassoCounterexample<T::State>| l.drop_with(alloc),
                            );
                            // Dropping user-defined states may unwind before ownership transfers.
                            drop(init_sys);
                            drop(graph);
                            return Ok(LivenessOutcome::Violated(LinearGuard::dismiss(lasso)));
                        }
                        if *graph.red_visited.as_slice().get(rv).ok_or(bounds)? == 0 {
                            if !graph.ensure_expanded(rv, system, neg_property, config)? {
                                return Ok(LivenessOutcome::BoundExceeded {
                                    product_states: graph.states.len(),
                                    transitions: graph.edges.len(),
                                });
                            }
                            *graph.red_visited.as_mut_slice().get_mut(rv).ok_or(bounds)? = 1;
                            let rv_start = graph.edge_ranges.as_slice().get(rv).ok_or(bounds)?.start;
                            graph
                                .red_stack
                                .try_push(DfsEntry { node: rv, edge_cursor: rv_start })
                                .map_err(|_| BuchiError::AllocFailure)?;
                        }
                    } else {
                        let _ = graph.red_stack.pop();
                    }
                }
            }

            *graph.on_blue_stack.as_mut_slice().get_mut(u).ok_or(bounds)? = 0;
            let _ = graph.blue_stack.pop();
        }
    }

    Ok(LivenessOutcome::Holds {
        product_states: graph.states.len(),
        transitions: graph.edges.len(),
    })
}

/// Finite trace with a lasso back-edge (`props[..loop_start]` stem, `props[loop_start..]` cycle)
/// wrapped as a [`TransitionSystem`] so any recorded DST trace can be checked directly against a
/// [`BuchiAutomaton`].
struct TraceLassoSystem<'a> {
    props: &'a [PropMask],
    initial: PropMask,
    cycle_entry: (usize, PropMask),
}

impl TransitionSystem for TraceLassoSystem<'_> {
    // Carry the validated mask with its index so propositions is infallible.
    type State = (usize, PropMask);

    fn initial_state(&self) -> Self::State {
        (0, self.initial)
    }

    fn propositions(&self, state: &Self::State) -> PropMask {
        state.1
    }

    fn successors(
        &self,
        state: &Self::State,
        out: &mut CompactVec<Self::State>,
    ) -> Result<(), BuchiError> using alloc: Alloc<'_> {
        let index = state.0.saturating_add(1);
        let next = if let Some(&mask) = self.props.get(index) {
            (index, mask)
        } else {
            self.cycle_entry
        };
        out.try_push(next).map_err(|_| BuchiError::AllocFailure)
    }
}

/// Checks whether a concrete lasso trace (`props[..loop_start]` followed by repeating
/// `props[loop_start..]`) is accepted by the negation Büchi automaton `neg_property`.
///
/// Returns `Ok(true)` if the lasso violates the liveness property (accepted by `neg_property`),
/// or `Ok(false)` if the lasso satisfies the liveness property.
/// Returns [`BuchiError::InvalidLoopStart`] if the cycle starts outside the trace, or
/// [`BuchiError::BoundExceeded`] if the search runs out of states or transitions.
pub fn check_trace_lasso(
    props: &[PropMask],
    loop_start: usize,
    neg_property: &BuchiAutomaton,
    config: BuchiConfig,
) -> Result<bool, BuchiError> using alloc: Alloc<'_> {
    let (Some(&initial), Some(&mask)) = (props.first(), props.get(loop_start)) else {
        return Err(BuchiError::InvalidLoopStart { loop_start, trace_len: props.len() });
    };
    let sys = TraceLassoSystem { props, initial, cycle_entry: (loop_start, mask) };
    let outcome = LinearGuard::new(
        check_liveness(&sys, neg_property, config)?,
        move |out: LivenessOutcome<(usize, PropMask)>| out.drop_with(alloc),
    );
    match &*outcome {
        LivenessOutcome::Violated(_) => Ok(true),
        LivenessOutcome::Holds { .. } => Ok(false),
        LivenessOutcome::BoundExceeded { product_states, transitions } => {
            Err(BuchiError::BoundExceeded {
                product_states: *product_states,
                transitions: *transitions,
            })
        }
    }
}
