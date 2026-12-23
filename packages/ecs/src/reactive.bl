//! Glitch-free push-pull fine-grained reactivity (`Signal<T>`, `Memo<T>`, `EffectId`) and
//! DBSP-style O(log N)-per-delta incremental collection helpers (`IncrementalCount`,
//! `IncrementalFilter`) — zero `<A: Allocator>`, `using alloc: Alloc<'_>`, `#[blaze::linear]`.

use core::any::Any;
use core::cell::Cell;
use core::marker::PhantomData;

use blaze_own::cap::{self, BTreeMap, BTreeSet};
use blaze_own::{Alloc, Box as OwnBox, DropWith, swap_linear};

use super::error::EcsError;
use super::guarded::{guard, push_linear_in};
use super::id::{u32_to_usize, usize_to_u32};

/// Compact 32-bit arena handle for any reactive graph node.
#[cfg_attr(not(blaze), derive(Clone, Copy, Debug, PartialEq, Eq, Hash))]
#[derive(PartialOrd, Ord)]
pub struct NodeId(pub u32);

/// Typed handle to a reactive state cell.
pub type Signal<T> = NodeHandle<T, false>;

/// Typed handle to a derived memo.
pub type Memo<T> = NodeHandle<T, true>;

/// The kind is part of the type. Copy and equality depend only on the ID.
pub struct NodeHandle<T: 'static, const MEMO: bool> {
    id: NodeId,
    _marker: PhantomData<fn() -> T>,
}

impl<T: 'static, const MEMO: bool> Clone for NodeHandle<T, MEMO> {
    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}

impl<T: 'static, const MEMO: bool> Copy for NodeHandle<T, MEMO> {}

impl<T: 'static, const MEMO: bool> PartialEq for NodeHandle<T, MEMO> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id
    }
}

impl<T: 'static, const MEMO: bool> Eq for NodeHandle<T, MEMO> {}

impl<T: 'static, const MEMO: bool> NodeHandle<T, MEMO> {
    #[inline]
    pub const fn node_id(self) -> NodeId {
        self.id
    }
}

/// Handle to a reactive side-effect / UI reactive hole (`$effect` equivalent).
#[cfg_attr(not(blaze), derive(Clone, Copy, Debug, PartialEq, Eq, Hash))]
pub struct EffectId(pub NodeId);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum NodeKind {
    Signal,
    Memo,
    Effect,
    Disposed,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DirtyState {
    Clean,
    Check,
    Dirty,
}

trait AnyValueCell {
    fn as_any(&self) -> &dyn Any;
    fn as_any_mut(&mut self) -> &mut dyn Any;
}

struct TypedCell<T: 'static> {
    val: T,
}

impl<T: 'static> AnyValueCell for TypedCell<T> {
    #[inline]
    fn as_any(&self) -> &dyn Any {
        &self.val
    }
    #[inline]
    fn as_any_mut(&mut self) -> &mut dyn Any {
        &mut self.val
    }
}

trait AnyMemoCompute<'a> {
    /// Recompute into `cell` and return `true` iff the output value changed (`new != old`).
    fn recompute(&mut self, cx: &mut ReadCx<'_, 'a>, cell: &mut dyn AnyValueCell) -> bool
    using alloc: Alloc<'_>;
}

struct TypedMemoCompute<T: PartialEq + 'static, F> {
    f: F,
    _marker: PhantomData<fn() -> T>,
}

impl<'a, T: PartialEq + 'static, F: FnMut(&mut ReadCx<'_, 'a>) -> T> AnyMemoCompute<'a>
    for TypedMemoCompute<T, F>
{
    fn recompute(&mut self, cx: &mut ReadCx<'_, 'a>, cell: &mut dyn AnyValueCell) -> bool
    using alloc: Alloc<'_> {
        let _ = alloc;
        let next = (self.f)(cx);
        if cx.error.is_some() || cx.deferred_dep.is_some() {
            return false;
        }
        if let Some(cur) = cell.as_any_mut().downcast_mut::<Option<T>>() {
            if cur.as_ref() == Some(&next) {
                return false;
            }
            *cur = Some(next);
            return true;
        }
        false
    }
}

trait AnyEffectFn<'a> {
    fn run(&mut self, cx: &mut ReadCx<'_, 'a>) using alloc: Alloc<'_>;
}

struct TypedEffectFn<F>(F);

impl<'a, F: FnMut(&mut ReadCx<'_, 'a>)> AnyEffectFn<'a> for TypedEffectFn<F> {
    fn run(&mut self, cx: &mut ReadCx<'_, 'a>) using alloc: Alloc<'_> {
        let _ = alloc;
        (self.0)(cx);
    }
}

#[blaze::linear]
struct ReactiveNode<'a> {
    kind: NodeKind,
    state: Cell<DirtyState>,
    queued: Cell<bool>,
    value_epoch: u64,
    deps: cap::Vec<(NodeId, u64)>,
    subs: BTreeSet<NodeId>,
    cell: Option<OwnBox<dyn AnyValueCell + 'a, Alloc<'a>>>,
    memo_fn: Option<OwnBox<dyn AnyMemoCompute<'a> + 'a, Alloc<'a>>>,
    effect_fn: Option<OwnBox<dyn AnyEffectFn<'a> + 'a, Alloc<'a>>>,
}

impl<'a, C: crate::guarded::ReleaseIn<'a>> DropWith<C> for ReactiveNode<'a> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: C) {
        let Self { cell, memo_fn, effect_fn, deps, subs, .. } = self;
        drop(cell);
        drop(memo_fn);
        drop(effect_fn);
        cx.buffer(deps);
        cx.set(subs);
    }
}

/// Tracked read context handed to `Memo` compute functions and `Effect` reactive holes.
pub struct ReadCx<'r, 'a> {
    nodes: &'r [ReactiveNode<'a>],
    recorded: &'r mut cap::Vec<(NodeId, u64)>,
    alloc: Alloc<'a>,
    deferred_dep: Option<NodeId>,
    error: Option<EcsError>,
}

impl<'r, 'a> ReadCx<'r, 'a> {
    /// Tracked read of a [`Signal<T>`].
    pub fn get<T: 'static>(&mut self, sig: Signal<T>) -> Option<&'r T> {
        let node = self.nodes.get(u32_to_usize(sig.id.0))?;
        if node.kind != NodeKind::Signal {
            return None;
        }
        self.record_dep(sig.id, node.value_epoch);
        node.cell.as_ref()?.as_any().downcast_ref::<T>()
    }

    /// Tracked `Copy` read of a [`Signal<T>`].
    #[inline]
    pub fn val<T: Copy + Default + 'static>(&mut self, sig: Signal<T>) -> T {
        self.get(sig).copied().unwrap_or_default()
    }

    /// Tracked read of a [`Memo<T>`].
    pub fn memo<T: 'static>(&mut self, m: Memo<T>) -> Option<&'r T> {
        let node = self.nodes.get(u32_to_usize(m.id.0))?;
        if node.kind != NodeKind::Memo {
            return None;
        }
        if node.state.get() != DirtyState::Clean && self.deferred_dep.is_none() {
            self.deferred_dep = Some(m.id);
        }
        self.record_dep(m.id, node.value_epoch);
        node.cell.as_ref()?.as_any().downcast_ref::<Option<T>>()?.as_ref()
    }

    /// Tracked `Copy` read of a [`Memo<T>`].
    #[inline]
    pub fn memo_val<T: Copy + Default + 'static>(&mut self, m: Memo<T>) -> T {
        self.memo(m).copied().unwrap_or_default()
    }

    fn record_dep(&mut self, id: NodeId, epoch: u64) {
        with alloc = self.alloc {
            if let Err(r) = self.recorded.try_push((id, epoch)) {
                self.error = Some(EcsError::Alloc(r.why));
            }
        }
    }
}

/// Glitch-free push-pull reactive dependency graph with zero `<A: Allocator>` generics.
#[blaze::linear]
pub struct ReactiveGraph<'a> {
    nodes: cap::Vec<ReactiveNode<'a>>,
    epoch: u64,
    pending_effects: cap::Vec<NodeId>,
    pending_memos: cap::Vec<NodeId>,
    eval_stack: cap::Vec<(NodeId, usize)>,
    push_stack: cap::Vec<NodeId>,
    deps_scratch: cap::Vec<(NodeId, u64)>,
    /// Cumulative count of `Memo` recomputations.
    pub memo_evals: u64,
    /// Cumulative count of `Effect` executions.
    pub effect_evals: u64,
}

impl<'a> ReactiveGraph<'a> {
    /// Construct an empty reactive graph with zero allocations.
    #[inline]
    pub const fn new() -> Self {
        Self {
            nodes: cap::Vec::new(),
            epoch: 1,
            pending_effects: cap::Vec::new(),
            pending_memos: cap::Vec::new(),
            eval_stack: cap::Vec::new(),
            push_stack: cap::Vec::new(),
            deps_scratch: cap::Vec::new(),
            memo_evals: 0,
            effect_evals: 0,
        }
    }

    #[inline]
    pub const fn epoch(&self) -> u64 {
        self.epoch
    }

    /// Create a new fine-grained reactive [`Signal<T>`].
    pub fn signal<T: 'static>(&mut self, initial: T) -> Result<Signal<T>, EcsError>
    using alloc: Alloc<'a> {
        let id = NodeId(usize_to_u32(self.nodes.len()).ok_or(EcsError::EntityCapacityExceeded)?);
        let boxed =
            OwnBox::try_new_in(TypedCell { val: initial }, alloc).map_err(|r| EcsError::Alloc(r.why))?;
        let cell: OwnBox<dyn AnyValueCell + 'a, Alloc<'a>> = boxed;
        let node = ReactiveNode {
            kind: NodeKind::Signal,
            state: Cell::new(DirtyState::Clean),
            queued: Cell::new(false),
            value_epoch: self.epoch,
            deps: cap::Vec::new(),
            subs: BTreeSet::new(),
            cell: Some(cell),
            memo_fn: None,
            effect_fn: None,
        };
        push_linear_in(&mut self.nodes, node)?;
        Ok(NodeHandle { id, _marker: PhantomData })
    }

    /// Untracked read of a [`Signal<T>`].
    pub fn get<T: 'static>(&self, sig: Signal<T>) -> Option<&T> {
        let node = self.nodes.get(u32_to_usize(sig.id.0))?;
        if node.kind != NodeKind::Signal {
            return None;
        }
        node.cell.as_ref()?.as_any().downcast_ref::<T>()
    }

    /// Equality-guarded write to a [`Signal<T>`].
    pub fn set<T: PartialEq + 'static>(
        &mut self,
        sig: Signal<T>,
        value: T,
    ) -> Result<bool, EcsError>
    using alloc: Alloc<'_> {
        self.update(sig, |cur| {
            if *cur == value {
                return false;
            }
            *cur = value;
            true
        })
    }

    /// Mutate a [`Signal<T>`] in place; `f` returns `true` iff the value changed.
    pub fn update<T: 'static, F: FnOnce(&mut T) -> bool>(
        &mut self,
        sig: Signal<T>,
        f: F,
    ) -> Result<bool, EcsError>
    using alloc: Alloc<'_> {
        let idx = u32_to_usize(sig.id.0);
        let changed = {
            let Some(node) = self.nodes.get_mut_at(idx) else {
                return Ok(false);
            };
            if node.kind != NodeKind::Signal {
                return Ok(false);
            }
            let Some(cell) = node.cell.as_mut() else {
                return Ok(false);
            };
            let Some(cur) = cell.as_any_mut().downcast_mut::<T>() else {
                return Ok(false);
            };
            f(cur)
        };
        if changed {
            self.epoch = self.epoch.saturating_add(1);
            if let Some(node) = self.nodes.get_mut_at(idx) {
                node.value_epoch = self.epoch;
            }
            self.mark_subscribers(sig.id);
        }
        Ok(changed)
    }

    /// Create a glitch-free derived [`Memo<T>`] initialized eagerly once.
    pub fn memo<T: PartialEq + 'static, F: FnMut(&mut ReadCx<'_, 'a>) -> T + 'a>(
        &mut self,
        compute: F,
    ) -> Result<Memo<T>, EcsError>
    using alloc: Alloc<'a> {
        let id = NodeId(usize_to_u32(self.nodes.len()).ok_or(EcsError::EntityCapacityExceeded)?);
        self.reserve_propagation()?;
        let boxed_cell = OwnBox::try_new_in(TypedCell { val: None::<T> }, alloc)
            .map_err(|r| EcsError::Alloc(r.why))?;
        let cell: OwnBox<dyn AnyValueCell + 'a, Alloc<'a>> = boxed_cell;
        let boxed_fn = OwnBox::try_new_in(
            TypedMemoCompute::<T, F> { f: compute, _marker: PhantomData },
            alloc,
        )
        .map_err(|r| EcsError::Alloc(r.why))?;
        let memo_fn: OwnBox<dyn AnyMemoCompute<'a> + 'a, Alloc<'a>> = boxed_fn;

        let node = ReactiveNode {
            kind: NodeKind::Memo,
            state: Cell::new(DirtyState::Dirty),
            queued: Cell::new(false),
            value_epoch: 0,
            deps: cap::Vec::new(),
            subs: BTreeSet::new(),
            cell: Some(cell),
            memo_fn: Some(memo_fn),
            effect_fn: None,
        };
        push_linear_in(&mut self.nodes, node)?;
        if let Err(err) = self.ensure_fresh(id) {
            self.dispose(id);
            return Err(err);
        }
        Ok(NodeHandle { id, _marker: PhantomData })
    }

    /// Ensure `memo` is up to date and borrow its value.
    pub fn get_memo<T: 'static>(&mut self, memo: Memo<T>) -> Result<Option<&T>, EcsError>
    using alloc: Alloc<'a> {
        self.ensure_fresh(memo.id)?;
        let Some(node) = self.nodes.get(u32_to_usize(memo.id.0)) else {
            return Ok(None);
        };
        if node.kind != NodeKind::Memo {
            return Ok(None);
        }
        Ok(node
            .cell
            .as_ref()
            .and_then(|c| c.as_any().downcast_ref::<Option<T>>())
            .and_then(|opt| opt.as_ref()))
    }

    /// Register a reactive side-effect (`$effect`) and run it once immediately.
    pub fn effect<F: FnMut(&mut ReadCx<'_, 'a>) + 'a>(
        &mut self,
        f: F,
    ) -> Result<EffectId, EcsError>
    using alloc: Alloc<'a> {
        let id = NodeId(usize_to_u32(self.nodes.len()).ok_or(EcsError::EntityCapacityExceeded)?);
        self.prepare_memos()?;
        self.reserve_propagation()?;
        let boxed = OwnBox::try_new_in(TypedEffectFn(f), alloc).map_err(|r| EcsError::Alloc(r.why))?;
        let effect_fn: OwnBox<dyn AnyEffectFn<'a> + 'a, Alloc<'a>> = boxed;
        let node = ReactiveNode {
            kind: NodeKind::Effect,
            state: Cell::new(DirtyState::Dirty),
            queued: Cell::new(false),
            value_epoch: 0,
            deps: cap::Vec::new(),
            subs: BTreeSet::new(),
            cell: None,
            memo_fn: None,
            effect_fn: Some(effect_fn),
        };
        push_linear_in(&mut self.nodes, node)?;
        if let Err(err) = self.run_effect_node(id) {
            self.dispose(id);
            return Err(err);
        }
        Ok(EffectId(id))
    }

    /// Flush all pending dirty effects in glitch-free order.
    pub fn flush(&mut self) -> Result<usize, EcsError> using alloc: Alloc<'a> {
        if self.pending_effects.is_empty() {
            return Ok(0);
        }
        self.prepare_memos()?;
        let mut ran = 0usize;
        // Keep the queue intact on failure. Already completed effects are clean.
        for i in 0..self.pending_effects.len() {
            if let Some(&id) = self.pending_effects.get(i) {
                if self.run_effect_node(id)? {
                    ran = ran.checked_add(1).ok_or(EcsError::EntityCapacityExceeded)?;
                }
            }
        }
        for &id in self.pending_effects.as_slice() {
            if let Some(node) = self.nodes.get(u32_to_usize(id.0)) {
                node.queued.set(false);
            }
        }
        self.pending_effects.clear();
        Ok(ran)
    }

    /// Dispose an effect or memo, cleanly unlinking it from all upstream subscriber lists.
    pub fn dispose(&mut self, id: NodeId) using alloc: Alloc<'_> {
        self.mark_subscribers(id);
        let idx = u32_to_usize(id.0);
        let mut old_deps = guard(cap::Vec::<(NodeId, u64)>::new(), alloc);
        if let Some(node) = self.nodes.get_mut_at(idx) {
            swap_linear(&mut old_deps.0, &mut node.deps);
            node.subs.clear();
            node.cell = None;
            node.memo_fn = None;
            node.effect_fn = None;
            node.kind = NodeKind::Disposed;
            node.state.set(DirtyState::Clean);
        }
        for &(dep, _) in old_deps.0.as_slice() {
            if let Some(dn) = self.nodes.get_mut_at(u32_to_usize(dep.0)) {
                dn.subs.remove(&id);
            }
        }
    }

    // One queue entry per node, even across multiple writes before a flush.
    // Reserve before publishing a new subscriber so invalidation cannot fail
    // halfway through a write or disposal.
    fn reserve_propagation(&mut self) -> Result<(), EcsError> using alloc: Alloc<'_> {
        let bound = self.nodes.len().checked_add(1).ok_or(EcsError::EntityCapacityExceeded)?;
        self.push_stack.try_reserve(bound)?;
        let memos = self.pending_memos.len();
        let effects = self.pending_effects.len();
        if memos > bound {
            return Err(EcsError::TraversalBoundExceeded { limit: bound });
        }
        self.pending_memos.try_reserve(bound - memos)?;
        if effects > bound {
            return Err(EcsError::TraversalBoundExceeded { limit: bound });
        }
        self.pending_effects.try_reserve(bound - effects)?;
        Ok(())
    }

    fn mark_subscribers(&mut self, root: NodeId) using alloc: Alloc<'_> {
        let mut current = Some(root);
        while let Some(id) = current {
            if let Some(node) = self.nodes.get(u32_to_usize(id.0)) {
                for &sub in node.subs.iter() {
                    let Some(next) = self.nodes.get(u32_to_usize(sub.0)) else { continue };
                    let direct = id == root;
                    if next.state.get() != DirtyState::Clean {
                        if direct {
                            next.state.set(DirtyState::Dirty);
                        }
                        continue;
                    }
                    next.state.set(if direct { DirtyState::Dirty } else { DirtyState::Check });
                    if next.kind == NodeKind::Memo {
                        self.push_stack.push(sub);
                        if !next.queued.replace(true) {
                            self.pending_memos.push(sub);
                        }
                    } else if next.kind == NodeKind::Effect && !next.queued.replace(true) {
                        self.pending_effects.push(sub);
                    }
                }
            }
            current = self.push_stack.pop();
        }
    }

    // An effect can branch to a previously unread memo. Refresh pending
    // values before invoking user code so side effects never need replay.
    fn prepare_memos(&mut self) -> Result<(), EcsError> using alloc: Alloc<'a> {
        while let Some(&id) = self.pending_memos.as_slice().last() {
            self.ensure_fresh(id)?;
            if let Some(node) = self.nodes.get(u32_to_usize(id.0)) {
                node.queued.set(false);
            }
            let _ = self.pending_memos.pop();
        }
        Ok(())
    }

    fn ensure_fresh(&mut self, target: NodeId) -> Result<(), EcsError> using alloc: Alloc<'a> {
        self.eval_stack.clear();
        self.eval_stack.try_push((target, 0)).map_err(|r| EcsError::Alloc(r.why))?;

        let mut steps: usize = 0;
        let max_steps = self.nodes.len().saturating_mul(8).saturating_add(64);
        while let Some((nid, cursor)) = self.eval_stack.pop() {
            if steps >= max_steps {
                return Err(EcsError::TraversalBoundExceeded { limit: max_steps });
            }
            let idx = u32_to_usize(nid.0);
            let (kind, state) = match self.nodes.get(idx) {
                Some(n) => (n.kind, n.state.get()),
                None => continue,
            };
            if kind != NodeKind::Memo || state == DirtyState::Clean {
                continue;
            }

            // Resume at the next edge, not the start of the list. At most
            // one child frame is live per parent, even in a dense DAG.
            steps += 1;
            let mut next = None;
            if let Some(node) = self.nodes.get(idx) {
                let limit = node.deps.len();
                for pos in cursor..limit {
                    let &(dep, _) = node.deps.get(pos).ok_or(EcsError::TraversalBoundExceeded { limit })?;
                    if let Some(dn) = self.nodes.get(u32_to_usize(dep.0)) {
                        if dn.kind == NodeKind::Memo && dn.state.get() != DirtyState::Clean {
                            next = Some((pos + 1, dep));
                            break;
                        }
                    }
                }
            }
            if let Some((resume, dep)) = next {
                self.eval_stack.try_push((nid, resume)).map_err(|r| EcsError::Alloc(r.why))?;
                self.eval_stack.try_push((dep, 0)).map_err(|r| EcsError::Alloc(r.why))?;
                continue;
            }

            if state == DirtyState::Check && !self.any_dep_epoch_changed(nid) {
                if let Some(node) = self.nodes.get_mut_at(idx) {
                    node.state.set(DirtyState::Clean);
                }
                continue;
            }

            let mut memo_fn = match self.nodes.get_mut_at(idx).and_then(|n| n.memo_fn.take()) {
                Some(f) => f,
                None => continue,
            };
            let mut cell = match self.nodes.get_mut_at(idx).and_then(|n| n.cell.take()) {
                Some(c) => c,
                None => {
                    if let Some(n) = self.nodes.get_mut_at(idx) {
                        n.memo_fn = Some(memo_fn);
                    }
                    continue;
                }
            };

            self.deps_scratch.clear();
            let (value_changed, deferred, error) = {
                let mut cx = ReadCx {
                    nodes: self.nodes.as_slice(),
                    recorded: &mut self.deps_scratch,
                    alloc,
                    deferred_dep: None,
                    error: None,
                };
                let ch = memo_fn.recompute(&mut cx, cell.as_mut());
                (ch, cx.deferred_dep, cx.error)
            };

            if let Some(n) = self.nodes.get_mut_at(idx) {
                n.memo_fn = Some(memo_fn);
                n.cell = Some(cell);
            }

            if let Some(err) = error {
                return Err(err);
            }
            if let Some(missing_dep) = deferred {
                self.eval_stack.try_push((nid, usize::MAX)).map_err(|r| EcsError::Alloc(r.why))?;
                self.eval_stack
                    .try_push((missing_dep, 0))
                    .map_err(|r| EcsError::Alloc(r.why))?;
                continue;
            }

            self.memo_evals = self.memo_evals.saturating_add(1);
            if value_changed {
                self.epoch = self.epoch.saturating_add(1);
                if let Some(n) = self.nodes.get_mut_at(idx) {
                    n.value_epoch = self.epoch;
                }
            }
            self.relink_deps(nid)?;
            if let Some(n) = self.nodes.get_mut_at(idx) {
                if n.value_epoch == 0 {
                    n.value_epoch = self.epoch;
                }
                n.state.set(DirtyState::Clean);
            }
        }
        Ok(())
    }

    fn run_effect_node(&mut self, eid: NodeId) -> Result<bool, EcsError> using alloc: Alloc<'a> {
        let idx = u32_to_usize(eid.0);
        let (kind, state) = match self.nodes.get(idx) {
            Some(n) => (n.kind, n.state.get()),
            None => return Ok(false),
        };
        if kind != NodeKind::Effect || state == DirtyState::Clean {
            return Ok(false);
        }

        if state == DirtyState::Check && !self.any_dep_epoch_changed(eid) {
            if let Some(n) = self.nodes.get_mut_at(idx) {
                n.state.set(DirtyState::Clean);
            }
            return Ok(false);
        }

        let Some(mut effect_fn) = self.nodes.get_mut_at(idx).and_then(|n| n.effect_fn.take()) else {
            return Ok(false);
        };
        self.deps_scratch.clear();
        let error = {
            let mut cx = ReadCx {
                nodes: self.nodes.as_slice(),
                recorded: &mut self.deps_scratch,
                alloc,
                deferred_dep: None,
                error: None,
            };
            effect_fn.run(&mut cx);
            cx.error
        };
        if let Some(n) = self.nodes.get_mut_at(idx) {
            n.effect_fn = Some(effect_fn);
        }
        if let Some(err) = error {
            return Err(err);
        }
        self.effect_evals = self.effect_evals.saturating_add(1);
        self.relink_deps(eid)?;
        if let Some(n) = self.nodes.get_mut_at(idx) {
            n.state.set(DirtyState::Clean);
        }
        Ok(true)
    }

    fn any_dep_epoch_changed(&self, nid: NodeId) -> bool {
        let Some(node) = self.nodes.get(u32_to_usize(nid.0)) else {
            return false;
        };
        for &(dep, observed_epoch) in node.deps.as_slice() {
            if let Some(dn) = self.nodes.get(u32_to_usize(dep.0)) {
                if dn.value_epoch == u64::MAX || dn.value_epoch != observed_epoch {
                    return true;
                }
            }
        }
        false
    }

    fn relink_deps(&mut self, nid: NodeId) -> Result<(), EcsError> using alloc: Alloc<'_> {
        let idx = u32_to_usize(nid.0);
        self.deps_scratch.as_mut_slice().sort_unstable();
        self.deps_scratch.dedup();
        // Install new edges before removing any old ones. On refusal,
        // undo only additions made by this attempt.
        let mut kept = guard(cap::Vec::<(NodeId, u64)>::new(), alloc);
        if let Some(node) = self.nodes.get_mut_at(idx) {
            swap_linear(&mut kept.0, &mut node.deps);
        }
        let mut failure = None;
        for &(dep, _) in self.deps_scratch.as_slice() {
            if kept.0.as_slice().binary_search_by_key(&dep, |p| p.0).is_err() {
                if let Some(dn) = self.nodes.get_mut_at(u32_to_usize(dep.0)) {
                    if let Err(r) = dn.subs.try_insert(nid) {
                        failure = Some(EcsError::Alloc(r.why));
                        break;
                    }
                }
            }
        }
        if failure.is_none() {
            swap_linear(&mut kept.0, &mut self.deps_scratch);
        }
        for &(dep, _) in self.deps_scratch.as_slice() {
            if kept.0.as_slice().binary_search_by_key(&dep, |p| p.0).is_err() {
                if let Some(dn) = self.nodes.get_mut_at(u32_to_usize(dep.0)) {
                    dn.subs.remove(&nid);
                }
            }
        }
        if let Some(node) = self.nodes.get_mut_at(idx) {
            swap_linear(&mut kept.0, &mut node.deps);
        }
        match failure {
            Some(err) => Err(err),
            None => Ok(()),
        }
    }

    /// Free all reactive nodes and scratch buffers via `using alloc: Alloc<'a>`.
    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'a> {
        self.drop_with(alloc);
    }
}

impl<'a, C: crate::guarded::ReleaseIn<'a>> DropWith<C> for ReactiveGraph<'a> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: C) {
        let Self { nodes, pending_effects, pending_memos, eval_stack, push_stack, deps_scratch, .. } = self;
        cx.elements(nodes);
        cx.buffer(pending_effects);
        cx.buffer(pending_memos);
        cx.buffer(eval_stack);
        cx.buffer(push_stack);
        cx.buffer(deps_scratch);
    }
}

// =============================================================================
// DBSP-Style O(log N)-Per-Delta Incremental Collection Aggregates
// =============================================================================

/// O(log N)-per-delta incremental predicate counter backed by a [`Signal<usize>`].
#[blaze::linear]
pub struct IncrementalCount<K: Ord + Copy> {
    flags: BTreeMap<K, bool>,
    count: usize,
    signal: Signal<usize>,
}

impl<K: Ord + Copy> IncrementalCount<K> {
    pub fn new<'a>(graph: &mut ReactiveGraph<'a>) -> Result<Self, EcsError>
    using alloc: Alloc<'a> {
        let signal = graph.signal(0usize)?;
        Ok(Self { flags: BTreeMap::new(), count: 0, signal })
    }

    #[inline]
    pub const fn signal(&self) -> Signal<usize> {
        self.signal
    }

    #[inline]
    pub const fn count(&self) -> usize {
        self.count
    }

    #[inline]
    pub fn get(&self, key: K) -> bool {
        self.flags.get(&key).copied().unwrap_or(false)
    }

    pub fn upsert<'a>(
        &mut self,
        graph: &mut ReactiveGraph<'a>,
        key: K,
        matches: bool,
    ) -> Result<bool, EcsError>
    using alloc: Alloc<'_> {
        if graph.get(self.signal).is_none() {
            return Ok(false);
        }
        let prev_opt = self.flags.get(&key).copied();
        let prev = prev_opt.unwrap_or(false);
        if prev == matches && prev_opt.is_some() {
            return Ok(false);
        }
        let _ = self.flags.try_insert(key, matches).map_err(|r| EcsError::Alloc(r.why))?;
        match (prev, matches) {
            (false, true) => self.count = self.count.saturating_add(1),
            (true, false) => self.count = self.count.saturating_sub(1),
            (false, false) | (true, true) => return Ok(false),
        }
        graph.set(self.signal, self.count)
    }

    pub fn remove<'a>(
        &mut self,
        graph: &mut ReactiveGraph<'a>,
        key: K,
    ) -> Result<bool, EcsError>
    using alloc: Alloc<'_> {
        if graph.get(self.signal).is_none() {
            return Ok(false);
        }
        let Some(prev) = self.flags.remove(&key) else {
            return Ok(false);
        };
        if prev {
            self.count = self.count.saturating_sub(1);
            return graph.set(self.signal, self.count);
        }
        Ok(false)
    }

    /// Free the backing buffers with the active allocator.
    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.drop_with(alloc);
    }
}

impl<C: crate::guarded::Release, K: Ord + Copy> DropWith<C> for IncrementalCount<K> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: C) {
        let Self { flags, .. } = self;
        cx.tree(flags);
    }
}

/// O(log N)-per-delta incremental filtered key list.
#[blaze::linear]
pub struct IncrementalFilter<K: Ord + Copy> {
    pos_by_key: BTreeMap<K, usize>,
    matched: cap::Vec<K>,
    version: Signal<u64>,
}

impl<K: Ord + Copy> IncrementalFilter<K> {
    pub fn new<'a>(graph: &mut ReactiveGraph<'a>) -> Result<Self, EcsError>
    using alloc: Alloc<'a> {
        let version = graph.signal(0u64)?;
        Ok(Self { pos_by_key: BTreeMap::new(), matched: cap::Vec::new(), version })
    }

    #[inline]
    pub const fn version_signal(&self) -> Signal<u64> {
        self.version
    }

    #[inline]
    pub fn matched(&self) -> &[K] {
        self.matched.as_slice()
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.matched.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.matched.is_empty()
    }

    pub fn set_match<'a>(
        &mut self,
        graph: &mut ReactiveGraph<'a>,
        key: K,
        matches: bool,
    ) -> Result<bool, EcsError>
    using alloc: Alloc<'_> {
        let Some(&version) = graph.get(self.version) else {
            return Ok(false);
        };
        if self.pos_by_key.contains_key(&key) == matches {
            return Ok(false);
        }
        let next_v = version.checked_add(1).ok_or(EcsError::EntityCapacityExceeded)?;
        if matches {
            let pos = self.matched.len();
            self.matched.try_reserve(1)?;
            let _ = self.pos_by_key.try_insert(key, pos).map_err(|r| EcsError::Alloc(r.why))?;
            self.matched.push(key);
        } else {
            let Some(pos) = self.pos_by_key.remove(&key) else {
                return Ok(false);
            };
            let _: K = self.matched.remove_swap(pos);
            if let Some(&moved_key) = self.matched.as_slice().get(pos) {
                if let Some(index) = self.pos_by_key.get_mut(&moved_key) {
                    *index = pos;
                }
            }
        }
        graph.set(self.version, next_v)
    }

    /// Free the backing buffers with the active allocator.
    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.drop_with(alloc);
    }
}

impl<C: crate::guarded::Release, K: Ord + Copy> DropWith<C> for IncrementalFilter<K> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: C) {
        let Self { pos_by_key, matched, .. } = self;
        cx.tree(pos_by_key);
        cx.buffer(matched);
    }
}
