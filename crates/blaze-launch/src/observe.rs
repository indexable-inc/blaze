//! The per-function observe overlay: the small stubs a slot's word can point at for a while,
//! the two swap operations that put one in and take it out, and automatic deoptimization of
//! optimized callers that inlined an observed callee (launcher.md; bottom.md section 11:
//! instrumentation is never compiled into a body's code, so a body stays a shareable record
//! and counting, marking, hooks and spans live in stubs reached through the slot word).
//!
//! # The body word
//!
//! A function has two words, not one. The **slot word** is what a call loads and jumps
//! through (`blaze_launch::launch`): it names the body, or a stub. A stub does not end in the
//! body's address; it ends in a jump to the address it reads from the function's **body
//! word**, a second per-function word that always holds the effective plain body address. So
//! the stub is written once and never re-emitted when the body changes: a publish or
//! deoptimization writes the body word, and the stub picks the new body up on its next call.
//!
//! # Inlining deoptimization (hook-toggle retreat)
//!
//! A fast-tier body calls every callee through its slot word. An optimized-tier body may inline
//! callees from its read list (`inlined`), bypassing their slot words. To make observing a
//! callee sound by construction:
//!
//! - Every slot keeps both its `fast` body and (when promoted) its `optimized` body plus the
//!   list of callees that optimized body inlined, and a reference count `deopt_refs` of how
//!   many of those inlined callees are currently observed.
//! - The slot's **effective body** is `optimized` if and only if `optimized.is_some()` and
//!   `deopt_refs == 0`; otherwise it is `fast`.
//! - [`Observe::observe`] increments `deopt_refs` on every optimized caller that inlined `c`
//!   and retreats callers transitioning `0 -> 1` to `fast` before installing the stub on `c`.
//! - [`Observe::plain`] removes the stub on `c`, decrements `deopt_refs` on those callers, and
//!   re-promotes any caller transitioning `1 -> 0` back to its `optimized` body.
//! - [`Observe::publish_optimized`] counts how many of the new record's inlined callees are
//!   already observed; if any are, `deopt_refs > 0` and the caller stays on `fast` until they
//!   return to plain.
//!
//! # The ordering, against a publish
//!
//! Every store here is one aligned word a program thread loads with acquire; the driver stores
//! with release. The body word is written before any slot word that a thread would follow to
//! it, so a thread that loads a stub address from the slot word and then the body word from the
//! stub never reads a body word that names code the slot word's stub was put in to reach.
//! [`ObservePlant`] takes each safeguard out, and the simulation's oracle (`tests::observe`)
//! catches each.

use core::alloc::Allocator;

use blaze_own::{Erased, cap::Vec};
use blaze_own::planted::{NoPlant, Planted, Plants};

use crate::Slot;
use crate::sink::Items;

/// A kind of stub a slot's word can point at. The bytes of each are the driver's
/// (`blaze-launch-rt`'s `observe`); the core knows only that a slot shows one.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Kind {
    /// Count the calls in a per-function counter and, at a threshold, queue the function for
    /// the optimizing tier and store the plain body back in the slot (so a hot function stops
    /// paying). A lost count is fine: the counter is not atomic.
    Count,
    /// Set one byte in a per-thread bitmap indexed by the function id: which functions a test
    /// entered.
    Mark,
    /// Call a runtime routine on entry with the function id and return address, for the
    /// monitor's count, break and allocation sampling.
    Hook,
    /// Entry+exit span hook: saves the return address on a per-thread shadow stack to record
    /// exact function durations and hierarchical parent-child span trees without touching `sp`.
    Span,
    /// Rust global-allocator shim hook (`__rust_alloc*` / `__rdl_*`): profiles every Rust
    /// allocator (`System`, `jemalloc`, `mimalloc`, custom `#[global_allocator]`) with exact
    /// `(size, align)` and zero overhead when switched back to `Plain`.
    Alloc(crate::telemetry::AllocHookKind),
}

/// An address in the launcher's one mapping, as the driver would store it. The core moves no
/// real memory; it carries these so the simulation can follow a thread to the code it reaches.
pub type Addr = u64;

/// What a slot's word names.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Slotword {
    /// No body yet: the lazy stub (`blaze_launch::launch`). A call here resolves.
    Lazy,
    /// The plain body, by its address.
    Body(Addr),
    /// An observe stub of `kind`, at `at`. The stub reads the body word and jumps.
    Stub { kind: Kind, at: Addr },
}

/// One store for the driver to carry out, as one aligned atomic store a program thread may
/// load. A call's writes are carried in the order given.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ObserveWrite {
    /// Store `body` in `slot`'s body word: the address every stub of the slot reads and jumps
    /// to. A publish writes this first.
    Body { slot: Slot, body: Addr },
    /// Store what `slot`'s word names.
    Slot { slot: Slot, to: Slotword },
}

/// A safeguard taken out, for the simulation's controls (`tests`): each must make the oracle
/// fail. Taken through blaze-own's seam (D165): [`Observe::new`] holds [`NoPlant`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ObservePlant {
    /// The overlay as it is.
    None,
    /// `publish` moves an observed slot's word off its stub to the new body, so a function
    /// under observation stops being counted, marked or hooked without `plain`.
    PublishDropsStub,
    /// `publish` leaves the body word stale, so a slot's stub reaches the body it replaced.
    PublishSkipsBody,
    /// `observe` installs the callee's stub without retreating optimized callers that inlined
    /// it, so calls through those callers silently bypass the stub.
    SkipDeoptOnObserve,
    /// `publish_optimized` activates an optimized body even when one of its inlined callees is
    /// already observed.
    PublishOptWhileCalleeObserved,
}

impl Plants for ObservePlant {}

/// One function the overlay keeps the two words and tier/inlining state of.
#[derive(Clone, Copy)]
struct Func {
    /// The slot word, as the driver last stored it.
    word: Slotword,
    /// The fast-tier body address (always calls callees through slot words), or `None` before
    /// the first publish.
    fast: Option<Addr>,
    /// The optimized-tier body address (may inline callees), if promoted.
    optimized: Option<Addr>,
    /// The effective body address currently in the body word.
    active: Option<Addr>,
    /// Slice `[inlined_start..inlined_start + inlined_len]` in `Observe::inlined` naming the
    /// unique callees that `optimized` inlined.
    inlined_start: usize,
    inlined_len: u32,
    /// How many callees in `inlined` are currently observed (`word == Stub { .. }`).
    deopt_refs: u32,
}

impl Func {
    const EMPTY: Func = Func {
        word: Slotword::Lazy,
        fast: None,
        optimized: None,
        active: None,
        inlined_start: 0,
        inlined_len: 0,
        deopt_refs: 0,
    };

    const fn is_observed(&self) -> bool {
        matches!(self.word, Slotword::Stub { .. })
    }

    /// The body this slot should run right now: `optimized` only when no inlined callee is
    /// observed, otherwise `fast`.
    const fn desired_body(&self) -> Option<Addr> {
        match (self.optimized, self.deopt_refs) {
            (Some(opt), 0) => Some(opt),
            (None, _) | (Some(_), 1..) => self.fast,
        }
    }
}

/// The per-function observe overlay of one process, its tables in `A`, the allocator its maker
/// names; `P` its plant seam. See the module documentation.
pub struct Observe<A: Allocator + Copy, P: Planted<ObservePlant> = NoPlant> {
    alloc: Erased<A>,
    funcs: Vec<Func>,
    /// Flat storage of inlined callee slots per optimized caller.
    inlined: Vec<Slot>,
    plant: P,
}

impl<A: Allocator + Copy, P: Planted<ObservePlant>> Drop for Observe<A, P> {
    fn drop(&mut self) {
        with alloc = self.alloc.handle() {
            self.funcs.clear_and_free();
            self.inlined.clear_and_free();
        }
    }
}

impl<A: Allocator + Copy> Observe<A, NoPlant> {
    /// An overlay of `slots` functions, each on its lazy stub with no body yet, in `alloc`.
    pub fn new(slots: u32, alloc: A) -> Observe<A, NoPlant> {
        Observe::planted(slots, alloc, NoPlant)
    }
}

impl<A: Allocator + Copy, P: Planted<ObservePlant>> Observe<A, P> {
    /// [`Observe::new`] with its plant seam: [`NoPlant`] where it ships, an [`ObservePlant`]
    /// under the simulation's controls.
    pub fn planted(slots: u32, alloc: A, plant: P) -> Observe<A, P> {
        let mut overlay = Observe {
            alloc: Erased::new(alloc),
            funcs: Vec::new(),
            inlined: Vec::new(),
            plant,
        };
        overlay.ensure_slots(slots);
        overlay
    }

    /// Ensures the table holds at least `slots` entries (new entries start lazy).
    pub fn ensure_slots(&mut self, slots: u32) {
        let want = crate::index(slots);
        if self.funcs.len() < want {
            with alloc = self.alloc.handle() { self.funcs.resize(want, Func::EMPTY); }
        }
    }

    /// Number of slots currently tracked.
    pub fn len(&self) -> u32 {
        // Both growth paths take a u32 slot count.
        u32::try_from(self.funcs.len()).unwrap_or(u32::MAX)
    }

    pub fn is_empty(&self) -> bool {
        self.funcs.is_empty()
    }

    // Undeclared slots have the same state as freshly declared ones.
    fn func(&self, slot: Slot) -> &Func {
        self.funcs.get(crate::index(slot.0)).unwrap_or(&Func::EMPTY)
    }

    /// What `slot`'s word names now.
    pub fn word(&self, slot: Slot) -> Slotword {
        self.func(slot).word
    }

    /// The effective plain body address of `slot`, or `None` before its first publish.
    pub fn body(&self, slot: Slot) -> Option<Addr> {
        self.func(slot).active
    }

    /// The fast-tier body address of `slot`, if published.
    pub fn fast_body(&self, slot: Slot) -> Option<Addr> {
        self.func(slot).fast
    }

    /// The optimized-tier body address of `slot`, if promoted.
    pub fn optimized_body(&self, slot: Slot) -> Option<Addr> {
        self.func(slot).optimized
    }

    /// Whether `slot` is currently retreated to its fast body due to an observed inlined callee.
    pub fn is_deoptimized(&self, slot: Slot) -> bool {
        let func = self.func(slot);
        func.optimized.is_some() && func.deopt_refs > 0
    }

    /// Whether `slot` shows an observe stub, and of which kind.
    pub fn observed(&self, slot: Slot) -> Option<Kind> {
        match self.word(slot) {
            Slotword::Stub { kind, .. } => Some(kind),
            Slotword::Lazy | Slotword::Body(_) => None,
        }
    }

    /// Emits the body-word and (if plain/lazy) slot-word stores to make `slot` execute `body`.
    fn switch_active<O: Items<ObserveWrite>>(&mut self, slot: Slot, body: Addr, out: &mut O) {
        let plant = self.plant;
        let Some(func) = self.funcs.get_mut(crate::index(slot.0)) else { return };
        func.active = Some(body);
        if !plant.has(ObservePlant::PublishSkipsBody) {
            out.push(ObserveWrite::Body { slot, body });
        }
        match func.word {
            // A stub stays in the slot: it reads the body word just written.
            Slotword::Stub { .. } if !plant.has(ObservePlant::PublishDropsStub) => {}
            // A plain or lazy slot now names the new body outright.
            Slotword::Lazy | Slotword::Body(_) | Slotword::Stub { .. } => {
                func.word = Slotword::Body(body);
                out.push(ObserveWrite::Slot { slot, to: Slotword::Body(body) });
            }
        }
    }

    /// A new plain (fast-tier) body for `slot`, at `body`. Stores the body word first, so every
    /// stub of the slot reaches the new body; moves the slot word to it only when the slot is
    /// plain, so a slot under observation keeps its stub (which reads the new body word).
    /// Also clears any superseded optimized body for `slot`.
    pub fn publish<O: Items<ObserveWrite>>(&mut self, slot: Slot, body: Addr, out: &mut O) {
        // Slot u32::MAX cannot be represented by a u32 slot count.
        let Some(count) = slot.0.checked_add(1) else { return };
        self.ensure_slots(count);
        {
            let Some(func) = self.funcs.get_mut(crate::index(slot.0)) else { return };
            func.fast = Some(body);
            func.optimized = None;
            func.inlined_start = 0;
            func.inlined_len = 0;
            func.deopt_refs = 0;
        }
        self.switch_active(slot, body, out);
    }

    /// Promotes `slot` to an optimized body at `body` that inlined `inlined_callees`.
    /// Requires `slot` to already have a fast body (so it can retreat if any inlined callee is
    /// observed); if no fast body exists yet, `fast` is left unchanged and nothing is published.
    ///
    /// If any callee in `inlined_callees` is currently observed, `slot` records the optimized
    /// body and its `deopt_refs` count but stays on its `fast` body until all those callees
    /// become plain.
    pub fn publish_optimized<O: Items<ObserveWrite>>(
        &mut self,
        slot: Slot,
        body: Addr,
        inlined_callees: &[Slot],
        out: &mut O,
    ) {
        if self.fast_body(slot).is_none() {
            return;
        }
        // Reject the entire promotion before appending any callee if its table cannot fit.
        if let Some(last) = inlined_callees.iter().map(|callee| callee.0).max() {
            let Some(slots) = last.checked_add(1) else { return };
            self.ensure_slots(slots);
        }
        // Append deduplicated inlined callee slots (ignoring self-recursion: observing `slot`
        // itself still goes through `slot`'s own stub at entry).
        let start = self.inlined.len();
        let mut count = 0u32;
        let mut deopt_refs = 0u32;
        for &callee in inlined_callees {
            if callee == slot {
                continue;
            }
            let Some(added) = self.inlined.get(start..) else { return };
            if added.contains(&callee) {
                continue;
            }
            with alloc = self.alloc.handle() { self.inlined.push(callee); }
            count += 1;
            if self.func(callee).is_observed() {
                deopt_refs += 1;
            }
        }
        let activate = {
            let Some(func) = self.funcs.get_mut(crate::index(slot.0)) else { return };
            func.optimized = Some(body);
            func.inlined_start = start;
            func.inlined_len = count;
            func.deopt_refs = deopt_refs;
            if self.plant.has(ObservePlant::PublishOptWhileCalleeObserved) {
                Some(body)
            } else {
                func.desired_body()
            }
        };
        if let Some(target) = activate {
            if self.body(slot) != Some(target) {
                self.switch_active(slot, target, out);
            }
        }
    }

    /// The optimized caller if it inlined this callee.
    fn inliner(&mut self, caller: Slot, callee: Slot) -> Option<&mut Func> {
        if caller == callee {
            return None;
        }
        let func = self.funcs.get_mut(crate::index(caller.0))?;
        func.optimized?;
        let start = func.inlined_start;
        let end = start.checked_add(crate::index(func.inlined_len))?;
        self.inlined.get(start..end)?.contains(&callee).then_some(func)
    }

    /// Puts a stub of `kind` in each of `slots`, at the address `at(slot)` the driver placed
    /// its stub. A slot with no body yet is left alone (nothing to observe until its first
    /// call resolves): the stub would read an unset body word. Stores each slot's body word
    /// before its slot word, and retreats any optimized caller that inlined a newly-observed
    /// slot back to its fast body.
    pub fn observe<O: Items<ObserveWrite>>(
        &mut self,
        slots: &[Slot],
        kind: Kind,
        mut at: impl FnMut(Slot) -> Addr,
        out: &mut O,
    ) {
        let skip_deopt = self.plant.has(ObservePlant::SkipDeoptOnObserve);
        for &slot in slots {
            let (was_observed, body) = {
                let func = self.func(slot);
                (func.is_observed(), func.active)
            };
            let Some(body) = body else {
                continue;
            };
            let stub = Slotword::Stub { kind, at: at(slot) };
            // The body word first: the stub reads it, so it must hold the current body before
            // the slot word points a thread at the stub.
            out.push(ObserveWrite::Body { slot, body });
            // Newly observed: retreat every optimized caller that inlined `slot` back to fast.
            // Fast path: when no caller has any inlined callees (`self.inlined.is_empty()`),
            // scanning `0..self.funcs.len()` is guaranteed a no-op (prevents O(N^2) pre-arm!).
            if !was_observed && !skip_deopt && !self.inlined.is_empty() {
                for caller in (0..self.len()).map(Slot) {
                    let Some(func) = self.inliner(caller, slot) else { continue };
                    let retreat = {
                        let prev = func.deopt_refs;
                        func.deopt_refs = prev.saturating_add(1);
                        if prev == 0 { func.fast } else { None }
                    };
                    if let Some(fast) = retreat {
                        if func.active != Some(fast) {
                            self.switch_active(caller, fast, out);
                        }
                    }
                }
            }
            // Publish the stub last so a new caller cannot still load an inlining body
            // after the callee starts being observed.
            let Some(func) = self.funcs.get_mut(crate::index(slot.0)) else { continue };
            func.word = stub;
            out.push(ObserveWrite::Slot { slot, to: stub });
        }
    }

    /// Retreats and invalidates every optimized caller that inlined `edited` so subsequent calls
    /// route through `edited`'s slot word and execute its newly hot-patched body.
    ///
    /// Returns the number of optimized callers retreated.
    pub fn invalidate_inliners<O: Items<ObserveWrite>>(
        &mut self,
        edited: Slot,
        out: &mut O,
    ) -> u32 {
        if self.inlined.is_empty() {
            return 0;
        }
        let mut retreated = 0u32;
        for caller in (0..self.len()).map(Slot) {
            let Some(func) = self.inliner(caller, edited) else { continue };
            let fast = {
                func.optimized = None;
                func.inlined_start = 0;
                func.inlined_len = 0;
                func.deopt_refs = 0;
                func.fast
            };
            if let Some(fast_addr) = fast {
                if func.active != Some(fast_addr) {
                    self.switch_active(caller, fast_addr, out);
                    retreated = retreated.saturating_add(1);
                }
            }
        }
        retreated
    }

    /// Temporarily routes `slot` through a transactional commit gate entry at `gate_entry`
    /// (preserving any active observe stub by writing the body word first).
    pub fn route_via_gate<O: Items<ObserveWrite>>(
        &mut self,
        slot: Slot,
        gate_entry: Addr,
        out: &mut O,
    ) {
        let Some(count) = slot.0.checked_add(1) else { return };
        self.ensure_slots(count);
        self.switch_active(slot, gate_entry, out);
    }

    /// Takes the stub out of each of `slots`: stores the plain body address back in the slot
    /// word, and re-promotes any deoptimized caller whose inlined callees are now all plain.
    /// A slot with no body, or already plain, is left alone.
    pub fn plain<O: Items<ObserveWrite>>(&mut self, slots: &[Slot], out: &mut O) {
        for &slot in slots {
            let removed = {
                let Some(func) = self.funcs.get_mut(crate::index(slot.0)) else { continue };
                if let (Slotword::Stub { .. }, Some(body)) = (func.word, func.active) {
                    func.word = Slotword::Body(body);
                    out.push(ObserveWrite::Slot { slot, to: Slotword::Body(body) });
                    true
                } else {
                    false
                }
            };
            if removed && !self.inlined.is_empty() {
                for caller in (0..self.len()).map(Slot) {
                    let Some(func) = self.inliner(caller, slot) else { continue };
                    let repromote = {
                        func.deopt_refs = func.deopt_refs.saturating_sub(1);
                        if func.deopt_refs == 0 { func.optimized } else { None }
                    };
                    if let Some(opt) = repromote {
                        if func.active != Some(opt) {
                            self.switch_active(caller, opt, out);
                        }
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod invalidate_tests {
    use super::*;
    use blaze_own::{DropWith, LinearGuard};

    #[test]
    fn undeclared_reads_are_lazy_and_unrepresentable_writes_do_nothing() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut obs = Observe::new(1, alloc);
        let mut writes = LinearGuard::new(Vec::<ObserveWrite>::new(), |v| v.drop_with(alloc));
        let invalid = Slot(u32::MAX);
        assert_eq!(obs.word(Slot(1)), Slotword::Lazy);
        assert_eq!(obs.body(invalid), None);
        assert_eq!(obs.fast_body(invalid), None);
        assert_eq!(obs.optimized_body(invalid), None);
        assert_eq!(obs.observed(invalid), None);
        assert!(!obs.is_deoptimized(invalid));
        obs.publish(Slot(0), 0x1000, &mut (&mut *writes, alloc));
        writes.clear();
        obs.publish(invalid, 0x2000, &mut (&mut *writes, alloc));
        obs.route_via_gate(invalid, 0x3000, &mut (&mut *writes, alloc));
        obs.publish_optimized(invalid, 0x4000, &[], &mut (&mut *writes, alloc));
        obs.publish_optimized(Slot(0), 0x5000, &[Slot(1), invalid], &mut (&mut *writes, alloc));
        assert!(writes.is_empty());
        assert_eq!(obs.len(), 1);
        assert_eq!(obs.body(Slot(0)), Some(0x1000));
        assert_eq!(obs.optimized_body(Slot(0)), None);
    }

    #[test]
    fn invalidate_inliners_retreats_only_callers_that_inlined_edited_callee() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut obs = Observe::new(4, alloc);
        let mut writes = LinearGuard::new(Vec::<ObserveWrite>::new(), |v| v.drop_with(alloc));

        // Publish fast bodies for callee (slot 1), caller_a (slot 2), caller_b (slot 3).
        obs.publish(Slot(1), 0x1000, &mut (&mut *writes, alloc));
        obs.publish(Slot(2), 0x2000, &mut (&mut *writes, alloc));
        obs.publish(Slot(3), 0x3000, &mut (&mut *writes, alloc));
        // Promote caller_a (inlined callee 1) and caller_b (inlined nothing).
        obs.publish_optimized(Slot(2), 0x2100, &[Slot(1)], &mut (&mut *writes, alloc));
        obs.publish_optimized(Slot(3), 0x3100, &[], &mut (&mut *writes, alloc));
        assert_eq!(obs.body(Slot(2)), Some(0x2100));
        assert_eq!(obs.body(Slot(3)), Some(0x3100));

        // Hot-patch callee 1 -> 0x1200 and invalidate inliners.
        writes.clear();
        obs.publish(Slot(1), 0x1200, &mut (&mut *writes, alloc));
        let retreated = obs.invalidate_inliners(Slot(1), &mut (&mut *writes, alloc));
        assert_eq!(retreated, 1);
        assert_eq!(obs.body(Slot(1)), Some(0x1200));
        assert_eq!(obs.body(Slot(2)), Some(0x2000), "caller_a must retreat to fast body");
        assert_eq!(obs.optimized_body(Slot(2)), None, "stale opt body must be cleared");
        assert_eq!(obs.body(Slot(3)), Some(0x3100), "unrelated caller_b stays on opt body");
    }
}
