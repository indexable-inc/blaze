//! [`Slots`]: the program's two words a function, as its control thread keeps them.
//!
//! - **The slot word** is what every caller loads and jumps through: the need stub (no code yet),
//!   the function's body itself (nothing observed: a call pays nothing), or a watch stub.
//! - **The body word** is the function's current code: the need stub or a body. A watch stub
//!   does what it watches ([`Watch`]: a count toward heat's bound, a test's mark, the viewer's
//!   hooks), then jumps through the body word.
//!
//! No instrumentation is ever compiled into a body, so a body's bytes are the same whatever is
//! watched, and a code record's key holds nothing about it ([`crate::CodeKey`]).
//!
//! The rule that keeps the two words true together: [`Slots::publish`] places the new body,
//! stores the body word, and stores the slot word too only when it held the old body word (no
//! stub in it); [`Slots::observe`] and [`Slots::plain`] change the slot's watch and store the
//! slot word as a stub, or as the body word *now* when the watch is empty. The control thread
//! is the one writer of both words: a stub's runtime call (a count reaching zero) only queues its
//! slot for the control thread and stores nothing, so a publish and an observe or plain are never
//! two writers racing on a word, whatever order their requests come in. Each call's writes are
//! carried in order after the last call's, so memory goes through the states the core went
//! through. A word never names code that is not whole: [`Write::Place`] comes before any store
//! that names it, and a word is one `u64` ([`Word`]), so no thread can see half of it.
//!
//! A replaced body is retired, never freed while a frame can be in it. This is blaze-launch's
//! epoch protocol (`blaze_launch::launch`, promise 4) with one body a batch, since a first call
//! and a promotion each mean what the code they replace meant and need no gate:
//!
//! - The publish that unlinks a body stamps it with the epoch it then publishes, after both
//!   stores: from then no word names it.
//! - A thread reports an epoch it loaded *before* it walked its stack, and the frames of its
//!   stack that are in placed code. It clears each retired body stamped at or before that epoch
//!   that none of its frames is in. Once clear, always: no word names the body any more. A stub
//!   is no safepoint, so a thread between a stub's load of the body word and its jump is not
//!   reported there, as a caller between its load of the slot word and its call is not.
//! - A thread is told to the core with the epoch its parent loaded before starting it, and holds
//!   only what is retired after that; a thread that ends holds nothing.
//! - [`Slots::collect`] frees a body once every thread that was alive at its stamp cleared it.
//!
//! What the driver keeps (the launcher's control thread, blaze-launch-rt's `drive`): it carries
//! each call's writes in order; a publish or a collect only once every earlier write is carried
//! (an observe or plain may come at any time: its writes follow the earlier ones in the queue);
//! a store and the epoch are each one atomic store with release order, a thread's loads acquire.
//! A `collect` before a publish's writes are carried frees a body while the old word is still in
//! memory, and a thread begun then can enter it: the core refuses such a thread
//! ([`Error::BehindFree`]), never runs it.

#![blaze::sans_io]

use core::fmt;

use blaze_hash::cap::Set;
use blaze_own::blaze_int::{Cast, idx};
use blaze_own::cap::Vec;
use blaze_own::{Alloc, AllocFailure, BrandedAlloc, DropWith, soa};

use crate::guarded::GuardedVec;

#[cfg(test)]
use crate::Plant;
use crate::{CodeRef, SlotId, ThreadId, Tier, Watch};

/// A placed body, by its number among every body the program ever placed: the offset the code
/// area handed out for it, which is never handed out again (launcher.md, "Code is appended").
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Body(pub u32);

/// What one word holds, all in one `u64`: 0 is the need stub; with the stub bit set, the slot's
/// watch stub for the watch in the low bits; else the body's number plus one, with the top bit
/// set for optimized code. In the program a word holds an address: of the need stub, of the
/// slot's stub for that watch, or of the body (whose tier is found from it). One store writes it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Word(pub u64);

const OPTIMIZED_BIT: u64 = 1 << 63;
const STUB_BIT: u64 = 1 << 62;

impl Word {
    pub const NEED: Word = Word(0);

    pub const fn of(body: Body, tier: Tier) -> Word {
        let bit = match tier {
            Tier::Fast => 0,
            Tier::Optimized => OPTIMIZED_BIT,
        };
        Word((Cast::<u32, u64>::widen(body.0) + 1) | bit)
    }

    pub const fn stub(watch: Watch) -> Word {
        Word(STUB_BIT | Cast::<u16, u64>::widen(watch.0))
    }

    /// What a call that loaded this word runs. A malformed word names no
    /// usable code or stub, so request resolution instead of aliasing a body.
    pub const fn names(self) -> Names {
        if self.0 & STUB_BIT != 0 {
            let watch = self.0 & !STUB_BIT;
            if watch > Cast::<u16, u64>::widen(u16::MAX) {
                return Names::Need;
            }
            let [lo, hi, ..] = watch.to_le_bytes();
            return Names::Stub(Watch(u16::from_le_bytes([lo, hi])));
        }
        let payload = self.0 & !OPTIMIZED_BIT;
        if payload == 0 || payload > Cast::<u32, u64>::widen(u32::MAX) + 1 {
            return Names::Need;
        }
        let tier = if self.0 & OPTIMIZED_BIT != 0 { Tier::Optimized } else { Tier::Fast };
        let [a, b, c, d, ..] = (payload - 1).to_le_bytes();
        Names::Code { body: Body(u32::from_le_bytes([a, b, c, d])), tier }
    }
}

/// What a word names.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Names {
    /// Not compiled here yet: a call raises a need.
    Need,
    /// A watch stub: it does what it watches, then jumps through the body word. Only ever in a
    /// slot word.
    Stub(Watch),
    Code { body: Body, tier: Tier },
}

/// One thing for the driver to do, in the order given.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Write {
    /// Read `code` from the store, copy it to `body`'s range, apply its fixups and check it
    /// against its record's digest. No word names it yet.
    Place { body: Body, slot: SlotId, code: CodeRef },
    /// Store `word` in `slot`'s body word: what its stubs jump to.
    Body { slot: SlotId, word: Word },
    /// Store `word` in `slot`'s slot word: what its callers jump to.
    Slot { slot: SlotId, word: Word },
    /// Publish the epoch where threads load it.
    Epoch { epoch: u64 },
    /// No thread is or can be in `body`: its range, unwind entry and symbol go.
    Free { body: Body },
}

/// Why the core refused a call. Each names what it is about; none changes the core's state.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Error {
    /// A table of no slot, or of more than a word can number.
    Config { what: &'static str, value: u64 },
    NoSlot { slot: SlotId, slots: u32 },
    /// The code the body word names already, published again: two publishes of one record
    /// (single flight broken upstream).
    Same { slot: SlotId, code: CodeRef },
    /// More bodies than the code area numbers: the program is restarted in place.
    Full { most: u32 },
    NoThread { thread: ThreadId },
    ThreadTwice { thread: ThreadId },
    /// An epoch a thread cannot have loaded: past the last published.
    Epoch { thread: ThreadId, said: u64, published: u64 },
    /// A frame in a body that was never placed.
    NoBody { thread: ThreadId, body: Body },
    /// A thread began on an epoch older than a body already freed: it may have loaded that
    /// body's word, so it may be in freed code. The driver carried a [`Write::Free`] before the
    /// [`Write::Epoch`] it follows, or began the thread on an epoch loaded before that.
    BehindFree { thread: ThreadId, epoch: u64, freed: u64 },
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Error::Config { what, value } => write!(f, "the slot table: {what} ({value})"),
            Error::NoSlot { slot, slots } => {
                write!(f, "slot {} is past the table's {slots} slots", slot.0)
            }
            Error::Same { slot, code } => write!(
                f,
                "slot {} was given the code it runs, {:02x?}, again: one record published twice",
                slot.0,
                code.0.get(..8).ok_or(fmt::Error)?
            ),
            Error::Full { most } => write!(
                f,
                "the code area has numbered all its {most} bodies: the program must start again"
            ),
            Error::NoThread { thread } => write!(f, "thread {} was never told", thread.0),
            Error::ThreadTwice { thread } => write!(f, "thread {} was told twice", thread.0),
            Error::Epoch { thread, said, published } => write!(
                f,
                "thread {} reported epoch {said}, past the last published, {published}",
                thread.0
            ),
            Error::NoBody { thread, body } => write!(
                f,
                "thread {} reported a frame in body {}, which was never placed",
                thread.0, body.0
            ),
            Error::BehindFree { thread, epoch, freed } => write!(
                f,
                "thread {} began on epoch {epoch}, older than a body freed at epoch {freed}: it may run freed code",
                thread.0
            ),
        }
    }
}

impl core::error::Error for Error {}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Life {
    /// Its slot's body word names it.
    Bound,
    /// Replaced; waits for every thread to clear it.
    Retired,
    Freed,
}

#[derive(Clone, Copy, Debug)]
struct Placed {
    slot: SlotId,
    tier: Tier,
    code: CodeRef,
    life: Life,
    /// Temporary membership during a complete stack report.
    on_stack: bool,
}

/// One retired body and the threads that have not cleared it.
#[blaze::linear]
struct Batch {
    /// The epoch the publish that unlinked it published, after its stores.
    stamp: u64,
    body: Body,
    waiting: Set<ThreadId>,
}

impl<'a> DropWith<Alloc<'a>> for Batch {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        self.waiting.drop_with(cx);
    }
}

/// A body as the core knows it: what a program counter in the area names.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Found {
    pub slot: SlotId,
    pub tier: Tier,
    pub code: CodeRef,
    /// Whether its slot's body word names it now; else it is retired or freed.
    pub bound: bool,
    pub freed: bool,
}

soa! {
    unmanaged
    /// One slot, by columns: a call loads `slot_words` alone, a stub `body_words` alone.
    struct Row, Rows, RowRef {
        slot_word: Word => slot_words / slot_words_mut,
        body_word: Word => body_words / body_words_mut,
        watch: Watch => watches / watches_mut,
    }
}

/// The table of one program. See the module's documentation.
#[blaze::linear]
pub struct Slots<'id> {
    table: Rows<'id>,
    bodies: Vec<Placed>,
    batches: Vec<Batch>,
    /// Every thread alive, as told.
    threads: Set<ThreadId>,
    epoch: u64,
    /// The newest stamp of a body freed: no thread may begin on an older epoch.
    freed_through: u64,
    /// The most bodies the code area numbers.
    most_bodies: u32,
    #[cfg(test)]
    pub(crate) plant: Plant,
}

impl<'id> Slots<'id> {
    /// A table of `slots` slots, each at its need stub and watching nothing, whose area numbers
    /// at most `most_bodies` bodies, in `alloc`.
    pub fn new(
        slots: u32,
        most_bodies: u32,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<Slots<'id>, Error> {
        if slots == 0 {
            return Err(Error::Config { what: "a table of no slot", value: 0 });
        }
        let count = idx(slots);
        let table = Rows::try_from_elem_in(
            alloc,
            Row { slot_word: Word::NEED, body_word: Word::NEED, watch: Watch::NONE },
            count,
        ).map_err(|cause| Error::Config {
            what: match cause {
                AllocFailure::CapacityOverflow { .. } => "slot table exceeds address space",
                AllocFailure::Refused { .. } => "allocator refused slot table",
            },
            value: u64::from(slots),
        })?;
        Ok(Slots {
            table,
            bodies: Vec::new(),
            batches: Vec::new(),
            threads: Set::new(),
            epoch: 0,
            freed_through: 0,
            most_bodies,
            #[cfg(test)]
            plant: Plant::None,
        })
    }

    pub fn slots(&self) -> u32 {
        // The table has its original u32 length for the lifetime of the run.
        u32::try_from(self.table.len()).unwrap_or(u32::MAX)
    }

    /// The epoch last published.
    pub fn epoch(&self) -> u64 {
        self.epoch
    }

    /// `slot`'s slot word, body word and watch, as the core last decided them (the driver's
    /// memory holds them once the writes are carried out).
    pub fn words(&self, slot: SlotId) -> Result<(Word, Word, Watch), Error> {
        let row = self.table.get(slot.index()).ok_or(Error::NoSlot { slot, slots: self.slots() })?;
        Ok((*row.slot_word, *row.body_word, *row.watch))
    }

    /// Retired bodies not freed yet.
    pub fn retired(&self) -> usize {
        self.batches.len()
    }

    pub fn found(&self, body: Body) -> Option<Found> {
        let placed = self.bodies.get(idx(body.0))?;
        Some(Found {
            slot: placed.slot,
            tier: placed.tier,
            code: placed.code,
            bound: placed.life == Life::Bound,
            freed: placed.life == Life::Freed,
        })
    }

    /// Makes `code` what `slot` runs, at `tier`: a new body placed, the body word stored, the
    /// slot word stored too when it held the old body word (never over a stub, whose watch goes
    /// on, now in front of the new body); the body it replaces, if any, retired under the epoch
    /// it publishes. A first call and a promotion each mean what the function means; the code
    /// the body word names already is refused.
    pub fn publish(
        &mut self,
        slot: SlotId,
        tier: Tier,
        code: CodeRef,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
        out: &mut GuardedVec<'_, Write>,
    ) -> Result<Body, Error> {
        let at = slot.index();
        let missing = Error::NoSlot { slot, slots: self.slots() };
        let (slots, bodies, _) = self.table.columns_mut();
        let slot_word = slots.get_mut(at).ok_or(missing)?;
        let body_word = bodies.get_mut(at).ok_or(missing)?;
        let old = *body_word;
        let next = u32::try_from(self.bodies.len()).map_err(|_| Error::Full { most: self.most_bodies })?;
        let retired = match old.names() {
            Names::Code { body, .. } => {
                let placed = self.bodies.get(idx(body.0)).ok_or(Error::Config {
                    what: "slot names a missing body", value: u64::from(body.0),
                })?;
                if placed.code == code {
                    return Err(Error::Same { slot, code });
                }
                Some(body)
            }
            Names::Need | Names::Stub(_) => None,
        };
        if next >= self.most_bodies {
            return Err(Error::Full { most: self.most_bodies });
        }
        let body = Body(next);
        let raw = *alloc.alloc();
        with alloc = raw {
            self.bodies.try_push(Placed { slot, tier, code, life: Life::Bound, on_stack: false })
                .map_err(|refused| Error::Config {
                    what: match refused.why {
                        AllocFailure::CapacityOverflow { .. } => "body table exceeds address space",
                        AllocFailure::Refused { .. } => "allocator refused body table growth",
                    },
                    value: u64::from(next),
                })?;
        }
        let word = Word::of(body, tier);
        *body_word = word;
        #[cfg(test)]
        let publish_over_stub = self.plant == Plant::PublishOverStub;
        #[cfg(not(test))]
        let publish_over_stub = false;
        #[cfg(test)]
        let early = self.plant == Plant::StoreBeforePlace;
        #[cfg(not(test))]
        let early = false;
        let plain = *slot_word == old || publish_over_stub;
        if !early {
            out.push(Write::Place { body, slot, code });
        }
        out.push(Write::Body { slot, word });
        if plain {
            *slot_word = word;
            out.push(Write::Slot { slot, word });
        }
        if early {
            out.push(Write::Place { body, slot, code });
        }
        if let Some(old) = retired {
            // The prior body was checked above and publication only appends.
            self.bodies.get_mut(idx(old.0)).ok_or(Error::Config {
                what: "slot lost its prior body", value: u64::from(old.0),
            })?.life = Life::Retired;
            // At most one retirement per publication, bounded by most_bodies (u32).
            let epoch = self.epoch + 1;
            self.epoch = epoch;
            with alloc = raw {
                self.retire(epoch, old);
            }
            out.push(Write::Epoch { epoch });
        }
        Ok(body)
    }

    fn retire(&mut self, stamp: u64, body: Body) using alloc: Alloc<'_> {
        // Reserve before taking ownership of the linear wait list.
        self.batches.reserve(1);
        // A clone preserves capacity. Avoid copying a past thread peak into every batch.
        if self.threads.capacity() / 2 > self.threads.len() {
            self.threads.shrink_to_fit();
        }
        let waiting = self.threads.clone_in();
        self.batches.push(Batch { stamp, body, waiting });
    }

    /// Turns `watch` on for `slot`: its slot word becomes the stub for the slot's whole watch.
    pub fn observe(&mut self, slot: SlotId, watch: Watch, out: &mut GuardedVec<'_, Write>) -> Result<(), Error> {
        self.watch(slot, watch, true, out)
    }

    /// Turns `watch` off for `slot`: its slot word becomes the stub for what is still watched,
    /// or, with nothing left, the body word as it is now (never one remembered from before).
    pub fn plain(&mut self, slot: SlotId, watch: Watch, out: &mut GuardedVec<'_, Write>) -> Result<(), Error> {
        self.watch(slot, watch, false, out)
    }

    fn watch(&mut self, slot: SlotId, watch: Watch, on: bool, out: &mut GuardedVec<'_, Write>) -> Result<(), Error> {
        let at = slot.index();
        let missing = Error::NoSlot { slot, slots: self.slots() };
        let (slots, bodies, watches) = self.table.columns_mut();
        let current = slots.get_mut(at).ok_or(missing)?;
        let body = bodies.get(at).ok_or(missing)?;
        let watched = watches.get_mut(at).ok_or(missing)?;
        let now = watched.with(watch, on);
        *watched = now;
        let word = match now.is_none() {
            true => *body,
            false => Word::stub(now),
        };
        if *current != word {
            *current = word;
            out.push(Write::Slot { slot, word });
        }
        Ok(())
    }

    /// A thread began, having loaded `epoch` before it could run any of the program's code (its
    /// parent loaded it before starting it): it holds what is retired after that until it reports.
    pub fn thread_began(
        &mut self,
        thread: ThreadId,
        epoch: u64,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<(), Error> {
        if self.threads.contains(&thread) {
            return Err(Error::ThreadTwice { thread });
        }
        if epoch > self.epoch {
            return Err(Error::Epoch { thread, said: epoch, published: self.epoch });
        }
        if epoch < self.freed_through {
            return Err(Error::BehindFree { thread, epoch, freed: self.freed_through });
        }
        let raw = *alloc.alloc();
        with alloc = raw {
            self.threads.insert(thread);
            for batch in self.batches.iter_mut().rev() {
                if batch.stamp <= epoch {
                    break;
                }
                batch.waiting.insert(thread);
            }
        }
        Ok(())
    }

    /// A thread ended: it is in no code any more.
    pub fn thread_ended(&mut self, thread: ThreadId) -> Result<(), Error> {
        if !self.threads.remove(&thread) {
            return Err(Error::NoThread { thread });
        }
        let mut at = 0;
        while let Some(batch) = self.batches.get_mut_at(at) {
            batch.waiting.remove(&thread);
            at += 1;
        }
        Ok(())
    }

    /// A thread's stack after it loaded `epoch`: the bodies its frames are in, and whether the
    /// walk reached the stack's end (one that gave up holds everything). Reports are taken in any
    /// order: what a thread cleared stays cleared.
    pub fn report(
        &mut self,
        thread: ThreadId,
        epoch: u64,
        frames: &[Body],
        complete: bool,
    ) -> Result<(), Error> {
        if epoch > self.epoch {
            return Err(Error::Epoch { thread, said: epoch, published: self.epoch });
        }
        if let Some(body) = frames.iter().find(|body| idx(body.0) >= self.bodies.len()) {
            return Err(Error::NoBody { thread, body: *body });
        }
        if !self.threads.contains(&thread) {
            return Err(Error::NoThread { thread });
        }
        if !complete {
            return Ok(());
        }
        for body in frames {
            self.bodies.get_mut(idx(body.0)).ok_or(Error::NoBody { thread, body: *body })?.on_stack = true;
        }
        let mut at = 0;
        while let Some(batch) = self.batches.get_mut_at(at) {
            if batch.stamp > epoch {
                break;
            }
            if self.bodies.get(idx(batch.body.0)).is_some_and(|placed| !placed.on_stack) {
                batch.waiting.remove(&thread);
            }
            at += 1;
        }
        for body in frames {
            self.bodies.get_mut(idx(body.0)).ok_or(Error::NoBody { thread, body: *body })?.on_stack = false;
        }
        Ok(())
    }

    /// Frees every retired body every thread cleared, the oldest first: how many.
    pub fn collect(
        &mut self,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
        out: &mut GuardedVec<'_, Write>,
    ) -> usize {
        let mut kept = 0;
        #[cfg(test)]
        let free_early = self.plant == Plant::FreeEarly;
        #[cfg(not(test))]
        let free_early = false;
        // Compact survivors in stamp order. Each retired wait list moves to the suffix
        // and stays owned by the table until the writes have been emitted.
        let mut at = 0;
        while let Some(batch) = self.batches.get(at) {
            let body = batch.body;
            // Only a known retired body can be freed. Keep every other wait list intact.
            if let Some(placed) = self.bodies.get_mut(idx(body.0)).filter(|_| batch.waiting.is_empty() || free_early) {
                self.freed_through = self.freed_through.max(batch.stamp);
                placed.life = Life::Freed;
                out.push(Write::Free { body });
            } else {
                with alloc = *alloc.alloc() {
                    if let Some([dst, .., src]) = self.batches.get_mut(kept..=at) {
                        blaze_own::swap_linear(dst, src);
                    }
                }
                kept += 1;
            }
            at += 1;
        }
        let freed = self.batches.len() - kept;
        while self.batches.len() > kept {
            let last = self.batches.len() - 1;
            self.batches.remove_swap(last).drop_with(*alloc.alloc());
        }
        freed
    }

    /// Consumes the table, freeing every buffer in `alloc`.
    #[blaze::consumes]
    pub fn free(self, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        self.table.free(alloc);
        let raw = *alloc.alloc();
        self.bodies.drop_with(raw);
        self.batches.drop_with_alloc_elems(raw);
        self.threads.drop_with(raw);
    }
}

impl<'a, 'id, 'mem> DropWith<&'a BrandedAlloc<'id, Alloc<'mem>>> for Slots<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, Alloc<'mem>>) {
        self.free(cx);
    }
}
