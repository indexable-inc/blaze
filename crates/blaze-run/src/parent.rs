//! [`Parent`]: the `blaze run` process's side of a running program. It is alive exactly as long
//! as the program, and holds nothing a record does not rebuild.
//!
//! The unit of work is a slot's function. Its code record is keyed by [`CodeKey`] (function,
//! tier) and holds no instrumentation, so each is made once and shared by every run whatever
//! any run observes.
//!
//! - **The start.** [`Parent::start`] is given what must have code before the program's first
//!   instruction (the entry, and what runs before `main`: the start sections' initializers) and
//!   what the last run's record says ran. The first are wanted at once; [`Effect::Begin`] goes
//!   out when each is published, [`Effect::NoStart`] when one has no code.
//! - **The startup image.** Before the start, the driver looks up the program's startup image
//!   (blaze-cas `plain::image`, keyed by the manifest) and hands it to [`Parent::warm`]: its rows
//!   are looked up at once, in one pass, so what the start needs is placed before the child's
//!   first ask. The run keeps what it placed before `main` ([`Parent::image`]); when `main`
//!   returns ([`Parent::ended`]) a changed set or order is written back ([`Effect::WriteImage`]).
//!   The image changes when records arrive, never which: a warm run asks for what a cold one does.
//! - **A need.** A thread called a need stub whose record the program does not hold. The slot's
//!   record is looked up by key ([`Effect::Lookup`]); found, it is published; absent, compiled
//!   by the [`Compiler`] ([`Effect::Compile`]), then published. However many threads ask, and
//!   however often, one compile of a function is in flight at a time (single flight), and each
//!   asker is answered with the same outcome after the publish.
//! - **No compile waits.** A compile returns its record or the records it lacks
//!   ([`Compiled::Need`]). The function is then blocked and holds no worker; each lacking record
//!   is made once however many compiles lack it ([`Effect::Make`], [`Parent::made`]), and the
//!   compile is entered again from the top once it lacks nothing.
//! - **Speculation.** The callees of each function published, and what the last run ran, are
//!   wanted at lower priorities ([`Priority`]). A background compile never takes the last free
//!   worker, so a thread's own function never waits behind speculation.
//! - **Hooks.** The viewer turns hooks on or off for a function or a set ([`Parent::toggle`]):
//!   each slot's hooks are kept here and sent as [`Effect::Hooks`], which the program's control
//!   thread makes a hook stub in front of the code (`Slots::observe`, `Slots::plain`). Nothing is
//!   compiled, so a toggle cannot fail and takes effect at the slot's next call, before its code
//!   exists too (the stub then jumps to the need stub).
//! - **Failure (rule 20).** A function that does not compile fails every caller with its typed
//!   [`CompileError`]; nothing else stops. The run goes on.
//! - **Bounds (rule 18).** A compile, with its re-entries, runs against one deadline on the
//!   driver's clock ([`Config::compile_bound`]); past it, its askers are failed with
//!   [`Why::Overran`]. Waiters are capped ([`Config::most_waiters`]).
//!
//! Mirrors `blaze_lazy::fetch::Fetcher` (the daemon-era single flight, priorities and the worker
//! held back for asks), re-seated: one program, records in place of the daemon's memory, and a
//! lookup before every compile.

#![blaze::sans_io]

pub mod declare;

use core::alloc::Allocator;
use core::fmt;

use blaze_own::blaze_int::{Cast, idx};
use blaze_own::cap::{BTreeMap, BTreeSet, Vec, VecDeque};
use blaze_own::{Alloc, AllocFailure, BrandedAlloc, DropWith, LinearGuard, soa};

pub use self::declare::{CompiledNamed, Named, NamedOptimized, Resolve};
pub use crate::first_call::Symbol;
use crate::first_call::{Waiters, expired};
use crate::guarded::GuardedVec;
use crate::registry::RunEvent;
#[cfg(not(test))]
use crate::tier::{Identities, Inlined, usable};
#[cfg(test)]
use crate::tier::{Identities, Inlined, usable_planted};
#[cfg(test)]
use crate::Plant;
use crate::{
    CodeId, CodeKey, CodeRef, CompileError, Hooks, InstanceKey, Made, Nanos, RecordKey,
    SlotId, ThreadId, Tier, Why,
};

/// What a compile is for, the most urgent first.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Priority {
    /// A thread waits for it, or the start does.
    Asked = 0,
    /// A function just published calls it.
    Callee = 1,
    /// The last run ran it.
    History = 2,
}

const PRIORITIES: [Priority; 3] = [Priority::Asked, Priority::Callee, Priority::History];

/// One function of the program's manifest, by slot.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Function {
    pub instance: InstanceKey,
    /// Its body's code identity in this snapshot.
    pub code: CodeId,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Config {
    /// Compiles at once; at least 2, so one is always free for a thread's own function.
    pub workers: u32,
    /// How long a compile, with its re-entries, may take on the driver's clock before its
    /// askers are failed.
    pub compile_bound: Nanos,
    /// The most asks waiting at once.
    pub most_waiters: u32,
}

pub use blaze_code::Read;

/// What the compiler made of one function: its fast-tier code record (written to the store by
/// the compile's task before it ends), the slots its code calls through, and its read list.
pub struct FastRecord<'a> {
    pub code: CodeRef,
    pub callees: GuardedVec<'a, SlotId>,
    pub reads: GuardedVec<'a, Read>,
}

/// The fast tier's compiler: the type checker and codegen behind one call (the real one comes
/// from the new item layer, bottom.md). A pure function of what it reads: it returns its record
/// or the records it lacks, and never waits. Its driver calls it for each [`Effect::Compile`].
pub trait Compiler {
    fn compile<'a>(&mut self, key: CodeKey, alloc: Alloc<'a>) -> Result<Made<'a, FastRecord<'a>>, Why>;
}

/// How one entry of a compile ended, as its driver hands it back. One lifetime: a record's
/// allocator outlives the borrow of it, and the parent reads only its code and callees.
pub enum Compiled<'r> {
    Record(&'r FastRecord<'r>),
    Need(&'r [RecordKey]),
    Failed(Why),
}

/// What a lookup found in the store: the function's fast record by key, and the optimized one
/// by its address, if either is there.
#[derive(Clone, Copy, Debug)]
pub struct Found<'a> {
    pub fast: CodeRef,
    pub callees: &'a [SlotId],
    pub optimized: Option<FoundOptimized<'a>>,
}

#[derive(Clone, Copy, Debug)]
pub struct FoundOptimized<'a> {
    pub code: CodeRef,
    pub inlined: &'a [Inlined],
}

/// One row of a startup image (blaze-cas `plain::image`): a slot and the code record placed in
/// it, in the order the run placed them before `main`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Placement {
    pub slot: SlotId,
    pub code: CodeRef,
}

/// The answer a waiting thread is given.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Answer {
    /// The slot's body word names code: call through the slot again.
    Code { tier: Tier },
    /// The function has no code: the call fails with this.
    Failed(CompileError),
}

/// What the parent asks its driver to do, in order.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Effect {
    /// Look `key`'s records up, then call [`Parent::looked`].
    Lookup { slot: SlotId, key: CodeKey },
    /// Run the compiler on a worker, then call [`Parent::compiled`]. Past `deadline` the
    /// parent's [`Parent::tick`] fails its askers.
    Compile { slot: SlotId, key: CodeKey, priority: Priority, deadline: Nanos },
    /// Make the record `key` (by the store or by its task), then call [`Parent::made`].
    Make { key: RecordKey, priority: Priority },
    /// Tell the program to place `code` as `slot`'s body (`Slots::publish`).
    Publish { slot: SlotId, tier: Tier, code: CodeRef },
    /// Tell the program `slot` is to run with `hooks` (all of them, not a change): its hook stub
    /// goes in or out (`Slots::observe`, `Slots::plain`).
    Hooks { slot: SlotId, hooks: Hooks },
    /// Wake `thread`, which waits on `slot`.
    Answer { thread: ThreadId, slot: SlotId, answer: Answer },
    /// Everything the start needs is published: run the entry.
    Begin,
    /// A function the start needs has no code: the program does not start.
    NoStart(CompileError),
    /// Put [`Parent::image`] in the store as the program's startup image (blaze-cas
    /// blaze-keyed `ReservedTag::Image`, keyed by `StartupImage::key_for(manifest)`), committed with the run's other
    /// records: the set or order of what was placed before `main` changed from the image read.
    WriteImage,
    /// Only under a planted bug: the run stopped at a failed compile.
    Stop(CompileError),
    /// For the run's event stream.
    Say(RunEvent),
    /// Tell the program `symbol` runs through `slot` (the run wire's `Down::Declare`): pushed
    /// before any [`Effect::Publish`] of a record that names `symbol` ([`declare`]).
    Declare { symbol: Symbol, slot: SlotId },
    /// `thread` asked for `symbol`, which names no function of the program: its call fails,
    /// naming it (the run wire's `Down::Failed` with `Failure::Unresolved`).
    Unresolved { thread: ThreadId, symbol: Symbol },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Error {
    Config { what: &'static str, value: u64 },
    NoSlot { slot: SlotId, slots: u32 },
    TooManyWaiters { most: u32, slot: SlotId },
    /// A lookup's answer for a slot that was not being looked up.
    NotLooking { slot: SlotId },
    /// A compile's end for a slot that was not compiling.
    NotCompiling { slot: SlotId },
    /// A `Need` that names nothing: the compile could never be entered again.
    EmptyNeed { slot: SlotId },
    /// A record made that no compile lacked.
    NotNeeded { key: RecordKey },
    /// Optimized code for a slot with no fast code.
    NotReady { slot: SlotId },
    StartedTwice,
    /// The startup image was given after the start, or twice: it must come before the start.
    WarmLate,
    /// A new instance was declared past the slots the program's reservation holds.
    Full { most: u32 },
    /// An instance declared again with another code identity than its slot runs (rule 21: two
    /// values under one key).
    TwoCodes { instance: InstanceKey, slot: SlotId },
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Error::Config { what, value } => write!(f, "the parent's config: {what} ({value})"),
            Error::NoSlot { slot, slots } => {
                write!(f, "the program asked for slot {}, past its {slots}", slot.0)
            }
            Error::TooManyWaiters { most, slot } => {
                write!(f, "more than {most} asks waiting at once, at slot {}", slot.0)
            }
            Error::NotLooking { slot } => {
                write!(f, "a lookup ended for slot {}, which was not being looked up", slot.0)
            }
            Error::NotCompiling { slot } => {
                write!(f, "a compile ended for slot {}, which was not compiling", slot.0)
            }
            Error::EmptyNeed { slot } => {
                write!(f, "the compile of slot {} lacked nothing and returned no record", slot.0)
            }
            Error::NotNeeded { key } => {
                write!(f, "record {:02x?} was made and no compile lacked it", key.0.first_chunk::<8>().ok_or(fmt::Error)?)
            }
            Error::NotReady { slot } => {
                write!(f, "slot {} was tiered before it had fast code", slot.0)
            }
            Error::StartedTwice => write!(f, "the program was started twice"),
            Error::WarmLate => {
                write!(f, "the startup image was given after the start or twice; it comes once, first")
            }
            Error::Full { most } => write!(
                f,
                "a new function was declared past the {most} slots the program's reservation holds (run.md, \"Slot table\")"
            ),
            Error::TwoCodes { instance, slot } => write!(
                f,
                "instance {:02x?} was declared again with another code identity than slot {} runs (rule 21)",
                instance.0.first_chunk::<8>().ok_or(fmt::Error)?,
                slot.0
            ),
        }
    }
}

impl core::error::Error for Error {}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum State {
    Unasked,
    Looking { priority: Priority },
    Queued { priority: Priority, deadline: Option<Nanos> },
    Compiling { priority: Priority, deadline: Nanos },
    /// Waits for `left` records to be made; holds no worker.
    Blocked { priority: Priority, deadline: Nanos, left: usize },
    Ready { tier: Tier, code: CodeRef },
    /// No code. `compiling` while an overrun compile still holds its worker.
    Failed { error: CompileError, compiling: Option<Priority> },
}

impl State {
    fn deadline(self) -> Option<Nanos> {
        match self {
            State::Compiling { deadline, .. } | State::Blocked { deadline, .. } => Some(deadline),
            State::Queued { deadline, .. } => deadline,
            State::Unasked | State::Looking { .. } | State::Ready { .. } | State::Failed { .. } => None,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Start {
    NotYet,
    Waiting,
    Begun,
    Refused,
}

soa! {
    unmanaged
    /// One slot as the parent keeps it: the function it runs, its code's state, and the hooks
    /// the viewer asked for.
    struct Row, Rows, RowRef {
        function: Function => functions / functions_mut,
        state: State => states / states_mut,
        hooks: Hooks => hooks / hooks_mut,
    }
}

/// One program's parent. See the module's documentation.
#[blaze::linear]
pub struct Parent<'id, 'a> {
    alloc: Alloc<'a>,
    config: Config,
    /// A row a slot, by columns ([`Row`]).
    table: Rows<'id>,
    /// Each instance's code identity, extended as new slots are declared.
    ids: BTreeMap<InstanceKey, CodeId>,
    /// Who waits for which slot, in the order they asked.
    waiters: Waiters<'a>,
    startup: BTreeSet<SlotId>,
    deadlines: BTreeSet<(Nanos, SlotId)>,
    queues: [VecDeque<SlotId>; 3],
    /// Each record being made, and the slots whose compiles lack it: the few in flight.
    making: BTreeMap<RecordKey, GuardedVec<'a, SlotId>>,
    running: u32,
    running_background: u32,
    /// What this run placed before `main`, in order: the next startup image.
    placed: GuardedVec<'a, Placement>,
    /// The image this run started from (empty without one), and whether one was given.
    image: GuardedVec<'a, Placement>,
    warmed: bool,
    start: Start,
    now: Nanos,
    compiles: u64,
    /// Each instance's slot, the pairs told to the program, and the most slots ([`declare`]).
    names: declare::Names<'a>,
    #[cfg(test)]
    pub(crate) plant: Plant,
}

impl Identities for Parent<'_, '_> {
    fn code_id(&self, instance: InstanceKey) -> Option<CodeId> {
        self.ids.get(&instance).copied()
    }
}

impl<'id, 'a> Parent<'id, 'a> {
    fn index_functions(functions: &[Function]) -> Result<BTreeMap<InstanceKey, CodeId>, Error>
    using alloc: Alloc<'a>
    {
        if functions.iter().zip(functions.iter().skip(1)).all(|(a, b)| a.instance < b.instance) {
            let mut ids = BTreeMap::new();
            for function in functions {
                ids.insert(function.instance, function.code);
            }
            return Ok(ids);
        }
        let mut pairs = LinearGuard::new(Vec::with_capacity(functions.len()), |v| v.drop_with(alloc));
        pairs.extend_from_iter(functions.iter().map(|function| (function.instance, function.code)));
        pairs.sort_unstable_by_key(|(instance, _)| *instance);
        if let Some(at) = pairs.iter().zip(pairs.iter().skip(1)).position(|(a, b)| a.0 >= b.0) {
            return Err(Error::Config {
                what: "two slots run one instance",
                value: Cast::<usize, u64>::widen(at + 1),
            });
        }
        let mut ids = BTreeMap::new();
        for &(instance, code) in pairs.as_slice() {
            ids.insert(instance, code);
        }
        Ok(ids)
    }

    /// The parent of a program whose slots run `functions`, in `alloc`.
    pub fn new(
        functions: &[Function],
        config: Config,
        alloc: &BrandedAlloc<'id, Alloc<'a>>,
    ) -> Result<Parent<'id, 'a>, Error> {
        if config.workers < 2 {
            return Err(Error::Config {
                what: "fewer than 2 workers: none would be kept for a thread's own function",
                value: u64::from(config.workers),
            });
        }
        if config.compile_bound.0 == 0 || config.most_waiters == 0 {
            return Err(Error::Config { what: "a bound of 0", value: 0 });
        }
        let raw = *alloc.alloc();
        let n = functions.len();
        let slots = u32::try_from(n).map_err(|_| Error::Full { most: u32::MAX })?;
        let ids = with alloc = raw { Self::index_functions(functions) }?;
        let ids = LinearGuard::new(ids, |ids| ids.drop_with(raw));
        let mut table = Rows::try_with_capacity_in(alloc, n).map_err(|cause| Error::Config {
            what: match cause {
                AllocFailure::CapacityOverflow { .. } => "parent slot table exceeds address space",
                AllocFailure::Refused { .. } => "allocator refused parent slot table",
            },
            value: u64::from(slots),
        })?;
        for function in functions {
            table.push(alloc, Row { function: *function, state: State::Unasked, hooks: Hooks::NONE });
        }
        let names = declare::Names::new(functions, slots, raw);
        Ok(Parent {
            names,
            config,
            table,
            ids: LinearGuard::dismiss(ids),
            waiters: Waiters::new(raw),
            startup: BTreeSet::new(),
            deadlines: BTreeSet::new(),
            queues: [VecDeque::new(), VecDeque::new(), VecDeque::new()],
            making: BTreeMap::new(),
            placed: GuardedVec::new_in(raw),
            image: GuardedVec::new_in(raw),
            warmed: false,
            alloc: raw,
            running: 0,
            running_background: 0,
            start: Start::NotYet,
            now: Nanos(0),
            compiles: 0,
            #[cfg(test)]
            plant: Plant::None,
        })
    }

    fn slots(&self) -> u32 {
        u32::try_from(self.table.len()).unwrap_or(u32::MAX)
    }

    // Input slots pass check before dispatch. Internal queues and deadlines
    // retain only those slots, and the table grows without removing rows.
    fn instance(&self, slot: SlotId) -> InstanceKey {
        self.table.functions()[slot.index()].instance
    }

    fn check(&self, slot: SlotId) -> Result<(), Error> {
        match slot.index() < self.table.len() {
            true => Ok(()),
            false => Err(Error::NoSlot { slot, slots: self.slots() }),
        }
    }

    fn state(&self, slot: SlotId) -> State {
        self.table.states()[slot.index()]
    }

    fn set(&mut self, slot: SlotId, state: State) {
        let current = &mut self.table.states_mut()[slot.index()];
        let old = current.deadline();
        let new = state.deadline();
        if old != new {
            if let Some(deadline) = old {
                with alloc = self.alloc { self.deadlines.remove(&(deadline, slot)); }
            }
            if let Some(deadline) = new {
                with alloc = self.alloc { self.deadlines.insert((deadline, slot)); }
            }
        }
        *current = state;
    }

    fn key(&self, slot: SlotId) -> CodeKey {
        CodeKey { function: self.instance(slot), tier: Tier::Fast }
    }

    pub fn function(&self, slot: SlotId) -> Option<Function> {
        self.table.functions().get(slot.index()).copied()
    }

    /// How many compile entries were started (re-entries after a `Need` included).
    pub fn compiles(&self) -> u64 {
        self.compiles
    }

    /// Whether `slot` has code, and at which tier.
    pub fn ready(&self, slot: SlotId) -> Option<Tier> {
        match self.table.states().get(slot.index()) {
            Some(State::Ready { tier, .. }) => Some(*tier),
            None | Some(State::Unasked | State::Looking { .. } | State::Queued { .. }
                | State::Compiling { .. } | State::Blocked { .. } | State::Failed { .. }) => None,
        }
    }

    /// The hooks `slot` is to run with.
    pub fn hooks(&self, slot: SlotId) -> Option<Hooks> {
        self.table.hooks().get(slot.index()).copied()
    }

    /// The startup image's lookup ended, before the start: `None` when the store has no image
    /// of this manifest, else its rows. Each row's slot is looked up at once, in image order and
    /// in this one call, so the driver reads them in one pass (in the store's read order) and
    /// places them before the child's first ask: the Welcome's known slots. A hint, never a
    /// proof: a row is looked up by its slot's key as any need is, and a row the store lacks is
    /// a miss like any other, compiled only when asked.
    pub fn warm(&mut self, image: Option<&[Placement]>, out: &mut GuardedVec<'_, Effect>) -> Result<(), Error> {
        if self.warmed || self.start != Start::NotYet {
            return Err(Error::WarmLate);
        }
        let rows = image.unwrap_or(&[]);
        for row in rows {
            self.check(row.slot)?;
        }
        self.warmed = true;
        self.image.extend_from_slice(rows);
        for row in rows {
            self.want(row.slot, Priority::History, out);
        }
        Ok(())
    }

    /// What this run placed before `main`, in order: the image [`Effect::WriteImage`] puts.
    pub fn image(&self) -> &[Placement] {
        &self.placed
    }

    /// `main` returned: the image is written when what was placed before it differs, in set or
    /// order, from the image the run started from.
    pub fn ended(&mut self, out: &mut GuardedVec<'_, Effect>) {
        if self.placed.as_slice() != self.image.as_slice() {
            out.push(Effect::WriteImage);
        }
    }

    /// The start: `needed` must have code before the first instruction; `history` ran last time.
    pub fn start(
        &mut self,
        needed: &[SlotId],
        history: &[SlotId],
        now: Nanos,
        out: &mut GuardedVec<'_, Effect>,
    ) -> Result<(), Error> {
        if self.start != Start::NotYet {
            return Err(Error::StartedTwice);
        }
        for slot in needed.iter().chain(history) {
            self.check(*slot)?;
        }
        // Reserve the entire start before emitting lookups. A capacity refusal
        // must leave no partial start that could later emit Begin.
        let alloc = self.alloc;
        let mut startup = LinearGuard::new(BTreeSet::new(), |set| set.drop_with(alloc));
        let available = idx(self.config.most_waiters).saturating_sub(self.waiters.len());
        for slot in needed {
            match self.state(*slot) {
                State::Ready { .. } => continue,
                State::Failed { .. } => break,
                State::Unasked | State::Looking { .. } | State::Queued { .. }
                | State::Compiling { .. } | State::Blocked { .. } => {}
            }
            with alloc = alloc { startup.insert(*slot); }
            if startup.len() > available {
                return Err(Error::TooManyWaiters { most: self.config.most_waiters, slot: *slot });
            }
        }
        self.now = self.now.max(now);
        self.start = Start::Waiting;
        core::mem::swap(&mut self.startup, &mut *startup);
        for slot in needed {
            if let State::Failed { error, .. } = self.state(*slot) {
                self.refuse_start(error, out);
                return Ok(());
            }
            self.want(*slot, Priority::Asked, out);
        }
        for slot in history {
            self.want(*slot, Priority::History, out);
        }
        self.begin_if_ready(out);
        self.pump(out);
        Ok(())
    }

    /// `thread` called `slot`'s need stub.
    pub fn need(
        &mut self,
        thread: ThreadId,
        slot: SlotId,
        now: Nanos,
        out: &mut GuardedVec<'_, Effect>,
    ) -> Result<(), Error> {
        self.check(slot)?;
        self.now = self.now.max(now);
        match self.state(slot) {
            State::Ready { tier, .. } => {
                out.push(Effect::Answer { thread, slot, answer: Answer::Code { tier } });
            }
            State::Failed { error, .. } => {
                out.push(Effect::Answer { thread, slot, answer: Answer::Failed(error) });
            }
            #[cfg(test)]
            State::Compiling { priority, deadline } if self.plant == Plant::CompileTwice => {
                self.record_wait(slot, thread)?;
                let key = self.key(slot);
                out.push(Effect::Compile { slot, key, priority, deadline });
            }
            State::Unasked
            | State::Looking { .. }
            | State::Queued { .. }
            | State::Compiling { .. }
            | State::Blocked { .. } => {
                self.record_wait(slot, thread)?;
                self.want(slot, Priority::Asked, out);
            }
        }
        self.pump(out);
        Ok(())
    }

    /// The viewer turned `hooks` on or off for each of `slots`: each slot whose hooks change is
    /// sent its whole set. Nothing is compiled.
    pub fn toggle(
        &mut self,
        slots: &[SlotId],
        hooks: Hooks,
        on: bool,
        out: &mut GuardedVec<'_, Effect>,
    ) -> Result<(), Error> {
        for slot in slots {
            self.check(*slot)?;
        }
        let count = self.slots();
        for slot in slots {
            let current = self.table.hooks_mut().get_mut(slot.index())
                .ok_or(Error::NoSlot { slot: *slot, slots: count })?;
            let was = *current;
            let now = was.with(hooks, on);
            #[cfg(test)]
            let off_keeps_hooks = self.plant == Plant::OffKeepsHooks;
            #[cfg(not(test))]
            let off_keeps_hooks = false;
            if now == was || (now.is_none() && off_keeps_hooks) {
                continue;
            }
            *current = now;
            out.push(Effect::Hooks { slot: *slot, hooks: now });
        }
        Ok(())
    }

    /// The tier made optimized `code` for `slot`: its code from now, published at once (a stub
    /// in front of it stays in front of the new body).
    pub fn tiered(&mut self, slot: SlotId, code: CodeRef, out: &mut GuardedVec<'_, Effect>) -> Result<(), Error> {
        self.check(slot)?;
        let State::Ready { .. } = self.state(slot) else {
            return Err(Error::NotReady { slot });
        };
        self.set(slot, State::Ready { tier: Tier::Optimized, code });
        out.push(Effect::Publish { slot, tier: Tier::Optimized, code });
        Ok(())
    }

    fn record_wait(&mut self, slot: SlotId, thread: ThreadId) -> Result<(), Error> {
        let available = idx(self.config.most_waiters).saturating_sub(self.startup.len());
        if !self.waiters.admit(slot, thread, available) {
            return Err(Error::TooManyWaiters { most: self.config.most_waiters, slot });
        }
        Ok(())
    }

    fn queue(&mut self, priority: Priority) -> &mut VecDeque<SlotId> {
        let [asked, callee, history] = &mut self.queues;
        match priority {
            Priority::Asked => asked,
            Priority::Callee => callee,
            Priority::History => history,
        }
    }

    /// Wants `slot` at `priority`: looked up first, or moved up in its queue.
    fn want(&mut self, slot: SlotId, priority: Priority, out: &mut GuardedVec<'_, Effect>) {
        match self.state(slot) {
            State::Unasked => {
                self.set(slot, State::Looking { priority });
                let key = self.key(slot);
                out.push(Effect::Lookup { slot, key });
            }
            State::Looking { priority: was } if priority < was => {
                self.set(slot, State::Looking { priority });
            }
            State::Queued { priority: was, deadline } if priority < was => {
                self.set(slot, State::Queued { priority, deadline });
                with alloc = self.alloc { self.queue(priority).push_back(slot); }
            }
            State::Blocked { priority: was, deadline, left } if priority < was => {
                self.set(slot, State::Blocked { priority, deadline, left });
            }
            State::Compiling { priority: was, deadline } if priority < was => {
                if priority == Priority::Asked {
                    self.running_background -= 1;
                }
                self.set(slot, State::Compiling { priority, deadline });
            }
            State::Looking { .. }
            | State::Queued { .. }
            | State::Compiling { .. }
            | State::Blocked { .. }
            | State::Ready { .. }
            | State::Failed { .. } => {}
        }
    }

    /// The store's answer to [`Effect::Lookup`] for `slot`.
    pub fn looked(
        &mut self,
        slot: SlotId,
        found: Option<Found<'_>>,
        out: &mut GuardedVec<'_, Effect>,
    ) -> Result<(), Error> {
        self.check(slot)?;
        let State::Looking { priority } = self.state(slot) else {
            return Err(Error::NotLooking { slot });
        };
        match found {
            Some(found) => {
                for &callee in found.callees {
                    self.check(callee)?;
                }
                let optimized = found.optimized.filter(|it| self.is_usable(it.inlined));
                let (tier, code) = match optimized {
                    Some(optimized) => (Tier::Optimized, optimized.code),
                    None => (Tier::Fast, found.fast),
                };
                self.has_code(slot, tier, code, found.callees, out);
            }
            None => {
                self.set(slot, State::Queued { priority, deadline: None });
                with alloc = self.alloc { self.queue(priority).push_back(slot); }
            }
        }
        self.pump(out);
        Ok(())
    }

    /// The end of one entry of [`Effect::Compile`] for `slot`.
    pub fn compiled(
        &mut self,
        slot: SlotId,
        ended: Compiled<'_>,
        now: Nanos,
        out: &mut GuardedVec<'_, Effect>,
    ) -> Result<(), Error> {
        self.check(slot)?;
        let (priority, deadline, late) = match self.state(slot) {
            State::Compiling { .. } if matches!(ended, Compiled::Need(keys) if keys.is_empty()) => {
                return Err(Error::EmptyNeed { slot });
            }
            State::Compiling { priority, deadline } => (priority, deadline, None),
            State::Failed { compiling: Some(priority), error } => (priority, self.now, Some(error)),
            State::Unasked | State::Looking { .. } | State::Queued { .. } | State::Blocked { .. }
            | State::Ready { .. } | State::Failed { compiling: None, .. } => return Err(Error::NotCompiling { slot }),
        };
        if let Compiled::Record(record) = &ended {
            for &callee in record.callees.as_slice() {
                self.check(callee)?;
            }
        }
        self.now = self.now.max(now);
        self.running -= 1;
        if priority != Priority::Asked {
            self.running_background -= 1;
        }
        match (ended, late) {
            // A late success still serves every later caller; the early ones were failed.
            (Compiled::Record(record), _) => {
                self.has_code(slot, Tier::Fast, record.code, &record.callees, out);
            }
            (Compiled::Need(_) | Compiled::Failed(_), Some(error)) => {
                self.set(slot, State::Failed { error, compiling: None });
            }
            (Compiled::Need(keys), None) => {
                let mut left = 0;
                for key in keys {
                    // This callback appends synchronously. A slot cannot
                    // re-enter until its previous key lists have drained.
                    match self.making.get_mut(key) {
                        Some(slots) if slots.last() == Some(&slot) => continue,
                        Some(slots) => slots.push(slot),
                        None => {
                            let mut slots = GuardedVec::new_in(self.alloc);
                            slots.push(slot);
                            with alloc = self.alloc { self.making.insert(*key, slots); }
                            out.push(Effect::Make { key: *key, priority });
                        }
                    }
                    left += 1;
                }
                self.set(slot, State::Blocked { priority, deadline, left });
            }
            (Compiled::Failed(why), None) => {
                let error = CompileError { function: self.instance(slot), slot, why };
                self.fail(slot, error, out);
            }
        }
        self.pump(out);
        Ok(())
    }

    /// The record `key` was made (or could not be): each compile that lacked it is entered again
    /// once it lacks nothing, or fails with the record's error.
    pub fn made(&mut self, key: RecordKey, result: Result<(), Why>, out: &mut GuardedVec<'_, Effect>) -> Result<(), Error> {
        let slots = with alloc = self.alloc { self.making.remove(&key) };
        let Some(slots) = slots else {
            return Err(Error::NotNeeded { key });
        };
        for &slot in slots.as_slice() {
            let State::Blocked { priority, deadline, left } = self.state(slot) else { continue };
            match result {
                Err(why) => {
                    let function = self.instance(slot);
                    self.fail(slot, CompileError { function, slot, why }, out);
                }
                Ok(()) if left > 1 && !self.reenter_early() => {
                    self.set(slot, State::Blocked { priority, deadline, left: left - 1 });
                }
                Ok(()) => {
                    self.set(slot, State::Queued { priority, deadline: Some(deadline) });
                    with alloc = self.alloc { self.queue(priority).push_front(slot); }
                }
            }
        }
        self.pump(out);
        Ok(())
    }

    /// The driver's clock: every compile past its deadline fails its askers.
    pub fn tick(&mut self, now: Nanos, out: &mut GuardedVec<'_, Effect>) {
        self.now = self.now.max(now);
        for slot in expired(&self.deadlines, self.now, self.alloc) {
            // State::deadline indexes only pending work. Only a compile already
            // dispatched to a worker retains that worker after timeout.
            let holds = if let State::Compiling { priority, .. } = self.state(slot) {
                Some(priority)
            } else {
                None
            };
            let why = Why::Overran { bound: self.config.compile_bound };
            let error = CompileError { function: self.instance(slot), slot, why };
            self.fail(slot, error, out);
            self.set(slot, State::Failed { error, compiling: holds });
        }
        self.pump(out);
    }

    /// `slot` has code: kept, published, its askers answered, its callees wanted.
    fn has_code(&mut self, slot: SlotId, tier: Tier, code: CodeRef, callees: &[SlotId], out: &mut GuardedVec<'_, Effect>) {
        self.set(slot, State::Ready { tier, code });
        let function = self.instance(slot);
        out.push(Effect::Say(match tier {
            Tier::Fast => RunEvent::Published { function },
            Tier::Optimized => RunEvent::Tiered { function },
        }));
        if !matches!(self.start, Start::Begun | Start::Refused) {
            self.placed.push(Placement { slot, code });
        }
        out.push(Effect::Publish { slot, tier, code });
        self.answer(slot, Answer::Code { tier }, out);
        for callee in callees {
            self.want(*callee, Priority::Callee, out);
        }
    }

    #[cfg(test)]
    fn is_usable(&self, inlined: &[Inlined]) -> bool {
        usable_planted(inlined, self, self.plant).is_ok()
    }

    #[cfg(not(test))]
    fn is_usable(&self, inlined: &[Inlined]) -> bool {
        usable(inlined, self).is_ok()
    }

    #[cfg(test)]
    fn reenter_early(&self) -> bool {
        self.plant == Plant::ReenterEarly
    }

    #[cfg(not(test))]
    fn reenter_early(&self) -> bool {
        false
    }

    fn fail(&mut self, slot: SlotId, error: CompileError, out: &mut GuardedVec<'_, Effect>) {
        self.set(slot, State::Failed { error, compiling: None });
        out.push(Effect::Say(RunEvent::Failed { function: error.function }));
        self.answer(slot, Answer::Failed(error), out);
        #[cfg(test)]
        if self.plant == Plant::StopOnFailure {
            out.push(Effect::Stop(error));
        }
    }

    /// Answers `slot`'s waiters in the order they asked, and the start if it waited.
    fn answer(&mut self, slot: SlotId, answer: Answer, out: &mut GuardedVec<'_, Effect>) {
        self.waiters.wake(slot, |thread| out.push(Effect::Answer { thread, slot, answer }));
        let pending = with alloc = self.alloc { self.startup.remove(&slot) };
        if !pending {
            return;
        }
        match answer {
            Answer::Code { .. } => self.begin_if_ready(out),
            Answer::Failed(error) => self.refuse_start(error, out),
        }
    }

    fn begin_if_ready(&mut self, out: &mut GuardedVec<'_, Effect>) {
        if self.start == Start::Waiting && self.startup.is_empty() {
            self.start = Start::Begun;
            out.push(Effect::Begin);
        }
    }

    fn refuse_start(&mut self, error: CompileError, out: &mut GuardedVec<'_, Effect>) {
        if self.start == Start::Waiting {
            self.start = Start::Refused;
            with alloc = self.alloc { self.startup.clear(); }
            out.push(Effect::NoStart(error));
        }
    }

    /// Starts what the workers may take: asks on any free worker, background work only while
    /// one worker stays free.
    fn pump(&mut self, out: &mut GuardedVec<'_, Effect>) {
        for priority in PRIORITIES {
            let background = priority != Priority::Asked;
            loop {
                if self.running >= self.config.workers
                    || (background && self.running_background >= self.config.workers - 1)
                {
                    break;
                }
                let Some(slot) = self.queue(priority).pop_front() else { break };
                let State::Queued { priority: at, deadline } = self.state(slot) else { continue };
                if at != priority {
                    continue;
                }
                let deadline = deadline.unwrap_or(self.now.after(self.config.compile_bound));
                self.set(slot, State::Compiling { priority, deadline });
                self.running += 1;
                self.running_background += u32::from(background);
                self.compiles = self.compiles.saturating_add(1);
                let key = self.key(slot);
                out.push(Effect::Compile { slot, key, priority, deadline });
                out.push(Effect::Say(RunEvent::Compiling { function: key.function }));
            }
        }
    }

    /// Consumes the parent, freeing its slot table in `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.ids.drop_with(self.alloc);
        self.startup.drop_with(self.alloc);
        self.deadlines.drop_with(self.alloc);
        let [asked, callee, history] = self.queues;
        asked.drop_with(self.alloc);
        callee.drop_with(self.alloc);
        history.drop_with(self.alloc);
        self.making.drop_with(self.alloc);
        self.table.free(alloc);
    }
}

impl<'b, 'id, 'a, A: Allocator> DropWith<&'b BrandedAlloc<'id, A>> for Parent<'id, 'a> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'b BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}
