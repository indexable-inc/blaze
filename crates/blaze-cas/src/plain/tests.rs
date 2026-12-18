//! The plain store under the deterministic simulation (`blaze_core::sim::Sim`): two writers
//! interleaved on one disk, power cuts at any completion (each file keeping a random prefix of
//! what was not synced, torn at a sector), failed effects, and a reader of a new boot after.
//! The writers put under three namespaces (this machine's, the public one, an organisation's),
//! so each commit writes up to three segments.
//!
//! The invariant: the open after a power cut reads a whole generation `w` ([`Report::whole`]),
//! or none; every record committed at or before `w` reads back byte for byte, under the
//! namespace it was put in, or its segment is reported lost by name; a record committed after
//! `w` (no sync on the edit path, so a cut can take every byte of it) reads back whole or not
//! at all; a record whose commit had not completed reads back whole or not at all; a key never
//! put is never found; a record put under one namespace is never found by a lookup that asks
//! only others (a `LOCAL` record by none that asks only `PUBLIC` or an organisation's); no read
//! returns a corrupt record; and with no power cut (in durable mode, with one too) nothing is
//! lost and every committed record reads back.
//!
//! A loss is reported at least once, never zero times: an open's report counts once its open
//! returned with it (`Driven::with`; here [`Plain::handed`]); one whose process stopped first
//! (an injected failure after its flip's slot landed: at the unlink of a file past its grace,
//! at mapping a segment another process committed, at the head's sync in durable mode) did not
//! report, and a later open must, from the mark its flip wrote. So every committed record is
//! read, or named lost by some open's handed report after the cut.
//!
//! [`Report::whole`]: super::Report::whole
//!
//! The controls (`the_oracle_catches_*`) plant one bug each and show the oracle fails.

use std::{
    alloc::{Allocator, Global},
    collections::{BTreeMap, BTreeSet, VecDeque},
    path::Path,
    time::Duration,
};

use blaze_core::{
    Completion, Done, Driver, Effect, FileName, IoError, Tag as EffectTag,
    sim::{Faults, Sim},
    wait::Deadline,
};
use blaze_hash::{BuildKeyHasher, Map, MapOpts};
use blaze_ids::ContentId;
use blaze_keyed::{
    exec::RecordRef,
    kind::{Namespace, Tag, Tier},
    store::{ENTRY, FOOTER, HEADER, Located, Put, Refused, RowRefused, SEGMENT_MOST, SegmentId, SegmentLen, SegmentRef, Source, Statement, StoreError, Verifier},
};
use blaze_mem::Frame;
use blaze_own::{Erased, cap};
use blaze_sim::{Config as SimConfig, Tape};

use super::{
    Serial,
    core::{CLEANUP_SLICES_MOST, CURSOR_BYTES, Committed, INDEX_CHUNK, INDEX_PIECE, MERGE_BUFFER, MERGE_CHUNKS_IN_FLIGHT, Plain, PlainConfig, Plant, Sliced, TAGS, TIER_FLOOR_BYTES, TIER_SEGMENTS_MOST, TierPlant, TierRow, Tiers},
    driven::{Cut, Driven, LocalDir},
    format::{self, Entry, FORMAT, SEGMENT_FORMAT, Slot, check_segment, seal_segment},
    handle::{LaneId, PlainStore},
    test_root,
};
use crate::{Key, must_err, must_ok, must_some};

const HEADER_BYTES: u64 = blaze_int::Cast::<usize, u64>::widen(HEADER);
const ENTRY_BYTES: u64 = blaze_int::Cast::<usize, u64>::widen(ENTRY);
const FOOTER_BYTES: u64 = blaze_int::Cast::<usize, u64>::widen(FOOTER);

/// A tag no store owns: the test's own asks (a clock, a listing).
const OWN: u64 = 1 << 60;

/// The tag every test record is put with.
const TAG: Tag = Tag(1);

fn dir() -> FileName {
    must_some(FileName::new("plain"), "a name")
}

/// The test's organisation.
fn org() -> Namespace {
    Namespace::named("an organisation")
}

/// What the writers write, in the order a commit writes their segments.
fn writes() -> [Namespace; 3] {
    [Namespace::LOCAL, Namespace::PUBLIC, org()]
}

/// What every store here reads, in the order a lookup asks them (as `Settings::reads`).
fn reads() -> [Namespace; 3] {
    [Namespace::LOCAL, org(), Namespace::PUBLIC]
}

/// The namespace record `n` is put under: the three in turn.
fn space(n: u32) -> Namespace {
    writes()[blaze_int::idx(n) % 3]
}

fn cfg(n: u64, boot: u64, durable: bool, root: &Frame) -> PlainConfig<&Frame> {
    let mut machine = PlainConfig::empty_machine(root);
    machine.insert(MACHINE);
    PlainConfig {
        dir: dir(),
        tags: n * TAGS,
        cap_bytes: u64::MAX,
        boot,
        nonce: 100 + n,
        durable,
        machine,
        writes: writes().to_vec_in(root),
        reads: reads().to_vec_in(root),
        liveness: super::Liveness::Everything,
        lock_step: crate::plain::LockStep::Backoff,
    }
}

fn key(n: u32) -> Key {
    Key(ContentId::of("plain store test key", &n.to_le_bytes()))
}

fn value(n: u32) -> Vec<u8> {
    let len = (blaze_int::idx(n) * 37) % 700;
    (0..len).map(|i| blaze_int::idx(n).wrapping_mul(31).wrapping_add(i).to_le_bytes()[0]).collect()
}

struct Actor<'f> {
    /// The base of this actor's disjoint range of completion tags.
    tags: u64,
    /// The process's store, its tables in the run's frame.
    store: Plain<&'f Frame>,
    effects: Vec<Effect>,
    /// The test's own failure: one effect of this kind fails, once, after this actor's flip
    /// wrote its slot (the commit point), so the generation that retires the losses its open
    /// found is on disk and the actor stops before its open returns.
    inject: Option<Place>,
    /// This actor's flip wrote its slot: the next effect of the injected kind fails.
    armed: bool,
    /// The injection fired.
    fired: bool,
    /// What each effect this actor asked is, by tag, while it is in flight (only when it
    /// injects).
    kinds: BTreeMap<u64, Kind>,
    /// The merge meter, counting while it is on.
    meter: Meter,
}

/// THE MERGE METER, the simulated driver's count of what a compaction's copy holds at once
/// (core.rs, `merge_holds_most`): while `on`, every write the store asks of a segment file, the
/// largest one write and the most bytes of such writes in flight at once (asked, not yet
/// completed: the bytes an effect owns live until it completes), records and index apart. A
/// segment's prefix and footer are counted by neither. The write tag identifies the index
/// chunks before the footer arrives.
#[derive(Default)]
struct Meter {
    on: bool,
    /// Ranges requested while measuring one concurrent rebase.
    manifest_reads: Option<Vec<(u64, usize)>>,
    /// Each write in flight: its bytes, and whether they are the index's.
    flying: BTreeMap<u64, (u64, bool)>,
    alive: u64,
    alive_most: u64,
    write_most: u64,
    /// The record bytes written while on.
    total: u64,
    /// The index's: in flight, the most at once, the largest write, all written.
    index_alive: u64,
    index_alive_most: u64,
    index_write_most: u64,
    index_total: u64,
}

impl Meter {
    fn asked(&mut self, effect: &Effect) {
        if let Some(reads) = &mut self.manifest_reads {
            if let Effect::Read { file, at, len, .. } = effect {
                if file.as_str().starts_with("plain/manifests-") {
                    reads.push((*at, *len));
                }
            }
        }
        let Effect::WriteAt { file, bytes, tag, .. } = effect else { return };
        let segment = file.as_str().rsplit('/').next().is_some_and(|leaf| leaf.starts_with("seg-"));
        if !self.on || !segment {
            return;
        }
        let piece = blaze_int::Cast::<u64, u32>::truncate(tag.0);
        if piece >= 2 * INDEX_PIECE {
            return;
        }
        let len = blaze_int::Cast::<usize, u64>::widen(bytes.len());
        if piece >= INDEX_PIECE {
            self.flying.insert(tag.0, (len, true));
            self.index_alive += len;
            self.index_total += len;
            self.index_alive_most = self.index_alive_most.max(self.index_alive);
            self.index_write_most = self.index_write_most.max(len);
            return;
        }
        self.flying.insert(tag.0, (len, false));
        self.alive += len;
        self.total += len;
        self.alive_most = self.alive_most.max(self.alive);
        self.write_most = self.write_most.max(len);
    }

    fn done(&mut self, tag: u64) {
        match self.flying.remove(&tag) {
            Some((len, true)) => self.index_alive -= len,
            Some((len, false)) => self.alive -= len,
            None => {}
        }
    }

    /// The bound, against a store's `buffer` and `index_chunk`: no write of records over its
    /// chunk, no more than the buffer of records in flight; no more than one index chunk in
    /// flight; and the core built no more than one index chunk and `inputs` cursors at once
    /// (`held`, what it said: `Plain::take_merge_held_most`).
    fn within(&self, buffer: u64, index_chunk: u64, held: u64, inputs: usize) -> Result<(), String> {
        let chunk = buffer / u64::from(MERGE_CHUNKS_IN_FLIGHT);
        if self.write_most > chunk || self.alive_most > buffer {
            return Err(format!(
                "the merge meter: a compaction's copy wrote {} bytes of records in one write (its chunk is {chunk}) and held {} in flight at once, past MERGE_BUFFER = {buffer}",
                self.write_most, self.alive_most
            ));
        }
        // One chunk of whole entries: `index_chunk / ENTRY` of them.
        let index_most = (index_chunk / ENTRY_BYTES).max(1) * ENTRY_BYTES;
        let held_most = index_most + must_ok(u64::try_from(inputs), "value fits u64") * CURSOR_BYTES;
        if self.index_alive_most > index_most || held > held_most {
            return Err(format!(
                "the merge meter: a compaction's copy held {} bytes of its index in flight at once (largest write {}) and built {held} at once, past one INDEX_CHUNK = {index_most} and {inputs} cursors ({held_most})",
                self.index_alive_most, self.index_write_most
            ));
        }
        Ok(())
    }
}

/// Where, after a flip's slot lands, the test fails one effect: the three effects a flip asks
/// after its commit point.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Place {
    /// Unlinking a file retired past its grace period.
    Remove,
    /// Mapping a segment the new generation names and this process has not mapped (another
    /// process committed it between this one's open and its flip).
    Map,
    /// The head's sync, in durable mode.
    HeadSync,
}

/// The kinds of effect [`Place`] tells apart, and the slot write that arms it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    Slot,
    At(Place),
    Other,
}

fn kind_of(effect: &Effect) -> Kind {
    match effect {
        // A flip's slot: 64 bytes in place in the head, not the blank of the other slot.
        Effect::WriteAt { file, bytes, .. } if file.as_str().ends_with("/head") && bytes.len() == format::SLOT && bytes.iter().any(|it| *it != 0) => Kind::Slot,
        Effect::Remove { .. } => Kind::At(Place::Remove),
        Effect::Map { .. } => Kind::At(Place::Map),
        Effect::Sync { file, .. } if file.as_str().ends_with("/head") => Kind::At(Place::HeadSync),
        Effect::ReadAll { .. } | Effect::Read { .. } | Effect::ReadInto { .. } | Effect::ReadMany { .. } | Effect::WriteFrom { .. }
        | Effect::ReadLink { .. } | Effect::Append { .. } | Effect::Sync { .. } | Effect::Barrier { .. } | Effect::WriteBack { .. }
        | Effect::SyncDir { .. } | Effect::Truncate { .. } | Effect::Write { .. } | Effect::WriteUnsynced { .. } | Effect::List { .. }
        | Effect::WriteAt { .. } | Effect::Rename { .. } | Effect::RenameUnsynced { .. } | Effect::Mode { .. } | Effect::Seal { .. }
        | Effect::Private { .. } | Effect::Times { .. } | Effect::Clone { .. } | Effect::CopyData { .. } | Effect::Prewarm { .. }
        | Effect::Link { .. } | Effect::Stat { .. } | Effect::Lstat { .. } | Effect::Lock { .. } | Effect::Unlock { .. } | Effect::Watch { .. }
        | Effect::Journal { .. } | Effect::Unwatch { .. } | Effect::Stamp { .. } | Effect::Entries { .. } | Effect::Flush { .. }
        | Effect::Timer { .. } | Effect::MapWrite { .. } | Effect::Spawn { .. } | Effect::Kill { .. } | Effect::Listen { .. }
        | Effect::Unlisten { .. } | Effect::Connect { .. } | Effect::Recv { .. } | Effect::Send { .. } | Effect::Hangup { .. }
        | Effect::Pressure { .. } | Effect::Bind { .. } | Effect::SendTo { .. } | Effect::RecvFrom { .. } | Effect::Unbind { .. }
        | Effect::Resolve { .. } | Effect::ReadStdin { .. } | Effect::WriteOut { .. } | Effect::Now { .. } | Effect::Random { .. }
        | Effect::Roots { .. } | Effect::MakeDir { .. } | Effect::RemoveDir { .. } | Effect::Ancestors { .. } | Effect::Above { .. }
        | Effect::Allocate { .. } | Effect::Discard { .. } | Effect::ReadAdvise { .. } | Effect::Swap { .. } | Effect::WriteMany { .. }
        | Effect::TruncateExisting { .. } | Effect::SyncExisting { .. } => Kind::Other,
    }
}

impl<'f> Actor<'f> {
    fn new(cfg: PlainConfig<&'f Frame>, root: &'f Frame, plant: Plant) -> Actor<'f> {
        Actor::injecting(cfg, root, plant, None)
    }

    fn injecting(cfg: PlainConfig<&'f Frame>, root: &'f Frame, plant: Plant, inject: Option<Place>) -> Actor<'f> {
        let tags = cfg.tags;
        let mut store = Plain::planted(cfg, root, plant);
        let mut effects = Vec::new_in(Global);
        store.open_whole(&mut effects);
        Actor { tags, store, effects, inject, armed: false, fired: false, kinds: BTreeMap::new(), meter: Meter::default() }
    }

    /// Before submit: what each effect asked is, when this actor injects; the merge meter's
    /// count.
    fn asking(&mut self) {
        for effect in &self.effects {
            self.meter.asked(effect);
            if self.inject.is_some() {
                self.kinds.insert(effect.tag().0, kind_of(effect));
            }
        }
    }

    /// A completion for this actor, failed when it is the injected one.
    fn injected(&mut self, completion: &mut Completion) {
        self.meter.done(completion.tag.0);
        let Some(place) = self.inject else { return };
        let kind = self.kinds.remove(&completion.tag.0).unwrap_or(Kind::Other);
        if kind == Kind::Slot && matches!(completion.done, Done::Written) {
            self.armed = true;
        } else if self.armed && !self.fired && kind == Kind::At(place) {
            self.fired = true;
            completion.done = Done::Failed(IoError(format!("injected by the test: {place:?} after the flip's slot landed")));
        }
    }
}

/// A store stopped by an injected failure (the simulation's or the test's), not on its own.
fn injected(why: &StoreError) -> bool {
    matches!(why, StoreError::Io { error, .. } if error.contains("injected"))
}

/// Runs until nothing is in flight, or `budget` completions have been taken (then `false`: the
/// caller cuts the power). Bounded: a run that does not settle in a million polls fails.
fn run(sim: &mut Sim, actors: &mut [Actor<'_>], budget: &mut Option<u32>) -> bool {
    run_traced(sim, actors, budget, &mut 0, &mut None)
}

/// [`run`], each effect asked and each completion taken written to `trace` when there is one.
/// The trace only observes: every statement of the untraced run is the same, in the same
/// order, and the trace reads (never takes) what the run holds.
fn run_traced(sim: &mut Sim, actors: &mut [Actor<'_>], budget: &mut Option<u32>, taken: &mut u32, trace: &mut Option<Trace>) -> bool {
    let mut owners = Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: Global, capacity: Some(actors.len()) });
    for (i, actor) in actors.iter().enumerate() {
        assert_eq!(actor.tags % TAGS, 0);
        assert!(owners.insert(actor.tags / TAGS, i).is_none());
    }
    let mut done: Vec<Completion> = Vec::new_in(Global);
    for _ in 0..1_000_000 {
        for (i, actor) in actors.iter_mut().enumerate() {
            if let Some(trace) = trace {
                trace.asked(i, &actor.effects);
            }
            actor.asking();
            sim.submit(&mut actor.effects);
        }
        if sim.in_flight() == 0 {
            return true;
        }
        let deadline = Deadline::after(sim.now(), Duration::from_secs(1));
        sim.poll(&mut done, deadline);
        let wall = sim.wall_ns();
        if let Some(trace) = trace {
            trace.polled(&done);
        }
        for mut completion in done.drain(..) {
            if completion.tag.0 >= OWN {
                continue;
            }
            if let Some(left) = budget {
                if *left == 0 {
                    // The power cut: this completion and the rest of the poll's reach no
                    // store (the trace lists them from what it read before the drain).
                    if let Some(trace) = trace {
                        trace.cut(&completion);
                    }
                    return false;
                }
                *left -= 1;
            }
            *taken += 1;
            let index = must_some(owners.get(&(completion.tag.0 / TAGS)), "a store asked for it");
            let actor = &mut actors[*index];
            assert!(actor.store.owns(completion.tag));
            actor.injected(&mut completion);
            if let Some(trace) = trace {
                trace.done(&completion);
            }
            actor.store.complete(completion, wall, &mut actor.effects);
            if let Some(trace) = trace {
                if let Some(why) = actor.store.broken() {
                    trace.broke(why);
                }
            }
        }
    }
    panic!("the simulation did not settle in a million polls");
}

fn settle(sim: &mut Sim, actors: &mut [Actor<'_>]) {
    assert!(run(sim, actors, &mut None));
}

/// One effect of the test's own, run to its completion.
fn ask(sim: &mut Sim, effect: Effect) -> Done {
    let mut effects = vec![effect];
    let mut done = Vec::new_in(Global);
    for _ in 0..10_000 {
        sim.submit(&mut effects);
        if sim.in_flight() == 0 {
            break;
        }
        sim.poll(&mut done, Deadline::after(sim.now(), Duration::from_secs(1)));
    }
    must_some(done.pop(), "its completion").done
}

/// Moves the simulation's clocks on by `after`.
fn wait(sim: &mut Sim, after: Duration) {
    assert!(matches!(ask(sim, Effect::Timer { after, tag: EffectTag(OWN) }), Done::Fired));
}

/// A reader of `boot` with `plant`, opened again while an injected failure breaks its open (a
/// new process each time: the store never retries itself). Its open returned, so its report
/// was handed ([`Plain::handed`]): what `Driven::with` does as it returns.
fn reader_with<'f>(sim: &mut Sim, n: u64, boot: u64, plant: Plant, root: &'f Frame) -> Actor<'f> {
    reader_traced(sim, n, boot, plant, None, &mut 0, &mut None, root)
}

/// [`reader_with`], each attempt's effects and what its open found written to `trace`; the
/// first attempt fails one effect at `inject` after its flip's slot lands (durable when that is
/// the head's sync).
fn reader_traced<'f>(sim: &mut Sim, n: u64, boot: u64, plant: Plant, inject: Option<Place>, taken: &mut u32, trace: &mut Option<Trace>, root: &'f Frame) -> Actor<'f> {
    let durable = inject == Some(Place::HeadSync);
    for attempt in 0..50 {
        if let Some(trace) = trace {
            trace.cast = vec![format!("reader {n} attempt {attempt}")];
        }
        let mut it = [Actor::injecting(cfg(n, boot, durable, root), root, plant, if attempt == 0 { inject } else { None })];
        assert!(run_traced(sim, &mut it, &mut None, taken, trace));
        let [mut it] = it;
        if let Some(trace) = trace {
            trace.opened(0, &it.store);
        }
        match it.store.broken() {
            None => {
                it.store.handed();
                return it;
            }
            Some(why) => assert!(injected(why), "a reader broke on its own: {why}\n\nthe run, traced (when it is):\n{}", trace.as_ref().map(Trace::render).unwrap_or_default()),
        }
    }
    panic!("no reader opened in 50 tries");
}

/// The flip that clears the marks of the losses `actor`'s handed report named, run (none when
/// it named none): whether the marks are cleared (`false`: an injected failure stopped it, and
/// the marks stay for the next open to report again).
fn acknowledged(sim: &mut Sim, actor: &mut Actor<'_>, taken: &mut u32, trace: &mut Option<Trace>) -> bool {
    if !actor.store.acknowledge(&mut actor.effects) {
        return true;
    }
    assert!(run_traced(sim, core::slice::from_mut(actor), &mut None, taken, trace));
    match actor.store.broken() {
        None => true,
        Some(why) => {
            assert!(injected(why), "an acknowledgement broke on its own: {why}");
            false
        }
    }
}

/// A reader that opened, handed its report and cleared the marks it named: a process that
/// read the store and made no flip of its own ([`Driven::acknowledge`]).
fn reader<'f>(sim: &mut Sim, n: u64, boot: u64, root: &'f Frame) -> Actor<'f> {
    let mut it = reader_with(sim, n, boot, Plant::None, root);
    assert!(acknowledged(sim, &mut it, &mut 0, &mut None), "no failure is injected here");
    it
}

/// The segments a report names lost.
fn named_lost<A: Allocator + Clone>(store: &Plain<A>) ->BTreeSet<u64> {
    store.report().lost.iter().filter_map(|it| it.segment).collect()
}

/// At most this many events in a trace; the rest are counted, not kept.
const TRACE_MOST: usize = 4000;

/// An effect a store asked, as the trace shows it: who asked it, what it is (with what its
/// bytes say, decoded: a head slot's generation, a manifest's segments) and its file.
struct Asked {
    who: usize,
    kind: &'static str,
    file: String,
    what: String,
}

/// One step of a traced run, in the order it happened.
enum Event {
    /// A completion handed to its store; `index` counts the completions taken since the trace
    /// began, from 1 (the scenario's budget counts the same ones).
    Done { index: u32, who: String, tag: u64, asked: String, outcome: String },
    /// The completion the power cut fell on: taken from the disk, never handed to its store.
    Cut { index: u32, who: String, tag: u64, asked: String, outcome: String },
    /// Completed on the disk in the same poll as the cut, after it: never handed to its store.
    Unseen { who: String, tag: u64, asked: String, outcome: String },
    /// Asked and not completed when the power went.
    InFlight { who: String, tag: u64, asked: String },
    /// Pushed by a store and never submitted: the power went first.
    Unsubmitted { who: String, tag: u64, asked: String },
    /// A store stopped, at the completion before this event.
    Broke { who: String, why: String },
    /// The test's own steps: a writer's puts, what `commit` returned, what `take_committed`
    /// gave after the run.
    Put { who: String, keys: String },
    Commit { who: String, returned: String },
    Committed { who: String, outcome: String },
    Crash,
    /// After the power cut: a file as it survived (pure reads of the simulated disk).
    Disk { file: String, says: String },
    /// A store's open ended: what it read and chose.
    Opened { who: String, says: String },
}

impl core::fmt::Display for Event {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Event::Done { index, who, tag, asked, outcome } => write!(f, "#{index:<4} {who:<18} t{tag:<6} {asked} -> {outcome}"),
            Event::Cut { index, who, tag, asked, outcome } => write!(f, "#{index:<4} {who:<18} t{tag:<6} {asked} -> {outcome}  [POWER CUT HERE: never handed to the store]"),
            Event::Unseen { who, tag, asked, outcome } => write!(f, "      {who:<18} t{tag:<6} {asked} -> {outcome}  [landed after the cut's completion, never handed to the store]"),
            Event::InFlight { who, tag, asked } => write!(f, "      {who:<18} t{tag:<6} {asked}  [in flight at the cut]"),
            Event::Unsubmitted { who, tag, asked } => write!(f, "      {who:<18} t{tag:<6} {asked}  [pushed, never submitted: the cut came first]"),
            Event::Broke { who, why } => write!(f, "  ** {who} broke: {why}"),
            Event::Put { who, keys } => write!(f, "  >> {who} put {keys}"),
            Event::Commit { who, returned } => write!(f, "  >> {who} commit() returned {returned}"),
            Event::Committed { who, outcome } => write!(f, "  >> {who} take_committed() = {outcome}"),
            Event::Crash => write!(f, "  == sim.crash()"),
            Event::Disk { file, says } => write!(f, "  disk {file}: {says}"),
            Event::Opened { who, says } => write!(f, "  >> {who} opened: {says}"),
        }
    }
}

/// A bounded log of a run: every effect asked, every completion taken and its outcome, the
/// test's steps, the disk after the cut, each open's result. Written by the scenario's driver
/// only; reading it changes nothing the simulation draws.
#[derive(Default)]
struct Trace {
    events: Vec<Event>,
    dropped: u32,
    /// What each store asked, by effect tag, oldest first (a tag asked again before its
    /// completion queues behind).
    asked: BTreeMap<u64, VecDeque<Asked>>,
    /// Every file an effect named.
    files: BTreeSet<String>,
    completions: u32,
    /// The actors' names, by their index in the run.
    cast: Vec<String>,
    /// The current poll's store completions as [`Trace::polled`] read them (tag, who, asked,
    /// outcome), and how many of them were handed to their stores so far.
    poll: Vec<(u64, String, String, String)>,
    taken_in_poll: usize,
    /// Who the last completion handed over went to.
    last_who: String,
}

impl Trace {
    fn push(&mut self, event: Event) {
        if self.events.len() < TRACE_MOST {
            self.events.push(event);
        } else {
            self.dropped += 1;
        }
    }

    fn who(&self, i: usize) -> String {
        self.cast.get(i).cloned().unwrap_or_else(|| format!("actor {i}"))
    }

    fn asked(&mut self, i: usize, effects: &[Effect]) {
        for effect in effects {
            let asked = describe(i, effect);
            if !asked.file.is_empty() {
                self.files.insert(asked.file.clone());
            }
            self.asked.entry(effect.tag().0).or_default().push_back(asked);
        }
    }

    /// The asked effect `completion` answers, and its outcome, rendered.
    fn answer(&mut self, completion: &Completion) -> (String, String, String) {
        let tag = completion.tag.0;
        let asked = self.retire(tag);
        match asked {
            Some(asked) => {
                let outcome = outcome(&asked, &completion.done);
                (self.who(asked.who), format!("{} {}{}", asked.kind, asked.file, asked.what), outcome)
            }
            None => ("?".into(), "(not seen asked)".into(), format!("{:?}", completion.done)),
        }
    }

    /// Reads (never takes) one poll's completions before the run drains them: what each store's
    /// completion answers, rendered, so the ones a power cut leaves undelivered can be listed.
    fn polled(&mut self, done: &[Completion]) {
        self.poll.clear();
        self.taken_in_poll = 0;
        let mut seen: BTreeMap<u64, usize> = BTreeMap::new();
        for completion in done.iter().filter(|it| it.tag.0 < OWN) {
            let tag = completion.tag.0;
            let k = seen.entry(tag).or_insert(0);
            let rendered = match self.asked.get(&tag).and_then(|queue| queue.get(*k)) {
                Some(asked) => (self.who(asked.who), format!("{} {}{}", asked.kind, asked.file, asked.what), outcome(asked, &completion.done)),
                None => ("?".into(), "(not seen asked)".into(), format!("{:?}", completion.done)),
            };
            *k += 1;
            self.poll.push((tag, rendered.0, rendered.1, rendered.2));
        }
    }

    /// The asked effect of `tag` answered: off the queue of what is still in flight.
    fn retire(&mut self, tag: u64) -> Option<Asked> {
        let queue = self.asked.get_mut(&tag)?;
        let asked = queue.pop_front();
        if queue.is_empty() {
            self.asked.remove(&tag);
        }
        asked
    }

    /// A completion handed to its store.
    fn done(&mut self, completion: &Completion) {
        self.completions += 1;
        self.taken_in_poll += 1;
        let (who, asked, outcome) = self.answer(completion);
        self.last_who = who.clone();
        self.push(Event::Done { index: self.completions, who, tag: completion.tag.0, asked, outcome });
    }

    /// The completion the budget ran out on, and after it the rest of its poll, as
    /// [`Trace::polled`] read them: none reaches a store.
    fn cut(&mut self, completion: &Completion) {
        self.completions += 1;
        let (who, asked, outcome) = self.answer(completion);
        self.push(Event::Cut { index: self.completions, who, tag: completion.tag.0, asked, outcome });
        let rest: Vec<(u64, String, String, String)> = self.poll.drain(..).skip(self.taken_in_poll + 1).collect();
        for (tag, who, asked, outcome) in rest {
            let _retired = self.retire(tag);
            self.push(Event::Unseen { who, tag, asked, outcome });
        }
    }

    /// Effects a store pushed and the run never submitted (the cut came first): read, not taken.
    fn unsubmitted(&mut self, i: usize, effects: &[Effect]) {
        for effect in effects {
            let asked = describe(i, effect);
            let who = self.who(i);
            self.push(Event::Unsubmitted { who, tag: effect.tag().0, asked: format!("{} {}{}", asked.kind, asked.file, asked.what) });
        }
    }

    /// Every effect still asked: in flight when the power goes. Then the cut itself.
    fn crash(&mut self) {
        let left = core::mem::take(&mut self.asked);
        for (tag, queue) in left {
            for asked in queue {
                let who = self.who(asked.who);
                self.push(Event::InFlight { who, tag, asked: format!("{} {}{}", asked.kind, asked.file, asked.what) });
            }
        }
        self.push(Event::Crash);
    }

    /// The store the last completion went to stopped.
    fn broke(&mut self, why: &StoreError) {
        let who = self.last_who.clone();
        // Once per store: a broken store stays broken.
        let seen = self.events.iter().any(|it| matches!(it, Event::Broke { who: w, .. } if *w == who));
        if !seen {
            self.push(Event::Broke { who, why: why.to_string() });
        }
    }

    fn opened<A: Allocator + Clone>(&mut self, i: usize, store: &Plain<A>) {
        let report = store.report();
        let mut lost = String::new();
        for it in &report.lost {
            lost.push_str(&format!("[{} segment {:x?} records {:?}: {}] ", it.file.as_str(), it.segment, it.records, it.why));
        }
        let says = format!(
            "broken {:?}; reads generation {}; whole {:?}; segments (id, records) {:x?}; checked {}; lost {}",
            store.broken(),
            store.generation(),
            report.whole,
            store.segments(),
            report.checked,
            if lost.is_empty() { "none".into() } else { lost }
        );
        let who = self.who(i);
        self.push(Event::Opened { who, says });
    }

    /// Every file an effect named, as the cut left it: length, and for the head each slot and
    /// the manifest each whole slot names, and for a segment whether it checks whole.
    fn disk(&mut self, sim: &Sim) {
        let files: Vec<String> = self.files.iter().cloned().collect();
        for file in files {
            let Some(name) = FileName::new(&file) else { continue };
            if !sim.exists(&name) {
                self.push(Event::Disk { file, says: "gone".into() });
                continue;
            }
            let bytes = sim.contents(&name);
            let mut says = format!("{} bytes", bytes.len());
            if file.ends_with("/head") {
                for (s, at) in format::SLOT_AT.iter().enumerate() {
                    let at = must_ok(usize::try_from(*at), "value fits usize");
                    let slot = if bytes.len() >= at + format::SLOT { Some(Slot::decode(&bytes[at..at + format::SLOT])) } else { None };
                    says.push_str(&format!("; slot {s}: {slot:?}"));
                    if let Some(format::SlotRead::Slot(slot)) = slot {
                        says.push_str(&format!(" naming {}", named_manifest(sim, &slot)));
                    }
                }
                says.push_str(&format!("; read_head: {:?}", format::read_head(&bytes)));
            } else if file.contains("/seg-") {
                says.push_str(&match check_segment(&bytes) {
                    Ok(_) => "; checks whole".to_string(),
                    Err(why) => format!("; does not check: {why}"),
                });
            }
            self.push(Event::Disk { file, says });
        }
    }

    fn render(&self) -> String {
        let mut out = String::new();
        for event in &self.events {
            out.push_str(&event.to_string());
            out.push('\n');
        }
        if self.dropped > 0 {
            out.push_str(&format!("... and {} events more, not kept (the trace keeps {TRACE_MOST})\n", self.dropped));
        }
        out
    }
}

/// The generation a power cut left: of the head's two slots as the disk holds them right after
/// the cut, the newest whole one whose manifest its log holds whole (its length, its CRC-32C and
/// its generation); 0 when none. Read by the test from the disk, not from any open: the opens
/// after a cut flip generations of their own, numbered on from this (from 1 when it is 0), so
/// a number an open reads later is not one a writer committed.
fn survived_on_disk(sim: &Sim) -> u64 {
    let head = must_some(FileName::new(&format!("{}/head", dir().as_str())), "the head's name");
    if !sim.exists(&head) {
        return 0;
    }
    let bytes = sim.contents(&head);
    let mut survived = 0;
    for at in format::SLOT_AT {
        let at = must_ok(usize::try_from(at), "value fits usize");
        if bytes.len() < at + format::SLOT {
            continue;
        }
        let format::SlotRead::Slot(slot) = Slot::decode(&bytes[at..at + format::SLOT]) else { continue };
        let Some(log) = FileName::new(&format!("{}/manifests-{:016x}", dir().as_str(), slot.log)) else { continue };
        if !sim.exists(&log) {
            continue;
        }
        let held = sim.contents(&log);
        if disk_manifest(&held, slot).is_some() {
            survived = survived.max(slot.generation);
        }
    }
    survived
}

/// The cut oracle walks the simulated disk independently of the opener's read schedule.
/// An intact tip alone proves nothing if a write to an earlier part of its log was lost.
fn disk_manifest(log: &[u8], mut slot: Slot) -> Option<format::Manifest> {
    use blaze_int::Int;
    use bstd::error::Absent;

    let torn = |why: &StoreError| matches!(why, StoreError::Manifest { .. } | StoreError::Row { .. } | StoreError::Format { .. });
    let owner = Erased::new(Global);
    with alloc = owner.handle() {
        let mut pending = cap::SmallVec::<format::ManifestDelta>::new();
        let mut checkpoint = None;
        loop {
            if slot.manifest_at > log.len().widen_to::<u64>() {
                return None;
            }
            let at = slot.manifest_at.narrow_or_stop::<usize>();
            let bytes = log.get(at..at.checked_add(slot.manifest_len.widen_to::<usize>())?)?;
            if blaze_ids::crc32c::crc32c(bytes) != slot.manifest_crc {
                return None;
            }
            if !bytes.starts_with(b"BLPD") {
                let mut manifest = must_ok(format::Manifest::decode(bytes, SEGMENT_MOST).absent_if(torn), "checkpoint decode")?;
                if manifest.generation != slot.generation || checkpoint.is_some_and(|base| base != slot) {
                    return None;
                }
                while let Some(delta) = pending.pop() {
                    must_ok(manifest.apply_delta(delta).absent_if(torn), "delta replay")?;
                }
                return Some(manifest);
            }
            let delta = must_ok(format::ManifestDelta::decode(bytes, slot, SEGMENT_MOST).absent_if(torn), "delta decode")?;
            if pending.len() >= usize::from(format::DELTA_CHAIN_MAX)
                || checkpoint.replace(delta.chain.checkpoint).is_some_and(|base| base != delta.chain.checkpoint)
                || delta.prev.manifest_at >= slot.manifest_at
            {
                return None;
            }
            slot = delta.prev;
            must_ok(pending.try_push(delta).map_err(|err| err.why), "queue manifest delta");
        }
    }
}

/// The manifest `slot` names, read from its log as the disk holds it now.
fn named_manifest(sim: &Sim, slot: &Slot) -> String {
    let Some(log) = FileName::new(&format!("{}/manifests-{:016x}", dir().as_str(), slot.log)) else {
        return "a log of no name".into();
    };
    let bytes = sim.contents(&log);
    let (at, len) = (must_ok(usize::try_from(slot.manifest_at), "value fits usize"), must_ok(usize::try_from(slot.manifest_len), "value fits usize"));
    if bytes.len() < at + len {
        return format!("manifests-{:016x} at {at}+{len}, and the log holds {} bytes", slot.log, bytes.len());
    }
    format!("manifests-{:016x} at {at}+{len}: {}", slot.log, manifest_says(&bytes[at..at + len]))
}

fn manifest_says(bytes: &[u8]) -> String {
    if bytes.starts_with(b"BLPD") {
        return format!("manifest delta ({} bytes)", bytes.len());
    }
    match format::Manifest::decode(bytes, SEGMENT_MOST) {
        Ok(manifest) => {
            let mut out = format!("generation {} segments [", manifest.generation);
            for it in &manifest.segments {
                out.push_str(&format!("{:016x} {:?} x{} of g{}, ", it.id, it.namespace, it.count, it.generation));
            }
            out.push_str(&format!("] retired {}", manifest.retired.len()));
            out
        }
        Err(why) => format!("no manifest: {why}"),
    }
}

/// What `bytes` written to `file` at `at` say, decoded where the trace knows the layout.
fn written_says(file: &str, at: u64, bytes: &[u8]) -> String {
    if file.ends_with("/head") {
        if bytes.len() == format::SLOT {
            let slot = format::SLOT_AT.iter().position(|it| *it == at);
            return format!(" = slot {slot:?}: {:?}", Slot::decode(bytes));
        }
        return format!(" = {:?}", format::read_head(bytes));
    }
    if file.contains("/manifests-") {
        return format!(" = {}", manifest_says(bytes));
    }
    String::new()
}

fn describe(who: usize, effect: &Effect) -> Asked {
    let (kind, file, what): (&'static str, &FileName, String) = match effect {
        Effect::ReadAll { file, .. } => ("read all", file, String::new()),
        Effect::Read { file, at, len, .. } => ("read", file, format!(" {at}+{len}")),
        Effect::WriteAt { file, at, bytes, .. } => ("write at", file, format!(" {at}+{}{}", bytes.len(), written_says(file.as_str(), *at, bytes))),
        Effect::WriteUnsynced { file, bytes, .. } => ("write unsynced", file, format!(" {} bytes{}", bytes.len(), written_says(file.as_str(), 0, bytes))),
        Effect::Write { file, bytes, .. } => ("write", file, format!(" {} bytes{}", bytes.len(), written_says(file.as_str(), 0, bytes))),
        Effect::Append { file, bytes, .. } => ("append", file, format!(" {} bytes", bytes.len())),
        Effect::Truncate { file, len, .. } => ("truncate", file, format!(" to {len}")),
        Effect::Sync { file, .. } => ("sync", file, String::new()),
        Effect::Lock { file, mode, .. } => ("lock", file, format!(" {mode:?}")),
        Effect::List { dir, .. } => ("list", must_some(dir.name(), "the store lists a directory beneath the root"), String::new()),
        Effect::Map { file, .. } => ("map", file, String::new()),
        Effect::Remove { file, .. } => ("remove", file, String::new()),
        Effect::Unlock { lock, .. } => return Asked { who, kind: "unlock", file: String::new(), what: format!("of the lock asked as t{}", lock.0) },
        Effect::Timer { after, .. } => return Asked { who, kind: "timer", file: String::new(), what: format!("{after:?}") },
        other => return Asked { who, kind: "other", file: String::new(), what: format!("{other:?}") },
    };
    Asked { who, kind, file: file.as_str().to_string(), what }
}

fn outcome(asked: &Asked, done: &Done) -> String {
    match done {
        Done::Failed(why) => format!("FAILED ({why})"),
        Done::Read(bytes) if asked.file.ends_with("/head") => format!("read {} bytes = {:?}", bytes.len(), format::read_head(bytes)),
        Done::Read(bytes) if asked.kind == "read" && asked.file.contains("/manifests-") => format!("read {} bytes = {}", bytes.len(), manifest_says(bytes)),
        Done::Read(bytes) => format!("read {} bytes", bytes.len()),
        Done::Listed(entries) => {
            let mut out = String::from("listed [");
            for (file, meta) in entries {
                out.push_str(&format!("{} {}b, ", file.as_str(), meta.len));
            }
            out.push(']');
            out
        }
        Done::Mapped(_) => "Mapped".into(),
        other => format!("{other:?}"),
    }
}

/// Where a committed record landed.
#[derive(Clone, Copy, Debug)]
struct Landed {
    segment: u64,
    generation: u64,
    space: Namespace,
}

#[derive(Default)]
struct Ledger {
    /// Keys whose commit completed.
    committed: BTreeMap<u32, Landed>,
    /// Keys put, whose commit had not completed, with the namespace each was put under.
    maybe: BTreeMap<u32, Namespace>,
    /// Keys never put.
    never: Vec<u32>,
}

impl Ledger {
    /// The commit of `keys` (each in `maybe`) completed as `committed`: one segment for each
    /// namespace that held one of them, in the order of [`writes`].
    fn land<A: Allocator + Clone>(&mut self, keys: &[u32], committed: &Committed<A>) ->Result<(), String> {
        let active = writes().into_iter().filter(|space| keys.iter().any(|n| self.maybe.get(n) == Some(space)));
        let slots: BTreeMap<_, _> = active.enumerate().map(|(at, space)| (space, at)).collect();
        if slots.len() != committed.segments.len() {
            return Err(format!("a commit of records under {slots:?} wrote segments {:x?}: one a namespace, in order", committed.segments));
        }
        for &n in keys {
            let space = self.maybe.remove(&n).ok_or_else(|| format!("record {n} landed and was never put"))?;
            let at = *must_some(slots.get(&space), "its namespace is listed");
            let segment = committed.segments[at];
            self.committed.insert(n, Landed { segment, generation: committed.generation, space });
        }
        Ok(())
    }
}

/// The oracle. `cut`: a power cut happened; `durable`: the writers synced every commit, so a
/// cut may take only what no commit completed (an interrupted flip's traces, reported, are
/// right to report) and every committed record must read back.
fn oracle<A: Allocator + Clone>(store: &Plain<A>, ledger: &Ledger, cut: bool, durable: bool) -> Result<(), String> {
    oracle_with(store, ledger, cut, durable, &BTreeSet::new())
}

/// [`oracle`], a loss counting as reported when `store`'s own report names it or `handed` does:
/// the segments named by the reports earlier opens since the cut handed to their callers (a
/// loss is reported at least once, by some open whose open returned; one whose report dies
/// with its process does not count).
fn oracle_with<A: Allocator + Clone>(store: &Plain<A>, ledger: &Ledger, cut: bool, durable: bool, handed: &BTreeSet<u64>) -> Result<(), String> {
    oracle_since(store, ledger, cut, durable, handed, store.report().whole.unwrap_or(0))
}

/// [`oracle_with`] against `survived`, the generation the cut left ([`survived_on_disk`]; with
/// no cut, the first open's newest whole generation), not the open's own. The promise "a record committed after the generation
/// that survived may be gone with no trace" is about the generations the writers numbered;
/// the openers' own flips number on from what survived (from 1 again when no slot did), so a
/// later open's newest whole generation is not one a writer committed, and only the first
/// open's says what survived the cut.
fn oracle_since<A: Allocator + Clone>(store: &Plain<A>, ledger: &Ledger, cut: bool, durable: bool, handed: &BTreeSet<u64>, survived: u64) -> Result<(), String> {
    let mut lost = named_lost(store);
    lost.extend(handed.iter().copied());
    // Verify once: no segment checked twice by this process, and no read checked anything.
    let mut once = BTreeSet::new();
    if let Some(twice) = store.fully_checked().iter().find(|it| !once.insert(**it)) {
        return Err(format!("segment {twice:016x} was checked in full twice in one open"));
    }
    // Without a power cut nothing committed is lost and no generation is torn; what may be
    // reported is a segment no commit completed (a commit an injected failure stopped before
    // its first flip landed), which the open finds unnamed and says so.
    let named: BTreeSet<u64> = ledger.committed.values().map(|it| it.segment).collect();
    if !cut {
        if let Some(it) = store.report().lost.iter().find(|it| it.segment.map_or(true, |it| named.contains(&it))) {
            return Err(format!("lost without a power cut: {it:?}"));
        }
    }
    let loss = cut && !durable;
    if !loss {
        if let Some(it) = store.report().lost.iter().find(|it| it.segment.is_some_and(|it| named.contains(&it))) {
            return Err(format!("a committed segment lost with no power cut or in durable mode: {it:?}"));
        }
    }
    // The newest generation the first open since the cut read whole: with no power cut, the
    // newest committed.
    let whole = survived;
    for (&n, &Landed { segment, generation, space }) in &ledger.committed {
        if !loss && generation > whole {
            return Err(format!("committed record {n} of generation {generation}, and with no power cut the open read generation {whole}"));
        }
        match store.get(&key(n)) {
            Some(got) if got.bytes == value(n) && got.tag == TAG && got.namespace == space => {}
            None if lost.contains(&segment) => {}
            // Committed after the generation that survived, with no sync: a cut may leave no
            // trace of it to name.
            None if generation > whole => {}
            other => {
                return Err(format!(
                    "committed record {n} (under {space:?}, segment {segment:016x}, generation {generation}; generation {whole} read whole) reads {other:?}, and no loss names it"
                ));
            }
        }
    }
    for (&n, &space) in &ledger.maybe {
        match store.get(&key(n)) {
            None => {}
            Some(got) if got.bytes == value(n) && got.namespace == space => {}
            other => return Err(format!("record {n}, put under {space:?} and not committed, reads {other:?}")),
        }
    }
    for &n in &ledger.never {
        match store.get(&key(n)) {
            None => {}
            other => return Err(format!("record {n}, never put, reads {other:?}")),
        }
    }
    // A lookup searches only the namespaces it names: a record is never found by one that asks
    // only others, whatever survived.
    let put = ledger.committed.iter().map(|(n, it)| (*n, it.space)).chain(ledger.maybe.iter().map(|(n, it)| (*n, *it)));
    for (n, space) in put {
        for other in reads().into_iter().filter(|it| *it != space) {
            if let Some(got) = store.get_in(&[other], &key(n)) {
                return Err(format!("record {n}, put under {space:?}, is found by a lookup that asks only {other:?}: {got:?}"));
            }
        }
    }
    if store.checks().per_read != 0 {
        return Err(format!("reads made checks: {:?}", store.checks()));
    }
    Ok(())
}

/// Two writers, `rounds` commits each of `per` records spread over the three namespaces,
/// interleaved; the power cut after `crash_after` completions when given; then a reader of a
/// new boot (or of the same, with no cut) and the oracle. `plants`: the two writers' and the
/// reader's.
fn scenario(seed: u64, rounds: u32, per: u32, crash_after: Option<u32>, fail_one_in: u32, plants: [Plant; 3], durable: bool) -> Result<(), String> {
    scenario_traced(seed, rounds, per, crash_after, fail_one_in, plants, durable, None, &mut 0, &mut None)
}

/// [`scenario`], every step written to `trace` when there is one (the same run: the trace
/// draws nothing from the simulation and takes nothing the run holds), and `taken` counting
/// the completions handed to stores, writers' and readers'. `inject`: the first reader's first
/// attempt fails one effect there after its flip's slot lands.
fn scenario_traced(
    seed: u64,
    rounds: u32,
    per: u32,
    crash_after: Option<u32>,
    fail_one_in: u32,
    plants: [Plant; 3],
    durable: bool,
    inject: Option<Place>,
    taken: &mut u32,
    trace: &mut Option<Trace>,
) -> Result<(), String> {
    // A run of its own: every process's store in a frame of this run, given back at its end.
    let root = test_root();
    let mut sim = Sim::new(seed, Faults { fail_one_in, ..Faults::default() });
    if let Some(trace) = trace {
        trace.cast = vec!["writer 0".into(), "writer 1".into()];
    }
    // Their opens' effects are asked, and traced, at the first run's submit.
    let mut actors = vec![Actor::new(cfg(0, 1, durable, &root), &root, plants[0]), Actor::new(cfg(1, 1, durable, &root), &root, plants[1])];
    let mut budget = crash_after;
    let mut ledger = Ledger { never: vec![500_000, 1_500_000], ..Ledger::default() };
    let mut next = [0u32, 1_000_000];
    let mut pending: [Option<Vec<u32>>; 2] = [None, None];
    let mut crashed = false;
    // The generation the cut left, read from the disk ([`survived_on_disk`]).
    let mut survived_cut = None;
    for round in 0..=rounds {
        for (i, actor) in actors.iter_mut().enumerate() {
            if round == rounds || !actor.store.ready() || pending[i].is_some() {
                continue;
            }
            let keys: Vec<u32> = (0..per).map(|k| next[i] + k).collect();
            next[i] += per;
            for &n in &keys {
                actor.store.put(key(n), space(n), TAG, &value(n)).map_err(|why| super::oracle_text("a put", why))?;
                ledger.maybe.insert(n, space(n));
            }
            if let Some(trace) = trace {
                let mut put = format!("round {round}: ");
                for &n in &keys {
                    put.push_str(&format!("{n} {:?}, ", space(n)));
                }
                let who = trace.who(i);
                trace.push(Event::Put { who, keys: put });
            }
            let returned = actor.store.commit(&[],sim.wall_ns(), &mut actor.effects);
            if let Some(trace) = trace {
                let who = trace.who(i);
                trace.push(Event::Commit { who, returned: format!("{returned:?}") });
            }
            returned.map_err(|it| it.to_string())?;
            pending[i] = Some(keys);
        }
        let settled = run_traced(&mut sim, &mut actors, &mut budget, taken, trace);
        for (i, actor) in actors.iter_mut().enumerate() {
            let got = actor.store.take_committed();
            if let Some(trace) = trace {
                if let Some(got) = &got {
                    let who = trace.who(i);
                    trace.push(Event::Committed { who, outcome: format!("{got:x?} (keys {:?})", pending[i]) });
                }
            }
            if let Some(Ok(committed)) = got {
                let keys = must_some(pending[i].take(), "a commit was pending");
                ledger.land(&keys, &committed)?;
            }
        }
        if !settled {
            if let Some(trace) = trace {
                for (i, actor) in actors.iter().enumerate() {
                    trace.unsubmitted(i, &actor.effects);
                }
            }
            sim.crash();
            if let Some(trace) = trace {
                trace.crash();
                trace.disk(&sim);
            }
            crashed = true;
            survived_cut = Some(survived_on_disk(&sim));
            break;
        }
        if let Some(why) = actors.iter().find_map(|it| it.store.broken()) {
            if !injected(why) {
                return Err(format!("a writer broke on its own: {why}"));
            }
        }
    }
    drop(actors);
    let boot = if crashed { 2 } else { 1 };
    // The first open whose report is handed: an attempt an injected failure stopped (after its
    // flip's slot landed, at `inject`, or anywhere) handed nothing, and the marks its flip
    // wrote make the next attempt report what it found.
    let mut r = reader_traced(&mut sim, 2, boot, plants[2], inject, taken, trace, &root);
    if let Some(trace) = trace {
        let mut ledger_says = String::from("the ledger's committed records (key: segment, generation): ");
        for (n, it) in &ledger.committed {
            ledger_says.push_str(&format!("{n}: {:016x} g{}, ", it.segment, it.generation));
        }
        trace.push(Event::Opened { who: "ledger".into(), says: ledger_says });
    }
    // With no cut, the first open's newest whole generation is the newest committed.
    let survived = survived_cut.unwrap_or_else(|| r.store.report().whole.unwrap_or(0));
    oracle_since(&r.store, &ledger, crashed, durable, &BTreeSet::new(), survived)?;
    let reported = named_lost(&r.store);
    // The reader hands its report, then clears the marks it named with one flip of its own
    // (an injected failure may stop that flip: the marks stay, reported again).
    let cleared = acknowledged(&mut sim, &mut r, taken, trace);
    // Reopened again in the same boot: what the first reader read, byte for byte; no loss
    // reported a second time once the marks were cleared, and with them not cleared, only what
    // the first reader reported (at least once, never a loss it did not name).
    let again = reader_traced(&mut sim, 3, boot, Plant::None, None, taken, trace, &root);
    for &n in ledger.committed.keys().chain(ledger.maybe.keys()) {
        let (a, b) = (r.store.get(&key(n)), again.store.get(&key(n)));
        if a.map(|it| it.bytes) != b.map(|it| it.bytes) {
            return Err(format!("record {n} reads {a:?}, and {b:?} after a reopen"));
        }
    }
    if cleared && !again.store.report().lost.is_empty() {
        return Err(format!("a second open reported again after the marks were cleared: {:?}", again.store.report().lost));
    }
    if let Some(it) = again.store.report().lost.iter().find(|it| it.segment.map_or(true, |id| !reported.contains(&id))) {
        return Err(format!("a second open reported a loss the first did not: {it:?}"));
    }
    oracle_since(&again.store, &ledger, crashed, durable, &reported, survived)?;
    // The first open of this boot recorded its checks: none is made twice in one boot.
    if !again.store.fully_checked().is_empty() {
        return Err(format!("segments checked in full a second time in one boot: {:x?}", again.store.fully_checked()));
    }
    Ok(())
}

const HONEST: [Plant; 3] = [Plant::None, Plant::None, Plant::None];

/// The invariant: two writers interleaved over three namespaces, power cut anywhere, effects
/// failing: every committed record reads back byte for byte under its namespace or is reported
/// lost by name; nothing put and not committed is half there; nothing never put is found; no
/// lookup finds a record of a namespace it did not ask; nothing corrupt is returned.
#[test]
fn two_writers_and_power_cuts_keep_every_committed_record_or_say_so() {
    blaze_sim::check(SimConfig::DEFAULT, two_writers_and_power_cuts);
}

/// Regression (2026-11-13, round 3): a power cut tore the head's first write (then a whole-file
/// write of 4160 bytes) to 3072 bytes, and the reader took the short head for another store's
/// file and stopped. The head is now made at its length and synced at the first open, every
/// flip writes one slot in place, and a short head is read as far as it goes.
///
/// The history is the property test's shrunk case of then (seed 0, two rounds of one record, a power cut
/// after 21 completions, no injected failure), written out step by step; the records are now
/// put under `LOCAL` and `PUBLIC` (keys 0 and 1_000_000), so the history is not the same one
/// completion for completion, and the test asserts only that the cut lands.
#[test]
fn a_head_torn_by_a_power_cut_is_read_through_not_refused() {
    let root = test_root();
    let mut sim = Sim::new(0, Faults::default());
    // Two writers of boot 1 open the empty store: the first to read the head makes it.
    let mut actors = vec![Actor::new(cfg(0, 1, false, &root), &root, Plant::None), Actor::new(cfg(1, 1, false, &root), &root, Plant::None)];
    let mut ledger = Ledger { never: vec![500_000, 1_500_000], ..Ledger::default() };
    let mut budget = Some(21);
    let mut pending: [Option<u32>; 2] = [None, None];
    let mut next = [0u32, 1_000_000];
    let mut crashed = false;
    // Each round, a writer whose open is done and whose last commit completed puts its next
    // record (0, 1, ... and 1_000_000, ...) and commits; then the disk runs until it settles
    // or the 21st completion, the power cut. (Round 0 finds the opens in flight: it runs them.)
    for _round in 0..2u32 {
        for (i, actor) in actors.iter_mut().enumerate() {
            if !actor.store.ready() || pending[i].is_some() {
                continue;
            }
            let n = next[i];
            next[i] += 1;
            must_ok(actor.store.put(key(n), space(n), TAG, &value(n)), "put record");
            ledger.maybe.insert(n, space(n));
            must_ok(actor.store.commit(&[],sim.wall_ns(), &mut actor.effects), "commit records");
            pending[i] = Some(n);
        }
        let settled = run(&mut sim, &mut actors, &mut budget);
        for (i, actor) in actors.iter_mut().enumerate() {
            if let Some(Ok(committed)) = actor.store.take_committed() {
                let n = must_some(pending[i].take(), "a commit was pending");
                must_ok(ledger.land(&[n], &committed), "record committed keys");
            }
        }
        if !settled {
            crashed = true;
            break;
        }
    }
    assert!(crashed, "the history ends before its 21st completion: the case no longer cuts it");
    drop(actors);
    sim.crash();
    // Whatever the cut left of the head (short, torn, or whole), a reader of the next boot
    // opens: the head is never taken for another store's file, and the invariant holds.
    let r = reader(&mut sim, 2, 2, &root);
    assert_eq!(r.store.broken(), None);
    let head = sim.contents(&must_some(FileName::new("plain/head"), "valid store path"));
    assert!(head.len() <= format::HEAD_LEN, "a head of {} bytes", head.len());
    let outcome = oracle(&r.store, &ledger, true, false);
    assert!(outcome.is_ok(), "{outcome:?}");
}

/// Regression (2026-11-13, round 4; the former engine's case `AXicY2MAAi5GIMGEQjFCKAZUCgAH4wBO`: seed 2, two
/// rounds of one record, no cut, one effect in 40 failing): a writer failed under the flip lock
/// and stopped holding it, so every reader's open that had to flip (to name an orphan) waited
/// on it, asking again every 2 ms, until an injected failure of one ask ended it, 50 times
/// over (the diagnosis read from the code, not from a trace of this case). A failure under
/// the lock now lets it go.
#[test]
fn a_store_that_fails_under_the_flip_lock_lets_it_go() {
    let outcome = scenario(2, 2, 1, None, 40, HONEST, false);
    assert!(outcome.is_ok(), "{outcome:?}");
}

/// Regression (2026-11-13, round 5; the former engine's case
/// `AXicJcaxCQAACAPBiGghOIf7WLv/HAaSIvcJrpw31yhjuAhhYgUeIBEBNg==`: seed 875559, three rounds
/// of five records, a power cut after 82 completions, one effect in 40 failing). The oracle
/// said: "committed record 0 (under LOCAL, generation 1; generation 1 read whole) reads None,
/// and no loss names it". The trace showed the cause: the cut took both slots (nothing was
/// synced), so the reader's first open found the head fresh, reported every segment lost and
/// flipped a fresh generation retiring them; that flip wrote its cache tag, the other slot's
/// blank and its slot at once, the tag write failed (#100) while the slot landed (#101), the
/// open stopped with its report, and the next open read the generation that had retired them
/// and reported none. A flip now writes its slot last, after everything else it writes has
/// succeeded. On failure the test prints the run's trace.
#[test]
fn a_flip_writes_its_slot_last_so_no_open_retires_a_loss_it_did_not_report() {
    let mut trace = Some(Trace::default());
    let outcome = scenario_traced(875_559, 3, 5, Some(82), 40, HONEST, false, None, &mut 0, &mut trace);
    if let Err(why) = outcome {
        let trace = must_some(trace, "the trace").render();
        panic!("{why}\n\nthe run, traced:\n{trace}\n{why}");
    }
}

/// The invariant: the trace only observes. A traced scenario is the untraced one: for each case
/// (the regression seeds above, and cuts early, late and none, with and without injected
/// failures, plain and durable) both return the same result and hand their stores the same
/// number of completions.
#[test]
fn a_traced_scenario_is_the_untraced_one() {
    let cases: [(u64, u32, u32, Option<u32>, u32, bool); 8] = [
        (875_559, 3, 5, Some(82), 40, false),
        (2, 2, 1, None, 40, false),
        (0, 2, 1, Some(21), 0, false),
        (0, 2, 1, Some(7), 40, false),
        (7, 4, 6, Some(150), 40, false),
        (11, 3, 3, None, 0, false),
        (13, 3, 4, Some(60), 40, true),
        (17, 5, 2, Some(1), 40, false),
    ];
    for (seed, rounds, per, cut, fail, durable) in cases {
        let mut bare = 0;
        let untraced = scenario_traced(seed, rounds, per, cut, fail, HONEST, durable, None, &mut bare, &mut None);
        let mut traced_taken = 0;
        let mut trace = Some(Trace::default());
        let traced = scenario_traced(seed, rounds, per, cut, fail, HONEST, durable, None, &mut traced_taken, &mut trace);
        let case = format!("seed {seed}, {rounds} rounds of {per}, cut {cut:?}, fail 1 in {fail}, durable {durable}");
        assert_eq!(untraced, traced, "{case}: the trace changed the outcome");
        assert_eq!(bare, traced_taken, "{case}: the trace changed the completions handed to stores");
        assert!(trace.is_some_and(|it| it.completions >= traced_taken), "{case}: the trace saw fewer completions than were handed over");
    }
}

/// The same small history (seed 0, two rounds of one record), cut at every completion, with
/// and without injected failures.
#[test]
fn a_small_history_cut_at_every_completion_keeps_the_invariant() {
    for fail in [0, 40] {
        for after in 0..400 {
            let outcome = scenario(0, 2, 1, Some(after), fail, HONEST, false);
            assert!(outcome.is_ok(), "cut after {after}, fail 1 in {fail}: {outcome:?}");
        }
    }
}

fn two_writers_and_power_cuts(tape: &Tape) {
    let seed = tape.next_u64("sim seed");
    let rounds = tape.int_in(1..=6u32, "rounds");
    let per = tape.int_in(1..=24u32, "records per round");
    let cut = tape.int_in(0..=1u32, "power cut") == 1;
    let after = tape.int_in(0..=400u32, "cut after");
    let fail = if tape.int_in(0..=3u32, "failing effects") == 0 { 40 } else { 0 };
    // The reader's first open fails one effect after its flip's slot lands (when it flips and
    // asks one there): the loss it found must still reach some open's report.
    let inject = [None, Some(Place::Remove), Some(Place::Map), Some(Place::HeadSync)][tape.index(4, "inject at")];
    let outcome = scenario_traced(seed, rounds, per, cut.then_some(after), fail, HONEST, false, inject, &mut 0, &mut None);
    assert!(outcome.is_ok(), "seed {seed}, {rounds} rounds of {per}, cut {cut} after {after}, fail 1 in {fail}, injected at {inject:?}: {outcome:?}");
}

/// Durable mode: a power cut loses nothing a completed commit wrote.
#[test]
fn durable_commits_survive_any_power_cut() {
    blaze_sim::check(SimConfig::DEFAULT, |tape| {
        let seed = tape.next_u64("sim seed");
        let after = tape.int_in(0..=400u32, "cut after");
        let outcome = scenario(seed, 4, 8, Some(after), 0, HONEST, true);
        assert!(outcome.is_ok(), "seed {seed}, cut after {after}: {outcome:?}");
    });
}

/// The oracle fails for some seed of `seeds` with `plants`, and passes for all without.
fn caught(seeds: u64, plants: [Plant; 3], durable: bool, cut: impl Fn(u64) -> Option<u32>) {
    let mut caught = None;
    for seed in 0..seeds {
        let honest = scenario(seed, 3, 6, cut(seed), 0, HONEST, durable);
        assert!(honest.is_ok(), "seed {seed} without the plant: {honest:?}");
        if caught.is_none() {
            if let Err(why) = scenario(seed, 3, 6, cut(seed), 0, plants, durable) {
                caught = Some(why);
            }
        }
    }
    assert!(caught.is_some(), "no seed of {seeds} caught {plants:?}");
}

/// [`caught`], a planted run also counting as caught when an open breaks on its own (the
/// harness's readers stop the run with a panic naming it: "a reader broke on its own").
fn caught_or_broke(seeds: u64, plants: [Plant; 3], durable: bool, cut: impl Fn(u64) -> Option<u32>) {
    let mut caught = None;
    for seed in 0..seeds {
        let honest = scenario(seed, 3, 6, cut(seed), 0, HONEST, durable);
        assert!(honest.is_ok(), "seed {seed} without the plant: {honest:?}");
        if caught.is_some() {
            continue;
        }
        let at = cut(seed);
        let planted = std::panic::catch_unwind(move || scenario(seed, 3, 6, at, 0, plants, durable));
        caught = match planted {
            Ok(Ok(())) => None,
            Ok(Err(why)) => Some(why),
            Err(panic) => Some(panic.downcast_ref::<String>().cloned().unwrap_or_else(|| "a panic".into())),
        };
    }
    assert!(caught.is_some(), "no seed of {seeds} caught {plants:?}");
}

/// The control of durable mode's directory sync: a file's sync does not make its name
/// durable, so a flip whose slot is written before the store's directory is synced can leave,
/// after a power cut, a durable generation naming a segment or a log that is gone (seen
/// 2026-11-16 once blaze-core's simulation kept a name only after its directory's sync: "a
/// committed segment lost with no power cut or in durable mode", and "writing a manifest log
/// .. failed: plain/manifests-..: no such file").
#[test]
fn the_oracle_catches_a_skipped_directory_sync() {
    caught_or_broke(64, [Plant::SkipDirSync, Plant::SkipDirSync, Plant::None], true, |seed| Some(40 + (blaze_int::Cast::<u64, u32>::truncate(seed) * 7) % 200));
}

/// The control of the lost log: after a power cut took the log the newest slot names (no
/// generation's manifest read back), the next flip starts a new log; the plant appends to the
/// lost one, and an open breaks on "no such file" (2026-11-16, seed 13 of the traced cases).
#[test]
fn the_oracle_catches_an_append_to_a_lost_log() {
    let plants = [Plant::AppendToLostLog, Plant::AppendToLostLog, Plant::AppendToLostLog];
    caught_or_broke(64, plants, false, |seed| Some(40 + (blaze_int::Cast::<u64, u32>::truncate(seed) * 7) % 200));
}

#[test]
fn the_oracle_catches_a_skipped_segment_sync() {
    caught(64, [Plant::SkipDataSync, Plant::SkipDataSync, Plant::None], true, |seed| Some(40 + (blaze_int::Cast::<u64, u32>::truncate(seed) * 7) % 200));
}

/// The control of the namespace rule: a reader whose lookup searches every namespace, not only
/// those it names, is caught by the oracle, with no power cut and across cuts (torn flips
/// among them).
#[test]
fn the_oracle_catches_a_lookup_that_ignores_the_namespace() {
    let plants = [Plant::None, Plant::None, Plant::IgnoresNamespace];
    caught(4, plants, false, |_| None);
    caught(16, plants, false, |seed| Some(40 + (blaze_int::Cast::<u64, u32>::truncate(seed) * 13) % 300));
}

/// The control of durable mode's order (the segment synced before the flip that names it). The
/// plant flips first and syncs the segment after, so its bug lives only in the window between
/// the commit's report and that late sync: a drawn cut almost never lands there, so the cut is
/// placed in it, at the first completion after the commit is reported, before anything else.
/// In the mode with no sync the plant changes nothing (no sync is on that path at all, and a
/// cut may take an unsynced commit by design): the control is for durable mode alone.
#[test]
fn the_oracle_catches_a_flip_before_the_sync() {
    let cut_as_the_commit_is_told = |seed: u64, plant: Plant| -> Result<(), String> {
        // A run of its own, its stores in a frame of this run.
        let root = test_root();
        let mut sim = Sim::new(seed, Faults::default());
        let mut w = [Actor::new(cfg(0, 1, true, &root), &root, plant)];
        settle(&mut sim, &mut w);
        let mut ledger = Ledger::default();
        let keys: Vec<u32> = (0..6).collect();
        for &n in &keys {
            must_ok(w[0].store.put(key(n), space(n), TAG, &value(n)), "put record");
            ledger.maybe.insert(n, space(n));
        }
        let effects = &mut w[0].effects;
        must_ok(w[0].store.commit(&[],sim.wall_ns(), effects), "commit records");
        let mut told = false;
        let mut done = Vec::new_in(Global);
        'run: for _ in 0..100_000 {
            sim.submit(&mut w[0].effects);
            assert!(sim.in_flight() > 0, "the commit settled without being told");
            sim.poll(&mut done, Deadline::after(sim.now(), Duration::from_secs(1)));
            let wall = sim.wall_ns();
            for completion in done.drain(..) {
                w[0].store.complete(completion, wall, &mut w[0].effects);
                if let Some(committed) = w[0].store.take_committed() {
                    ledger.land(&keys, &must_ok(committed, "the commit completes"))?;
                    told = true;
                    // The power cut, now: what the commit asked after its report (the plant's
                    // late sync) has not completed.
                    break 'run;
                }
            }
        }
        assert!(told, "the commit was never told");
        drop(w);
        sim.crash();
        let r = reader(&mut sim, 1, 2, &root);
        oracle(&r.store, &ledger, true, true)
    };
    let mut caught = None;
    for seed in 0..16 {
        let honest = cut_as_the_commit_is_told(seed, Plant::None);
        assert!(honest.is_ok(), "seed {seed} without the plant: {honest:?}");
        if caught.is_none() {
            caught = cut_as_the_commit_is_told(seed, Plant::FlipBeforeSync).err();
        }
    }
    assert!(caught.is_some(), "no seed of 16 caught a flip before the segment's sync in durable mode");
}

#[test]
fn the_oracle_catches_an_index_off_by_one() {
    let outcome = scenario(1, 2, 4, None, 0, [Plant::IndexOffByOne, Plant::None, Plant::None], false);
    assert!(outcome.is_err(), "an index one unit off went unseen");
}

#[test]
fn the_oracle_catches_a_flip_on_a_stale_base() {
    caught(16, [Plant::StaleBase, Plant::StaleBase, Plant::None], false, |_| None);
}

/// Two writers each commit while the other does: both commits land, and the flip lock is
/// contended (the second waits on its timer, bounded).
#[test]
fn two_writers_commit_at_once() {
    let root = test_root();
    let mut sim = Sim::new(7, Faults::default());
    let mut actors = vec![Actor::new(cfg(0, 1, false, &root), &root, Plant::None), Actor::new(cfg(1, 1, false, &root), &root, Plant::None)];
    settle(&mut sim, &mut actors);
    for round in 0..8u32 {
        for (i, actor) in actors.iter_mut().enumerate() {
            let n = round * 2 + must_ok(u32::try_from(i), "value fits u32");
            must_ok(actor.store.put(key(n), space(n), TAG, &value(n)), "put record");
            must_ok(actor.store.commit(&[],sim.wall_ns(), &mut actor.effects), "commit records");
        }
        settle(&mut sim, &mut actors);
        for actor in &mut actors {
            assert!(matches!(actor.store.take_committed(), Some(Ok(_))));
        }
    }
    let r = reader(&mut sim, 2, 1, &root);
    // Generation 0 is the empty store (no slot written); each commit's flip makes the next.
    assert_eq!(r.store.generation(), 16, "16 commits by two writers, each flipped once on the one before");
    for n in 0..16 {
        assert_eq!(r.store.get(&key(n)).map(|it| it.bytes.to_vec()), Some(value(n)));
    }
}

fn newest_slot(sim: &Sim) -> Slot {
    let head = sim.contents(&must_some(FileName::new("plain/head"), "valid store path"));
    let format::HeadRead::Committed(slot, _, _) = format::read_head(&head) else { panic!("no committed slot") };
    slot
}

fn manifest_log(slot: Slot) -> FileName {
    must_some(FileName::new(&format!("plain/manifests-{:016x}", slot.log)), "valid store path")
}

fn manifest_record(sim: &Sim, slot: Slot) -> Vec<u8> {
    let log = sim.contents(&manifest_log(slot));
    let at = must_ok(usize::try_from(slot.manifest_at), "value fits usize");
    let bytes = &log[at..at + must_ok(usize::try_from(slot.manifest_len), "value fits usize")];
    assert_eq!(blaze_ids::crc32c::crc32c(bytes), slot.manifest_crc);
    bytes.to_vec()
}

/// Install a full checkpoint at the end of a durable log, updating its matching slot.
fn replace_checkpoint(sim: &mut Sim, manifest: &format::Manifest) -> Slot {
    let mut slot = newest_slot(sim);
    assert_eq!(slot.generation, manifest.generation);
    let bytes = must_ok(manifest.encode(SEGMENT_MOST), "encode manifest");
    slot.manifest_len = must_ok(u32::try_from(bytes.len()), "value fits u32");
    slot.manifest_crc = blaze_ids::crc32c::crc32c(&bytes);
    sim.rot(&manifest_log(slot), slot.manifest_at, &bytes);
    let at = format::SLOT_AT[must_ok(usize::try_from(slot.generation % 2), "value fits usize")];
    sim.rot(&must_some(FileName::new("plain/head"), "valid store path"), at, &slot.encode());
    slot
}

#[test]
fn delta_chain_rolls_over_in_the_same_log_and_reopens_all_tables() {
    let root = test_root();
    let mut sim = Sim::new(51, Faults::default());
    one_local_commit(&mut sim, 1..3, &root);
    // Seed an existing checkpoint, including rows that ordinarily require a GC history.
    let mut seed = must_ok(format::Manifest::decode(&manifest_record(&sim, newest_slot(&sim)), SEGMENT_MOST), "decode manifest");
    seed.root_ghosts.push(key(9).0);
    seed.leases.push(format::Lease { holder: 17, since: 1, opened_ns: sim.wall_ns(), expires_ns: format::NEVER, boot: 1, pid: 0 });
    seed.retired.push(format::Retired { id: 32, log: true, since_ns: sim.wall_ns(), lost: None });
    let mut slot = replace_checkpoint(&mut sim, &seed);
    let mut writer = reader(&mut sim, 1, 1, &root);
    assert_eq!(writer.store.manifest_for_test(), &seed);
    writer.store.use_large_log_for_test();
    let mut checkpoint = slot;
    for step in 1..=format::DELTA_CHAIN_MAX + 2 {
        must_ok(writer.store.root("answer", &[key(1 + u32::from(step % 2))]), "set root");
        must_ok(writer.store.commit(&[], sim.wall_ns(), &mut writer.effects), "commit records");
        settle(&mut sim, core::slice::from_mut(&mut writer));
        let generation = must_ok(must_some(writer.store.take_committed(), "commit completed"), "commit succeeded").generation;
        let current = newest_slot(&sim);
        assert_eq!(current.generation, generation);
        assert_eq!(generation, slot.generation + 1);
        assert_eq!((current.log, current.manifest_at), (slot.log, slot.log_end()));
        let record = manifest_record(&sim, current);
        if step == format::DELTA_CHAIN_MAX + 1 {
            assert_eq!(&must_ok(format::Manifest::decode(&record, SEGMENT_MOST), "decode manifest"), writer.store.manifest_for_test());
            checkpoint = current;
        } else {
            let delta = must_ok(format::ManifestDelta::decode(&record, current, SEGMENT_MOST), "decode manifest delta");
            assert_eq!(delta.prev, slot);
            assert_eq!(delta.chain.checkpoint, checkpoint);
            assert_eq!(u64::from(delta.chain.chain_len), generation - checkpoint.generation);
        }
        if step >= format::DELTA_CHAIN_MAX {
            let mut cold = Actor::new(cfg(2, 1, false, &root), &root, Plant::None);
            cold.meter.manifest_reads = Some(Vec::new_in(Global));
            settle(&mut sim, core::slice::from_mut(&mut cold));
            assert_eq!(cold.store.broken(), None);
            assert_eq!(cold.store.report().whole, Some(generation));
            assert_eq!(cold.store.manifest_for_test(), writer.store.manifest_for_test());
            let mut reads = vec![(current.manifest_at, must_ok(usize::try_from(current.manifest_len), "manifest length fits usize"))];
            if checkpoint != current {
                reads.push((checkpoint.manifest_at, must_ok(usize::try_from(current.manifest_at - checkpoint.manifest_at), "value fits usize") + record.len()));
            }
            assert_eq!(must_some(cold.meter.manifest_reads, "manifest reads recorded"), reads);
        }
        slot = current;
    }
    let final_state = writer.store.manifest_for_test();
    assert!(!final_state.segments.is_empty() && !final_state.roots.is_empty());
    assert_eq!(final_state.root_ghosts, seed.root_ghosts);
    assert_eq!(final_state.retired, seed.retired);
    assert_eq!(final_state.leases, seed.leases);
}

#[test]
fn torn_delta_and_corrupt_ancestors_use_the_other_slot() {
    #[derive(Debug, Copy, Clone)]
    enum Damage { ShortTip, Tip, Predecessor, Checkpoint, SharedCheckpoint, BadLink, WrongGeneration }
    for damage in [
        Damage::ShortTip, Damage::Tip, Damage::Predecessor, Damage::Checkpoint,
        Damage::SharedCheckpoint, Damage::BadLink, Damage::WrongGeneration,
    ] {
        let root = test_root();
        let mut sim = Sim::new(53, Faults::default());
        let mut writer = [Actor::new(cfg(0, 1, true, &root), &root, Plant::None)];
        settle(&mut sim, &mut writer);
        let mut ledger = Ledger::default();
        commit_local(&mut sim, &mut writer, 1..2, &mut ledger);
        let first = newest_slot(&sim);
        commit_local(&mut sim, &mut writer, 2..3, &mut ledger);
        // Replace generation two with a full checkpoint. Keep generation one's
        // slot to model an independently surviving head sector after the next two flips.
        let base = replace_checkpoint(&mut sim, writer[0].store.manifest_for_test());
        drop(writer);
        let head = must_some(FileName::new("plain/head"), "valid store path");
        let log = manifest_log(base);
        let mut writer = [Actor::new(cfg(1, 1, true, &root), &root, Plant::None)];
        settle(&mut sim, &mut writer);
        commit_local(&mut sim, &mut writer, 3..4, &mut ledger);
        let prev = newest_slot(&sim);
        commit_local(&mut sim, &mut writer, 4..5, &mut ledger);
        let tip = newest_slot(&sim);
        assert_eq!((prev.log, tip.log), (base.log, base.log));
        assert!(manifest_record(&sim, prev).starts_with(b"BLPD"));
        assert!(manifest_record(&sim, tip).starts_with(b"BLPD"));
        drop(writer);
        sim.crash();
        let expected = match damage {
            Damage::ShortTip => {
                let len = tip.manifest_at + u64::from(tip.manifest_len) - 1;
                assert!(matches!(ask(&mut sim, Effect::Truncate { file: log.clone(), len, tag: EffectTag(OWN) }), Done::Truncated));
                Some(3)
            }
            Damage::Tip => {
                sim.rot(&log, tip.manifest_at, b"!");
                Some(3)
            }
            Damage::BadLink | Damage::WrongGeneration => {
                // Keep the outer CRC valid so the decoder must reject the link itself.
                let mut record = manifest_record(&sim, tip);
                let offset = if matches!(damage, Damage::BadLink) { 36 } else { 12 };
                record[offset..offset + 8].copy_from_slice(&u64::MAX.to_le_bytes());
                let bad = Slot { manifest_crc: blaze_ids::crc32c::crc32c(&record), ..tip };
                sim.rot(&log, tip.manifest_at, &record);
                sim.rot(&head, format::SLOT_AT[must_ok(usize::try_from(tip.generation % 2), "value fits usize")], &bad.encode());
                Some(3)
            }
            Damage::SharedCheckpoint => {
                // Normal adjacent delta heads share a checkpoint. Neither can survive.
                sim.rot(&log, base.manifest_at, b"!");
                None
            }
            Damage::Predecessor | Damage::Checkpoint => {
                sim.rot(&head, format::SLOT_AT[1], &first.encode());
                let damaged = if matches!(damage, Damage::Checkpoint) { base } else { prev };
                sim.rot(&log, damaged.manifest_at, b"!");
                Some(1)
            }
        };
        let cold = reader_with(&mut sim, 2, 2, Plant::None, &root);
        assert_eq!(cold.store.report().whole, expected, "{damage:?}");
        assert!(cold.store.report().lost.iter().any(|lost| lost.file == log), "{damage:?}");
        for n in 1..=4 {
            assert_eq!(cold.store.get(&key(n)).is_some(), u64::from(n) <= expected.unwrap_or(0), "{damage:?}, record {n}");
        }
    }
}

#[test]
fn power_cut_at_every_delta_completion_selects_one_complete_generation() {
    for cut in 0..1000 {
        let root = test_root();
        let mut sim = Sim::new(52, Faults::default());
        let mut writer = [Actor::new(cfg(0, 1, true, &root), &root, Plant::None)];
        settle(&mut sim, &mut writer);
        commit_local(&mut sim, &mut writer, 1..2, &mut Ledger::default());
        let actor = &mut writer[0];
        must_ok(actor.store.put(key(2), Namespace::LOCAL, TAG, &value(2)), "put record");
        must_ok(actor.store.root("new", &[key(2)]), "set root");
        must_ok(actor.store.commit(&[], sim.wall_ns(), &mut actor.effects), "commit records");
        let settled = run(&mut sim, &mut writer, &mut Some(cut));
        if settled {
            assert_eq!(must_ok(must_some(writer[0].store.take_committed(), "commit completed"), "commit succeeded").generation, 2);
            assert!(manifest_record(&sim, newest_slot(&sim)).starts_with(b"BLPD"));
        }
        drop(writer);
        sim.crash();
        let survived = survived_on_disk(&sim);
        assert!(matches!(survived, 1 | 2), "cut {cut}");
        let cold = reader(&mut sim, 1, 2, &root);
        assert_eq!(cold.store.report().whole, Some(survived), "cut {cut}");
        assert_eq!(must_some(cold.store.get(&key(1)), "record present").bytes, value(1));
        assert_eq!(cold.store.root_named("new").is_some(), survived == 2);
        assert_eq!(cold.store.get(&key(2)).map(|row| row.bytes.to_vec()), (survived == 2).then(|| value(2)));
        if settled {
            assert_eq!(survived, 2);
            return;
        }
    }
    panic!("a single durable delta did not settle");
}

#[test]
fn concurrent_root_commits_rebase_by_reading_only_the_winning_delta() {
    let root = test_root();
    let mut sim = Sim::new(54, Faults::default());
    one_local_commit(&mut sim, 1..3, &root);
    let mut writers = [reader(&mut sim, 1, 1, &root), reader(&mut sim, 2, 1, &root)];
    let [left, right] = &mut writers;
    let edits = [(left, "left", 1), (right, "right", 2)].map(|(writer, name, n)| {
        assert_eq!(writer.store.generation(), 1);
        writer.meter.manifest_reads = Some(Vec::new_in(Global));
        let expected = must_ok(writer.store.root(name, &[key(n)]), "set root");
        must_ok(writer.store.commit(&[], sim.wall_ns(), &mut writer.effects), "commit records");
        (name, expected)
    });
    settle(&mut sim, &mut writers);
    let mut landed = writers.each_mut().map(|writer| must_ok(must_some(writer.store.take_committed(), "commit completed"), "commit succeeded").generation);
    landed.sort_unstable();
    assert_eq!(landed, [2, 3]);
    let slot = newest_slot(&sim);
    let delta = must_ok(format::ManifestDelta::decode(&manifest_record(&sim, slot), slot, SEGMENT_MOST), "decode manifest delta");
    let winner = delta.prev;
    assert!(manifest_record(&sim, winner).starts_with(b"BLPD"));
    let reads: Vec<_> = writers.into_iter().flat_map(|writer| must_some(writer.meter.manifest_reads, "manifest reads recorded")).collect();
    assert_eq!(reads, [(winner.manifest_at, must_ok(usize::try_from(winner.manifest_len), "manifest length fits usize"))]);
    let cold = reader(&mut sim, 3, 1, &root);
    for (name, expected) in edits {
        assert_eq!(cold.store.root_named(name), Some(expected));
    }
}

#[test]
fn live_writer_refuses_a_regressed_head_or_torn_foreign_manifest() {
    for foreign in [false, true] {
        let root = test_root();
        let mut sim = Sim::new(57, Faults::default());
        let mut writer = [Actor::new(cfg(0, 1, true, &root), &root, Plant::None)];
        settle(&mut sim, &mut writer);
        let mut ledger = Ledger::default();
        commit_local(&mut sim, &mut writer, 1..2, &mut ledger);
        let head = must_some(FileName::new("plain/head"), "valid store path");
        if foreign {
            let mut winner = [Actor::new(cfg(1, 1, true, &root), &root, Plant::None)];
            settle(&mut sim, &mut winner);
            commit_local(&mut sim, &mut winner, 2..3, &mut ledger);
            let tip = newest_slot(&sim);
            sim.rot(&manifest_log(tip), tip.manifest_at, b"!");
        } else {
            commit_local(&mut sim, &mut writer, 2..3, &mut ledger);
            let tip = newest_slot(&sim);
            assert_eq!(tip.generation, 2);
            sim.rot(&head, format::SLOT_AT[0], &[0; format::SLOT]);
        }
        let disk = sim.contents(&head).to_vec();
        let before = writer[0].store.manifest_for_test().clone();
        let actor = &mut writer[0];
        must_ok(actor.store.root("pending", &[key(1)]), "set root");
        must_ok(actor.store.commit(&[], sim.wall_ns(), &mut actor.effects), "commit records");
        settle(&mut sim, &mut writer);
        assert!(matches!(writer[0].store.take_committed(), Some(Err(StoreError::Manifest { .. }))));
        assert_eq!(writer[0].store.manifest_for_test(), &before);
        assert_eq!(sim.contents(&head).to_vec(), disk);
    }
}

#[test]
fn refused_rebase_keeps_the_readable_snapshot_and_retries_the_pending_root() {
    let root = test_root();
    let mut sim = Sim::new(56, Faults::default());
    one_local_commit(&mut sim, 1..2, &root);
    let mut writer = reader_with(&mut sim, 1, 1, Plant::CommitTooSlowBlind, &root);
    let mut winner = [reader(&mut sim, 2, 1, &root)];
    let before = writer.store.manifest_for_test().clone();
    let pending = must_ok(writer.store.root("pending", &[key(1)]), "set root");
    must_ok(writer.store.commit(&[], sim.wall_ns(), &mut writer.effects), "commit records");
    run_until_it_asks_the_lock(&mut sim, &mut writer);

    // A single append would allow a direct delta rebase. Force a refusal under
    // the lock, after reading the winner but before publishing our own edit.
    commit_local(&mut sim, &mut winner, 2..3, &mut Ledger::default());
    let landed = newest_slot(&sim);
    assert!(manifest_record(&sim, landed).starts_with(b"BLPD"));
    sim.advance(Duration::from_nanos(super::GRACE_NS + 1));
    settle(&mut sim, core::slice::from_mut(&mut writer));
    assert!(matches!(writer.store.take_committed(), Some(Err(StoreError::CommitTooSlow { .. }))));
    assert_eq!(newest_slot(&sim), landed);
    assert_eq!(writer.store.manifest_for_test(), &before);
    assert_eq!(must_some(writer.store.get(&key(1)), "record present").bytes, value(1));
    assert!(writer.store.get(&key(2)).is_none());

    must_ok(writer.store.commit(&[], sim.wall_ns(), &mut writer.effects), "commit records");
    settle(&mut sim, core::slice::from_mut(&mut writer));
    assert_eq!(must_ok(must_some(writer.store.take_committed(), "commit completed"), "commit succeeded").generation, landed.generation + 1);
    assert_eq!(must_some(writer.store.get(&key(2)), "record present").bytes, value(2));
    assert_eq!(writer.store.root_named("pending"), Some(pending));
    let cold = reader(&mut sim, 3, 1, &root);
    assert_eq!(writer.store.manifest_for_test(), cold.store.manifest_for_test());
}

#[test]
fn delta_commits_keep_retired_snapshot_files_until_a_fresh_scan() {
    let root = test_root();
    let mut sim = Sim::new(55, Faults::default());
    let mut writer = [Actor::new(cfg(0, 1, false, &root), &root, Plant::None)];
    settle(&mut sim, &mut writer);
    let mut ledger = Ledger::default();
    for n in 1..=40 {
        commit_local(&mut sim, &mut writer, n..n + 1, &mut ledger);
    }
    let old = newest_slot(&sim);
    let snapshot = reader(&mut sim, 1, 1, &root);
    let opened = sim.wall_ns();
    assert!(writer[0].store.compact(&mut writer[0].effects));
    settle(&mut sim, &mut writer);
    assert!(!must_some(writer[0].store.take_sliced(), "slice completed").aborted);
    let owner = Erased::new(&root);
    with alloc = owner.handle() {
        let mut files = cap::Vec::new();
        for row in &writer[0].store.manifest_for_test().retired {
            if !row.log {
                let file = must_some(FileName::new(&format!("plain/seg-{:016x}", row.id)), "valid store path");
                must_ok(files.try_push(file), "track retired segment");
            }
        }
        assert!(!files.is_empty());
        must_ok(files.try_push(manifest_log(old)), "track retired log");
        // Cross the small test log's byte limit while the earlier reader is still live.
        for n in 100..200 {
            if newest_slot(&sim).log != old.log {
                break;
            }
            commit_local(&mut sim, &mut writer, n..n + 1, &mut ledger);
        }
        assert_ne!(newest_slot(&sim).log, old.log);
        assert!(writer[0].store.manifest_for_test().retired.iter().any(|row| row.log && row.id == old.log));
        wait(&mut sim, Duration::from_nanos(super::GRACE_NS + 1_000_000_000));
        for n in 201..=203 {
            if n == 202 {
                writer[0].store.set_external_reader_since(Some(opened), sim.wall_ns());
            }
            commit_local(&mut sim, &mut writer, n..n + 1, &mut ledger);
            assert!(manifest_record(&sim, newest_slot(&sim)).starts_with(b"BLPD"));
            for file in &files {
                assert!(sim.exists(file), "{} disappeared at commit {n}", file.as_str());
            }
            assert_eq!(must_some(snapshot.store.get(&key(1)), "record present").bytes, value(1));
        }
        drop(snapshot);
        writer[0].store.set_external_reader_since(None, sim.wall_ns());
        commit_local(&mut sim, &mut writer, 204..205, &mut ledger);
        assert!(manifest_record(&sim, newest_slot(&sim)).starts_with(b"BLPD"));
        for file in &files {
            assert!(!sim.exists(file), "{} still present after scan", file.as_str());
        }
    }
    let cold = reader(&mut sim, 2, 1, &root);
    assert_eq!(cold.store.manifest_for_test(), writer[0].store.manifest_for_test());
}

/// A store of one writer that has committed `keys` under `LOCAL` in one commit, durably; the
/// commit's one segment and its ledger.
fn one_local_commit(sim: &mut Sim, keys: core::ops::Range<u32>, root: &Frame) -> (u64, Ledger) {
    let mut w = [Actor::new(cfg(0, 1, true, root), root, Plant::None)];
    settle(sim, &mut w);
    let mut ledger = Ledger::default();
    let segment = commit_local(sim, &mut w, keys, &mut ledger);
    (segment, ledger)
}

/// `w`'s commit of `keys` under `LOCAL`, run to its end and entered in `ledger`: its one segment.
fn commit_local(sim: &mut Sim, w: &mut [Actor<'_>], keys: core::ops::Range<u32>, ledger: &mut Ledger) -> u64 {
    let keys: Vec<u32> = keys.collect();
    for &n in &keys {
        must_ok(w[0].store.put(key(n), Namespace::LOCAL, TAG, &value(n)), "put record");
        ledger.maybe.insert(n, Namespace::LOCAL);
    }
    let effects = &mut w[0].effects;
    must_ok(w[0].store.commit(&[],sim.wall_ns(), effects), "commit records");
    settle(sim, w);
    let committed = must_ok(must_some(w[0].store.take_committed(), "commit completed"), "commit succeeded");
    must_ok(ledger.land(&keys, &committed), "record committed keys");
    assert_eq!(committed.segments.len(), 1, "one namespace, one segment");
    committed.segments[0]
}

/// Three bytes of `segment`'s first record changed on the disk: what a power cut that did not
/// let the kernel write it back leaves, found by the full check of the next boot's open.
fn rot_segment(sim: &mut Sim, segment: u64) {
    let file = must_some(FileName::new(&format!("plain/seg-{segment:016x}")), "valid store path");
    sim.rot(&file, HEADER_BYTES + 3, &[0xff, 0x00, 0xff]);
}

/// Runs `actor` alone until it asks the flip lock and nothing of its own is in flight; the ask
/// is kept, not submitted, so another process can commit before this one's flip.
fn run_until_it_asks_the_lock(sim: &mut Sim, actor: &mut Actor<'_>) {
    let mut done = Vec::new_in(Global);
    let mut asks = false;
    for _ in 0..100_000 {
        // Once parked the batch stays in place as the last completions arrive.
        asks = asks || actor.effects.iter().any(|it| matches!(it, Effect::Lock { .. }));
        if asks && sim.in_flight() == 0 {
            return;
        }
        if !asks {
            actor.asking();
            sim.submit(&mut actor.effects);
        }
        assert!(sim.in_flight() > 0, "the open settled without asking the flip lock");
        sim.poll(&mut done, Deadline::after(sim.now(), Duration::from_secs(1)));
        let wall = sim.wall_ns();
        for mut completion in done.drain(..) {
            actor.injected(&mut completion);
            actor.store.complete(completion, wall, &mut actor.effects);
        }
    }
    panic!("the open did not ask the flip lock in 100000 polls");
}

/// One history of the class rule 54 names: an open finds a committed `LOCAL` segment lost,
/// its flip retires it and lands its slot, and then one effect fails at `place`, so the open
/// stops and its report dies with it (the reader opening with `plant`). Then a reader of the
/// same boot opens, and the oracle asks of it what it asks after any cut: every committed
/// record reads back or is named lost, by its report or by one an earlier open handed.
/// Returns the oracle's verdict, and whether the failure fired (else the history is not the
/// one it says).
///
/// - [`Place::Remove`]: two segments; the first open of boot 2 loses the first (reported and
///   cleared), the grace period passes, and the open of boot 3 loses the second; its flip
///   retires the second and drops the first's row past its grace, and the unlink fails.
/// - [`Place::Map`]: the open of boot 2 loses the one segment and asks the lock; before it has
///   it, the writer (alive) commits a second segment; the open's flip builds on that
///   generation, and mapping the new segment fails.
/// - [`Place::HeadSync`]: the open of boot 2, durable, loses the one segment, and the head's
///   sync after its slot fails.
fn lost_after_the_slot(place: Place, plant: Plant) -> (Result<(), String>, bool) {
    // A run of its own, its stores in a frame of this run.
    let root = test_root();
    let mut sim = Sim::new(31, Faults::default());
    let mut ledger = Ledger::default();
    let mut w = [Actor::new(cfg(0, 1, true, &root), &root, Plant::None)];
    settle(&mut sim, &mut w);
    let first = commit_local(&mut sim, &mut w, 0..6, &mut ledger);
    let mut handed = BTreeSet::new();
    let (fired, r2) = match place {
        Place::Remove => {
            let second = commit_local(&mut sim, &mut w, 6..12, &mut ledger);
            drop(w);
            sim.crash();
            rot_segment(&mut sim, first);
            let earlier = reader(&mut sim, 1, 2, &root);
            assert_eq!(named_lost(&earlier.store), BTreeSet::from([first]), "{:?}", earlier.store.report());
            handed.extend(named_lost(&earlier.store));
            drop(earlier);
            wait(&mut sim, Duration::from_nanos(super::GRACE_NS + 1_000_000_000));
            rot_segment(&mut sim, second);
            let mut r = [Actor::injecting(cfg(2, 3, false, &root), &root, plant, Some(place))];
            r[0].store.set_external_reader_since(None, sim.wall_ns());
            settle(&mut sim, &mut r);
            let [r] = r;
            assert!(r.store.broken().is_some_and(injected), "{place:?}: {:?}", r.store.broken());
            (r.fired, reader(&mut sim, 3, 3, &root))
        }
        Place::Map => {
            // No cut: the writer lives on (its commits are durable, so the rot alone stands for
            // what a cut did not let reach the disk), and the reader is of a later boot.
            rot_segment(&mut sim, first);
            let mut r = Actor::injecting(cfg(1, 2, false, &root), &root, plant, Some(place));
            run_until_it_asks_the_lock(&mut sim, &mut r);
            commit_local(&mut sim, &mut w, 6..12, &mut ledger);
            settle(&mut sim, core::slice::from_mut(&mut r));
            assert!(r.store.broken().is_some_and(injected), "{place:?}: {:?}", r.store.broken());
            drop(w);
            (r.fired, reader(&mut sim, 2, 2, &root))
        }
        Place::HeadSync => {
            drop(w);
            sim.crash();
            rot_segment(&mut sim, first);
            let mut r = [Actor::injecting(cfg(1, 2, true, &root), &root, plant, Some(place))];
            settle(&mut sim, &mut r);
            let [r] = r;
            assert!(r.store.broken().is_some_and(injected), "{place:?}: {:?}", r.store.broken());
            (r.fired, reader(&mut sim, 2, 2, &root))
        }
    };
    (oracle_with(&r2.store, &ledger, true, false, &handed), fired)
}

/// The invariant (the class of 2026-11-13's seed 875559, closed): a loss an open found is on
/// the disk in the same manifest that retires it ("lost, not yet reported", the retired row's
/// mark), so whatever fails after that manifest's slot lands (the unlink of a file past its
/// grace, mapping a segment another process committed, the head's sync in durable mode) and
/// the open stops with its report, the next open reports it from the mark. Reported at least
/// once, never zero times.
#[test]
fn a_loss_an_open_retires_is_reported_whatever_fails_after_its_slot_lands() {
    for place in [Place::Remove, Place::Map, Place::HeadSync] {
        let (outcome, fired) = lost_after_the_slot(place, Plant::None);
        assert!(fired, "{place:?}: the failure after the slot never fired");
        assert!(outcome.is_ok(), "{place:?}: {outcome:?}");
    }
}

/// The control: the mark cleared in the flip that sets it (the retirement on disk, the report
/// only in the stopped process's memory) is caught by the oracle at each of the three places.
#[test]
fn the_oracle_catches_a_mark_cleared_in_the_flip_that_sets_it() {
    for place in [Place::Remove, Place::Map, Place::HeadSync] {
        let (outcome, fired) = lost_after_the_slot(place, Plant::ClearMarkAtOnce);
        assert!(fired, "{place:?}: the failure after the slot never fired");
        assert!(outcome.is_err(), "{place:?}: a mark cleared in the flip that set it went unseen");
    }
}

/// At least once: an open whose report was handed and that made no flip after it (its process
/// exited) leaves the mark, and the next open reports the loss again, by name, with its count;
/// once a flip of a process that handed the report clears it, no open reports it again.
#[test]
fn a_loss_is_reported_until_a_flip_after_its_report_clears_it() {
    let root = test_root();
    let mut sim = Sim::new(33, Faults::default());
    let (segment, ledger) = one_local_commit(&mut sim, 0..6, &root);
    sim.crash();
    rot_segment(&mut sim, segment);
    let file = must_some(FileName::new(&format!("plain/seg-{segment:016x}")), "valid store path");
    let first = reader_with(&mut sim, 1, 2, Plant::None, &root);
    assert_eq!(first.store.segment_set_checksum(), crate::lthash::LtHash::zero().checksum());
    let named = |it: &Actor<'_>| it.store.report().lost.iter().map(|it| (it.file.clone(), it.segment, it.records)).collect::<Vec<_>>();
    assert_eq!(named(&first), vec![(file.clone(), Some(segment), Some(6))]);
    drop(first);
    let mut second = reader_with(&mut sim, 2, 2, Plant::None, &root);
    assert_eq!(named(&second), vec![(file, Some(segment), Some(6))], "the mark the first open's flip wrote reports it again");
    must_ok(oracle(&second.store, &ledger, true, false), "check store after cut");
    assert!(acknowledged(&mut sim, &mut second, &mut 0, &mut None));
    let third = reader_with(&mut sim, 3, 2, Plant::None, &root);
    assert!(third.store.report().lost.is_empty(), "reported after its mark was cleared: {:?}", third.store.report());
    must_ok(oracle_with(&third.store, &ledger, true, false, &BTreeSet::from([segment])), "check store after cut");
}

/// A segment of an earlier boot whose bytes did not survive (here: rotted after a durable
/// commit) is checked at the first open of the new boot, dropped and reported by name with its
/// count; the plant that trusts it returns a corrupt record instead.
#[test]
fn the_oracle_catches_a_segment_of_an_earlier_boot_read_unchecked() {
    let root = test_root();
    let outcome = |plant: Plant| {
        let mut sim = Sim::new(3, Faults::default());
        let (segment, ledger) = one_local_commit(&mut sim, 0..10, &root);
        sim.crash();
        let file = must_some(FileName::new(&format!("plain/seg-{segment:016x}")), "valid store path");
        sim.rot(&file, HEADER_BYTES + 3, &[0xff, 0x00, 0xff]);
        let mut r = [Actor::new(cfg(1, 2, false, &root), &root, plant)];
        settle(&mut sim, &mut r);
        let report = r[0].store.report().clone();
        // The rot stands for bytes a power cut did not let reach the disk: a loss to report.
        (oracle(&r[0].store, &ledger, true, false), report, file)
    };
    let (honest, report, file) = outcome(Plant::None);
    assert!(honest.is_ok(), "{honest:?}");
    assert_eq!(report.lost.len(), 1, "{report:?}");
    assert_eq!((report.lost[0].file.clone(), report.lost[0].records), (file, Some(10)));
    let (planted, ..) = outcome(Plant::TrustBoot);
    assert!(planted.is_err(), "a segment of an earlier boot was read unchecked and nothing saw it");
}

/// Verify once (decision 18): a record whose bytes rot on the disk after its segment was proved
/// (here, in the boot that wrote it) is not looked at by a read, which checks nothing; the
/// explicit scrub finds it, naming its key and segment; and in the next boot the segment's one
/// full check drops it and reports it by name.
#[test]
fn a_byte_rotted_after_its_proof_is_found_by_scrub_or_the_next_boot_not_by_a_read() {
    let root = test_root();
    let mut sim = Sim::new(5, Faults::default());
    let (segment, _) = one_local_commit(&mut sim, 9..10, &root);
    let file = must_some(FileName::new(&format!("plain/seg-{segment:016x}")), "valid store path");
    sim.rot(&file, HEADER_BYTES, &[!value(9)[0]]);
    let r = reader(&mut sim, 1, 1, &root);
    let read = r.store.get(&key(9)).map(|it| it.bytes.to_vec());
    assert_ne!(read, Some(value(9)), "the read returned the bytes as they lie, unchecked");
    assert_eq!(r.store.checks(), super::Checks { full: 0, reads: 1, per_read: 0 });
    let found = r.store.scrub();
    assert_eq!(found.iter().map(|it| (it.key, it.pack.clone())).collect::<Vec<_>>(), vec![(key(9), file.clone())]);
    // The next boot proves the segment once, from its digest, and drops it by name.
    let next = reader(&mut sim, 2, 2, &root);
    assert_eq!(next.store.checks().full, 1);
    assert_eq!(next.store.report().lost.iter().map(|it| (it.file.clone(), it.records)).collect::<Vec<_>>(), vec![(file, Some(1))]);
    assert_eq!(next.store.get(&key(9)).map(|it| it.bytes.len()), None);
}

/// The control for "verify once": an open that checks a segment of an earlier boot and does not
/// record it makes the next open of the same boot check it again, and the check the oracle
/// makes (no segment fully checked in a second open of one boot) sees it.
#[test]
fn the_oracle_catches_a_full_check_made_twice_in_one_boot() {
    let root = test_root();
    let second_open_checks = |plant: Plant| {
        let mut sim = Sim::new(8, Faults::default());
        one_local_commit(&mut sim, 0..6, &root);
        sim.crash();
        let mut first = [Actor::new(cfg(1, 2, false, &root), &root, plant)];
        settle(&mut sim, &mut first);
        assert_eq!(first[0].store.checks().full, 1);
        let second = reader(&mut sim, 2, 2, &root);
        second.store.fully_checked().len()
    };
    assert_eq!(second_open_checks(Plant::None), 0, "an honest open records its check");
    assert_eq!(second_open_checks(Plant::ForgetCheck), 1, "the planted bug went unseen");
}

/// The files of `dir`, by name, with their bytes.
fn files(sim: &mut Sim) -> BTreeMap<String, Vec<u8>> {
    let Done::Listed(listed) = ask(sim, Effect::List { dir: dir().into(), tag: EffectTag(OWN + 1) }) else { panic!("a listing") };
    listed.into_iter().filter(|(_, meta)| !meta.dir).map(|(name, _)| (name.as_str().to_owned(), sim.contents(&name))).collect()
}

fn build(seed: u64, root: &Frame) -> (BTreeMap<String, Vec<u8>>, Sim) {
    let mut sim = Sim::new(seed, Faults::default());
    let mut w = [Actor::new(cfg(0, 1, false, root), root, Plant::None)];
    settle(&mut sim, &mut w);
    for round in 0..5u32 {
        for n in round * 10..round * 10 + 10 {
            must_ok(w[0].store.put(key(n), space(n), TAG, &value(n)), "put record");
        }
        let effects = &mut w[0].effects;
        must_ok(w[0].store.commit(&[],sim.wall_ns(), effects), "commit records");
        settle(&mut sim, &mut w);
        assert!(matches!(w[0].store.take_committed(), Some(Ok(_))));
    }
    (files(&mut sim), sim)
}

/// The persisted round trip: two builds of the same puts write the same bytes, file for file;
/// a reopen reads every record back byte for byte, under its namespace.
#[test]
fn the_same_puts_write_the_same_bytes_and_read_back() {
    let root = test_root();
    let (a, mut sim) = build(11, &root);
    let (b, _) = build(11, &root);
    assert_eq!(a, b, "two builds of one history wrote different bytes");
    assert!(a.keys().any(|it| it.ends_with("CACHEDIR.TAG")), "{:?}", a.keys());
    let r = reader(&mut sim, 1, 1, &root);
    for n in 0..50 {
        let got = r.store.get(&key(n));
        assert_eq!(got.map(|it| (it.bytes.to_vec(), it.namespace)), Some((value(n), space(n))), "record {n}");
    }
    // Every segment is self-describing: its own check passes on its bytes as they lie, and it
    // holds one namespace.
    let mut spaces = BTreeSet::new();
    for (name, bytes) in &a {
        if name.contains("/seg-") {
            let described = check_segment(bytes).unwrap_or_else(|why| panic!("{name}: {why}"));
            spaces.insert(described.namespace.0);
        }
    }
    assert_eq!(spaces.len(), 3, "a segment for each namespace written");
}

/// The head cut at every length from 0 to 4160 after three commits (generation 1 in slot 1,
/// 2 in slot 0, 3 in slot 1), each of records under all three namespaces (so three segments a
/// commit): never refused; a whole slot 0 (64 bytes or more) reads generation 2, every record
/// of generations 1 and 2 back under its namespace and in no other, and generation 3's
/// segments reported lost by name with the torn slot; shorter, no generation survives and every
/// segment is read from its footer and reported lost; the whole head reads generation 3 and
/// loses nothing. A second open reports nothing again.
#[test]
fn a_head_cut_at_any_length_reads_the_slot_before_or_the_orphans_and_says_so() {
    let root = test_root();
    let mut sim = Sim::new(21, Faults::default());
    let mut w = [Actor::new(cfg(0, 1, false, &root), &root, Plant::None)];
    settle(&mut sim, &mut w);
    let mut ledger = Ledger::default();
    let mut rounds = [[0u64; 3]; 3];
    for (round, segments) in (0..3u32).zip(&mut rounds) {
        let keys = [0, 1, 2, 3].map(|offset| round * 4 + offset);
        for &n in &keys {
            must_ok(w[0].store.put(key(n), space(n), TAG, &value(n)), "put record");
            ledger.maybe.insert(n, space(n));
        }
        let effects = &mut w[0].effects;
        must_ok(w[0].store.commit(&[],sim.wall_ns(), effects), "commit records");
        settle(&mut sim, &mut w);
        let committed = must_ok(must_some(w[0].store.take_committed(), "commit completed"), "commit succeeded");
        assert_eq!(committed.generation, u64::from(round) + 1);
        assert_eq!(committed.segments.len(), 3, "four records over three namespaces");
        must_ok(ledger.land(&keys, &committed), "record committed keys");
        segments.copy_from_slice(&committed.segments);
    }
    let saved = files(&mut sim);
    let head = saved["plain/head"].clone();
    assert_eq!(head.len(), format::HEAD_LEN);
    for cut in 0..=format::HEAD_LEN {
        let mut sim = Sim::new(22, Faults::default());
        for (name, bytes) in &saved {
            let bytes = if name == "plain/head" { head[..cut].to_vec() } else { bytes.clone() };
            let file = must_some(FileName::new(name), "valid store path");
            assert!(matches!(ask(&mut sim, Effect::Write { file, bytes, tag: EffectTag(OWN) }), Done::Written));
        }
        // Each cut's two readers in a frame of that cut, given back before the next.
        let cut_root = test_root();
        let r = reader(&mut sim, 1, 2, &cut_root);
        let report = r.store.report().clone();
        let lost: BTreeSet<u64> = report.lost.iter().filter_map(|it| it.segment).collect();
        oracle(&r.store, &ledger, true, false).unwrap_or_else(|why| panic!("head cut to {cut}: {why}"));
        let (whole, gone): (Option<u64>, &[[u64; 3]]) = if cut == format::HEAD_LEN {
            (Some(3), &[])
        } else if cut >= format::SLOT {
            (Some(2), &rounds[2..])
        } else {
            (None, &rounds[..])
        };
        assert_eq!(report.whole, whole, "head cut to {cut}: {report:?}");
        for id in gone.iter().flatten() {
            assert!(lost.contains(id), "head cut to {cut}: segment {id:016x} gone and not reported: {report:?}");
        }
        if cut < format::HEAD_LEN && cut > 0 {
            assert!(report.lost.iter().any(|it| it.file.as_str() == "plain/head"), "head cut to {cut}: the torn slot not reported: {report:?}");
        }
        if cut == format::HEAD_LEN {
            assert!(report.lost.is_empty(), "the whole head lost something: {report:?}");
        }
        for (&n, landed) in &ledger.committed {
            if whole.is_some_and(|it| landed.generation <= it) {
                assert_eq!(r.store.get(&key(n)).map(|it| it.bytes.to_vec()), Some(value(n)), "head cut to {cut}: record {n}");
            }
        }
        let again = reader(&mut sim, 2, 2, &cut_root);
        assert!(again.store.report().lost.is_empty(), "head cut to {cut}: reported again: {:?}", again.store.report());
        assert!(again.store.fully_checked().is_empty(), "head cut to {cut}: checked twice in one boot");
    }
}

/// A file of a previous layout is refused naming it, never read as empty or overwritten (rule
/// 26): the content-addressed store's `head`; a plain head whose slot is of format 2 (before
/// retired rows were marked lost), 1 (entries holding a kind's byte, before blaze-keyed's
/// `Tag`) or 0; a manifest of format 2; and a segment of format 1, each refused as
/// [`StoreError::Format`] naming what it is, its format and the one read. A manifest with
/// marked rows round-trips.
#[test]
fn a_previous_layout_is_refused_by_name() {
    let root = test_root();
    let refused = |head: Vec<u8>| {
        let mut sim = Sim::new(1, Faults::default());
        let file = must_some(FileName::new("plain/head"), "valid store path");
        assert!(matches!(ask(&mut sim, Effect::Write { file: file.clone(), bytes: head.clone(), tag: EffectTag(OWN) }), Done::Written));
        let mut r = [Actor::new(cfg(0, 1, false, &root), &root, Plant::None)];
        settle(&mut sim, &mut r);
        let why = must_some(r[0].store.broken().cloned(), "refused");
        assert_eq!(sim.contents(&file), head, "a refused head is left as it was");
        why
    };
    let old = refused(b"BLZHEAD\x03 a content-addressed store's head".to_vec());
    assert_eq!(old, StoreError::Head { what: format::HEAD_FOREIGN, at: format::SLOT_AT[0] });
    for (format, at) in (0..FORMAT).flat_map(|version| [(version, 0usize), (version, 1)]) {
        let slot = Slot { generation: 2 + must_ok(u64::try_from(at), "value fits u64"), log: 7, manifest_at: 0, manifest_len: 64, manifest_crc: 0 }.encode_as(format);
        let mut head = vec![0u8; format::HEAD_LEN];
        let start = must_ok(usize::try_from(format::SLOT_AT[at]), "value fits usize");
        head[start..start + format::SLOT].copy_from_slice(&slot);
        assert_eq!(refused(head), StoreError::Format { what: format::HEAD_SLOT, found: format, wanted: FORMAT }, "slot {at} of format {format}");
    }

    // Older format numbers on an otherwise valid empty manifest must be refused.
    for old in 2..FORMAT {
        let mut manifest = must_ok(format::Manifest::default().encode(SEGMENT_MOST), "an empty manifest encodes");
        manifest[4..8].copy_from_slice(&old.to_le_bytes());
        assert_eq!(format::Manifest::decode(&manifest, SEGMENT_MOST), Err(StoreError::Format { what: "a plain store's manifest", found: old, wanted: FORMAT }));
    }
    // This format's retired rows, marked and not, and lease rows (with boot + pid) decode to what
    // was encoded; non-zero reserved bits in a lease row are refused.
    let mut marked = format::Manifest::default();
    marked.generation = 4;
    marked.roots = vec![
        format::Root { name: "kept".to_owned(), key: key(1).0, generation: 3, expires_ns: format::NEVER, fifo: format::RootFifo::default() },
        format::Root { name: "a checkout's answer".to_owned(), key: key(2).0, generation: 4, expires_ns: 99, fifo: format::RootFifo::main(3) },
    ];
    marked.root_ghosts.push(key(3).0);
    marked.leases = vec![format::Lease { holder: 7, since: 4, opened_ns: 5, expires_ns: 6, boot: 11, pid: 4242 }];
    marked.retired = vec![
            format::Retired { id: 1, log: false, since_ns: 10, lost: None },
            format::Retired { id: 2, log: true, since_ns: 11, lost: None },
            format::Retired { id: 3, log: false, since_ns: 12, lost: Some(format::LostMark { kind: format::LostKind::NotWhole, records: Some(9) }) },
            format::Retired { id: 4, log: false, since_ns: 13, lost: Some(format::LostMark { kind: format::LostKind::Orphan, records: None }) },
            format::Retired { id: 5, log: false, since_ns: 14, lost: Some(format::LostMark { kind: format::LostKind::Gone, records: Some(0) }) },
    ];
    let encoded_marked = must_ok(marked.encode(SEGMENT_MOST), "rows of no segment encode");
    assert_eq!(format::Manifest::decode(&encoded_marked, SEGMENT_MOST), Ok(marked));
    let mut bad_lease_reserved = encoded_marked;
    // Lease row starts at header (40) + retired (5 * 24 = 120) = 160; reserved u32 is at +44 = 204.
    bad_lease_reserved[204..208].copy_from_slice(&1u32.to_le_bytes());
    assert!(matches!(format::Manifest::decode(&bad_lease_reserved, SEGMENT_MOST), Err(StoreError::Manifest { .. })));

    // A segment of format 1: the bytes of a whole segment of this format with only its format
    // word changed (its digest then fails too; the format is named first).
    let mut bytes = Vec::new_in(Global);
    must_ok(seal_segment(Namespace::LOCAL, &[(RecordRef { tag: TAG, key: key(1).0 }, &value(1)[..])], &mut bytes), "seal segment");
    bytes[4..8].copy_from_slice(&1u32.to_le_bytes());
    assert_eq!(check_segment(&bytes), Err(StoreError::Format { what: "a plain store's segment", found: 1, wanted: SEGMENT_FORMAT }));
}

/// D160: the store's folder is named by every form of its files. A `pub const ..FORMAT: u32` of
/// format.rs (the one home of the store's files' forms) not entered in [`format::FORMS`] fails
/// here, so a bump of any of them moves the folder. The name round-trips, and names of other
/// shapes are no store's.
#[test]
fn every_store_format_names_the_place() {
    let source = include_str!("format.rs");
    let declared: Vec<&str> = source
        .lines()
        .filter_map(|line| line.split_once("const ").map(|(_, rest)| rest))
        .filter_map(|rest| rest.split_once(": u32 = "))
        .map(|(name, _)| name)
        .filter(|name| name.ends_with("FORMAT"))
        .collect();
    assert_eq!(declared, ["FORMAT", "SEGMENT_FORMAT"], "a format constant of the store's files is declared: enter it in FORMS (D160)");
    assert_eq!(format::FORMS.map(|it| it.1), [FORMAT, SEGMENT_FORMAT]);
    let this = format::PlaceName::THIS;
    assert_eq!(this.as_str(), format!("f{FORMAT}s{SEGMENT_FORMAT}"));
    assert_eq!(format::PlaceName::parse(this.as_str()), Some(format::FORMS));
    assert_eq!(format::PlaceName::of([(b'f', 12), (b's', 3)]).as_str(), "f12s3");
    assert_eq!(format::PlaceName::parse("f12s3"), Some([(b'f', 12), (b's', 3)]));
    for not in ["", "f5", "s2f5", "f05s2", "f5s2x", "f5s", "fs2", "seg-0000000000000001", "head", "f99999999999s2"] {
        assert_eq!(format::PlaceName::parse(not), None, "{not:?} read as a store's folder");
    }
    for leaf in ["head", "flip", "ribbon", "seg-0000000000000001", "manifests-00000000000000ff"] {
        assert!(super::store_leaf(leaf), "{leaf}");
    }
    for leaf in ["CACHEDIR.TAG", "f5s2", "seg-1", "notes", "extents"] {
        assert!(!super::store_leaf(leaf), "{leaf}");
    }
}

/// The invariant: [`check_segment`] accepts what [`seal_segment`] wrote and describes exactly
/// the records sealed: their namespace and count, each distinct key once with the tag and
/// payload of its first record given (a later duplicate dropped), no key that was not given,
/// and the same records sealed twice are the same bytes. Zero records is a valid segment.
#[test]
fn check_segment_accepts_exactly_what_seal_segment_sealed() {
    blaze_sim::check(SimConfig::DEFAULT, check_segment_accepts_exactly_what_seal_segment_sealed_case);
}

fn check_segment_accepts_exactly_what_seal_segment_sealed_case(tape: &Tape) {
    let count = blaze_int::idx(tape.int_in(0..=60u32, "records"));
    let namespace = writes()[blaze_int::idx(tape.int_in(0..=2u32, "namespace"))];
    let owner = Erased::new(Global);
    with alloc = owner.handle() {
        let mut given = must_ok(cap::SmallVec::try_with_capacity(count), "allocate record inputs");
        for _ in 0..count {
            // Keys from a small range, so duplicates happen; each record its own tag and payload.
            let n = tape.int_in(0..=40u32, "key");
            let tag = tape.int::<u16>("tag");
            let payload = tape.int_in(0..=5_000u32, "payload");
            must_ok(given.try_push((n, tag, payload)), "record seal input");
        }
        let mut payloads = cap::SmallVec::new();
        must_ok(payloads.try_extend_from_iter(given.iter().map(|it| value(it.2))), "allocate record payloads");
        let mut records = cap::SmallVec::new();
        let rows = given.iter().zip(&payloads).map(|(it, bytes)| (RecordRef { tag: Tag(it.1), key: key(it.0).0 }, &bytes[..]));
        must_ok(records.try_extend_from_iter(rows), "allocate record views");
        let mut out = Vec::new_in(Global);
        let sealed = must_ok(seal_segment(namespace, &records, &mut out), "seal segment");
        let checked = check_segment(&out).unwrap_or_else(|why| panic!("{count} records: {why}"));
        assert_eq!(checked, sealed, "check_segment describes what seal_segment says it wrote");
        // The first record of each key, in the order given.
        let mut first: BTreeMap<ContentId, (Tag, &[u8])> = BTreeMap::new();
        for (record, bytes) in &records {
            first.entry(record.key).or_insert((record.tag, *bytes));
        }
        assert_eq!((checked.namespace, blaze_int::idx(checked.count)), (namespace, first.len()));
        let run = &out[must_ok(usize::try_from(checked.index_at), "value fits usize")..must_ok(usize::try_from(checked.index_at), "value fits usize") + blaze_int::idx(checked.count) * ENTRY];
        let mut read = BTreeMap::new();
        for i in 0..blaze_int::idx(checked.count) {
            let entry = must_ok(Entry::decode(&run[i * ENTRY..(i + 1) * ENTRY]), "decode index entry");
            let payload = &out[must_ok(usize::try_from(entry.at), "value fits usize")..must_ok(usize::try_from(entry.at + u64::from(entry.len)), "value fits usize")];
            assert!(read.insert(entry.key, (entry.tag, payload)).is_none(), "a key twice in one index");
        }
        assert_eq!(read, first, "the records read are the records sealed, the first of each key");
        if count == 0 {
            assert_eq!(out.len(), HEADER + FOOTER, "zero records: a header and a footer");
        }
        let mut again = Vec::new_in(Global);
        must_ok(seal_segment(namespace, &records, &mut again), "seal segment");
        assert_eq!(again, out, "the same records sealed twice wrote different bytes");
    }
}

/// Compaction under a reader: past `K` segments of a tier (`super::core::Tiers`) the tier is
/// merged, so at most [`super::SEGMENTS_MOST`] are named after;
/// over the cap what no root names and is older than the window goes; a reader opened before
/// keeps reading what it read; every file a generation named stays until a grace period after
/// it was retired, and goes after it.
#[test]
fn compaction_keeps_roots_and_the_grace_period() {
    let root = test_root();
    let mut sim = Sim::new(9, Faults::default());
    let mut w = [Actor::new(cfg(0, 1, false, &root), &root, Plant::None)];
    settle(&mut sim, &mut w);
    let mut named = BTreeSet::new();
    for n in 0..40u32 {
        must_ok(w[0].store.put(key(n), Namespace::LOCAL, TAG, &value(n)), "put record");
        if n == 39 {
            must_ok(w[0].store.root("kept", &[key(1), key(2), key(3)]), "set root");
        }
        let effects = &mut w[0].effects;
        must_ok(w[0].store.commit(&[],sim.wall_ns(), effects), "commit records");
        settle(&mut sim, &mut w);
        named.extend(must_ok(must_some(w[0].store.take_committed(), "commit completed"), "commit succeeded").segments);
    }
    let before = reader(&mut sim, 1, 1, &root);
    // A merge first (no cap): fewer segments, everything kept.
    let mut slices = 0;
    loop {
        assert!(w[0].store.compact(&mut w[0].effects));
        settle(&mut sim, &mut w);
        let sliced = must_some(w[0].store.take_sliced(), "slice completed");
        slices += 1;
        assert!(!sliced.aborted);
        if !sliced.more || slices > 20 {
            break;
        }
    }
    assert!(w[0].store.segments().len() <= super::SEGMENTS_MOST, "{} segments", w[0].store.segments().len());
    let fresh = reader(&mut sim, 2, 1, &root);
    for n in 0..40 {
        assert_eq!(fresh.store.get(&key(n)).map(|it| it.bytes.to_vec()), Some(value(n)), "merged record {n}");
        assert_eq!(before.store.get(&key(n)).map(|it| it.bytes.to_vec()), Some(value(n)), "a reader of before, record {n}");
    }
    // Within the grace period every file any generation named is still there.
    for id in &named {
        assert!(sim.exists(&must_some(FileName::new(&format!("plain/seg-{id:016x}")), "valid segment name")), "seg {id:016x} went inside the grace period");
    }
    // Past it, the next slice unlinks what was retired.
    wait(&mut sim, Duration::from_nanos(super::GRACE_NS + 1_000_000_000));
    w[0].store.set_external_reader_since(None, sim.wall_ns());
    assert!(w[0].store.compact(&mut w[0].effects));
    settle(&mut sim, &mut w);
    let sliced = must_some(w[0].store.take_sliced(), "slice completed");
    assert!(sliced.removed > 0, "{sliced:?}");
    let live: BTreeSet<u64> = w[0].store.segments().iter().map(|it| it.0).collect();
    for id in named.difference(&live) {
        assert!(!sim.exists(&must_some(FileName::new(&format!("plain/seg-{id:016x}")), "valid segment name")), "retired seg {id:016x} stayed past the grace period");
    }
}

/// Over a cap, records no root names that are older than the window go; rooted ones stay.
#[test]
fn pruning_keeps_what_roots_name() {
    let root = test_root();
    let mut sim = Sim::new(13, Faults::default());
    let mut c = cfg(0, 1, false, &root);
    // Above any one commit here (the first holds four records and the root, about 720 bytes;
    // each later one record of at most 699 bytes), below what the 18 commits hold together: the
    // store goes over the cap, and no commit is refused as larger than it alone.
    c.cap_bytes = 2048;
    let mut w = [Actor::new(c, &root, Plant::None)];
    settle(&mut sim, &mut w);
    must_ok(w[0].store.root("kept", &[key(0), key(1)]), "set root");
    for n in 0..4u32 {
        must_ok(w[0].store.put(key(n), Namespace::LOCAL, TAG, &value(n)), "put record");
    }
    let effects = &mut w[0].effects;
    must_ok(w[0].store.commit(&[],sim.wall_ns(), effects), "commit records");
    settle(&mut sim, &mut w);
    assert!(matches!(w[0].store.take_committed(), Some(Ok(_))));
    // Age it past the window.
    for n in 100..100 + must_ok(u32::try_from(super::WINDOW), "value fits u32") + 1 {
        must_ok(w[0].store.put(key(n), Namespace::LOCAL, TAG, &value(n)), "put record");
        let effects = &mut w[0].effects;
        must_ok(w[0].store.commit(&[],sim.wall_ns(), effects), "commit records");
        settle(&mut sim, &mut w);
        assert!(matches!(w[0].store.take_committed(), Some(Ok(_))));
    }
    assert!(w[0].store.compact(&mut w[0].effects));
    settle(&mut sim, &mut w);
    let sliced = must_some(w[0].store.take_sliced(), "slice completed");
    assert!(sliced.dropped >= 2, "{sliced:?}");
    let r = reader(&mut sim, 1, 1, &root);
    for n in [0, 1] {
        assert_eq!(r.store.get(&key(n)).map(|it| it.bytes.to_vec()), Some(value(n)), "rooted record {n}");
    }
    for n in [2, 3] {
        assert_eq!(r.store.get(&key(n)).map(|it| it.bytes.len()), None, "unrooted old record {n}");
    }
}

// ---- the tiered merge (D159): the invariant of `core::Tiers`, checked after every cleanup ----

/// The policy simulation's choices from one seed (splitmix64), so the honest policy and a
/// planted one run the same history.
struct Draw(u64);

impl Draw {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }

    /// A segment's length, log-uniform over [1 KiB, `most`] (`most` the segment cap, a power
    /// of two; at the store's 4 GiB, six orders of magnitude), as numbers (the policy reads
    /// lengths alone). A commit's segment is never past the cap: its layout refuses it.
    fn len(&mut self, most: u64) -> u64 {
        let top = u64::from(most.ilog2());
        let shift = 10 + self.below(top - 10);
        (1u64 << shift) + self.below(1u64 << shift)
    }
}

/// A row of the policy simulation's namespace: its length, what a merge of it drops (a
/// pointer's older values), and the records it holds.
struct ModelRow {
    id: u64,
    len: u64,
    dead: u64,
    keys: Vec<u32>,
}

/// The policy simulation's store: one namespace's rows in manifest order, and the history's
/// counts.
#[derive(Default)]
struct TierWorld {
    rows: Vec<ModelRow>,
    next_id: u64,
    next_key: u32,
    /// Every row a merge replaced: never named again, never merged again.
    gone: BTreeSet<u64>,
    /// Scratch marks for the dense committed key range `0..next_key`.
    held: Vec<u8>,
    written: u64,
    commits: u64,
    merged: u64,
    cleanups: u32,
    merges: u32,
    most_rows: usize,
}

impl TierWorld {
    /// A commit's segment, landed: one record, a length from `draw`, a quarter of them with
    /// up to half their bytes dropped by a later merge.
    fn commit(&mut self, draw: &mut Draw, tiers: Tiers) -> u64 {
        let len = draw.len(tiers.segment_most());
        let dead = if draw.below(4) == 0 { draw.below(len / 2 + 1) } else { 0 };
        let id = self.next_id;
        self.next_id += 1;
        let key = self.next_key;
        self.next_key += 1;
        self.rows.push(ModelRow { id, len, dead, keys: vec![key] });
        self.written += len;
        self.commits += 1;
        id
    }

    /// `picked` (indices into the rows) merged as the store's flip applies a slice: one copy
    /// of what they keep, at the NEWEST one's place.
    fn apply(&mut self, picked: &[usize], most: u64) -> Result<(), String> {
        if picked.is_empty() {
            return Ok(());
        }
        if let Some(twice) = picked.iter().map(|&i| self.rows[i].id).find(|id| self.gone.contains(id)) {
            return Err(format!("row {twice} merged twice"));
        }
        let (mut len, mut dead, mut keys) = (0u64, 0u64, Vec::new());
        for &i in picked {
            len += self.rows[i].len;
            dead += self.rows[i].dead;
            keys.extend_from_slice(&self.rows[i].keys);
            self.gone.insert(self.rows[i].id);
        }
        let overhead = blaze_int::Cast::<usize, u64>::widen(HEADER + FOOTER);
        let out = len.saturating_sub(dead).saturating_sub((blaze_int::Cast::<usize, u64>::widen(picked.len()) - 1) * overhead).max(overhead);
        // THE CAP, where the store checks it (`copy_live`, before a byte of the copy is
        // written): a copy past it is refused.
        if out > most {
            return Err(format!("{CAUGHT_PAST_CAP}: a merge of {} rows is {out} bytes, past the cap of {most}", picked.len()));
        }
        // Tiers::merge emits distinct indices in ascending order.
        let newest = *must_some(picked.last(), "not empty");
        let place = newest + 1 - picked.len();
        let copy = ModelRow { id: self.next_id, len: out, dead: 0, keys };
        self.next_id += 1;
        let mut remaining = picked.iter().copied().peekable();
        let mut i = 0;
        self.rows.retain(|_| {
            let removed = remaining.next_if_eq(&i).is_some();
            i += 1;
            !removed
        });
        assert!(remaining.next().is_none());
        self.rows.insert(place, copy);
        self.merged += len;
        self.merges += 1;
        Ok(())
    }

    /// The oracles after a completed cleanup whose flip committed `own`.
    fn oracles(&mut self, tiers: Tiers, own: u64) -> Result<(), String> {
        self.cleanups += 1;
        let mut count = [0usize; 64];
        // A closed row (`Tiers::closed`) is outside the tiers' counts: never merged again.
        for row in self.rows.iter().filter(|it| it.id != own && !tiers.closed(it.len)) {
            count[tiers.tier(row.len)] += 1;
        }
        if let Some(row) = self.rows.iter().find(|it| it.len > tiers.segment_most()) {
            return Err(format!("{CAUGHT_PAST_CAP}: after cleanup {}, row {} is {} bytes, past the cap of {}", self.cleanups, row.id, row.len, tiers.segment_most()));
        }
        if let Some(t) = (0..64).find(|&t| count[t] > tiers.most()) {
            return Err(format!("after cleanup {}, tier {t} names {} segments, past K = {}: {count:?}", self.cleanups, count[t], tiers.most()));
        }
        let bytes: u64 = self.rows.iter().map(|it| it.len).sum();
        if self.rows.len() > tiers.segments_most(bytes) {
            return Err(format!("after cleanup {}, {} segments of {bytes} bytes, past the bound {}", self.cleanups, self.rows.len(), tiers.segments_most(bytes)));
        }
        // Every committed record is readable, once, and nothing else is.
        self.held.resize(blaze_int::idx(self.next_key), 0);
        self.held.fill(0);
        let mut held = 0;
        for key in self.rows.iter().flat_map(|it| it.keys.iter()) {
            let Some(seen) = self.held.get_mut(must_ok(usize::try_from(*key), "value fits usize")) else {
                return Err(format!("uncommitted record {key} after cleanup {}", self.cleanups));
            };
            if *seen != 0 {
                return Err(format!("record {key} is in two rows after cleanup {}", self.cleanups));
            }
            *seen = 1;
            held += 1;
        }
        if held != self.next_key {
            return Err(format!("after cleanup {}, the rows hold {held} records of the {} committed", self.cleanups, self.next_key));
        }
        if let Some(row) = self.rows.iter().find(|it| self.gone.contains(&it.id)) {
            return Err(format!("merged row {} is named again", row.id));
        }
        if self.merged > tiers.merged_most(self.written, self.commits) {
            return Err(format!(
                "{} bytes merged after {} committed in {} commits: past the amortisation's {}",
                self.merged,
                self.written,
                self.commits,
                tiers.merged_most(self.written, self.commits)
            ));
        }
        self.most_rows = self.most_rows.max(self.rows.len());
        Ok(())
    }
}

/// The policy simulation: `commands` commands of one namespace merging by `tiers`, each
/// committing 0 to 4 segments mid-command, then its cleanup: the merge `tiers` plans over the
/// rows, flipped with the command's last segment, unless a power cut takes the cleanup (one in
/// ten) or the merge's sync fails (one in ten: the store stops before the flip, so neither the
/// merge nor the commit lands). After every completed cleanup, [`TierWorld::oracles`].
fn tier_history(seed: u64, commands: u32, tiers: Tiers) -> Result<TierWorld, String> {
    let mut draw = Draw(seed);
    let mut world = TierWorld::default();
    for _ in 0..commands {
        for _ in 0..draw.below(5) {
            world.commit(&mut draw, tiers);
        }
        let mut merge = world.plan(tiers);
        if draw.below(10) < 2 {
            continue;
        }
        // As `Lent::clean_on`: a split merge (`more`) is followed by the next, in the same
        // cleanup, until the policy plans none (the real store also stops on its slice count
        // and budget; the policy alone must converge).
        let mut slices = 0u32;
        loop {
            if merge.out_len > tiers.segment_most() {
                return Err(format!("{CAUGHT_PAST_CAP}: a merge of {} rows planned at {} bytes, past the cap of {}", merge.rows.len(), merge.out_len, tiers.segment_most()));
            }
            world.apply(&merge.rows, tiers.segment_most())?;
            if !merge.more {
                break;
            }
            slices += 1;
            if slices > 64 {
                return Err(format!("after cleanup {}, the policy planned 64 merges and still had more", world.cleanups));
            }
            merge = world.plan(tiers);
        }
        let own = world.commit(&mut draw, tiers);
        world.oracles(tiers, own)?;
    }
    Ok(world)
}

/// What an oracle says when a segment past the cap was planned, copied or named: the control
/// (`TierPlant::PastCap`) is caught by it and nothing else.
const CAUGHT_PAST_CAP: &str = "past the segment cap";

impl TierWorld {
    /// The merge `tiers` plans over the rows.
    fn plan(&self, tiers: Tiers) -> super::core::TierMerge<Global> {
        let owner = Erased::new(Global);
        with alloc = owner.handle() {
            let mut view = cap::Vec::new();
            let rows = self.rows.iter().map(|it| TierRow { len: it.len, mergeable: true });
            must_ok(view.try_extend_from_iter(rows), "allocate tier rows");
            tiers.merge(&view, Global)
        }
    }
}

/// THE INVARIANT, as numbers: up to 500 commands, segments of 1 KiB to 16 GiB, cuts and failed
/// syncs: after every completed cleanup no tier over `K` but the flip's own segment, the
/// namespace within `segments_most` of its bytes, every committed record in one row, no row
/// merged twice, the merged bytes within `16 W + 5/4 B C`.
#[test]
fn the_tier_invariant_holds_after_every_cleanup() {
    blaze_sim::check(SimConfig::DEFAULT, |tape| {
        let seed = tape.next_u64("history seed");
        let commands = tape.int_in(1..=500u32, "commands");
        let got = tier_history(seed, commands, Tiers::STORE);
        assert!(got.is_ok(), "seed {seed}, {commands} commands: {:?}", got.err());
    });
}

/// Five hundred commands a seed, the store's geometry: prints the most segments named and the
/// bytes merged per byte committed (the amortisation's ratio, its bound 16 and `5/4 B` a commit).
#[test]
fn five_hundred_commands_keep_the_tier_bound() {
    for seed in 0..16 {
        let world = tier_history(seed, 500, Tiers::STORE).unwrap_or_else(|why| panic!("seed {seed}: {why}"));
        assert!(world.merges > 0, "seed {seed}: no merge ran: the history did not cover one");
        println!(
            "tiers: seed {seed}: {} cleanups, {} merges, at most {} segments named, {:.2} bytes merged a byte committed",
            world.cleanups,
            world.merges,
            world.most_rows,
            crate::metric_count(world.merged) / crate::metric_count(world.written.max(1))
        );
    }
}

/// Control 1: the refusal D159 removes (a merge thrown away once its second segment passes
/// `SLICE_BYTES`) breaks the invariant, and the oracle says so.
#[test]
fn the_tier_oracle_catches_a_merge_refused_past_the_slice() {
    let planted = Tiers::planted(TIER_FLOOR_BYTES, TierPlant::RefusedPastSlice);
    let mut caught = None;
    for seed in 0..64 {
        let honest = tier_history(seed, 500, Tiers::STORE);
        assert!(honest.is_ok(), "seed {seed} without the plant: {:?}", honest.err());
        if caught.is_none() {
            caught = tier_history(seed, 500, planted).err();
        }
    }
    assert!(caught.is_some(), "no seed of 64 caught a merge refused past SLICE_BYTES");
}

/// THE CAP as numbers, with the cap a parameter: a 64 KiB cap over a 1 KiB floor (two open
/// tiers), and the store's 4 GiB. After every cleanup no row is past the cap, no planned
/// merge's estimate is, the open tiers hold at most `K`, and the bound counts the closed rows.
#[test]
fn no_merge_is_planned_past_the_segment_cap() {
    for tiers in [Tiers::capped(1 << 10, 64 << 10, TierPlant::None), Tiers::STORE] {
        blaze_sim::check(SimConfig::DEFAULT, |tape| {
            let seed = tape.next_u64("history seed");
            let commands = tape.int_in(1..=500u32, "commands");
            let got = tier_history(seed, commands, tiers);
            assert!(got.is_ok(), "cap {}, seed {seed}, {commands} commands: {:?}", tiers.segment_most(), got.err());
        });
    }
}

/// The cold tempo check's store, as numbers: 88 commit rows of 256 MiB behind one cleanup (a
/// lent commit each 256 MiB, 22 GiB in all). The merge before 2026-11-20 planned all 88 as one
/// 22 GiB segment; now each merge is under 4 GiB and the cleanup ends with every row named
/// readable by the open's check.
#[test]
fn a_cold_build_of_large_commits_merges_under_the_cap() {
    let tiers = Tiers::STORE;
    let rows = [TierRow { len: 256 << 20, mergeable: true }; 88];
    let planted = Tiers::capped(TIER_FLOOR_BYTES, SEGMENT_MOST, TierPlant::PastCap).merge(&rows, Global);
    assert!(planted.out_len > SEGMENT_MOST, "the planted policy of before plans one {} byte merge", planted.out_len);
    let mut world = TierWorld::default();
    for _ in 0..88 {
        world.rows.push(ModelRow { id: world.next_id, len: 256 << 20, dead: 0, keys: vec![world.next_key] });
        world.next_id += 1;
        world.next_key += 1;
    }
    let mut merges = 0;
    loop {
        let merge = world.plan(tiers);
        if merge.rows.is_empty() {
            break;
        }
        assert!(merge.out_len <= SEGMENT_MOST, "merge {merges} planned at {} bytes", merge.out_len);
        world.apply(&merge.rows, SEGMENT_MOST).unwrap_or_else(|why| panic!("{why}"));
        merges += 1;
        assert!(merges < 32, "the policy does not converge");
    }
    for row in &world.rows {
        assert!(row.len <= SEGMENT_MOST, "row {} of {} bytes", row.id, row.len);
    }
    assert!(world.rows.len() <= tiers.segments_most(88 * (256 << 20)), "{} rows past the bound", world.rows.len());
    println!("tiers: 88 rows of 256 MiB: {merges} merges, {} rows named after", world.rows.len());
}

/// Control: the policy blind to the cap (`TierPlant::PastCap`, the one before 2026-11-20) is
/// caught past the cap, by the cap's oracle, on some seed of a 64 KiB cap.
#[test]
fn the_cap_oracle_catches_a_policy_blind_to_the_cap() {
    let planted = Tiers::capped(1 << 10, 64 << 10, TierPlant::PastCap);
    let mut caught = None;
    for seed in 0..64 {
        if let Err(why) = tier_history(seed, 500, planted) {
            assert!(why.starts_with(CAUGHT_PAST_CAP), "seed {seed}: caught by another oracle: {why}");
            caught = Some(why);
            break;
        }
    }
    assert!(caught.is_some(), "no seed of 64 caught a merge past a 64 KiB cap");
}

/// The real store's tiers in the simulation: from 1 KiB, so its KiB segments span five tiers.
const TEST_TIERS: Tiers = Tiers::planted(1 << 10, TierPlant::None);

/// The simulation's merge buffer: 2 KiB, chunks of 1 KiB, so a merge of KiB segments (records
/// of up to 700 bytes, some across two chunks) takes tens of chunks, and most merges are
/// larger than the buffer (what the whole-`Batch` control needs to be caught).
const TEST_MERGE_BUFFER: u64 = 2 << 10;

const _: () = assert!(TEST_MERGE_BUFFER < MERGE_BUFFER);

/// The simulation's index chunk: four entries, so a merge of more than four records writes its
/// index in several chunks (what the whole-index control needs to be caught).
const TEST_INDEX_CHUNK: u64 = 4 * ENTRY_BYTES;

const _: () = assert!(TEST_INDEX_CHUNK < INDEX_CHUNK);

/// One process of a tiered history: its store merging by [`TEST_TIERS`], streaming through
/// [`TEST_MERGE_BUFFER`] and [`TEST_INDEX_CHUNK`], opened whole.
/// `sweep`: the store keeps what its roots reach (`Liveness::Reached`, sweep mode), not
/// everything.
fn tiered_actor<'f>(n: u64, boot: u64, durable: bool, plant: Plant, sweep: bool, root: &'f Frame) -> Actor<'f> {
    tiered_actor_in(TEST_TIERS, n, boot, durable, plant, sweep, root)
}

/// [`tiered_actor`] merging by `tiers` (its segment cap among them).
fn tiered_actor_in<'f>(tiers: Tiers, n: u64, boot: u64, durable: bool, plant: Plant, sweep: bool, root: &'f Frame) -> Actor<'f> {
    let mut config = cfg(n, boot, durable, root);
    if sweep {
        config.liveness = super::Liveness::Reached;
    }
    let tags = config.tags;
    let mut store = Plain::tiered(config, root, plant, tiers, TEST_MERGE_BUFFER, TEST_INDEX_CHUNK);
    let mut effects = Vec::new_in(Global);
    store.open_whole(&mut effects);
    Actor { tags, store, effects, inject: None, armed: false, fired: false, kinds: BTreeMap::new(), meter: Meter::default() }
}

/// `count` fresh keys of the local namespace ([`space`] of a multiple of three).
fn local_keys(next: &mut u32, count: u32) -> Vec<u32> {
    (0..count)
        .map(|_| {
            let n = *next;
            *next += 3;
            n
        })
        .collect()
}

/// `count` fresh keys: of the local namespace alone, or `spread` over the three a writer
/// writes ([`space`] of each in turn), so several namespaces fall behind at once.
fn fresh_keys(next: &mut u32, count: u32, spread: bool) -> Vec<u32> {
    if !spread {
        return local_keys(next, count);
    }
    let keys = (*next..*next + count).collect();
    *next += count;
    keys
}

/// How a process's run ended.
enum Ran {
    Settled,
    /// The power cut.
    Cut,
    /// An injected failure stopped it.
    Broke,
}

fn tier_ran(sim: &mut Sim, a: &mut Actor<'_>, budget: &mut Option<u32>) -> Result<Ran, String> {
    if !run(sim, core::slice::from_mut(a), budget) {
        return Ok(Ran::Cut);
    }
    match a.store.broken() {
        None => Ok(Ran::Settled),
        Some(why) if injected(why) => Ok(Ran::Broke),
        // The cap's typed refusals, by variant: a copy or commit past it before a byte was
        // written, or a manifest row the open refuses.
        Some(StoreError::Shape { namespace, why: RowRefused::TooLong { len, most } }) => Err(format!("{CAUGHT_PAST_CAP}: namespace {:x}: a segment of {len} bytes refused before its write, past {most}", namespace.0)),
        Some(StoreError::Row { generation, segment, why: RowRefused::TooLong { len, most }, .. }) => Err(format!("{CAUGHT_PAST_CAP}: generation {generation}'s row of segment {segment:016x} is {len} bytes, past {most}")),
        Some(why) => Err(format!("a writer broke on its own: {why}")),
    }
}

/// THE CAP's oracle on the real store, after every commit: every row the store names is one
/// its next open reads (`format::Row::new` against the manifest's generation and the cap).
fn cap_oracle(store: &Plain<&Frame>, generation: u64) -> Result<(), String> {
    let most = store.tiers().segment_most();
    for seg in store.named_rows() {
        if let Err(why) = format::Row::new(format::RowFields::of(seg), generation, most) {
            return Err(format!("{CAUGHT_PAST_CAP}: generation {generation} names segment {:016x}, a row its open refuses: {why:?}", seg.id));
        }
    }
    Ok(())
}

/// What a tiered history did.
#[derive(Default)]
struct TierLog {
    gone: BTreeSet<u64>,
    written: u64,
    commits: u64,
    merged: u64,
    cleanups: u32,
    merges: u32,
    most_named: usize,
    /// Copies the merge meter saw larger than the store's buffer (a whole-`Batch` copy of
    /// one would hold past it), and the most bytes it saw in flight at once.
    over_buffer: u32,
    alive_most: u64,
    /// Copies whose index the meter saw larger than one index chunk (a whole index held would
    /// be past it), and the most bytes of index it saw in flight at once.
    over_index: u32,
    index_alive_most: u64,
    /// Sweeps (sweep mode's slices of a sparse run, not tiered merges): their bytes are not
    /// the merge's, so not in `merged`.
    sweeps: u32,
    /// Slices past a cleanup's first (`Plain::cleanup_goes_on`), and cleanups that stopped on
    /// their work budget with a namespace still behind (the remainder allowed).
    extra_slices: u32,
    left_over: u32,
}

/// The commit of `keys` landed: in the ledger, and its segments' bytes in the log.
fn tier_landed(ledger: &mut Ledger, log: &mut TierLog, store: &Plain<&Frame>, keys: &[u32], committed: &Committed<&Frame>) -> Result<(), String> {
    ledger.land(keys, committed)?;
    let mut rows = Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: Global, capacity: Some(store.named_rows().len()) });
    rows.extend(store.named_rows().iter().map(|row| (row.id, row)));
    for id in committed.segments.iter() {
        let row = rows.get(id).ok_or_else(|| format!("committed segment {id:016x} is not named"))?;
        log.written += row.file_len();
        log.commits += 1;
    }
    cap_oracle(store, store.generation())
}

/// A sweep-mode history's roots and litter: one index a commit of the ledger's keys it put,
/// all named by the one root `kept` (re-set each commit, so its old record is dead too), and
/// LITTER beside them, records no root names, more bytes than the commit's live ones: so every
/// segment past its youth is under half live, and a sparse row is always there to sweep.
#[derive(Default)]
struct Sweeping {
    indexes: Vec<Key>,
    litter: u32,
}

/// Where litter's numbers start: past every key a history puts in the ledger.
const LITTER_FROM: u32 = 1 << 28;

/// `keys` put in `a` and noted in the ledger as maybe; in sweep mode (`sweeping`), with three
/// litter records a key and two more, an index of `keys` and the root `kept` naming every index
/// so far.
fn tier_put(a: &mut Actor<'_>, ledger: &mut Ledger, keys: &[u32], sweeping: Option<&mut Sweeping>) -> Result<(), String> {
    for &n in keys {
        a.store.put(key(n), space(n), TAG, &value(n)).map_err(|why| super::oracle_text("a put", why))?;
        ledger.maybe.insert(n, space(n));
    }
    let Some(sweeping) = sweeping else { return Ok(()) };
    if keys.is_empty() {
        return Ok(());
    }
    for _ in 0..3 * keys.len() + 2 {
        let n = LITTER_FROM + sweeping.litter;
        sweeping.litter += 1;
        a.store.put(key(n), Namespace::LOCAL, TAG, &value(n)).map_err(|why| super::oracle_text("a litter put", why))?;
    }
    let named: Vec<Key> = keys.iter().map(|&n| key(n)).collect();
    let index = a.store.index(&named).map_err(|it| it.to_string())?;
    sweeping.indexes.push(index);
    a.store.root_through("kept", &sweeping.indexes, format::NEVER).map_err(|it| it.to_string())?;
    Ok(())
}

/// `mids`' commits (each that many fresh records, [`fresh_keys`]) in `a`: how the run ended.
fn tier_commits(sim: &mut Sim, a: &mut Actor<'_>, ledger: &mut Ledger, log: &mut TierLog, next: &mut u32, mids: &[u32], spread: bool, mut sweeping: Option<&mut Sweeping>, budget: &mut Option<u32>) -> Result<Ran, String> {
    for &count in mids {
        let keys = fresh_keys(next, count, spread);
        tier_put(a, ledger, &keys, sweeping.as_deref_mut())?;
        a.store.commit(&[], sim.wall_ns(), &mut a.effects).map_err(|it| it.to_string())?;
        let ran = tier_ran(sim, a, budget)?;
        if let Some(Ok(committed)) = a.store.take_committed() {
            tier_landed(ledger, log, &a.store, &keys, &committed)?;
        }
        if !matches!(ran, Ran::Settled) {
            return Ok(ran);
        }
    }
    Ok(Ran::Settled)
}

/// The oracles after a completed cleanup of one slice: [`tier_slice_oracles`], then
/// [`tier_invariant`] with no remainder allowed.
fn tier_oracles(store: &Plain<&Frame>, before: &[format::Segment], committed: &Committed<&Frame>, ledger: &mut Ledger, log: &mut TierLog) -> Result<(), String> {
    log.cleanups += 1;
    tier_slice_oracles(store, before, committed, true, ledger, log)?;
    let own: BTreeSet<u64> = committed.segments.iter().copied().collect();
    tier_invariant(store, &own, false, log)
}

/// The oracles after one slice's flip landed: `before`, the rows it was planned over;
/// `committed`, the flip's commit; `merged`, the slice was a tiered merge (else a sweep, whose
/// bytes the amortisation does not bound). The merged records re-land in the copy (the ledger
/// follows them), and read back equal; no row merged twice or named again once merged; one
/// copy a slice.
fn tier_slice_oracles(store: &Plain<&Frame>, before: &[format::Segment], committed: &Committed<&Frame>, merged: bool, ledger: &mut Ledger, log: &mut TierLog) -> Result<(), String> {
    let after = store.named_rows();
    let own: BTreeSet<u64> = committed.segments.iter().copied().collect();
    let named_before: BTreeSet<u64> = before.iter().map(|it| it.id).collect();
    let named_after: BTreeSet<u64> = after.iter().map(|it| it.id).collect();
    let candidates: BTreeSet<u64> = named_before.difference(&named_after).copied().collect();
    let made: Vec<u64> = named_after.iter().copied().filter(|id| !named_before.contains(id) && !own.contains(id)).collect();
    if !candidates.is_empty() {
        if let Some(id) = candidates.iter().find(|id| log.gone.contains(id)) {
            return Err(format!("segment {id:016x} merged twice"));
        }
        let &[copy] = made.as_slice() else {
            return Err(format!("a merge of {candidates:x?} named {made:x?}: one copy"));
        };
        for (n, landed) in ledger.committed.iter_mut().filter(|(_, it)| candidates.contains(&it.segment)) {
            landed.segment = copy;
            match store.get(&key(*n)) {
                Some(got) if got.bytes == value(*n) && got.tag == TAG => {}
                other => return Err(format!("merged record {n} reads {other:?} after cleanup {}", log.cleanups)),
            }
        }
        if merged {
            log.merged += before.iter().filter(|it| candidates.contains(&it.id)).map(|it| it.file_len()).sum::<u64>();
            log.merges += 1;
        } else {
            log.sweeps += 1;
        }
        log.gone.extend(candidates.iter().copied());
    }
    if let Some(id) = named_after.iter().find(|id| log.gone.contains(id)) {
        return Err(format!("merged segment {id:016x} is named again"));
    }
    Ok(())
}

/// After a whole cleanup (every slice of it landed): THE INVARIANT in every namespace a writer
/// writes (no tier over `K`, the cleanup's own commit's segments, `own`, apart), each within
/// its bound; the merged bytes within the amortisation's. `remainder`: the cleanup stopped on
/// its work budget (`Plain::cleanup_goes_on`) with a slice still to run, so a namespace may
/// still be over: that remainder, and only it, is allowed (the next command's), and a cleanup
/// that stopped for any other reason must have left every namespace within.
fn tier_invariant(store: &Plain<&Frame>, own: &BTreeSet<u64>, remainder: bool, log: &mut TierLog) -> Result<(), String> {
    let tiers = store.tiers();
    let after = store.named_rows();
    let mut behind = 0u32;
    for namespace in writes() {
        let mut count = [0usize; 64];
        let (mut bytes, mut named) = (0u64, 0usize);
        for row in after.iter().filter(|it| it.namespace == namespace) {
            bytes += row.file_len();
            named += 1;
            if row.local && !row.published && !own.contains(&row.id) && !tiers.closed(row.file_len()) {
                count[tiers.tier(row.file_len())] += 1;
            }
        }
        let over = (0..64).find(|&t| count[t] > tiers.most());
        if over.is_some() || named > tiers.segments_most(bytes) {
            if !remainder {
                return Err(format!(
                    "after cleanup {}, namespace {:x}: tier {over:?} past K = {}, or {named} segments of {bytes} bytes past the bound {}: {count:?}",
                    log.cleanups,
                    namespace.0,
                    tiers.most(),
                    tiers.segments_most(bytes)
                ));
            }
            behind += 1;
        }
        if namespace == Namespace::LOCAL {
            log.most_named = log.most_named.max(named);
        }
    }
    if behind > 0 {
        log.left_over += 1;
    }
    if log.merged > tiers.merged_most(log.written, log.commits) {
        return Err(format!("{} bytes merged after {} committed in {} commits: past the amortisation's bound", log.merged, log.written, log.commits));
    }
    Ok(())
}

/// One slice folded in `a` (written with no lock) under the merge meter: THE MERGE'S MEMORY
/// BOUND, checked whether the run settled, was cut or broke.
fn tier_fold(sim: &mut Sim, a: &mut Actor<'_>, log: &mut TierLog, budget: &mut Option<u32>) -> Result<Ran, String> {
    a.meter = Meter { on: true, ..Meter::default() };
    // A slice's inputs are rows this generation names: at most this many cursors.
    let inputs = a.store.named_rows().len();
    a.store.take_merge_held_most();
    a.store.fold_slice(&mut a.effects).map_err(|it| it.to_string())?;
    let ran = tier_ran(sim, a, budget)?;
    let meter = core::mem::take(&mut a.meter);
    let held = a.store.take_merge_held_most();
    meter.within(a.store.merge_buffer(), a.store.index_chunk(), held, inputs)?;
    if meter.total > a.store.merge_buffer() {
        log.over_buffer += 1;
    }
    if meter.index_total > a.store.index_chunk() {
        log.over_index += 1;
    }
    log.alive_most = log.alive_most.max(meter.alive_most);
    log.index_alive_most = log.index_alive_most.max(meter.index_alive_most);
    Ok(ran)
}

/// A command's cleanup in `a`, as blaze-cli's `after_answer`: the slice folded, then the commit
/// of `keys` (one more record) whose flip names it; then, while the store's
/// `Plain::cleanup_goes_on` says so (as `Lent::clean_on`), one more slice folded and named by
/// a commit of nothing else. [`tier_slice_oracles`] after each slice's flip landed, and
/// [`tier_invariant`] once the cleanup is over, allowing a namespace still behind only when it
/// stopped on its work budget or count, or after a pruning slice; in sweep mode (`sweeping`)
/// a stop after a sweep allows none (the merge is planned first, and goes on after a sweep
/// that left a namespace over).
fn tier_cleanup(sim: &mut Sim, a: &mut Actor<'_>, ledger: &mut Ledger, log: &mut TierLog, next: &mut u32, spread: bool, mut sweeping: Option<&mut Sweeping>, budget: &mut Option<u32>) -> Result<Ran, String> {
    let sweep_mode = sweeping.is_some();
    if sweep_mode {
        // As a command's `after_answer`: the answer's commit (the loop's first, whose roots
        // name its records) lets the process's lease go, so the rows its lease kept from the
        // first slice are a later slice's to merge.
        a.store.release_lease();
    }
    let ran = tier_fold(sim, a, log, budget)?;
    if !matches!(ran, Ran::Settled) {
        return Ok(ran);
    }
    log.cleanups += 1;
    let mut keys = fresh_keys(next, 1, spread);
    let mut own: BTreeSet<u64> = BTreeSet::new();
    let mut slices = 0u32;
    let mut so_far: Option<Sliced> = None;
    loop {
        let before: Vec<format::Segment> = a.store.named_rows().to_vec();
        tier_put(a, ledger, &keys, sweeping.as_deref_mut())?;
        a.store.commit(&[], sim.wall_ns(), &mut a.effects).map_err(|it| it.to_string())?;
        let ran = tier_ran(sim, a, budget)?;
        let Some(Ok(committed)) = a.store.take_committed() else { return Ok(ran) };
        tier_landed(ledger, log, &a.store, &keys, &committed)?;
        keys.clear();
        let Some(last) = a.store.take_sliced() else { return Ok(ran) };
        if last.aborted {
            return Ok(ran);
        }
        tier_slice_oracles(&a.store, &before, &committed, last.merged, ledger, log)?;
        own.extend(committed.segments.iter().copied());
        if !matches!(ran, Ran::Settled) {
            return Ok(ran);
        }
        if slices > 0 && last.segments > 0 {
            // Only merges go on: a slice past the first follows a tiered merge, or is one (in
            // sweep mode, after a sweep that left a namespace over).
            if !so_far.is_some_and(|it| it.merged) && !(sweep_mode && last.merged) {
                return Err(format!("after cleanup {}: a slice ran past a cleanup's first after a pruning or sweeping slice, and was no merge", log.cleanups));
            }
            log.extra_slices += 1;
        }
        slices += u32::from(last.segments > 0);
        let total = so_far.map_or(last, |it| it.and(last));
        so_far = Some(total);
        if !a.store.cleanup_goes_on(&total, slices, &last) {
            // Stopped: on the budget or the count with a slice still to run, or after a
            // pruning slice, which ends a cleanup (the remainder allowed); or because the last
            // found nothing to do. In sweep mode a stop after a sweep leaves no remainder: THE
            // INVARIANT holds after it (the case `Plant::SweepBeforeMerge` breaks).
            let remainder = last.segments > 0 && (total.bytes_in >= a.store.cleanup_budget() || slices >= CLEANUP_SLICES_MOST || (!last.merged && !sweep_mode));
            tier_invariant(&a.store, &own, remainder, log)?;
            return Ok(ran);
        }
        let ran = tier_fold(sim, a, log, budget)?;
        if !matches!(ran, Ran::Settled) {
            return Ok(ran);
        }
    }
}

/// The tiered history on the real store: `commands` processes, one at a time, each opening the
/// store, committing 0 to 4 times mid-command (1 to 32 records each: segments of under 1 KiB
/// to tens of KiB, merged into hundreds), then its cleanup; effects failing one in
/// `fail_one_in` (a failed segment sync stops the store before its flip), and a power cut after
/// `cut` completions (durable only: a cut there loses nothing committed). The oracles after
/// every completed cleanup ([`tier_oracles`]), and at the end a reader's: every committed
/// record reads back. Each process's store carries `plant`; its records are local, or `spread`
/// over the three namespaces (so several fall behind at once, and a cleanup runs more than
/// one slice: [`tier_cleanup`]). `sweep`: in sweep mode (`Liveness::Reached`), every commit
/// rooting its records and leaving litter beside them ([`Sweeping`]).
fn tiered_history(seed: u64, commands: u32, cut: Option<u32>, fail_one_in: u32, durable: bool, plant: Plant, spread: bool, sweep: bool) -> Result<TierLog, String> {
    tiered_history_in(TEST_TIERS, seed, commands, cut, fail_one_in, durable, plant, spread, sweep)
}

/// [`tiered_history`] merging by `tiers`: its floor `B` and its segment cap parameters.
fn tiered_history_in(tiers: Tiers, seed: u64, commands: u32, cut: Option<u32>, fail_one_in: u32, durable: bool, plant: Plant, spread: bool, sweep: bool) -> Result<TierLog, String> {
    let mut sweeping = sweep.then(Sweeping::default);
    let root = test_root();
    let mut sim = Sim::new(seed, Faults { fail_one_in, ..Faults::default() });
    let mut draw = Draw(seed ^ 0x5EED);
    let mut ledger = Ledger { never: vec![1, 2], ..Ledger::default() };
    let mut log = TierLog::default();
    // Spread keys from 3 on, past the ledger's `never`.
    let mut next = if spread { 3 } else { 0 };
    let mut boot = 1;
    let mut budget = cut;
    let mut crashed = false;
    for command in 0..commands {
        let mids: Vec<u32> = (0..draw.below(5)).map(|_| 1 << draw.below(6)).collect();
        let mut a = tiered_actor_in(tiers, 10 + 2 * u64::from(command), boot, durable, plant, sweep, &root);
        let mut ran = tier_ran(&mut sim, &mut a, &mut budget)?;
        if matches!(ran, Ran::Settled) {
            ran = tier_commits(&mut sim, &mut a, &mut ledger, &mut log, &mut next, &mids, spread, sweeping.as_mut(), &mut budget)?;
        }
        if matches!(ran, Ran::Settled) {
            ran = tier_cleanup(&mut sim, &mut a, &mut ledger, &mut log, &mut next, spread, sweeping.as_mut(), &mut budget)?;
        }
        drop(a);
        if matches!(ran, Ran::Cut) {
            sim.crash();
            boot += 1;
            crashed = true;
            budget = None;
        }
    }
    // The history's faults end here: the reader opens and acknowledges what it found with no
    // injected failure (`reader` asserts none). What the history's failures left (an orphaned
    // temporary copy, a commit's unnamed segment) the reader's open reports and its
    // acknowledgement flips; the oracle then reads every committed record back.
    sim.heal();
    let r = reader(&mut sim, 5, boot, &root);
    oracle(&r.store, &ledger, crashed, durable)?;
    // And every row it opened on is one a store of this history's cap reads.
    for seg in r.store.named_rows() {
        if let Err(why) = format::Row::new(format::RowFields::of(seg), r.store.generation(), tiers.segment_most()) {
            return Err(format!("{CAUGHT_PAST_CAP}: the reader's generation names segment {:016x}: {why:?}", seg.id));
        }
    }
    Ok(log)
}

/// The cap in the simulation: a 64 KiB cap over a 1 KiB floor (two open tiers, closed rows
/// from 16 KiB), so a history of KiB commits reaches it within tens of commands. Power cuts,
/// failed effects, three namespaces: the cap's oracle after every commit (`cap_oracle`), the
/// open's own check after every crash (the next command opens through it), the reader's at
/// the end, and the invariant with closed rows outside the counts after every cleanup.
const CAPPED_TIERS: Tiers = Tiers::capped(1 << 10, 64 << 10, TierPlant::None);

// Let the test runner distribute the same 256 complete histories across processes.
fn history_shard(first: u64, exercise: fn(&Tape)) {
    blaze_sim::check(SimConfig::cases(32).first(first), exercise);
}

mod a_capped_store_never_names_a_segment_past_its_cap {
    use super::{capped_history_case, history_shard};

    #[test]
    fn seeds_000() { history_shard(0, capped_history_case); }
    #[test]
    fn seeds_032() { history_shard(32, capped_history_case); }
    #[test]
    fn seeds_064() { history_shard(64, capped_history_case); }
    #[test]
    fn seeds_096() { history_shard(96, capped_history_case); }
    #[test]
    fn seeds_128() { history_shard(128, capped_history_case); }
    #[test]
    fn seeds_160() { history_shard(160, capped_history_case); }
    #[test]
    fn seeds_192() { history_shard(192, capped_history_case); }
    #[test]
    fn seeds_224() { history_shard(224, capped_history_case); }
}

fn capped_history_case(tape: &Tape) {
    let seed = tape.next_u64("sim seed");
    let commands = tape.int_in(1..=80u32, "commands");
    let durable = tape.int_in(0..=1u32, "durable") == 1;
    let cut = if durable && tape.int_in(0..=1u32, "power cut") == 1 { Some(tape.int_in(0..=6000u32, "cut after")) } else { None };
    let fail = if tape.int_in(0..=3u32, "failing effects") == 0 { 40 } else { 0 };
    let spread = tape.int_in(0..=1u32, "spread over namespaces") == 1;
    let got = tiered_history_in(CAPPED_TIERS, seed, commands, cut, fail, durable, Plant::None, spread, false);
    assert!(got.is_ok(), "seed {seed}, {commands} commands, durable {durable}, cut {cut:?}, fail 1 in {fail}, spread {spread}: {:?}", got.err());
}

/// Long capped histories: merges split and rows close; prints how many.
#[test]
fn a_long_capped_history_splits_merges_and_closes_rows() {
    for seed in 0..4 {
        let log = tiered_history_in(CAPPED_TIERS, seed, 150, None, 0, true, Plant::None, false, false).unwrap_or_else(|why| panic!("seed {seed}: {why}"));
        assert!(log.merges > 0, "seed {seed}: no merge ran");
        println!("capped: seed {seed}: {} merges, {} slices past a cleanup's first, at most {} segments named", log.merges, log.extra_slices, log.most_named);
    }
}

/// Control: the real store with the policy blind to the cap (`TierPlant::PastCap`) under a
/// 64 KiB cap is caught with the typed refusal: `StoreError::Shape` with `RowRefused::TooLong`
/// from `copy_live`, before the copy is written (or, were that check gone, `StoreError::Row`
/// at the flip's encode). Nothing else catches it first.
#[test]
fn the_cap_oracle_catches_a_merge_past_the_cap() {
    let planted = Tiers::capped(1 << 10, 64 << 10, TierPlant::PastCap);
    let mut caught = None;
    for seed in 0..16 {
        if let Err(why) = tiered_history_in(planted, seed, 150, None, 0, true, Plant::None, false, false) {
            assert!(why.starts_with(CAUGHT_PAST_CAP), "seed {seed}: caught by another oracle: {why}");
            caught = Some(why);
            break;
        }
    }
    let why = must_some(caught, "no seed of 16 caught a merge past a 64 KiB cap");
    println!("capped, planted PastCap: caught: {why}");
}

/// The row type's one check: each condition refused with its values, the manifest's encode
/// refusing what its decode would, and the decode refusing the cold tempo check's row (a
/// 22 GiB segment, the first row, at byte 40) by segment, byte and lengths.
#[test]
fn a_row_no_commit_writes_is_refused_by_name() {
    let good = format::RowFields {
        digest: ContentId([7; 32]),
        len: HEADER_BYTES + 16 + ENTRY_BYTES + FOOTER_BYTES,
        index_at: HEADER_BYTES + 16,
        count: 1,
        flags: 1,
        namespace: Namespace::LOCAL,
        generation: 3,
        boot: 1,
        touched: 3,
    };
    assert!(format::Row::new(good, 3, SEGMENT_MOST).is_ok());
    let at_cap = |len| format::RowFields { len, index_at: len - ENTRY_BYTES - FOOTER_BYTES, ..good };
    assert_eq!(format::Row::new(at_cap(64 << 10), 3, 64 << 10).map(|_| ()), Ok(()));
    let cases = [
        (format::RowFields { len: (22 << 30) + 16 + ENTRY_BYTES + FOOTER_BYTES, index_at: (22 << 30) + 16, ..good }, RowRefused::TooLong { len: (22 << 30) + 16 + ENTRY_BYTES + FOOTER_BYTES, most: SEGMENT_MOST }),
        (format::RowFields { index_at: HEADER_BYTES + 17, len: HEADER_BYTES + 17 + ENTRY_BYTES + FOOTER_BYTES, ..good }, RowRefused::Unaligned { index_at: HEADER_BYTES + 17, align: 16 }),
        (format::RowFields { len: good.len + 16, ..good }, RowRefused::NotItsEnd { index_at: good.index_at, count: 1, end: Some(good.len), len: good.len + 16 }),
        (format::RowFields { generation: 4, ..good }, RowRefused::NewerGeneration { row: 4, manifest: 3 }),
        (format::RowFields { touched: 9, ..good }, RowRefused::NewerTouch { row: 9, manifest: 3 }),
        (format::RowFields { flags: 8, ..good }, RowRefused::Flags { flags: 8 }),
    ];
    for (fields, why) in cases {
        assert_eq!(format::Row::new(fields, 3, SEGMENT_MOST).map(|_| ()), Err(why), "{fields:?}");
    }
    // The manifest of generation 403 naming the 22 GiB copy first: refused at encode, so never
    // written; and the bytes the old encode wrote are refused at decode, naming the segment.
    let copy = must_ok(format::Row::new(format::RowFields { len: 64 << 10, index_at: (64 << 10) - ENTRY_BYTES - FOOTER_BYTES, generation: 1, touched: 1, ..good }, 403, 64 << 10), "a row under a 64 KiB cap").segment();
    let mut manifest = format::Manifest::default();
    manifest.generation = 403;
    manifest.push_segment(copy);
    let bytes = must_ok(manifest.encode(64 << 10), "under its cap");
    let segment = copy.id;
    let refused = StoreError::Row { generation: 403, segment, at: 40, why: RowRefused::TooLong { len: 64 << 10, most: 32 << 10 } };
    assert_eq!(manifest.encode(32 << 10), Err(refused.clone()));
    assert_eq!(format::Manifest::decode(&bytes, 32 << 10), Err(refused));
    assert_eq!(format::Manifest::decode(&bytes, 64 << 10).map(|it| it.segments.len()), Ok(1));
}

// THE INVARIANT on the real store, through power cuts and failed effects.
mod tiered_cleanup_keeps_the_invariant_through_cuts_and_failures {
    use super::{tiered_history_case, history_shard};

    #[test]
    fn seeds_000() { history_shard(0, tiered_history_case); }
    #[test]
    fn seeds_032() { history_shard(32, tiered_history_case); }
    #[test]
    fn seeds_064() { history_shard(64, tiered_history_case); }
    #[test]
    fn seeds_096() { history_shard(96, tiered_history_case); }
    #[test]
    fn seeds_128() { history_shard(128, tiered_history_case); }
    #[test]
    fn seeds_160() { history_shard(160, tiered_history_case); }
    #[test]
    fn seeds_192() { history_shard(192, tiered_history_case); }
    #[test]
    fn seeds_224() { history_shard(224, tiered_history_case); }
}

fn tiered_history_case(tape: &Tape) {
    let seed = tape.next_u64("sim seed");
    let commands = tape.int_in(1..=40u32, "commands");
    let durable = tape.int_in(0..=1u32, "durable") == 1;
    let cut = if durable && tape.int_in(0..=1u32, "power cut") == 1 { Some(tape.int_in(0..=4000u32, "cut after")) } else { None };
    let fail = if tape.int_in(0..=3u32, "failing effects") == 0 { 40 } else { 0 };
    let spread = tape.int_in(0..=1u32, "spread over namespaces") == 1;
    let got = tiered_history(seed, commands, cut, fail, durable, Plant::None, spread, false);
    assert!(got.is_ok(), "seed {seed}, {commands} commands, durable {durable}, cut {cut:?}, fail 1 in {fail}, spread {spread}: {:?}", got.err());
}

/// A local and a multi-namespace tiered history on the real store. Each crosses the
/// merge buffer and index chunk thresholds and exercises recovery after a cut.
#[test]
fn a_long_tiered_history_keeps_the_invariant() {
    let mut extra = 0;
    for seed in [0, 4] {
        let spread = seed >= 4;
        let log = tiered_history(seed, 72, Some(1500), 0, true, Plant::None, spread, false).unwrap_or_else(|why| panic!("seed {seed}: {why}"));
        assert!(log.merges > 0, "seed {seed}: no merge ran: the history did not cover one");
        // The meter's pass counts only if it saw copies past the buffer (rule 61).
        assert!(log.over_buffer > 0, "seed {seed}: no copy was larger than the merge buffer: the meter checked nothing it could catch");
        assert!(log.over_index > 0, "seed {seed}: no copy's index was larger than one index chunk: the meter checked nothing it could catch");
        extra += log.extra_slices;
        println!(
            "tiers on the store: seed {seed}, spread {spread}: {} cleanups checked, {} merges, at most {} local segments named, {:.2} bytes merged a byte committed; {} copies past the {TEST_MERGE_BUFFER}-byte buffer, at most {} bytes of records in flight; {} indexes past the {TEST_INDEX_CHUNK}-byte chunk, at most {} bytes of index in flight; {} slices past a cleanup's first, {} cleanups left a remainder",
            log.cleanups,
            log.merges,
            log.most_named,
            crate::metric_count(log.merged) / crate::metric_count(log.written.max(1)),
            log.over_buffer,
            log.alive_most,
            log.over_index,
            log.index_alive_most,
            log.extra_slices,
            log.left_over
        );
    }
    // The multi-namespace cleanup's pass counts only if one ran past its first slice.
    assert!(extra > 0, "no cleanup of the spread histories ran a second slice: the loop was not covered");
}

/// Control 3: the old copy, every record of a merge in one write held whole (the planted
/// `Plant::MergeWholeBatch`), is caught by the merge meter on a merge over the buffer.
#[test]
fn the_merge_meter_catches_a_whole_batch_copy() {
    let mut caught = None;
    for seed in 0..8 {
        if let Err(why) = tiered_history(seed, 60, None, 0, false, Plant::MergeWholeBatch, false, false) {
            assert!(why.contains("the merge meter"), "seed {seed}: the planted copy failed another oracle first: {why}");
            caught = Some(why);
            break;
        }
    }
    assert!(caught.is_some(), "no seed of 8 caught a merge copied whole");
}

/// Control 3b: the index held whole (the planted `Plant::MergeWholeIndex`: every entry built at
/// once and written as one chunk, as the copy did before its k-way merge) is caught by the
/// merge meter on a merge of more records than one index chunk holds.
#[test]
fn the_merge_meter_catches_a_whole_index() {
    let mut caught = None;
    for seed in 0..8 {
        if let Err(why) = tiered_history(seed, 60, None, 0, false, Plant::MergeWholeIndex, false, false) {
            assert!(why.contains("the merge meter") && why.contains("INDEX_CHUNK"), "seed {seed}: the planted index failed another oracle first: {why}");
            caught = Some(why);
            break;
        }
    }
    assert!(caught.is_some(), "no seed of 8 caught a merge's index held whole");
}

/// Control 4: a cleanup that stops after its first slice with budget left (the planted
/// `Plant::CleanupOneSlice`, one namespace a command as before) leaves another namespace over
/// its bound, which the invariant's oracle allows only on the budget: caught.
#[test]
fn the_tier_oracle_catches_a_cleanup_of_one_namespace() {
    let mut caught = None;
    for seed in 0..8 {
        if let Err(why) = tiered_history(seed, 150, None, 0, false, Plant::CleanupOneSlice, true, false) {
            assert!(why.contains("past K") || why.contains("past the bound"), "seed {seed}: the planted cleanup failed another oracle first: {why}");
            caught = Some(why);
            break;
        }
    }
    assert!(caught.is_some(), "no seed of 8 caught a cleanup of one namespace");
}

/// THE INVARIANT in sweep mode (`Liveness::Reached`): a history whose every segment holds more
/// litter than live bytes ([`Sweeping`]), so a sparse row is always there to sweep, still has
/// every namespace within its bound after every cleanup, the merge planned before the sweep.
/// Its pass counts only if both kinds of slice ran (rule 61).
#[test]
fn sweep_mode_with_a_sparse_row_always_keeps_the_invariant() {
    for seed in 0..4 {
        let log = tiered_history(seed, 150, None, 0, true, Plant::None, false, true).unwrap_or_else(|why| panic!("seed {seed}: {why}"));
        assert!(log.merges > 0, "seed {seed}: no tiered merge ran in sweep mode: the history did not cover one");
        assert!(log.sweeps > 0, "seed {seed}: no sweep ran: no sparse row was ever there, the history did not cover the case");
        println!("sweep mode: seed {seed}: {} cleanups checked, {} merges, {} sweeps, at most {} local segments named, {} slices past a cleanup's first", log.cleanups, log.merges, log.sweeps, log.most_named, log.extra_slices);
    }
}

/// Control 5: the sweep planned before the merge, and no slice after a sweep (the planted
/// `Plant::SweepBeforeMerge`, as `plan_reached` was), starves the merge while a sparse row is
/// always there: caught by the invariant's oracle after a cleanup that stopped after a sweep.
#[test]
fn the_tier_oracle_catches_a_sweep_that_starves_the_merge() {
    let mut caught = None;
    for seed in 0..8 {
        if let Err(why) = tiered_history(seed, 150, None, 0, true, Plant::SweepBeforeMerge, false, true) {
            assert!(why.contains("past K") || why.contains("past the bound"), "seed {seed}: the planted sweep failed another oracle first: {why}");
            caught = Some(why);
            break;
        }
    }
    assert!(caught.is_some(), "no seed of 8 caught a sweep that starves the merge");
}

/// One cleanup that merges `K + 1` one-record segments, its commit's completions taken one by
/// one; the power cut the moment the commit is told (what the flip asked after, the plant's
/// late sync of the merge, has not completed); then a reader of a new boot and the oracle,
/// the merged records landed in the copy.
fn merge_cut_as_told(seed: u64, plant: Plant) -> Result<(), String> {
    let root = test_root();
    let mut sim = Sim::new(seed, Faults::default());
    let mut ledger = Ledger::default();
    let mut log = TierLog::default();
    let mut next = 0u32;
    let mut a = tiered_actor(10, 1, true, plant, false, &root);
    settle(&mut sim, core::slice::from_mut(&mut a));
    let mids = [1u32; TIER_SEGMENTS_MOST + 1];
    assert!(matches!(tier_commits(&mut sim, &mut a, &mut ledger, &mut log, &mut next, &mids, false, None, &mut None)?, Ran::Settled));
    a.store.fold_slice(&mut a.effects).map_err(|it| it.to_string())?;
    settle(&mut sim, core::slice::from_mut(&mut a));
    assert!(a.store.slice_parked(), "K + 1 segments of tier 0 and no merge parked");
    let before: Vec<format::Segment> = a.store.named_rows().to_vec();
    let keys = local_keys(&mut next, 1);
    for &n in &keys {
        a.store.put(key(n), space(n), TAG, &value(n)).map_err(|why| super::oracle_text("a put", why))?;
        ledger.maybe.insert(n, space(n));
    }
    a.store.commit(&[], sim.wall_ns(), &mut a.effects).map_err(|it| it.to_string())?;
    let mut told = false;
    let mut done = Vec::new_in(Global);
    'run: for _ in 0..100_000 {
        sim.submit(&mut a.effects);
        assert!(sim.in_flight() > 0, "the commit settled without being told");
        sim.poll(&mut done, Deadline::after(sim.now(), Duration::from_secs(1)));
        let wall = sim.wall_ns();
        for completion in done.drain(..) {
            a.store.complete(completion, wall, &mut a.effects);
            if let Some(committed) = a.store.take_committed() {
                let committed = committed.map_err(|it| it.to_string())?;
                tier_landed(&mut ledger, &mut log, &a.store, &keys, &committed)?;
                tier_oracles(&a.store, &before, &committed, &mut ledger, &mut log)?;
                told = true;
                break 'run;
            }
        }
    }
    assert!(told, "the commit was never told");
    assert_eq!(log.merges, 1, "the cleanup's flip did not name the merge");
    drop(a);
    sim.crash();
    let r = reader(&mut sim, 1, 2, &root);
    oracle(&r.store, &ledger, true, true)
}

/// Control 2: a merged segment handed to the flip before its sync (`Synced` makes that a
/// planted path alone) is caught by the crash oracle: a power cut after the flip tears the
/// copy whose inputs the generation retired.
#[test]
fn the_crash_oracle_catches_a_merge_flipped_before_its_sync() {
    let mut caught = None;
    for seed in 0..32 {
        let honest = merge_cut_as_told(seed, Plant::None);
        assert!(honest.is_ok(), "seed {seed} without the plant: {honest:?}");
        if caught.is_some() {
            continue;
        }
        caught = match std::panic::catch_unwind(move || merge_cut_as_told(seed, Plant::MergeFlipsBeforeSync)) {
            Ok(Ok(())) => None,
            Ok(Err(why)) => Some(why),
            Err(panic) => Some(panic.downcast_ref::<String>().cloned().unwrap_or_else(|| "a panic".into())),
        };
    }
    assert!(caught.is_some(), "no seed of 32 caught a merge flipped before its sync");
}

/// The interpolation search over ranged reads finds every key of a sorted run and no other, in
/// a bounded number of reads.
#[test]
fn a_ranged_index_probe_finds_every_key_in_few_reads() {
    let run = run_of(20_000);
    let count = must_ok(u32::try_from(run.len() / ENTRY), "value fits u32");
    let segment = SegmentId(ContentId([9; 32]));
    let mut most = 0;
    for n in (0..20_000u32).step_by(97).chain([20_001, 30_000]) {
        let mut reads = 0;
        let found = must_ok(format::find_ranged(segment, count, &key(n).0, |at, out| {
            reads += 1;
            let start = must_ok(usize::try_from(at), "read offset fits usize");
            out.copy_from_slice(&run[start..start + out.len()]);
            Ok(())
        }), "look up key in segment");
        assert_eq!(found.map(|it| (it.1.key, it.1.tag)), (n < 20_000).then_some((key(n).0, TAG)), "key {n}");
        most = most.max(reads);
    }
    assert!(most <= 3, "a probe took {most} ranged reads of a 20,000-entry run");
}

/// A large sorted index keeps each content lookup to a small, bounded number of row probes.
#[test]
fn a_hundred_thousand_row_gets_use_a_small_probe_bound() {
    const ROWS: u32 = 100_000;
    let run = run_of(ROWS);
    let count = blaze_int::idx(ROWS);
    let prefix_at = |i: usize| blaze_format::rows::prefix(&run[i * ENTRY..i * ENTRY + 8]);
    // Exact-division control from 75ce877461: five guesses, a 16-row fence, then bisection.
    // The key's known rank gives the result of each comparison without another lookup.
    let exact_probes = |target: usize| {
        let want = prefix_at(target);
        let (mut lo, mut hi) = (0, count);
        let (mut least, mut most) = (0, u64::MAX);
        let (mut guesses, mut probes, mut moved_lo) = (0, 0u32, false);
        loop {
            let at = if guesses < 5 && most > least {
                guesses += 1;
                let span = u128::from(most - least) + 1;
                lo + must_ok(usize::try_from((u128::from(want - least) * blaze_int::Cast::<usize, u128>::widen(hi - lo)) / span), "value fits usize")
            } else if guesses == 5 && hi - lo > 32 {
                guesses += 1;
                if moved_lo { lo + 16 } else { hi - 1 - 16 }
            } else {
                lo + (hi - lo) / 2
            };
            probes += 1;
            match at.cmp(&target) {
                core::cmp::Ordering::Equal => break probes,
                core::cmp::Ordering::Less => {
                    lo = at + 1;
                    least = prefix_at(at);
                    moved_lo = true;
                }
                core::cmp::Ordering::Greater => {
                    hi = at;
                    most = prefix_at(at);
                    moved_lo = false;
                }
            }
        }
    };
    let (mut most, mut exact_most, mut total) = (0, 0, 0);
    for n in 0..ROWS {
        let key = key(n).0;
        let mut probes = 0u32;
        let at = must_some(format::find_by(count, &key, |at| {
            probes += 1;
            &run[at * ENTRY..at * ENTRY + 32]
        }), "a stored key was not found");
        assert_eq!(format::key_at(&run, at), key);
        most = most.max(probes);
        exact_most = exact_most.max(exact_probes(at));
        total += probes;
    }
    assert!(most <= exact_most, "a lookup took {most} row probes, exact interpolation took at most {exact_most}");
    assert!(total <= 6 * ROWS, "{total} row probes for {ROWS} lookups");
}

/// A test's builder: its "signature" is a keyed hash of the statement's body under a secret only
/// it knows, standing in for the remote lane's real signature; its public key is a hash of the
/// secret. As a [`Verifier`] it trusts its own statements and no one else's.
struct Builder {
    secret: &'static str,
}

impl Builder {
    fn public(&self) -> [u8; 32] {
        ContentId::of("plain store test signer", self.secret.as_bytes()).0
    }

    fn sign(&self, body: &[u8; Statement::BODY]) -> [u8; 64] {
        let owner = Erased::new(Global);
        with alloc = owner.handle() {
            let mut bytes = must_ok(cap::Vec::try_from_slice(self.secret.as_bytes()), "copy signing secret");
            must_ok(bytes.try_extend_from_slice(body), "append statement");
            let mut out = [0u8; 64];
            out[..32].copy_from_slice(&ContentId::of("plain store test signature 0", &bytes).0);
            out[32..].copy_from_slice(&ContentId::of("plain store test signature 1", &bytes).0);
            out
        }
    }

    /// Its signed statement over the segment `bytes`, of `namespace`.
    fn statement(&self, namespace: Namespace, bytes: &[u8]) -> Statement {
        let described = must_ok(check_segment(bytes), "validate segment");
        let mut it = Statement {
            namespace,
            segment: SegmentId(described.digest),
            len: must_ok(SegmentLen::new(blaze_int::Cast::<usize, u64>::widen(bytes.len())), "valid segment length"),
            toolchain: ContentId([7; 32]),
            records: described.count,
            tier: Tier::Top,
            issued: 1,
            signer: self.public(),
            signature: [0; 64],
        };
        it.signature = self.sign(&it.body());
        it
    }
}

impl Verifier for Builder {
    fn verify(&self, statement: &Statement, segment: &SegmentRef) -> Result<(), Refused> {
        if statement.signer != self.public() {
            return Err(Refused::Untrusted { signer: statement.signer });
        }
        if statement.signature != self.sign(&statement.body()) {
            return Err(Refused::Signature { signer: statement.signer });
        }
        if statement.segment != segment.digest() {
            return Err(Refused::Segment { found: statement.segment, wanted: segment.digest() });
        }
        if statement.len != segment.segment_len() {
            return Err(Refused::Length { found: statement.len, wanted: segment.segment_len() });
        }
        Ok(())
    }
}

fn scratch(name: &str) -> std::path::PathBuf {
    let dir = std::env::temp_dir().join(format!("blaze-plain-{name}-{}", std::process::id()));
    if let Err(why) = std::fs::remove_dir_all(&dir) {
        if why.kind() != std::io::ErrorKind::NotFound {
            panic!("cannot clear {dir:?}: {why}");
        }
    }
    dir
}

/// A store over the simulation, through the driver, reading `reads`.
fn driven<'f>(n: u64, reads: &[Namespace], root: &'f Frame) -> Driven<Sim, &'f Frame> {
    let mut c = cfg(n, 1, false, root);
    c.reads = reads.to_vec_in(root);
    must_ok(Driven::with(Sim::new(n, Faults::default()), Path::new("/sim"), c, root), "open store")
}

/// The record under `k` through `d`'s get (mapping at a first probe) and got: its bytes and
/// namespace.
fn read(d: &mut Driven<Sim, &Frame>, k: &Key) -> Option<(Vec<u8>, Namespace)> {
    let found = must_ok(d.get(k), "a get with no failure")?;
    let got = d.got(found);
    Some((got.bytes.to_vec(), got.namespace))
}

fn refs(keys: core::ops::Range<u32>) -> Vec<RecordRef> {
    keys.map(|n| RecordRef { tag: TAG, key: key(n).0 }).collect()
}

/// A trusted builder's segment in the public namespace, its bytes as they lie, in a source; the
/// bytes are also [`seal_segment`]'s of the same records (the commit and the push's sealing are
/// one writer).
fn published(source: &LocalDir, builder: &Builder, root: &Frame) -> (Vec<u8>, ContentId) {
    let mut ci = driven(0, &reads(), root);
    for n in 0..8 {
        must_ok(ci.put(key(n), Namespace::PUBLIC, TAG, &value(n)), "put record");
    }
    let committed = must_ok(ci.commit_with(&[]), "commit records");
    assert_eq!(committed.segments.len(), 1);
    let (seg, bytes) = must_some(ci.core().segment(committed.segments[0]), "committed segment present");
    let bytes = must_some(bytes, "segment mapped").to_vec();
    let values: Vec<Vec<u8>> = (0..8).map(value).collect();
    let records: Vec<(RecordRef, &[u8])> = (0..8).map(|n| (RecordRef { tag: TAG, key: key(n).0 }, &values[blaze_int::idx(n)][..])).collect();
    let mut sealed = Vec::new_in(Global);
    must_ok(seal_segment(Namespace::PUBLIC, &records, &mut sealed), "seal segment");
    assert_eq!(sealed, bytes, "seal_segment and the commit wrote different bytes for the same records");
    must_ok(source.put(&bytes, &builder.statement(Namespace::PUBLIC, &bytes)), "put record");
    (bytes, seg.digest)
}

/// A pulled segment is the bytes a builder wrote, mapped as a local one, under its namespace
/// alone; a forged one (bytes changed under a real statement, or a statement nobody trusted
/// signed, or one whose namespace was changed) is refused before it is written; and a key is
/// never answered from a namespace the caller did not ask for.
#[test]
fn a_fetched_segment_is_verified_before_it_is_used() {
    let root = test_root();
    let builder = Builder { secret: "the trusted builder's secret" };
    let at = scratch("fetch");
    let mut source = LocalDir::new(&at);
    let (bytes, digest) = published(&source, &builder, &root);
    let keys = refs(0..8);

    let mut me = driven(1, &reads(), &root);
    assert_eq!(read(&mut me, &key(0)).map(|it| it.0.len()), None);
    let pulled = must_ok(me.fetch_missing(&mut source, &builder, Namespace::PUBLIC, &keys), "fetch missing records");
    assert_eq!(pulled.len(), 1);
    let mut expected = crate::lthash::LtHash::zero();
    expected.add(&digest.0);
    assert_eq!(me.core().segment_set_checksum(), expected.checksum());
    for n in 0..8 {
        assert_eq!(read(&mut me, &key(n)), Some((value(n), Namespace::PUBLIC)), "pulled record {n}");
        assert_eq!(me.core().get_in(&[Namespace::LOCAL, org()], &key(n)).map(|it| it.bytes.len()), None, "pulled record {n} answers for another namespace");
    }
    assert!(must_ok(me.fetch_missing(&mut source, &builder, Namespace::PUBLIC, &keys), "fetch missing records").is_empty(), "held records fetched again");

    // Forged: one payload byte changed, under the real name and statement.
    let mut forged = bytes.clone();
    forged[HEADER] ^= 1;
    let hex: String = digest.0.iter().map(|it| format!("{it:02x}")).collect();
    must_ok(std::fs::write(at.join(format!("{hex}.seg")), &forged), "write segment fixture");
    let mut other = driven(2, &[Namespace::LOCAL, Namespace::PUBLIC], &root);
    let why = must_err(other.fetch_missing(&mut source, &builder, Namespace::PUBLIC, &keys), "a forged segment is refused");
    assert!(matches!(why, StoreError::Layout { segment, .. } if segment == SegmentId(digest)), "{why}");
    assert_eq!(read(&mut other, &key(0)).map(|it| it.0.len()), None, "nothing of it was used");

    // A whole, consistent segment no trusted builder signed.
    must_ok(std::fs::write(at.join(format!("{hex}.seg")), &bytes), "segment mapped");
    let someone = Builder { secret: "someone else" };
    let why = must_err(other.fetch_missing(&mut source, &someone, Namespace::PUBLIC, &keys), "an unsigned segment is refused");
    assert_eq!(why, StoreError::Refused { segment: SegmentId(digest), why: Refused::Untrusted { signer: builder.public() } });

    // A namespace the store does not read is never asked of a source, nor answered from.
    let why = must_err(other.fetch_missing(&mut source, &builder, org(), &keys), "a namespace the store does not read");
    assert!(matches!(why, StoreError::Other { .. }), "{why}");
    let owner = Erased::new(&root);
    with alloc = owner.handle() {
        let mut found = must_ok(cap::Vec::<Option<Located>>::try_from_elem(None, keys.len()), "allocate lookup results");
        must_ok(source.find(Namespace::LOCAL, &keys, &mut found), "find local records");
        assert!(found.iter().all(Option::is_none), "a public segment answered for another namespace");
    }

    // A source that lies about the namespace: it answers a find of `LOCAL` with the public
    // segment, and (`rewrite`) changes the statement's namespace to match.
    struct Liar {
        inner: LocalDir,
        rewrite: bool,
    }
    impl Source for Liar {
        fn find(&mut self, _: Namespace, keys: &[RecordRef], found: &mut [Option<Located>]) -> Result<(), StoreError> {
            self.inner.find(Namespace::PUBLIC, keys, found)
        }
        fn fetch_into(&mut self, segment: &SegmentRef, range: core::ops::Range<u64>, out: &mut [u8]) -> Result<(), StoreError> {
            self.inner.fetch_into(segment, range, out)
        }
        fn statement(&mut self, segment: &SegmentRef) -> Result<Statement, StoreError> {
            let mut it = self.inner.statement(segment)?;
            if self.rewrite {
                it.namespace = Namespace::LOCAL;
            }
            Ok(it)
        }
    }
    let wanted = SegmentId(digest);
    // The statement names its namespace: refused before a byte is fetched.
    let mut liar = Liar { inner: LocalDir::new(&at), rewrite: false };
    let why = must_err(other.fetch_missing(&mut liar, &builder, Namespace::LOCAL, &keys), "a segment of another namespace than asked");
    assert_eq!(why, StoreError::Refused { segment: wanted, why: Refused::Namespace { found: Namespace::PUBLIC, wanted: Namespace::LOCAL } });
    // The signature covers the namespace: a statement changed to match is refused.
    let mut liar = Liar { inner: LocalDir::new(&at), rewrite: true };
    let why = must_err(other.fetch_missing(&mut liar, &builder, Namespace::LOCAL, &keys), "a statement changed after it was signed");
    assert_eq!(why, StoreError::Refused { segment: wanted, why: Refused::Signature { signer: builder.public() } });
    // With a verifier that trusts every statement (one that is wrong or compromised), the
    // namespace written in the segment's own bytes still refuses it.
    struct TrustsAll;
    impl Verifier for TrustsAll {
        fn verify(&self, _: &Statement, _: &SegmentRef) -> Result<(), Refused> {
            Ok(())
        }
    }
    let why = must_err(other.fetch_missing(&mut liar, &TrustsAll, Namespace::LOCAL, &keys), "a segment whose bytes say another namespace");
    assert_eq!(why, StoreError::Namespace { found: Namespace::PUBLIC, wanted: Namespace::LOCAL });
    assert_eq!(read(&mut other, &key(0)).map(|it| it.0.len()), None, "nothing of the lie was used");
    must_ok(std::fs::remove_dir_all(&at), "remove fetch fixture");
}

// ---- The exit tail, the endpoint-free lookup and sealed sharing (store-next.md) ----

/// This machine's path as the tests' stores know it ([`PlainConfig::machine`]).
const MACHINE: &[u8] = b"/Users/someone/checkout";

/// One history of the exit tail. Writer 0 commits and, in the rounds between, seals (the tail
/// of a command that answered) or runs a compaction slice; writer 1 commits every round; a
/// reader of boot 1 opens after the first round and holds what it mapped. The power cut after
/// `cut_after` completions when given, else a last process of boot 1 seals what is left (an
/// orderly exit, with the sealer's `plant`). Then always a power cut and a new boot, whose
/// reader is held to the oracle and to two more promises: a segment proved by its sealed row
/// is whole on the disk, and when the boot's last seal survived, the new boot's open checks no
/// segment in full (it reads no segment's bytes to prove it).
fn sealing(seed: u64, rounds: u32, per: u32, cut_after: Option<u32>, fail_one_in: u32, plant: Plant) -> Result<(), String> {
    // A run of its own, its stores in a frame of this run.
    let root = test_root();
    let mut sim = Sim::new(seed, Faults { fail_one_in, ..Faults::default() });
    let mut actors = vec![Actor::new(cfg(0, 1, false, &root), &root, plant), Actor::new(cfg(1, 1, false, &root), &root, Plant::None)];
    let mut budget = cut_after;
    let mut ledger = Ledger { never: vec![500_000, 1_500_000], ..Ledger::default() };
    let mut next = [0u32, 1_000_000];
    let mut pending: [Option<Vec<u32>>; 2] = [None, None];
    let mut early: Option<(Actor<'_>, Vec<u32>)> = None;
    let mut cut = false;
    for round in 0..=rounds {
        for (i, actor) in actors.iter_mut().enumerate() {
            if round == rounds || !actor.store.ready() || pending[i].is_some() {
                continue;
            }
            if i == 0 && round % 2 == 1 {
                let _asked = if round % 3 == 0 { actor.store.compact(&mut actor.effects) } else { actor.store.seal(&mut actor.effects) };
                continue;
            }
            let keys: Vec<u32> = (0..per).map(|k| next[i] + k).collect();
            next[i] += per;
            for &n in &keys {
                actor.store.put(key(n), space(n), TAG, &value(n)).map_err(|why| super::oracle_text("a put", why))?;
                ledger.maybe.insert(n, space(n));
            }
            actor.store.commit(&[],sim.wall_ns(), &mut actor.effects).map_err(|it| it.to_string())?;
            pending[i] = Some(keys);
        }
        let settled = run(&mut sim, &mut actors, &mut budget);
        for (i, actor) in actors.iter_mut().enumerate() {
            let _slice = actor.store.take_sliced();
            if let Some(Ok(committed)) = actor.store.take_committed() {
                let keys = must_some(pending[i].take(), "a commit was pending");
                ledger.land(&keys, &committed)?;
            }
        }
        if !settled {
            cut = true;
            break;
        }
        if let Some(why) = actors.iter().find_map(|it| it.store.broken()) {
            if !injected(why) {
                return Err(format!("a writer broke on its own: {why}"));
            }
        }
        if round == 0 && early.is_none() {
            let held: Vec<u32> = ledger.committed.keys().copied().collect();
            early = Some((reader_with(&mut sim, 5, 1, Plant::None, &root), held));
        }
    }
    drop(actors);
    // The generation the boot's last seal wrote, when it ran and completed.
    let mut sealed_at = None;
    if !cut {
        let mut last = reader_with(&mut sim, 6, 1, plant, &root);
        if last.store.seal(&mut last.effects) {
            settle(&mut sim, core::slice::from_mut(&mut last));
        }
        if last.store.broken().is_none() {
            sealed_at = Some(last.store.generation());
        }
    }
    // A reader of boot 1 keeps reading what it mapped, through seals and compaction.
    if let Some((r, held)) = &early {
        for &n in held {
            if r.store.get(&key(n)).map(|it| it.bytes.to_vec()) != Some(value(n)) {
                return Err(format!("record {n}, held by a reader of boot 1, no longer reads back under it"));
            }
        }
    }
    drop(early);
    sim.crash();
    let r = reader_with(&mut sim, 2, 2, Plant::None, &root);
    // 2026-11-20 (D182 lane): what a planted run reached, printed so a control that catches
    // nothing says which step its plant never got to (the seal flipped, its slot kept, a
    // segment trusted by it). Shown only when the control fails.
    if plant != Plant::None {
        println!(
            "sealing seed {seed}, {plant:?}: cut {cut}, last seal at {sealed_at:?}, next boot read generation {:?}, proved by seal {:x?}, sealed rows {:x?}, checked in full {:x?}, lost {:?}",
            r.store.report().whole,
            r.store.proved_by_seal(),
            r.store.sealed_segments(),
            r.store.fully_checked(),
            r.store.report().lost.iter().map(|it| (it.segment, it.why.as_str())).collect::<Vec<_>>(),
        );
    }
    oracle(&r.store, &ledger, true, false)?;
    for id in r.store.proved_by_seal() {
        let bytes = sim.contents(&must_some(FileName::new(&format!("plain/seg-{id:016x}")), "a name"));
        if let Err(why) = check_segment(&bytes) {
            return Err(format!("segment {id:016x} was proved by its sealed row and is not whole on the disk: {why}"));
        }
    }
    if let Some(at) = sealed_at {
        if r.store.report().whole.is_some_and(|whole| whole >= at) && !r.store.fully_checked().is_empty() {
            return Err(format!("the boot's last seal (generation {at}) survived, and the next boot checked {:x?} in full", r.store.fully_checked()));
        }
    }
    Ok(())
}

/// The invariant of the exit tail: interleaved writers, seals and compaction slices, effects
/// failing, a power cut anywhere (the seal's barriers and flip among them): every committed
/// record reads back or is reported lost by name, nothing sealed is torn, and an orderly exit
/// leaves the next boot nothing to check.
#[test]
fn a_sealed_tail_survives_any_power_cut_and_is_never_read_to_prove() {
    blaze_sim::check(SimConfig::DEFAULT, |tape| {
        let seed = tape.next_u64("sim seed");
        let rounds = tape.int_in(1..=7u32, "rounds");
        let per = tape.int_in(1..=12u32, "records per round");
        let cut = tape.int_in(0..=1u32, "power cut") == 1;
        let after = tape.int_in(0..=300u32, "cut after");
        let fail = if tape.int_in(0..=3u32, "failing effects") == 0 { 40 } else { 0 };
        let outcome = sealing(seed, rounds, per, cut.then_some(after), fail, Plant::None);
        assert!(outcome.is_ok(), "seed {seed}, {rounds} rounds of {per}, cut {cut} after {after}, fail 1 in {fail}: {outcome:?}");
    });
}

/// The control: a seal that flips before its barriers names segments sealed whose bytes the
/// power cut may still tear; the oracle catches it for some seed of an orderly exit.
///
/// Three rounds, not four: [`sealing`]'s round 3 is a compaction, and since the size-tiered
/// merge (tier 0 merged at `K + 1` = 5 rows, which rounds 0 to 2 make) it copies every segment
/// the planted seal of round 1 named into one new, unsealed segment and removes them, before
/// the cut: what the plant sealed is gone, and only the last seal's segments (its slot the head's
/// last write, which a cut rarely keeps) were left to tear; no seed of 64 caught it
/// (2026-11-20; under the former policy, merging only past 16 segments, round 3's compaction
/// did nothing). With three rounds no compaction runs, and round 1's planted seal names round
/// 0's segments, unsynced, under every later generation, as it did before. The printed line
/// of each planted run ([`sealing`]) says what the plant reached.
#[test]
fn the_oracle_catches_a_seal_before_its_barrier() {
    let mut caught = None;
    for seed in 0..64 {
        let honest = sealing(seed, 3, 6, None, 0, Plant::None);
        assert!(honest.is_ok(), "seed {seed} without the plant: {honest:?}");
        if caught.is_none() {
            caught = sealing(seed, 3, 6, None, 0, Plant::SealBeforeBarrier).err();
        }
    }
    assert!(caught.is_some(), "no seed of 64 caught a seal flipped before its barriers");
}

/// One history of the background pass (store-next.md, "the bound"): boot 1 commits `segments`
/// local segments of eight records each and seals them; the power is cut, and one byte of the
/// last non-empty record (in index order) of one segment rots on the disk. At boot 2 a holder
/// opens (every segment proved by its seal, no byte read) and holds a record of the rotted
/// segment's mapping; then durable processes of boot 2 walk the pass one record a slice, the
/// power cut after `cut_after` completions once when it is given (the next process resumes).
/// The oracle: no segment is walked again once its walk's flip landed, none is skipped, the
/// rot is found, lost by name and retired so no lookup serves it, the holder's bytes stay as
/// they were mapped, every other committed record reads back, and boot 3 walks the survivors
/// again.
fn scrubbing(seed: u64, segments: u32, cut_after: Option<u32>, plant: Plant) -> Result<(), String> {
    // A run of its own, its stores in a frame of this run.
    let root = test_root();
    let mut sim = Sim::new(seed, Faults::default());
    let mut ledger = Ledger::default();
    let mut w = [Actor::new(cfg(0, 1, true, &root), &root, Plant::None)];
    settle(&mut sim, &mut w);
    let mut keys_of = BTreeMap::new();
    for s in 0..segments {
        let range = s * 8..s * 8 + 8;
        keys_of.insert(commit_local(&mut sim, &mut w, range.clone(), &mut ledger), range);
    }
    assert!(w[0].store.seal(&mut w[0].effects), "boot 1 has a tail to seal");
    settle(&mut sim, &mut w);
    let rotted = *must_some(keys_of.keys().nth(must_ok(usize::try_from(seed % u64::from(segments)), "value fits usize")), "a segment");
    // The last record in index order with a payload: a pass that stops after its first slice
    // never reaches it.
    let (row, bytes) = must_some(w[0].store.segment(rotted), "named");
    let index = row.run(must_some(bytes, "mapped here"));
    let target = must_some((0..blaze_int::idx(row.count)).rev().map(|i| Entry::read(&index[i * ENTRY..(i + 1) * ENTRY])).find(|it| it.len > 0), "a record with a payload");
    let bad = must_some(keys_of[&rotted].clone().find(|&n| key(n).0 == target.key), "the record's key");
    drop(w);
    sim.crash();
    let file = must_some(FileName::new(&format!("plain/seg-{rotted:016x}")), "a name");
    let was = sim.contents(&file)[must_ok(usize::try_from(target.at), "value fits usize")];
    sim.rot(&file, target.at, &[!was]);

    let holder = reader(&mut sim, 1, 2, &root);
    assert_eq!(holder.store.proved_by_seal().len(), blaze_int::idx(segments), "boot 2 proves every segment by its seal");
    let kept = must_some(keys_of[&rotted].clone().find(|&n| n != bad && !value(n).is_empty()), "another record");
    let held = must_some(holder.store.get(&key(kept)), "mapped by the holder").bytes;

    // Walked to its end by some process (its flip may have been cut), and walked to its end
    // with its flip landed (a later process of the boot must not walk it again).
    let mut ended: BTreeSet<u64> = BTreeSet::new();
    let mut landed: BTreeSet<u64> = BTreeSet::new();
    let mut lost_by_name = false;
    let mut budget = cut_after;
    let mut n = 2;
    let last = 'pass: loop {
        let mut b = [Actor::new(cfg(n, 2, true, &root), &root, plant)];
        n += 1;
        settle(&mut sim, &mut b);
        if let Some(why) = b[0].store.broken() {
            return Err(format!("a scrubber's open broke: {why}"));
        }
        // A rot found by a process the cut stopped after its flip landed: reported from its
        // mark by the next open.
        lost_by_name |= named_lost(&b[0].store).contains(&rotted);
        loop {
            let Some(slice) = b[0].store.scrub_next(1, &mut b[0].effects) else { break 'pass b };
            if landed.contains(&slice.segment) {
                return Err(format!("segment {:016x} walked again after its walk's flip landed", slice.segment));
            }
            if slice.done {
                ended.insert(slice.segment);
            }
            if !run(&mut sim, &mut b, &mut budget) {
                // The power cut mid-pass: the next process of this boot resumes.
                budget = None;
                drop(b);
                sim.crash();
                continue 'pass;
            }
            if let Some(why) = b[0].store.broken() {
                return Err(format!("a scrubber broke on its own: {why}"));
            }
            if slice.done {
                landed.insert(slice.segment);
            }
            if let Some(rot) = slice.rot {
                if slice.segment != rotted || rot.key != key(bad) {
                    return Err(format!("the pass found rot in {:016x} ({rot:?}), planted only in record {bad} of {rotted:016x}", slice.segment));
                }
                lost_by_name |= named_lost(&b[0].store).contains(&rotted);
                if b[0].store.get(&key(bad)).is_some() {
                    return Err(format!("record {bad} served by the process that retired its segment"));
                }
            }
        }
    };
    let all: BTreeSet<u64> = keys_of.keys().copied().collect();
    if ended != all {
        return Err(format!("the pass skipped {:x?}", all.difference(&ended).collect::<Vec<_>>()));
    }
    if !lost_by_name {
        return Err(format!("the rot in record {bad} of segment {rotted:016x} was never found and lost by name"));
    }
    if last[0].store.get(&key(bad)).is_some() {
        return Err(format!("record {bad} of the retired segment {rotted:016x} is still served"));
    }
    drop(last);
    if held != value(kept).as_slice() {
        return Err(format!("record {kept}, held through the retire of {rotted:016x}, changed under its holder"));
    }
    let after = reader_with(&mut sim, 20, 2, Plant::None, &root);
    if after.store.get(&key(bad)).is_some() {
        return Err(format!("a later lookup of record {bad} hit the retired segment {rotted:016x}"));
    }
    if !after.store.unscrubbed().is_empty() {
        return Err(format!("boot 2's pass ended and {:x?} is still left this boot", after.store.unscrubbed()));
    }
    // `cut`, not durable: the rotted segment's records are lost, by name.
    oracle_with(&after.store, &ledger, true, false, &BTreeSet::from([rotted]))?;
    drop(after);
    drop(holder);
    sim.crash();
    let next = reader(&mut sim, 21, 3, &root);
    let survivors: BTreeSet<u64> = all.iter().copied().filter(|it| *it != rotted).collect();
    if next.store.unscrubbed().into_iter().collect::<BTreeSet<u64>>() != survivors {
        return Err(format!("boot 3 has {:x?} left to walk, not every surviving segment {survivors:x?}", next.store.unscrubbed()));
    }
    Ok(())
}

/// The bound of the accepted risk (store-next.md): a byte that rots in a sealed segment is
/// found by the boot's background pass and the segment retired, a crash anywhere in the pass
/// resumes it with nothing walked twice and nothing skipped, and a reader holding the
/// segment's mapping keeps its bytes.
#[test]
fn the_background_pass_retires_rot_and_resumes_after_a_cut() {
    blaze_sim::check(SimConfig::DEFAULT, |tape| {
        let seed = tape.next_u64("sim seed");
        let segments = tape.int_in(1..=4u32, "sealed segments");
        let cut = tape.int_in(0..=1u32, "power cut") == 1;
        let after = tape.int_in(0..=80u32, "cut after");
        let outcome = scrubbing(seed, segments, cut.then_some(after), Plant::None);
        assert!(outcome.is_ok(), "seed {seed}, {segments} segments, cut {cut} after {after}: {outcome:?}");
    });
}

/// The control: a pass that records a segment walked after its first slice never reaches the
/// rot in its last record; the oracle catches it.
#[test]
fn the_oracle_catches_a_segment_marked_scrubbed_before_its_walk_ends() {
    let mut caught = None;
    for seed in 0..16 {
        let honest = scrubbing(seed, 3, None, Plant::None);
        assert!(honest.is_ok(), "seed {seed} without the plant: {honest:?}");
        if caught.is_none() {
            caught = scrubbing(seed, 3, None, Plant::ScrubMarkedEarly).err();
        }
    }
    assert!(caught.is_some(), "no seed of 16 caught a segment marked scrubbed before its walk ended");
}

/// A key every worker puts each round, with equal bytes.
const SHARED: u32 = 900_000;

/// A durable store over `sim` behind the handle, opened with `plant` at `boot`.
fn handle(sim: Sim, n: u64, boot: u64, plant: Plant, root: &Frame) -> PlainStore<Sim, &Frame> {
    must_ok(PlainStore::new(must_ok(Driven::planted(sim, Path::new("/sim"), cfg(n, boot, true, root), root, plant), "an open with no cut and no failure")), "made whole with no cut and no failure")
}

/// One history of the lanes (store-next.md, "Puts on every worker"): `workers` lanes put into
/// one handle, each round its own keys and one key all of them put with equal bytes, in an
/// order the seed turns; a reader's lane that puts nothing looks before and after each
/// commit; the power is cut once where `cut_at` says, and the machine comes back
/// at a new boot. The oracle: a record whose commit's flip landed (the commit returned, or
/// the generation it flipped to is this process's) reads back after every cut; no record is
/// seen by another lane before its commit's flip; each worker sees its own puts at once; the
/// key every worker put is one record of equal bytes.
fn lanes(seed: u64, workers: u32, rounds: u32, cut_at: Option<Cut>, plant: Plant) -> Result<(), String> {
    // A run of its own: its stores, and the reads' copies, in a frame of this run.
    let root = test_root();
    let mut boot = 1;
    let mut store = handle(Sim::new(seed, Faults::default()), 1, boot, plant, &root);
    store.writer().cut(cut_at);
    let mut promised: BTreeSet<u32> = BTreeSet::new();
    let owner = Erased::new(&root);
    with alloc = owner.handle() {
        let mut ids = cap::Vec::<LaneId>::new();
        must_ok(ids.try_extend_from_iter((0..workers).map(|_| must_ok(store.lane(), "under the cap"))), "allocate worker lanes");
        let mut put = cap::Vec::<u32>::new();
        let mut reader = must_ok(store.lane(), "under the cap");
        let mut cut = false;
        for round in 0..rounds {
            put.clear();
            for turn in 0..workers {
                let w = (turn + round + blaze_int::Cast::<u64, u32>::truncate(seed)) % workers;
                let lane = ids[blaze_int::idx(w)];
                let keys = (0..3).map(|i| w * 10_000 + round * 10 + i);
                for n in keys.chain([SHARED + round]) {
                    // Matched by variant: `matches!` left the must-handle `PutError` live on every
                    // later exit. Other bytes under the key are the oracle's finding (the store read
                    // back what it was not given); any other refusal is the harness's own failure (a
                    // LOCAL put of a short value, no I/O): a panic naming it.
                    match store.put_in(lane, key(n), Namespace::LOCAL, TAG, &value(n)) {
                        Ok(Put::Written | Put::Same) => {}
                        Ok(other) => return Err(format!("worker {w}'s put of record {n}: {other:?}")),
                        Err(super::core::PutError::Mismatch(two)) => return Err(format!("worker {w}'s put of record {n}: other bytes under its key: {two:?}")),
                        Err(why) => panic!("worker {w}'s put of record {n} was refused: {why:?}"),
                    }
                    if !store.get(Some(lane), &key(n), &root).is_some_and(|it| it.1 == value(n)) {
                        return Err(format!("worker {w} does not see its own put of record {n}"));
                    }
                    must_ok(put.try_push(n), "record worker put");
                }
            }
            for &n in put.iter().filter(|n| !promised.contains(n)) {
                if store.get(Some(reader), &key(n), &root).is_some() {
                    return Err(format!("record {n} seen by another lane before its commit's flip"));
                }
            }
            let before = store.writer().core().generation();
            match store.commit_lanes() {
                Ok(_) => {
                    promised.extend(put.iter().copied());
                    for &n in put.iter() {
                        if !store.get(Some(reader), &key(n), &root).is_some_and(|it| it.1 == value(n)) {
                            return Err(format!("record {n} not seen by another lane after its commit returned"));
                        }
                    }
                }
                Err(StoreError::Unfinished { what: "a run the test's power cut stopped" }) if !cut && cut_at.is_some() => {
                    if store.writer().core().generation() > before {
                        // The flip landed before the cut: what it names is promised.
                        promised.extend(put.iter().copied());
                    }
                    cut = true;
                    let mut sim = store.into_writer().into_driver();
                    sim.crash();
                    boot += 1;
                    store = handle(sim, 2, boot, plant, &root);
                    for id in ids.iter_mut() {
                        *id = must_ok(store.lane(), "under the cap");
                    }
                    reader = must_ok(store.lane(), "under the cap");
                    for &n in &promised {
                        if !store.get(None, &key(n), &root).is_some_and(|it| it.1 == value(n)) {
                            return Err(format!("record {n}, promised by a flip that landed, does not read back after the power cut"));
                        }
                    }
                }
                Err(why) => return Err(format!("a commit failed with no cut: {why}")),
            }
        }
    }
    // Every promise kept after a last cut, and the shared keys one record each.
    let mut sim = store.into_writer().into_driver();
    sim.crash();
    let last = handle(sim, 99, boot + 1, Plant::None, &root);
    for &n in &promised {
        if !last.get(None, &key(n), &root).is_some_and(|it| it.1 == value(n)) {
            return Err(format!("record {n}, promised, does not read back at the next boot"));
        }
    }
    let writer = last.writer();
    for id in writer.core().segments().iter().map(|it| it.0) {
        let (row, bytes) = must_some(writer.core().segment(id), "named");
        let Some(bytes) = bytes else { continue };
        let run = row.run(bytes);
        let mut seen = BTreeSet::new();
        for i in 0..blaze_int::idx(row.count) {
            if !seen.insert(Entry::read(&run[i * ENTRY..(i + 1) * ENTRY]).key) {
                return Err(format!("segment {id:016x} indexes one key twice"));
            }
        }
    }
    Ok(())
}

/// The invariant of puts on every worker: lanes and a reader interleaved, a power cut
/// anywhere in a commit: no promise is lost, nothing is seen before its flip, a worker sees
/// its own puts, and workers that put one key with equal bytes converge on one record.
#[test]
fn lanes_put_with_no_shared_lock_and_keep_every_flip_s_promise() {
    blaze_sim::check(SimConfig::DEFAULT, |tape| {
        let seed = tape.next_u64("sim seed");
        let workers = tape.int_in(1..=8u32, "workers");
        let rounds = tape.int_in(1..=5u32, "rounds");
        let cut = match tape.int_in(0..=2u32, "power cut") {
            0 => None,
            1 => Some(Cut::AtFlip),
            2.. => Some(Cut::After(tape.int_in(0..=200u32, "cut after"))),
        };
        let outcome = lanes(seed, workers, rounds, cut, Plant::None);
        assert!(outcome.is_ok(), "seed {seed}, {workers} workers, {rounds} rounds, cut {cut:?}: {outcome:?}");
    });
}

/// The control: index entries published (the flip) before the segment's bytes are durable;
/// a cut between the two loses what the flip promised, and the oracle catches it.
#[test]
fn the_oracle_catches_a_lane_commit_flipped_before_its_bytes_are_durable() {
    let mut caught = None;
    for seed in 0..16u64 {
        let honest = lanes(seed, 4, 3, Some(Cut::AtFlip), Plant::None);
        assert!(honest.is_ok(), "seed {seed}, cut at the flip, without the plant: {honest:?}");
        if caught.is_none() {
            caught = lanes(seed, 4, 3, Some(Cut::AtFlip), Plant::FlipBeforeSync).err();
        }
    }
    assert!(caught.is_some(), "no seed of 16 caught a flip before its segment's sync");
}

/// Rule 25 across workers: the same records, split over other lanes and put in another order,
/// commit to a segment of equal bytes.
#[test]
fn two_builders_on_other_lanes_write_equal_segments() {
    let root = test_root();
    let bytes_of = |seed: u64, workers: u32, reversed: bool| -> Vec<u8> {
        let store = handle(Sim::new(seed, Faults::default()), 1, 1, Plant::None, &root);
        let ids: Vec<LaneId> = (0..workers).map(|_| must_ok(store.lane(), "under the cap")).collect();
        let mut keys: Vec<u32> = (0..40).collect();
        if reversed {
            keys.reverse();
        }
        for (i, n) in keys.into_iter().enumerate() {
            let lane = ids[i % blaze_int::idx(workers)];
            must_ok(store.put_in(lane, key(n), Namespace::LOCAL, TAG, &value(n)), "a put");
            // A second worker puts some keys again, with equal bytes.
            if n % 7 == 0 {
                must_ok(store.put_in(ids[(i + 1) % blaze_int::idx(workers)], key(n), Namespace::LOCAL, TAG, &value(n)), "a put");
            }
        }
        must_ok(store.commit_lanes(), "a commit");
        let writer = store.writer();
        let segments = writer.core().segments();
        assert_eq!(segments.len(), 1, "one namespace, one segment");
        must_some(writer.core().segment(segments[0].0).and_then(|it| it.1), "mapped").to_vec()
    };
    assert_eq!(bytes_of(1, 1, false), bytes_of(2, 5, true), "two builders of the same records wrote other bytes");
}

/// A run of `n` test keys, sorted.
fn run_of(n: u32) -> Vec<u8> {
    let owner = Erased::new(Global);
    with alloc = owner.handle() {
        let mut entries = cap::CompactVec::new();
        let rows = (0..n).map(|k| Entry { key: key(k).0, tag: TAG, at: HEADER_BYTES, len: 0, crc: 0 });
        must_ok(entries.try_extend_from_iter(rows), "allocate index entries");
        must_ok(format::sorted_run(&mut entries), "sort index entries")
    }
}

/// The lookup before 2026-11-15, kept as the control of the test below: each guess read the
/// range's first and last entries.
fn endpoint_find<'a>(n: usize, key: &ContentId, mut key_of: impl FnMut(usize) -> &'a [u8]) -> Option<usize> {
    let prefix = |k: &[u8]| u64::from_be_bytes(must_ok(k[0..8].try_into(), "eight-byte key prefix"));
    let want = prefix(&key.0);
    let (mut lo, mut hi, mut guesses) = (0usize, n, 0);
    while lo < hi {
        let mid = if guesses < 3 && hi - lo > 8 {
            guesses += 1;
            let (first, last) = (prefix(key_of(lo)), prefix(key_of(hi - 1)));
            if want < first || want > last {
                return None;
            }
            match last - first {
                0 => lo + (hi - lo) / 2,
                span => lo + must_ok(usize::try_from((u128::from(want - first) * blaze_int::Cast::<usize, u128>::widen(hi - 1 - lo)) / u128::from(span)), "value fits usize"),
            }
        } else {
            lo + (hi - lo) / 2
        };
        match key_of(mid).cmp(&key.0[..]) {
            core::cmp::Ordering::Equal => return Some(mid),
            core::cmp::Ordering::Less => lo = mid + 1,
            core::cmp::Ordering::Greater => hi = mid,
        }
    }
    None
}

/// The pages of 16 KiB a lookup of each probed key touches, at most and in all, and how many
/// lookups read the run's first or last entry with their key at neither.
fn pages_touched(run: &[u8], n: u32, endpoints: bool) -> (usize, usize, usize) {
    const PAGE: usize = 16 << 10;
    let count = run.len() / ENTRY;
    let (mut most, mut total, mut at_ends) = (0, 0, 0);
    for k in (0..n).step_by(101).chain([n + 1, n + 7_000]) {
        let mut pages = BTreeSet::new();
        let mut entries = BTreeSet::new();
        let key_of = |i: usize| {
            pages.insert(i * ENTRY / PAGE);
            entries.insert(i);
            &run[i * ENTRY..i * ENTRY + 32]
        };
        let found = if endpoints { endpoint_find(count, &key(k).0, key_of) } else { format::find_by(count, &key(k).0, key_of) };
        assert_eq!(found.map(|i| run[i * ENTRY..i * ENTRY + 32] == key(k).0.0), (k < n).then_some(true), "key {k}");
        // The cause, measured exactly: a read of the run's first or last entry for a key that
        // is neither. (A page measure counts a probe that interpolation put on the first or
        // last page for a key on the page next to it: a probe, not an endpoint read.)
        if (entries.contains(&0) && found != Some(0)) || (entries.contains(&(count - 1)) && found != Some(count - 1)) {
            at_ends += 1;
        }
        most = most.max(pages.len());
        total += pages.len();
    }
    (most, total, at_ends)
}

/// The lookup reads the pages its probes land on and never the run's ends for a key elsewhere
/// (two cold pages a segment probed, before): the cause removed, the control (the old lookup
/// over the same run) shows the effect it had.
#[test]
fn a_lookup_reads_only_the_pages_its_probes_land_on() {
    let n = 200_000;
    let run = run_of(n);
    let (most, total, at_ends) = pages_touched(&run, n, false);
    assert_eq!(at_ends, 0, "lookups read the run's first or last entry for keys at neither");
    assert!(most <= 6, "a lookup touched {most} pages of a {n}-entry run");
    let (_, old_total, old_at_ends) = pages_touched(&run, n, true);
    assert!(old_at_ends > 0, "the control: the old lookup read the run's ends");
    assert!(total < old_total, "the endpoint-free lookup touched {total} pages in all, the old {old_total}");
}

/// `find_many` answers what `find_by` does for every key of a batch, in the batch's order: held
/// keys, absent ones, a key twice, an empty batch, a run of none.
#[test]
fn find_many_equals_find_by_for_every_key() {
    blaze_sim::check(SimConfig::DEFAULT, |tape| {
        let n = tape.int_in(0..=3000u32, "entries");
        let run = run_of(n);
        let count = run.len() / ENTRY;
        let take = tape.int_in(0..=200u32, "keys");
        let root = test_root();
        let owner = Erased::new(&root);
        with alloc = owner.handle() {
            let mut keys = cap::SmallVec::new();
            for _ in 0..take {
                let k = tape.int_in(0..=n + 50, "key");
                must_ok(keys.try_push(key(k).0), "record lookup key");
                if tape.int_in(0..=7u32, "twice") == 0 {
                    must_ok(keys.try_push(key(k).0), "record lookup key");
                }
            }
            let at = |i: usize| &run[i * ENTRY..i * ENTRY + 32];
            let many = format::find_many(count, &keys, at, &root);
            for (k, got) in keys.iter().zip(&many) {
                assert_eq!(*got, format::find_by(count, k, at), "{k:?} in a run of {n}");
            }
        }
    });
}

/// What a batch of lookups touches of a million-entry index: `(pages, probes)` one lookup a
/// key against `find_many`, and the floor, the distinct pages the batch's held keys live on.
fn batch_pages(run: &[u8], keys: &[ContentId]) -> [(usize, usize); 3] {
    const PAGE: usize = 16 << 10;
    let count = run.len() / ENTRY;
    let mut one = (BTreeSet::new(), 0usize);
    for k in keys {
        format::find_by(count, k, |i| {
            one.0.insert(i * ENTRY / PAGE);
            one.1 += 1;
            &run[i * ENTRY..i * ENTRY + 32]
        });
    }
    let mut many = (BTreeSet::new(), 0usize);
    let root = test_root();
    let found = format::find_many(
        count,
        keys,
        |i| {
            many.0.insert(i * ENTRY / PAGE);
            many.1 += 1;
            &run[i * ENTRY..i * ENTRY + 32]
        },
        &root,
    );
    // The floor with a filter: the pages held keys live on. Without one: those, and the page
    // an absent key's neighbours are on, which a lookup must read to say it is absent.
    let held: BTreeSet<usize> = found.iter().flatten().map(|i| i * ENTRY / PAGE).collect();
    let all: BTreeSet<usize> = keys
        .iter()
        .map(|k| {
            let (mut lo, mut hi) = (0, count);
            while lo < hi {
                let mid = lo + (hi - lo) / 2;
                if run[mid * ENTRY..mid * ENTRY + 32] < k.0[..] { lo = mid + 1 } else { hi = mid }
            }
            lo.min(count - 1) * ENTRY / PAGE
        })
        .collect();
    [(one.0.len(), one.1), (many.0.len(), many.1), (held.len(), all.len())]
}

/// The pages and probes of batches of 1, 64 and 4,096 keys (three in four held) over a run of a
/// million entries: `find_many` touches no more pages than a lookup a key and fewer probes, and
/// its pages are within 10% of the floor's (rule 67) once a batch shares pages. Measured
/// 2026-11-15 (16 KiB pages): 1 key 2 pages either way, floor 1; 64 keys 171 one at a time, 87
/// batched, floor 63; 4,096 keys 2,776, 2,234, floor 2,186 (1.02). Before the gallop (three
/// guesses and fences): 147 and 2,626 batched.
#[test]
fn a_batch_touches_the_index_pages_its_keys_live_on() {
    let n = 1_000_000u32;
    let run = run_of(n);
    let owner = Erased::new(Global);
    with alloc = owner.handle() {
        let mut keys = cap::SmallVec::new();
        let mut checked = 0;
        for batch in [1u32, 64, 4096] {
            keys.clear();
            let batch_keys = (0..batch).map(|i| key(i.wrapping_mul(2_654_435_761) % (n + n / 3)).0);
            must_ok(keys.try_extend_from_iter(batch_keys), "allocate page probe keys");
            let [(one_pages, one_probes), (many_pages, many_probes), (held, all)] = batch_pages(&run, &keys);
            let line = format!("{batch}: one at a time {one_pages} pages {one_probes} probes; find_many {many_pages} pages {many_probes} probes; floor {all} (held keys only {held})");
            assert!(many_pages <= one_pages && many_probes <= one_probes, "{line}");
            // The guess's page and the key's for one key; within 10% of the floor once a batch
            // shares pages.
            let bound = if batch == 1 {
                2 * all
            } else if batch == 64 {
                all * 3 / 2
            } else {
                all * 11 / 10
            };
            assert!(many_pages <= bound, "{line}");
            checked += 1;
        }
        assert_eq!(checked, 3);
    }
}

/// The lookup finds every key of a run whose keys are not spread evenly (clusters of prefixes,
/// runs of one prefix), and no key it does not hold.
#[test]
fn a_lookup_finds_every_key_of_an_uneven_run() {
    blaze_sim::check(SimConfig::DEFAULT, |tape| {
        let clusters = tape.int_in(1..=4u32, "clusters");
        let mut keys = BTreeSet::new();
        for c in 0..clusters {
            let base = tape.next_u64("cluster base");
            let size = tape.int_in(1..=200u32, "cluster size");
            let width = [0u64, 1, 1 << 20, u64::MAX >> 8][tape.index(4, "cluster width")];
            for i in 0..size {
                let mut k = ContentId::of("uneven run", &[c.to_le_bytes(), i.to_le_bytes()].concat()).0;
                let offset = if width == 0 { 0 } else { u64::from_be_bytes(must_ok(k[0..8].try_into(), "eight-byte key prefix")) % width };
                k[0..8].copy_from_slice(&base.wrapping_add(offset).to_be_bytes());
                keys.insert(k);
            }
        }
        let owner = Erased::new(Global);
        let run = with alloc = owner.handle() {
            let mut entries = cap::SmallVec::new();
            let rows = keys.iter().map(|k| Entry { key: ContentId(*k), tag: TAG, at: HEADER_BYTES, len: 0, crc: 0 });
            must_ok(entries.try_extend_from_iter(rows), "allocate uneven index entries");
            must_ok(format::sorted_run(&mut entries), "sort index entries")
        };
        for (i, k) in keys.iter().enumerate() {
            assert_eq!(format::find(&run, &ContentId(*k)), Some(i), "key {i} of {}", keys.len());
            let mut absent = *k;
            absent[31] ^= 1;
            if !keys.contains(&absent) {
                assert_eq!(format::find(&run, &ContentId(absent)), None, "a key not held, next to key {i}");
            }
        }
    });
}

/// Sealed sharing (rule 25): a record holding this machine's path is refused for a shared
/// namespace, by a put (naming the key and the offset) and in a worker's batch at the commit,
/// and kept under the local one. The control: the same puts with no path listed go through.
#[test]
fn a_record_naming_the_machine_never_reaches_a_shared_namespace() {
    let root = test_root();
    let mut sim = Sim::new(3, Faults::default());
    let mut w = [Actor::new(cfg(0, 1, false, &root), &root, Plant::None)];
    settle(&mut sim, &mut w);
    let mut leaky = b"a record built at ".to_vec();
    leaky.extend_from_slice(MACHINE);
    leaky.extend_from_slice(b"/src/lib.rs");
    for space in [Namespace::PUBLIC, org()] {
        match w[0].store.put(key(1), space, TAG, &leaky) {
            Err(super::core::PutError::Machine { at: 18, needle: 0, namespace, .. }) => assert_eq!(namespace, space, "the refusal names the namespace put to"),
            other => panic!("not a refusal of the machine's path at byte 18: {other:?}"),
        }
    }
    must_ok(w[0].store.put(key(1), Namespace::LOCAL, TAG, &leaky), "the local namespace keeps it");
    let mut batch = super::core::Batch::new(org());
    must_ok(batch.put(key(2), TAG, &leaky), "put record");
    let refused = w[0].store.commit(&[&batch],sim.wall_ns(), &mut w[0].effects);
    assert!(matches!(refused, Err(StoreError::Other { .. })), "{refused:?}");
    // The control: a store that lists no path of the machine takes both.
    let mut open = cfg(1, 1, false, &root);
    open.machine.clear();
    let mut c = [Actor::new(open, &root, Plant::None)];
    settle(&mut sim, &mut c);
    must_ok(c[0].store.put(key(3), Namespace::PUBLIC, TAG, &leaky), "a store listing no path of the machine keeps it in a shared namespace");
    let mut batch = super::core::Batch::new(org());
    must_ok(batch.put(key(4), TAG, &leaky), "put record");
    assert!(c[0].store.commit(&[&batch],sim.wall_ns(), &mut c[0].effects).is_ok());
    settle(&mut sim, &mut c);
}

/// A startup image round-trips byte for byte, refuses another program's or format's bytes by
/// name, and orders its reads by segment and offset from what a real store places: the image's
/// records committed over two commits (two segments), read back in one ascending pass each.
#[test]
fn a_startup_image_round_trips_and_reads_in_place_order() {
    use super::image::{ImageError, Placement, StartupImage};
    let root = test_root();
    let manifest = ContentId::of("a program's manifest", b"hello");
    let mut sim = Sim::new(5, Faults::default());
    let mut w = [Actor::new(cfg(0, 1, false, &root), &root, Plant::None)];
    settle(&mut sim, &mut w);
    // Placed before main in this order: 7, 3, 9, 1, 5 (slots 0..5); committed in two batches.
    let order = [7u32, 3, 9, 1, 5];
    for half in [&[7u32, 9, 5][..], &[3u32, 1][..]] {
        for &n in half {
            must_ok(w[0].store.put(key(n), Namespace::LOCAL, TAG, &value(n)), "put record");
        }
        must_ok(w[0].store.commit(&[],sim.wall_ns(), &mut w[0].effects), "commit records");
        settle(&mut sim, &mut w);
        assert!(matches!(w[0].store.take_committed(), Some(Ok(_))));
    }
    let owner = Erased::new(&root);
    with alloc = owner.handle() {
        let mut placed = cap::CompactVec::new();
        let rows = (0u32..).zip(order).map(|(slot, n)| Placement { slot, code: key(n).0 });
        must_ok(placed.try_extend_from_iter(rows), "allocate startup placements");
        must_ok(placed.try_push(Placement { slot: 5, code: key(400_000).0 }), "append missing placement");
        let image = StartupImage { manifest, placed };
        let mut bytes = cap::Vec::new();
        image.encode_into(&mut bytes);
        let decoded = must_ok(StartupImage::decode_in(&bytes, &manifest), "decode startup image");
        let mut again = cap::Vec::new();
        decoded.encode_into(&mut again);
        assert_eq!(bytes, again, "decode then encode is the same bytes");
        assert_eq!(decoded, image);
        let other = ContentId::of("a program's manifest", b"another");
        // Each refusal matched by variant: an `assert_eq!`/`matches!` on the `Result` drops the
        // must-handle `ImageError` after comparing it.
        match StartupImage::decode_in(&bytes, &other) {
            Err(ImageError::Manifest { found, wanted }) => assert_eq!((found, wanted), (manifest, other), "the refusal names both manifests"),
            got => panic!("another program's image was not refused by its manifest: {got:?}"),
        }
        let mut old = must_ok(bytes.try_clone_in(), "copy image to change format");
        old[4..8].copy_from_slice(&2u32.to_le_bytes());
        match StartupImage::decode_in(&old, &manifest) {
            Err(ImageError::Format { found, wanted }) => assert_eq!((found, wanted), (2, 1), "the refusal names both formats"),
            got => panic!("an image of another format was not refused by its format: {got:?}"),
        }
        match StartupImage::decode_in(&bytes[..bytes.len() - 1], &manifest) {
            Err(ImageError::Short { .. }) => {}
            got => panic!("a short image was not refused as short: {got:?}"),
        }
        again[92] = 1; // Reserved word in the second row, after the first placement was decoded.
        match StartupImage::decode_in(&again, &manifest) {
            Err(ImageError::NotZero { at }) => assert_eq!(at, 92),
            got => panic!("a nonzero placement word was not refused: {got:?}"),
        }
        again[92] = 0;
        again[40..44].copy_from_slice(&u32::MAX.to_le_bytes());
        match StartupImage::decode_in(&again, &manifest) {
            Err(ImageError::Short { len, wanted }) => {
                assert_eq!(len, blaze_int::Cast::<usize, u64>::widen(again.len()));
                assert_eq!(wanted, 48 + 40 * u64::from(u32::MAX));
            }
            got => panic!("an impossible startup row count was not refused: {got:?}"),
        }
        let mut reads = cap::Vec::new();
        must_ok(image.read_order(|k| w[0].store.locate(k), &mut reads), "order startup reads");
        assert_eq!(reads.len(), 5, "the key the store does not hold is left out");
        for pair in reads.windows(2) {
            let (a, b) = (&pair[0].1, &pair[1].1);
            assert!(a.segment.0 < b.segment.0 || (a.segment == b.segment && a.at < b.at), "reads out of place order: {a:?} then {b:?}");
        }
        let segments: BTreeSet<[u8; 32]> = reads.iter().map(|it| it.1.segment.0).collect();
        assert_eq!(segments.len(), 2, "two commits, two segments");
    }
}

/// Resident daemon lease lifecycle: `release_lease` drops the lease to 0 while idle (never
/// blocking `blaze gc`), and `rearm_lease` lets the next request acquire a fresh lease.
#[test]
fn daemon_rearm_lease_reacquires_after_idle_zero_leases() {
    use super::lent::Lent;
    let root = test_root();
    let mut c = cfg(0, 1, false, &root);
    c.liveness = super::core::Liveness::Reached;
    let store = must_ok(super::driven::Driven::with(Sim::new(71, Faults::default()), Path::new("/sim"), c, &root), "open store");
    let lent = Lent::new(store, &root);
    must_ok(lent.map_all_for_maintenance(), "map segments for maintenance");

    // Request 1: multi-phase write acquires a lease on its first segment commit.
    must_ok(lent.put(&key(1), Namespace::LOCAL, TAG, &value(1)), "put record");
    must_ok(lent.commit(), "commit records");
    assert_eq!(lent.leases_len(), 1, "active request must hold a lease");

    // Request 1 finishes: releases lease and commits final root -> 0 leases while idle.
    must_ok(lent.root("ans.req1", &[key(1)]), "set root");
    lent.release_lease();
    must_ok(lent.commit(), "commit records");
    assert_eq!(lent.leases_len(), 0, "idle daemon must hold 0 leases");

    // Without rearm_lease, subsequent writes stay unleased (legacy one-shot command behavior).
    must_ok(lent.put(&key(2), Namespace::LOCAL, TAG, &value(2)), "put record");
    must_ok(lent.commit(), "commit records");
    assert_eq!(lent.leases_len(), 0, "without rearm_lease, released stays true");

    // Request 2 starts: rearm_lease re-enables lease acquisition for the new request.
    let gen_before_req2 = lent.generation();
    lent.rearm_lease();
    must_ok(lent.put(&key(3), Namespace::LOCAL, TAG, &value(3)), "put record");
    must_ok(lent.commit(), "commit records");
    assert_eq!(lent.leases_len(), 1, "rearm_lease must allow Request 2 to acquire a fresh lease");

    // Calling rearm_lease while a lease is already held is a no-op and keeps the lease intact.
    lent.rearm_lease();
    assert_eq!(lent.leases_len(), 1);
    assert!(lent.generation() > gen_before_req2);

    // Request 2 finishes: releases lease -> back to 0 leases while idle.
    must_ok(lent.root("ans.req2", &[key(3)]), "set root");
    lent.release_lease();
    must_ok(lent.commit(), "commit records");
    assert_eq!(lent.leases_len(), 0, "idle daemon after Request 2 must hold 0 leases");
}

/// Resident daemon arena reclamation: `reclaim_between_requests(&mut lent)` drops `kept_arenas`
/// (in `InArena` mode) and kept lent chunks (in `AfterCommit` mode) once all `Lend` borrows end,
/// while keeping mapped segments warm and all committed records readable.
#[test]
fn daemon_reclaim_between_requests_drops_kept_arenas_and_preserves_mapped_segments() {
    use super::arena::Visibility;
    use super::lent::Lent;

    // 1. Visibility::InArena (shared arenas accumulated in kept_arenas).
    let root = test_root();
    let store = must_ok(super::driven::Driven::with(Sim::new(72, Faults::default()), Path::new("/sim"), cfg(0, 1, false, &root), &root), "open store");
    let mut lent = Lent::with_visibility(store, &root, Visibility::InArena { shared: blaze_mem::Kept(blaze_mem::Tag::Store) });
    must_ok(lent.map_all_for_maintenance(), "map segments for maintenance");

    // Two commits where own puts are borrowed via `get` before commit -> 2 kept_arenas.
    must_ok(lent.put(&key(10), Namespace::LOCAL, TAG, &value(10)), "put record");
    {
        let lend = must_some(must_ok(lent.get(&key(10)), "read record"), "own put readable");
        assert!(lend.own && lend.shared);
        assert_eq!(lend.bytes, value(10).as_slice());
        must_ok(lent.commit(), "commit records");
    }
    must_ok(lent.put(&key(11), Namespace::LOCAL, TAG, &value(11)), "put record");
    {
        let lend = must_some(must_ok(lent.get(&key(11)), "read record"), "own put readable");
        assert_eq!(lend.bytes, value(11).as_slice());
        must_ok(lent.commit(), "commit records");
    }
    assert!(lent.counts().held_bytes > 0, "lent shared arenas stay held until reclaim");

    // Uncommitted put prevents reclamation so live uncommitted data is never dropped.
    must_ok(lent.put(&key(12), Namespace::LOCAL, TAG, &value(12)), "put record");
    assert_eq!(lent.reclaim_between_requests(), 0, "must not reclaim while uncommitted puts exist");
    assert_eq!(must_some(must_ok(lent.get(&key(12)), "read record"), "uncommitted put intact").bytes, value(12).as_slice());
    must_ok(lent.commit(), "commit records");

    // All borrows ended and uncommitted_bytes == 0 -> reclaim drops all 3 kept_arenas.
    let (mapped_before, named_before) = lent.mapped_of_named();
    assert_eq!((mapped_before, named_before), (3, 3));
    let reclaimed = lent.reclaim_between_requests();
    assert_eq!(reclaimed, 3, "expected 3 kept shared arenas reclaimed");
    assert_eq!(lent.counts().held_bytes, 0, "held_bytes must be 0 after reclaim");
    assert_eq!(lent.reclaim_between_requests(), 0, "second reclaim is a no-op");

    // Mapped segments stayed open and all committed records remain readable in place.
    assert_eq!(lent.mapped_of_named(), (3, 3));
    for n in [10u32, 11, 12] {
        let lend = must_some(must_ok(lent.get(&key(n)), "read record"), "committed record readable after reclaim");
        assert!(!lend.own);
        assert_eq!(lend.bytes, value(n).as_slice());
    }

    // 2. Visibility::AfterCommit (private lent chunks).
    let store2 = must_ok(super::driven::Driven::with(Sim::new(73, Faults::default()), Path::new("/sim"), cfg(1, 1, false, &root), &root), "open store");
    let mut lent2 = Lent::new(store2, &root);
    must_ok(lent2.map_all_for_maintenance(), "map segments for maintenance");
    must_ok(lent2.put(&key(20), Namespace::LOCAL, TAG, &value(20)), "put record");
    {
        let lend = must_some(must_ok(lent2.get(&key(20)), "read record"), "own private put readable");
        assert!(lend.own && !lend.shared);
        must_ok(lent2.commit(), "commit records");
    }
    assert!(lent2.counts().held_bytes > 0);
    assert_eq!(lent2.reclaim_between_requests(), 1, "expected 1 private lent chunk reclaimed");
    assert_eq!(lent2.counts().held_bytes, 0);
    assert_eq!(must_some(must_ok(lent2.get(&key(20)), "read record"), "committed record readable").bytes, value(20).as_slice());
}

/// `head_generation_on_disk` reads only the head file in O(1), matching `generation()` before
/// external writes and immediately detecting external commits and store wipes.
#[test]
fn daemon_head_generation_on_disk_catches_external_commits() {
    use super::lent::Lent;
    use super::settings::Settings;

    let dir = scratch("daemon-head-gen");
    must_ok(std::fs::create_dir_all(&dir), "create store directory");

    let root = test_root();
    let settings = Settings { durable: false, ..Settings::default() };

    let store1 = must_ok(super::driven::Driven::open(&dir, &settings, &root), "open store");
    let lent = Lent::new(store1, &root);
    must_ok(lent.map_all_for_maintenance(), "map segments for maintenance");
    assert_eq!(lent.generation(), 0);
    assert_eq!(must_ok(lent.head_generation_on_disk(), "read head generation"), 0);

    // Actor 1 commits generation 1.
    must_ok(lent.put(&key(100), Namespace::LOCAL, TAG, &value(100)), "put record");
    must_ok(lent.commit(), "commit records");
    assert_eq!(lent.generation(), 1);
    assert_eq!(must_ok(lent.head_generation_on_disk(), "read head generation"), 1);

    // Actor 2 opens the same store externally and commits generation 2.
    let mut actor2 = must_ok(super::driven::Driven::open(&dir, &settings, &root), "open store");
    must_ok(actor2.put(key(101), Namespace::LOCAL, TAG, &value(101)), "put record");
    must_ok(actor2.commit(&[]), "commit records");
    assert_eq!(actor2.core().generation(), 2);

    // Actor 1 still holds generation 1 in memory, but head_generation_on_disk sees 2 immediately!
    let (mapped_before, named_before) = lent.mapped_of_named();
    assert_eq!(lent.generation(), 1);
    assert_eq!(must_ok(lent.head_generation_on_disk(), "read head generation"), 2);
    assert_eq!(lent.mapped_of_named(), (mapped_before, named_before), "head check must not map new segments");

    // External wipe (`blaze clean --store` deleting head) reports generation 0 != 1.
    must_ok(std::fs::remove_file(dir.join("plain/head")), "remove head file");
    assert_eq!(must_ok(lent.head_generation_on_disk(), "read head generation"), 0);

    drop(actor2);
    drop(lent);
    must_ok(std::fs::remove_dir_all(&dir), "remove head generation fixture");
}

/// Bounded-window streamed commit DST (rule 43): commits records spanning `Plain::put`, external
/// `Batch`es, and `LentRecord`s (including an oversized 10 KiB single record under a 2 KiB piece
/// cap) through `Driven::commit_records` with shuffled completions in `Sim`, asserting:
/// 1. Peak in-flight payload `WriteAt` bytes never exceeds `COMMIT_PIECES_IN_FLIGHT * piece_bytes`.
/// 2. Every committed record reads back equal and the on-disk segment bytes match `seal_segment`
///    byte-for-byte.
/// 3. A planted unbounded commit (`Plant::CommitWholeWindow`) is caught by the commit meter.
fn run_commit_meter_case(seed: u64, plant: Plant) -> Result<(), String> {
    use super::core::{COMMIT_PIECES_IN_FLIGHT, LentRecord};
    use super::driven::Driven;
    use super::format::{record_crc, seal_segment};
    use crate::plain::Batch;
    use blaze_keyed::exec::RecordRef;

    let piece_bytes = 2048usize;
    let window_cap = u64::from(COMMIT_PIECES_IN_FLIGHT) * (blaze_int::Cast::<usize, u64>::widen(piece_bytes));
    let root = test_root();
    let base = (blaze_int::Cast::<u64, u32>::truncate(seed)) * 100;

    // All payloads live in the frame through both commit paths and the seal oracle.
    let mut expected = blaze_own::FixedVec::<(Key, &[u8]), 26>::new();
    for i in 0..12u32 {
        let k = key(1000 + base + i);
        let v = root.alloc_slice_fill_with(700 + blaze_int::idx(i) * 53, |_| (i * 31 + blaze_int::Cast::<u64, u32>::truncate(seed)).to_le_bytes()[0]);
        v[0] = must_ok(u8::try_from(i), "value fits u8");
        must_ok(expected.push((k, v)), "twelve store puts");
    }
    // External worker batch, including a 10 KiB record larger than piece_bytes.
    let mut batch = Batch::new(Namespace::LOCAL);
    for i in 0..6u32 {
        let k = key(2000 + base + i);
        let v = if i == 0 {
            root.alloc_slice_fill_with(10_333, |j| (j * 17 + blaze_int::Cast::<u64, usize>::truncate(seed)).to_le_bytes()[0])
        } else {
            root.alloc_slice_fill_with(1_300 + blaze_int::idx(i) * 211, |j| (j * 13 + blaze_int::idx(i)).to_le_bytes()[0])
        };
        batch.put(k, TAG, v).map_err(|why| super::oracle_text("batch put", why))?;
        must_ok(expected.push((k, v)), "six batch puts");
    }
    // Lent records share their immutable bytes with the expected values.
    let lent_recs: &[LentRecord<'_>] = root.alloc_slice_fill_with(8, |i| {
        let k = key(3000 + base + must_ok(u32::try_from(i), "value fits u32"));
        let bytes: &[u8] = root.alloc_slice_fill_with(1_900 + i * 173, |j| (j * 7 + blaze_int::Cast::<u64, usize>::truncate(seed)).to_le_bytes()[0]);
        must_ok(expected.push((k, bytes)), "eight lent records");
        LentRecord { key: k, namespace: Namespace::LOCAL, tag: TAG, bytes, crc: record_crc(&k.0, TAG, bytes), refresh: false }
    });

    // Meter every seg-* WriteAt during streamed commit via `Sim` + `Meter`.
    let mut sim = Sim::new(seed.wrapping_add(17), Faults::default());
    let mut actors = [Actor::new(cfg(1, 2, true, &root), &root, plant)];
    settle(&mut sim, &mut actors);
    actors[0].store.set_stream_commits(true);
    actors[0].store.set_commit_piece_bytes(piece_bytes);
    actors[0].store.map_all_for_maintenance(sim.wall_ns(), &mut actors[0].effects).map_err(|why| super::oracle_text("map_all", why))?;
    settle(&mut sim, &mut actors);
    let mut meter = Meter::default();
    let mut done = Default::default();
    for (k, v) in expected.iter().take(12) {
        actors[0].store.put(*k, Namespace::LOCAL, TAG, v).map_err(|why| super::oracle_text("plain put", why))?;
    }
    meter.on = true;
    actors[0]
        .store
        .commit_records(&[&batch], lent_recs, sim.wall_ns(), &mut actors[0].effects)
        .map_err(|why| super::oracle_text("commit_records", why))?;
    loop {
        for e in &actors[0].effects {
            meter.asked(e);
        }
        sim.submit(&mut actors[0].effects);
        if sim.in_flight() == 0 {
            break;
        }
        sim.poll(&mut done, Deadline::after(sim.now(), Duration::from_secs(60)));
        let wall = sim.wall_ns();
        for c in done.drain(..) {
            meter.done(c.tag.0);
            actors[0].store.complete_with_par(c, wall, &[&batch], lent_recs, &Serial, &mut actors[0].effects);
        }
    }
    meter.on = false;
    if let Some(why) = actors[0].store.broken() {
        return Err(format!("plain broken: {why}"));
    }
    let committed = actors[0].store.take_committed().ok_or("commit did not settle")?.map_err(|why| super::oracle_text("commit err", why))?;
    if meter.total <= window_cap {
        return Err("fixture too small".into());
    }
    if meter.alive_most > window_cap {
        return Err("the commit meter: peak in-flight payload bytes exceeded cap".into());
    }
    if meter.write_most > blaze_int::Cast::<usize, u64>::widen(piece_bytes) {
        return Err("the commit meter: single WriteAt exceeded piece_bytes".into());
    }
    // Verify byte-for-byte equality with `seal_segment`!
    let refs = root.alloc_slice_from_iter(expected.iter().map(|(k, v)| (RecordRef { key: k.0, tag: TAG }, *v)));
    let mut sealed_bytes = Vec::new_in(&root);
    let _described = seal_segment(Namespace::LOCAL, refs, &mut sealed_bytes).map_err(|why| super::oracle_text("seal_segment", why))?;
    let seg_id = committed.segments.first().copied().ok_or("no segment committed")?;
    let seg_path = format!("plain/seg-{seg_id:016x}");
    let disk = sim.contents(&must_some(FileName::new(&seg_path), "seg path"));
    if disk.as_slice() != sealed_bytes.as_slice() {
        return Err("segment bytes mismatch vs seal_segment".into());
    }

    // Also run `Driven::commit_records` end-to-end and verify every record reads back equal!
    let mut driven = match Driven::with(Sim::new(seed, Faults::default()), Path::new("/sim"), cfg(1, 1, true, &root), &root) {
        Ok(store) => store,
        Err(why) => return Err(super::oracle_text("driven open", why)),
    };
    driven.core_mut().set_commit_piece_bytes(piece_bytes);
    for (k, v) in expected.iter().take(12) {
        driven.put(*k, Namespace::LOCAL, TAG, v).map_err(|why| super::oracle_text("driven put", why))?;
    }
    driven.commit_records(&[&batch], lent_recs).map_err(|why| super::oracle_text("driven commit", why))?;
    for (k, v) in expected.iter() {
        let got = driven.get(k).map_err(|why| super::oracle_text("get", why))?.ok_or("missing key")?;
        if driven.got(got).bytes != *v {
            return Err("record payload mismatch".into());
        }
    }
    Ok(())
}

#[test]
fn streamed_commit_stays_within_window_and_matches_seal_segment() {
    for seed in 0..8 {
        if let Err(why) = run_commit_meter_case(seed, Plant::None) {
            panic!("seed {seed}: {why}");
        }
    }
}

#[test]
fn the_commit_meter_catches_an_unbounded_window() {
    let mut caught = None;
    for seed in 0..8 {
        if let Err(why) = run_commit_meter_case(seed, Plant::CommitWholeWindow) {
            assert!(why.contains("the commit meter"), "seed {seed}: planted unbounded commit failed another check first: {why}");
            caught = Some(why);
            break;
        }
    }
    assert!(caught.is_some(), "no seed of 8 caught an unbounded commit window");
}

#[test]
fn reused_semi_join_tracks_dead_resurrection_without_touching_live_roots() {
    let root = test_root();
    let mut c = cfg(1, 1, false, &root);
    c.liveness = super::core::Liveness::Reached;
    let sim = Sim::new(77, Faults::default());
    let mut store = must_ok(Driven::with(sim, Path::new("/sim"), c, &root), "open store");
    store.disable_auto_merge();

    // 1. Commit an unrooted (dead) record in its own segment.
    let dead_k = key(90_001);
    must_ok(store.put(dead_k, Namespace::LOCAL, TAG, b"dead-record"), "put dead");
    let dead_commit = must_ok(store.commit_with(&[]), "commit dead");
    let dead_seg_id = dead_commit.segments[0];

    // 2. Commit 16 unrelated indexed roots (`other-0`..`other-15`) + one `checkout` root with
    //    two page indexes (`idx_a`, `idx_b`).
    let mut other_sample = key(0);
    for r in 0..16u32 {
        let mut keys = [key(0); 8];
        for (j, slot) in keys.iter_mut().enumerate() {
            let k = key(1_000 + r * 100 + must_ok(u32::try_from(j), "value fits u32"));
            if r == 7 && j == 3 {
                other_sample = k;
            }
            must_ok(store.put(k, Namespace::LOCAL, TAG, &[must_ok(u8::try_from(r), "value fits u8"), must_ok(u8::try_from(j), "value fits u8"), 42]), "put other");
            *slot = k;
        }
        let idx = must_ok(store.index(&keys), "other index");
        must_ok(store.root_through(&format!("other-{r}"), &[idx], super::core::ROOT_LIFE_NS), "other root");
    }
    let ka1 = key(50_001);
    let ka2 = key(50_002);
    let kb1 = key(50_003);
    let kb2 = key(50_004);
    for (k, v) in [(ka1, b"a1"), (ka2, b"a2"), (kb1, b"b1"), (kb2, b"b2")] {
        must_ok(store.put(k, Namespace::LOCAL, TAG, v), "put checkout");
    }
    let idx_a = must_ok(store.index(&[ka1, ka2]), "idx_a");
    let idx_b = must_ok(store.index(&[kb1, kb2]), "idx_b");
    must_ok(store.root_through("checkout", &[idx_a, idx_b], super::core::ROOT_LIFE_NS), "checkout root");
    let live_commit = must_ok(store.commit_with(&[]), "commit live");
    let live_seg_id = live_commit.segments[0];

    // 3. Incremental edit on `checkout`: replace `idx_b` with `idx_b2` reusing live `kb1` (from
    //    replaced `idx_b`), live `other_sample` (from `other-7`), and one brand-new record.
    //    Every reused key is already live, so ZERO committed segments should be marked touched.
    let kb3 = key(50_005);
    must_ok(store.put(kb3, Namespace::LOCAL, TAG, b"b3"), "put kb3");
    let idx_b2 = must_ok(store.index(&[kb1, other_sample, kb3]), "idx_b2");
    must_ok(store.root_through("checkout", &[idx_a, idx_b2], super::core::ROOT_LIFE_NS), "update checkout");
    let inc = must_ok(store.commit_with(&[]), "commit incremental");
    let live_touched = must_some(store.core().segment_touched(live_seg_id), "live seg");
    assert_ne!(live_touched, inc.generation, "already-live keys must not touch their segment");
    let dead_touched = must_some(store.core().segment_touched(dead_seg_id), "dead seg");
    assert_ne!(dead_touched, inc.generation, "unreferenced dead segment must not be touched");

    // 4. Resurrect `dead_k` via a new index on `checkout`: `dead_seg_id` MUST be marked touched
    //    at this generation so any concurrent sweep slice on it aborts.
    let idx_resurrect = must_ok(store.index(&[dead_k, kb3]), "idx_resurrect");
    must_ok(store.root_through("checkout", &[idx_a, idx_resurrect], super::core::ROOT_LIFE_NS), "resurrect root");
    let res = must_ok(store.commit_with(&[]), "commit resurrection");
    let dead_touched = must_some(store.core().segment_touched(dead_seg_id), "dead seg after");
    assert_eq!(dead_touched, res.generation, "resurrected dead key must mark its segment touched");
}

#[test]
fn reverse_reach_probes_only_pending_keys_after_reopen() {
    let mut baseline = None;
    for count in [10u32, 100] {
        let root = test_root();
        let mut c = cfg(1, 1, false, &root);
        c.liveness = super::core::Liveness::Reached;
        let sim = Sim::new(781, Faults::default());
        let mut store = must_ok(Driven::with(sim, Path::new("/sim"), c, &root), "open");
        store.disable_auto_merge();
        let pending = [key(1001), key(1002), key(1003)];
        for k in pending.into_iter().chain([key(1004), key(1005), key(1006)]) {
            must_ok(store.put(k, Namespace::LOCAL, TAG, b"dead"), "put unrooted");
        }
        let dead = must_ok(store.commit_with(&[]), "commit unrooted").segments[0];
        // Expire position zero, so shifting the suffix would charge every unrelated root.
        let short_key = key(1007);
        must_ok(store.put(short_key, Namespace::LOCAL, TAG, b"short"), "put expiring leaf");
        let short_index = must_ok(store.index(&[short_key]), "short index");
        must_ok(store.root_through("short", &[short_index], 1_000_000_000), "short lease");
        let short = must_ok(store.commit_with(&[]), "commit short lease").segments[0];
        for n in 0..count {
            let k = key(n);
            must_ok(store.put(k, Namespace::LOCAL, TAG, &n.to_le_bytes()), "put leaf");
            let name = format!("other-{n}");
            if n % 4 == 0 {
                let index = must_ok(store.index(&[k]), "index");
                must_ok(store.root_through(&name, &[index], super::core::ROOT_LIFE_NS), "indexed root");
            } else if n % 4 == 1 {
                must_ok(store.root(&name, &[k]), "direct root");
            } else {
                let singleton = if n % 4 == 2 { k } else { must_ok(store.index(&[k]), "standalone index") };
                store.core_mut().set_foreign_root_for_test(&name, singleton, super::core::ROOT_LIFE_NS);
            }
        }
        let live = must_ok(store.commit_with(&[]), "commit unrelated roots").segments[0];
        let mut c = cfg(2, 1, false, &root);
        c.liveness = super::core::Liveness::Reached;
        let mut store = must_ok(Driven::with(store.into_driver(), Path::new("/sim"), c, &root), "reload index");
        store.disable_auto_merge();
        let start = store.core().reverse_work();
        must_ok(store.root("resurrect", &pending), "root dead keys");
        let before = store.core().reverse_probes();
        let after = must_ok(store.commit_with(&[]), "commit resurrection");
        assert_eq!(store.core().reverse_probes(), (before.0 + pending.len(), before.1), "{count} unrelated roots");
        assert_eq!(store.core().segment_touched(dead), Some(after.generation));
        assert_ne!(must_some(store.core().segment_touched(live), "live segment"), after.generation);
        let reopened = store.core().reverse_work() - start;

        // Replace one indexed root. Its leaf becomes dead while another root
        // still witnesses key(1). Both segments must be handled independently.
        let start = store.core().reverse_work();
        must_ok(store.root("other-0", &[key(1), key(1004)]), "replace indexed root");
        let replaced = must_ok(store.commit_with(&[]), "publish replacement");
        assert_eq!(store.core().segment_touched(dead), Some(replaced.generation));
        assert_ne!(store.core().segment_touched(live), Some(replaced.generation));
        let replacement = store.core().reverse_work() - start;

        let start = store.core().reverse_work();
        must_ok(store.root("after-replacement", &[key(0), key(1005)]), "recover former leaf");
        let restored = must_ok(store.commit_with(&[]), "commit after replacement");
        assert_eq!(store.core().segment_touched(live), Some(restored.generation));
        assert_eq!(store.core().segment_touched(dead), Some(restored.generation));
        let post_replacement = store.core().reverse_work() - start;
        assert_eq!(store.core().reverse_probes().1, before.1, "replacement must retain coverage");

        assert_eq!(store.core().roots_expiring().first().map(|row| row.0.as_str()), Some("short"));
        store.driver().advance(Duration::from_secs(2));
        let start = store.core().reverse_work();
        must_ok(store.root("recover-short", &[short_key]), "recover expired leaf");
        let before_expiry = store.core().reverse_probes();
        let expired = must_ok(store.commit_with(&[]), "prune expired witness");
        let expiry = store.core().reverse_work() - start;
        assert_eq!(store.core().root_target("short"), None);
        assert_eq!(store.core().segment_touched(short), Some(expired.generation));
        let pruned = store.core().reverse_probes();
        assert_eq!(pruned, (before_expiry.0 + 1, before_expiry.1), "expiry must retain coverage");

        let start = store.core().reverse_work();
        assert_eq!(store.core().root_named("other-2"), Some(key(2)));
        must_ok(store.root("after-expiry", &[key(1006), key(2)]), "dead leaf and surviving singleton");
        let last = must_ok(store.commit_with(&[]), "commit after expiry");
        assert_eq!(store.core().segment_touched(dead), Some(last.generation));
        assert_eq!(store.core().reverse_probes(), (pruned.0 + 2, pruned.1));
        let post_expiry = store.core().reverse_work() - start;

        let work = [reopened, replacement, post_replacement, expiry, post_expiry];
        // Each edit names at most three leaves and one prior root.
        // Allow all mapping retries, but no work proportional to unrelated rows.
        assert!(work.iter().all(|&units| (1..=128).contains(&units)), "query work {work:?}");
        // Expiry updates the rank tree, whose height can differ between runs.
        let before_expiry = [reopened, replacement, post_replacement];
        if let Some(smaller) = baseline {
            assert_eq!(before_expiry, smaller, "extra unrelated roots must add no query work before expiry");
        } else {
            baseline = Some(before_expiry);
        }
    }
}

#[test]
fn root_row_work_is_independent_of_early_removal_batches() {
    let root = test_root();
    let mut c = cfg(1, 1, false, &root);
    c.liveness = super::core::Liveness::Reached;
    let mut store = must_ok(Driven::with(Sim::new(788, Faults::default()), Path::new("/sim"), c, &root), "open");
    store.disable_auto_merge();
    for n in 0..63u32 {
        let leaf = key(n);
        must_ok(store.put(leaf, Namespace::LOCAL, TAG, &n.to_le_bytes()), "put leaf");
        must_ok(store.root(&format!("rank-{n}"), &[leaf]), "root leaf");
    }
    must_ok(store.commit_with(&[]), "publish roots");
    let rows = store.core().roots();
    assert_eq!(rows.len(), 63);
    let (tail, expected) = must_some(rows.last(), "last root");
    let start = store.core().reverse_work();
    assert_eq!(store.core().root_named(tail), Some(*expected));
    assert_eq!(store.core().reverse_work() - start, 0, "dense slots need no rank probes");

    // Stay below the checkpoint limit. Slot 62 has five set bits, so its
    // exclusive prefix always takes five probes even as its manifest row shifts.
    for (name, _) in rows.iter().take(24) {
        store.unroot(name);
        must_ok(store.commit_with(&[]), "remove first surviving root");
        assert_eq!(store.core().root_named(name), None);
        let start = store.core().reverse_work();
        assert_eq!(store.core().root_named(tail), Some(*expected));
        assert_eq!(store.core().reverse_work() - start, 5, "lookup after removing {name}");
    }

    // Appending slot 63 creates a node covering the entire sparse prefix.
    must_ok(store.root("bridge", &[key(60), key(61)]), "append slot 63");
    must_ok(store.commit_with(&[]), "publish bridge");
    let last = must_ok(store.root("last", &[key(61), key(62)]), "append slot 64");
    must_ok(store.commit_with(&[]), "publish last");
    let start = store.core().reverse_work();
    assert_eq!(store.core().root_named("last"), Some(last));
    assert_eq!(store.core().reverse_work() - start, 1);

    // Retiring 33 of 65 slots in total should restore dense positions.
    for (name, _) in rows.iter().skip(24).take(9) {
        store.unroot(name);
    }
    must_ok(store.commit_with(&[]), "compact root positions");
    let start = store.core().reverse_work();
    assert_eq!(store.core().root_named("last"), Some(last));
    assert_eq!(store.core().reverse_work() - start, 0);
}

#[test]
fn reverse_reach_replacing_one_shared_leaf_witness_has_bounded_work() {
    let mut baseline = None;
    for count in [10u32, 100] {
        let root = test_root();
        let mut c = cfg(1, 1, false, &root);
        c.liveness = super::core::Liveness::Reached;
        let mut store = must_ok(Driven::with(Sim::new(787, Faults::default()), Path::new("/sim"), c, &root), "open");
        store.disable_auto_merge();
        let shared = key(2001);
        must_ok(store.put(shared, Namespace::LOCAL, TAG, b"shared"), "shared leaf");
        let segment = must_ok(store.commit_with(&[]), "isolate shared leaf").segments[0];
        for n in 0..count {
            // Distinct root keys force one posting per witness, even after alias coalescing.
            let unique = key(n);
            must_ok(store.put(unique, Namespace::LOCAL, TAG, &n.to_le_bytes()), "private leaf");
            must_ok(store.root(&format!("witness-{n}"), &[shared, unique]), "share leaf");
        }
        must_ok(store.commit_with(&[]), "publish witnesses");
        let start = store.core().reverse_work();
        must_ok(store.root("witness-0", &[key(0)]), "replace one witness");
        must_ok(store.commit_with(&[]), "remove one posting");
        let work = store.core().reverse_work() - start;
        assert!((1..=128).contains(&work), "replacement work {work}");
        if let Some(smaller) = baseline {
            assert_eq!(work, smaller, "unrelated witnesses must add no removal work");
        } else {
            baseline = Some(work);
        }
        let before = store.core().reverse_probes();
        must_ok(store.root("reuse", &[shared]), "reuse shared leaf");
        let commit = must_ok(store.commit_with(&[]), "verify remaining witnesses");
        assert_eq!(store.core().reverse_probes(), (before.0 + 1, before.1));
        assert_ne!(must_some(store.core().segment_touched(segment), "shared segment"), commit.generation);
    }
}

#[test]
fn reverse_reach_expires_tied_leases_but_keeps_a_live_alias() {
    let root = test_root();
    let mut c = cfg(1, 1, false, &root);
    c.liveness = super::core::Liveness::Reached;
    let mut store = must_ok(Driven::with(Sim::new(785, Faults::default()), Path::new("/sim"), c, &root), "open");
    store.disable_auto_merge();
    let shared = key(1501);
    let dead = key(1502);
    must_ok(store.put(shared, Namespace::LOCAL, TAG, b"shared"), "put shared leaf");
    let live_segment = must_ok(store.commit_with(&[]), "isolate shared leaf").segments[0];
    must_ok(store.put(dead, Namespace::LOCAL, TAG, b"short"), "put expiring leaf");
    // Expire the first representative, so verification must find its surviving alias.
    let alias = must_ok(store.root_for("alias", &[shared], 1_000_000_000), "short alias");
    let permanent = must_ok(store.root("permanent", &[shared]), "permanent root");
    assert_eq!(alias, permanent);
    must_ok(store.root_for("short", &[dead], 1_000_000_000), "short root");
    let dead_segment = must_ok(store.commit_with(&[]), "publish tied leases").segments[0];
    let rows = store.core().roots_expiring();
    let expiry = |name: &str| must_some(rows.iter().find(|row| row.0 == name), "lease row").2;
    assert_eq!(expiry("alias"), expiry("short"));

    store.driver().advance(Duration::from_secs(2));
    must_ok(store.root("recover", &[shared, dead]), "recover both leaves");
    let before = store.core().reverse_probes();
    let commit = must_ok(store.commit_with(&[]), "expire both short leases");
    assert_eq!(store.core().reverse_probes(), (before.0 + 2, before.1));
    assert_eq!(store.core().root_named("alias"), None);
    assert_eq!(store.core().root_named("short"), None);
    assert_eq!(store.core().root_named("permanent"), Some(permanent));
    assert_eq!(store.core().segment_touched(dead_segment), Some(commit.generation));
    assert_ne!(must_some(store.core().segment_touched(live_segment), "live segment"), commit.generation);
}

#[test]
fn reverse_reach_rejects_a_posting_for_an_opaque_root() {
    use super::sidecar::{SidecarBuilder, root_filter_digest};
    use crate::ribbon::Width;

    let root = test_root();
    let mut c = cfg(1, 1, false, &root);
    c.liveness = super::core::Liveness::Reached;
    let mut store = must_ok(Driven::with(Sim::new(786, Faults::default()), Path::new("/sim"), c, &root), "open");
    store.disable_auto_merge();
    let dead = key(1601);
    let opaque = key(1602);
    must_ok(store.put(dead, Namespace::LOCAL, TAG, b"dead"), "put dead leaf");
    let segment = must_ok(store.commit_with(&[]), "commit unrooted").segments[0];
    must_ok(store.put(opaque, Namespace::LOCAL, TAG, &dead.0.0), "put opaque bytes");
    store.core_mut().set_foreign_root_for_test("opaque", opaque, super::core::ROOT_LIFE_NS);
    must_ok(store.commit_with(&[]), "publish opaque root");

    // Forge a CRC-valid direct-key posting without changing the manifest or its coverage.
    let mut builder = SidecarBuilder::with_width(2, Width::Ten);
    builder.insert(&opaque.0.0);
    builder.insert(&dead.0.0);
    let forged = builder.finish(&root_filter_digest(&opaque.0)).with_reach(opaque.0, &[], &dead.0.0);
    let mut sim = store.into_driver();
    let file = must_some(FileName::new("plain/ribbon"), "ribbon path");
    // The first complete reverse frame wins over later duplicates.
    let mut bytes = forged.as_slice().to_vec();
    bytes.extend_from_slice(&sim.contents(&file));
    sim.change(&file, &bytes);

    let mut c = cfg(2, 1, false, &root);
    c.liveness = super::core::Liveness::Reached;
    let mut store = must_ok(Driven::with(sim, Path::new("/sim"), c, &root), "reload forged posting");
    store.disable_auto_merge();
    assert_eq!(store.core().root_named("opaque"), Some(opaque));
    must_ok(store.root("recover", &[dead]), "recover dead leaf");
    let before = store.core().reverse_probes();
    let commit = must_ok(store.commit_with(&[]), "commit resurrection");
    let after = store.core().reverse_probes();
    assert!(after.0 > before.0, "probe the forged posting");
    assert!(after.1 > before.1, "opaque bytes cannot certify reachability");
    assert_eq!(store.core().segment_touched(segment), Some(commit.generation));
}

#[test]
fn reverse_reach_rechecks_a_crc_valid_forged_leaf() {
    use blaze_ids::crc32c;
    use super::sidecar::{FLAG_REVERSE, MAGIC, RECORD_HEADER};

    let root = test_root();
    let mut c = cfg(1, 1, false, &root);
    c.liveness = super::core::Liveness::Reached;
    let mut store = must_ok(Driven::with(Sim::new(784, Faults::default()), Path::new("/sim"), c, &root), "open");
    store.disable_auto_merge();
    let dead = key(1401);
    let live = key(1402);
    must_ok(store.put(dead, Namespace::LOCAL, TAG, b"dead"), "put dead leaf");
    let segment = must_ok(store.commit_with(&[]), "commit unrooted").segments[0];
    must_ok(store.put(live, Namespace::LOCAL, TAG, b"live"), "put live leaf");
    let index = must_ok(store.index(&[live]), "live index");
    let witness = must_ok(store.root_through("live", &[index], super::core::ROOT_LIFE_NS), "live root");
    must_ok(store.commit_with(&[]), "publish witness");

    // The frame contains exactly the root, its sole index and its sole leaf.
    // Keep both the coverage certificate and the authoritative records intact.
    let mut sim = store.into_driver();
    let file = must_some(FileName::new("plain/ribbon"), "ribbon path");
    let mut bytes = sim.contents(&file);
    let at = must_some(bytes.windows(RECORD_HEADER).position(|head| {
        head.starts_with(&MAGIC) && head[8..40] == witness.0.0 && head[56..60] == FLAG_REVERSE.to_le_bytes()
    }), "persisted reverse frame");
    let body = at + RECORD_HEADER;
    let leaf = body + 64;
    let end = leaf + 32;
    assert_eq!(bytes[leaf..end], live.0.0);
    bytes[leaf..end].copy_from_slice(&dead.0.0);
    let crc = crc32c::extend(crc32c::crc32c(&bytes[at..at + 60]), &bytes[body..end]);
    bytes[at + 60..body].copy_from_slice(&crc.to_le_bytes());
    sim.change(&file, &bytes);

    let mut c = cfg(2, 1, false, &root);
    c.liveness = super::core::Liveness::Reached;
    let mut store = must_ok(Driven::with(sim, Path::new("/sim"), c, &root), "reload forged posting");
    store.disable_auto_merge();
    must_ok(store.root("resurrect", &[dead]), "resurrect dead leaf");
    let before = store.core().reverse_probes();
    let commit = must_ok(store.commit_with(&[]), "commit resurrection");
    let after = store.core().reverse_probes();
    assert!(after.0 > before.0, "probe the CRC-valid candidate");
    assert!(after.1 > before.1, "reject its claim and fall back to exact traversal");
    assert_eq!(store.core().segment_touched(segment), Some(commit.generation));
}

#[test]
fn reverse_reach_tracks_replacement_and_the_last_alias() {
    let root = test_root();
    let mut c = cfg(1, 1, false, &root);
    c.liveness = super::core::Liveness::Reached;
    let mut store = must_ok(Driven::with(Sim::new(783, Faults::default()), Path::new("/sim"), c, &root), "open");
    store.disable_auto_merge();
    let old = key(1301);
    let new = key(1302);
    must_ok(store.put(old, Namespace::LOCAL, TAG, b"old"), "old leaf");
    must_ok(store.root("main", &[old]), "first name");
    must_ok(store.root("alias", &[old]), "second name");
    let segment = must_ok(store.commit_with(&[]), "publish aliases").segments[0];
    must_ok(store.put(new, Namespace::LOCAL, TAG, b"new"), "new leaf");
    must_ok(store.root("main", &[new]), "replace first name");
    must_ok(store.commit_with(&[]), "publish replacement");
    must_ok(store.root("both", &[old, new]), "share leaves");
    let shared = must_ok(store.commit_with(&[]), "reuse via alias");
    assert_ne!(must_some(store.core().segment_touched(segment), "old segment"), shared.generation);
    store.unroot("alias");
    store.unroot("both");
    must_ok(store.commit_with(&[]), "drop final witnesses");

    let mut c = cfg(2, 1, false, &root);
    c.liveness = super::core::Liveness::Reached;
    let mut store = must_ok(Driven::with(store.into_driver(), Path::new("/sim"), c, &root), "reload");
    must_ok(store.root("again", &[old, new]), "restore both");
    let before = store.core().reverse_probes();
    let restored = must_ok(store.commit_with(&[]), "resurrect old leaf");
    let after = store.core().reverse_probes();
    assert!(after.0 > before.0);
    assert_eq!(after.1, before.1);
    assert_eq!(store.core().segment_touched(segment), Some(restored.generation));
}

#[test]
fn reverse_reach_ignores_expired_witnesses_and_rejects_damaged_frames() {
    use blaze_ids::crc32c;
    use super::sidecar::{FLAG_COVERAGE, FLAG_REVERSE, MAGIC, RECORD_HEADER};

    // Keep the expired and shared leaves in different segments so a missed
    // shared witness cannot be hidden by a legitimate resurrection touch.
    for (damage, expire) in [
        ("intact", false), ("intact", true),
        ("torn", false), ("corrupt", false), ("stale generation", false), ("wrong roots", false),
        ("torn", true), ("corrupt", true), ("stale generation", true), ("wrong roots", true),
    ] {
        let root = test_root();
        let mut c = cfg(1, 1, false, &root);
        c.liveness = super::core::Liveness::Reached;
        let sim = Sim::new(782, Faults::default());
        let mut store = must_ok(Driven::with(sim, Path::new("/sim"), c, &root), "open");
        store.disable_auto_merge();
        let expired = key(1201);
        let shared = key(1202);
        must_ok(store.put(expired, Namespace::LOCAL, TAG, b"expired"), "put expiring leaf");
        let index = must_ok(store.index(&[expired]), "short index");
        must_ok(store.root_through("short", &[index], 1_000_000_000), "short lease");
        let short = must_ok(store.commit_with(&[]), "commit short lease").segments[0];
        must_ok(store.put(shared, Namespace::LOCAL, TAG, b"shared"), "put shared leaf");
        let index = must_ok(store.index(&[shared]), "long index");
        let long_root = must_ok(store.root_through("long", &[index], super::core::ROOT_LIFE_NS), "long lease");
        let long = must_ok(store.commit_with(&[]), "commit long lease").segments[0];
        let mut sim = store.into_driver();
        if damage != "intact" {
            let file = must_some(FileName::new("plain/ribbon"), "ribbon path");
            let mut bytes = sim.contents(&file);
            let start = must_some(bytes.windows(RECORD_HEADER).position(|head| {
                head.starts_with(&MAGIC) && head[8..40] == long_root.0.0 && head[56..60] == FLAG_REVERSE.to_le_bytes()
            }), "persisted reverse witness");
            let body = start + RECORD_HEADER;
            if damage == "torn" {
                bytes.truncate(body + 1);
            } else if damage == "corrupt" {
                bytes[body] ^= 1;
            } else {
                // A stale but internally valid certificate must miss even when
                // all individual postings are intact and pass their own CRCs.
                let at = must_some(bytes.windows(RECORD_HEADER).rposition(|head| {
                    head.starts_with(&MAGIC) && head[56..60] == FLAG_COVERAGE.to_le_bytes()
                }), "coverage certificate");
                let payload = at + RECORD_HEADER;
                let changed = if damage == "wrong roots" { at + 8 } else { payload };
                bytes[changed] ^= 1;
                let crc = crc32c::extend(crc32c::crc32c(&bytes[at..at + 60]), &bytes[payload..payload + 16]);
                bytes[at + 60..payload].copy_from_slice(&crc.to_le_bytes());
            }
            sim.change(&file, &bytes);
        }
        let mut c = cfg(2, 1, false, &root);
        c.liveness = super::core::Liveness::Reached;
        let mut store = must_ok(Driven::with(sim, Path::new("/sim"), c, &root), "reload witnesses");
        store.disable_auto_merge();
        if expire {
            store.driver().advance(Duration::from_secs(2));
        }
        must_ok(store.root("new", &[expired, shared]), "reuse both leaves");
        let before = store.core().reverse_probes();
        let commit = must_ok(store.commit_with(&[]), "commit after expiry");
        let after = store.core().reverse_probes();
        if damage != "intact" {
            assert!(after.1 > before.1, "{damage} record must trigger fallback");
        }
        let touched = must_some(store.core().segment_touched(short), "short-lived segment");
        assert_eq!(touched == commit.generation, expire, "{damage}");
        if !expire && damage == "intact" {
            assert_eq!(after, (before.0 + 2, before.1), "both leaves have live witnesses");
        }
        assert_ne!(must_some(store.core().segment_touched(long), "shared segment"), commit.generation, "{damage}");
    }
}

#[test]
fn root_reach_ribbon_and_replaced_index_hints_preserve_exact_touches_across_reopen() {
    let root = test_root();
    let mut c = cfg(1, 1, false, &root);
    c.liveness = super::core::Liveness::Reached;
    let sim = Sim::new(88, Faults::default());
    let mut store = must_ok(Driven::with(sim, Path::new("/sim"), c, &root), "open store");
    store.disable_auto_merge();

    // 1. Commit a dead record in its own segment, plus a dead index naming it (not rooted).
    let dead_k = key(95_001);
    must_ok(store.put(dead_k, Namespace::LOCAL, TAG, b"dead-record-ribbon"), "put dead");
    let bogus_dead_idx = must_ok(store.index(&[dead_k]), "dead index");
    let dead_commit = must_ok(store.commit_with(&[]), "commit dead");
    let dead_seg_id = dead_commit.segments[0];

    // 2. Commit a large indexed shard (>= 16 indexes so a persistent root reach filter is built)
    //    plus a second large shard holding unrelated keys.
    let mut shard0 = [key(0); 20];
    let mut shard1 = [key(0); 20];
    let mut kept_k = key(0);
    for i in 0..20usize {
        let i32_v = must_ok(u32::try_from(i), "value fits u32");
        let k0 = key(10_000 + i32_v * 2);
        let k1 = key(10_000 + i32_v * 2 + 1);
        must_ok(store.put(k0, Namespace::LOCAL, TAG, &i32_v.to_le_bytes()), "put s0a");
        must_ok(store.put(k1, Namespace::LOCAL, TAG, &(i32_v + 100).to_le_bytes()), "put s0b");
        if i == 11 {
            kept_k = k0;
        }
        shard0[i] = must_ok(store.index(&[k0, k1]), "s0 idx");

        let u0 = key(20_000 + i32_v * 2);
        let u1 = key(20_000 + i32_v * 2 + 1);
        must_ok(store.put(u0, Namespace::LOCAL, TAG, &(i32_v + 200).to_le_bytes()), "put s1a");
        must_ok(store.put(u1, Namespace::LOCAL, TAG, &(i32_v + 300).to_le_bytes()), "put s1b");
        shard1[i] = must_ok(store.index(&[u0, u1]), "s1 idx");
    }
    must_ok(store.root_through("ws.reach.00", &shard0, super::core::ROOT_LIFE_NS), "root s0");
    must_ok(store.root_through("ws.reach.01", &shard1, super::core::ROOT_LIFE_NS), "root s1");
    must_ok(store.root_through("ws.reach.delta", &[], super::core::ROOT_LIFE_NS), "root delta");
    let base_commit = must_ok(store.commit_with(&[]), "commit shards");
    let live_seg_id = base_commit.segments[0];

    // 3. Reopen the store from disk so root filters are loaded from the `ribbon` sidecar.
    let sim = store.into_driver();
    let mut c2 = cfg(2, 1, false, &root);
    c2.liveness = super::core::Liveness::Reached;
    let mut store = must_ok(Driven::with(sim, Path::new("/sim"), c2, &root), "reopen store");
    store.disable_auto_merge();

    // 4. Incremental delta edit reusing `kept_k` from `shard0[11]`, passing `shard0[11]` as a
    //    replaced-index hint: zero segments should be marked touched.
    let fresh_k = key(30_001);
    must_ok(store.put(fresh_k, Namespace::LOCAL, TAG, b"fresh-val"), "put fresh");
    let delta_idx = must_ok(store.index(&[kept_k, fresh_k]), "delta idx");
    store.hint_replaced_indexes(&[shard0[11]]);
    must_ok(store.root_through("ws.reach.delta", &[delta_idx], super::core::ROOT_LIFE_NS), "delta");
    let inc = must_ok(store.commit_with(&[]), "commit delta");
    assert_ne!(must_some(store.core().segment_touched(live_seg_id), "live seg"), inc.generation, "already-live key must not touch its segment");
    assert_ne!(must_some(store.core().segment_touched(dead_seg_id), "dead seg"), inc.generation, "unreferenced dead segment must not be touched");

    // 5. Soundness control: resurrect `dead_k` while passing an UNROOTED `bogus_dead_idx` as a
    //    hint — `reused` must verify hints against live unexpired roots, ignore `bogus_dead_idx`,
    //    and STILL mark `dead_seg_id` touched.
    let res_idx = must_ok(store.index(&[dead_k, fresh_k]), "resurrect idx");
    store.hint_replaced_indexes(&[bogus_dead_idx]);
    must_ok(store.root_through("ws.reach.delta", &[res_idx], super::core::ROOT_LIFE_NS), "delta res");
    let res = must_ok(store.commit_with(&[]), "commit resurrection");
    assert_eq!(must_some(store.core().segment_touched(dead_seg_id), "dead seg"), res.generation, "bogus unrooted hint must never suppress touching a dead segment");
}
