//! A [`Driver`] on the real file system: a few threads run blocking calls, and the thread that
//! polls keeps the timers. Portable: the reference the other drivers are tested against. Two
//! appends to one file in flight at once may land in either order, as with any asynchronous
//! driver; a state machine that needs their order waits for the first.
//!
//! What may wait on a peer for as long as the peer likes (a process, a listen, a receive, a
//! send, a connect, a watch on Linux) is an errand, run by a pool of threads that grows to the
//! most errands at once and keeps them: a warm driver starts no thread. A process's input and
//! output are one poll loop on its errand's thread, not a thread per pipe.
//!
//! Every thread tells the driver through one mailbox, a queue under a lock that never blocks
//! the teller; the polling thread takes everything in it at once, swapping its queue for an
//! empty one, so neither side allocates once both have grown to the most told between polls.
//! What the driver says itself (a failure it sees at once, a timer, a watch's end on macOS)
//! goes straight to its own list of ready completions.
//!
//! Sockets, spawns, listens and watches are the driver's, in slabs ([`tagged::Tagged`] where a
//! tag names them): a [`crate::Conn`] is a slab handle's bits, so a stale one is detected, and
//! what a thread tells of an entry carries its handle, so a completion of one that was
//! replaced or ended is dropped rather than told as another's.

use std::{
    collections::VecDeque,
    io,
    path::{Path, PathBuf},
    sync::Arc,
    thread::JoinHandle,
    time::{Duration, Instant},
};

use crate::lock::{Lock, LockGuard, Signal};

#[cfg(target_os = "linux")]
use std::alloc::Global;

#[cfg(unix)]
use blaze_mem::{Slab, Tag as MemTag};
use blaze_own::Share;

use crate::{
    Completion, Confine, Done, Driver, Effect, IoError, Tag,
    descriptors::Descriptors,
    fs,
    wait::Deadline,
    wheel::{self, Wheel},
};

/// Tags in flight at once a driver makes room for before it grows.
const RESERVE: usize = 256;

/// Stopped watches kept for the next.
#[cfg(any(target_os = "linux", target_os = "macos"))]
const SPARE: usize = 16;

/// The most connections at once.
#[cfg(unix)]
const CONNECTIONS: u32 = 1 << 20;

/// Why a process or a socket fails here.
#[cfg(windows)]
const UNIX_ONLY: &str = "processes and sockets are built on Unix only; Windows' are lane usercode's (AppContainer and job objects)";

// The driver handles these directly. Shared by both file dispatch paths.
macro_rules! driver_effects {
    () => {
        Effect::Timer { .. }
        | Effect::Watch { .. }
        | Effect::Journal { .. }
        | Effect::Unwatch { .. }
        | Effect::Flush { .. }
        | Effect::Spawn { .. }
        | Effect::Kill { .. }
        | Effect::Listen { .. }
        | Effect::Unlisten { .. }
        | Effect::Connect { .. }
        | Effect::Recv { .. }
        | Effect::Send { .. }
        | Effect::Hangup { .. }
        | Effect::Pressure { .. }
        | Effect::Bind { .. }
        | Effect::SendTo { .. }
        | Effect::RecvFrom { .. }
        | Effect::Unbind { .. }
        | Effect::Resolve { .. }
        | Effect::ReadStdin { .. }
        | Effect::WriteOut { .. }
        | Effect::Now { .. }
        | Effect::Random { .. }
        | Effect::Roots { .. }
    };
}

/// Values in slots of their own, each named by a [`Tag`] and by a generational handle: what a
/// driver keeps of the spawns, watches and listens in flight. A handle of one removed, or
/// replaced by another of its tag, names nothing.
/// File calls made on the asker's own thread: [`inline::Inline`], what a native driver whose
/// file calls are this module's blocking calls hands out ([`crate::Driver::inline_files`]).
pub mod inline;
/// Which lane of file threads an effect waits in: the kqueue driver's dispatcher, sans IO.
pub mod lanes;
/// How the kqueue driver's file threads open the file of an effect a kept descriptor serves.
#[cfg(target_os = "macos")]
#[expect(unsafe_code, reason = "mmap of a kept descriptor, under Effect::Map's contract")]
pub mod opening;
/// A thread's QoS class on macOS, and the guard that holds a stretch of work at one.
#[cfg(target_os = "macos")]
#[expect(unsafe_code, reason = "pthread_get_qos_class_np and pthread_set_qos_class_self_np of the calling thread")]
pub mod qos;

pub(crate) mod tagged {
    use blaze_hash::{FixedState, Map, MapOpts};
    use blaze_mem::{Slab, Tag as MemTag};
    use std::alloc::Global;

    use crate::Tag;

    /// The most in flight at once.
    const MOST: u32 = 1 << 20;

    pub(crate) struct Entry<T> {
        tag: Tag,
        value: T,
    }

    pub(crate) type Id<T> = blaze_mem::Handle<Entry<T>>;

    pub(crate) struct Tagged<T> {
        slab: Slab<Entry<T>>,
        by_tag: Map<Tag, Id<T>, FixedState, Global>,
    }

    impl<T> Tagged<T> {
        /// Room for `reserve` tags before the map grows; the slab's room is reserved address
        /// space, committed as it fills.
        pub(crate) fn new(reserve: usize) -> Tagged<T> {
            // alloc: none, address space reserved.
            let slab = match Slab::new(MOST, MemTag::Io) {
                Ok(it) => it,
                Err(error) => {
                    // This infallible table has the same allocation contract as its Map.
                    // Keep the OS cause even when the requested layout itself overflowed.
                    use std::{alloc::{Layout, handle_alloc_error}, io::Write as _};
                    let _ = writeln!(std::io::stderr(), "reserving driver tags: {error}");
                    let count = usize::try_from(MOST).unwrap_or(usize::MAX);
                    let layout = Layout::array::<Entry<T>>(count).unwrap_or_else(|_| Layout::new::<Entry<T>>());
                    handle_alloc_error(layout)
                }
            };
            // alloc: once per driver, the room of the tags in flight at once.
            let by_tag = Map::new(MapOpts { hasher: FixedState, alloc: Global, capacity: Some(reserve) });
            Tagged { slab, by_tag }
        }

        /// `value` as `tag`'s, and the value `tag` named before, whose handle names nothing
        /// now.
        pub(crate) fn insert(&mut self, tag: Tag, value: T) -> (Id<T>, Option<T>) {
            let old = self.remove(tag);
            let id = self.slab.insert(Entry { tag, value });
            self.by_tag.insert(tag, id);
            (id, old)
        }

        pub(crate) fn id(&self, tag: Tag) -> Option<Id<T>> {
            self.by_tag.get(&tag).copied()
        }

        pub(crate) fn get(&self, tag: Tag) -> Option<&T> {
            self.slab.get(self.id(tag)?).map(|it| &it.value)
        }

        pub(crate) fn get_mut(&mut self, tag: Tag) -> Option<&mut T> {
            let id = self.id(tag)?;
            self.slab.get_mut(id).map(|it| &mut it.value)
        }

        pub(crate) fn remove(&mut self, tag: Tag) -> Option<T> {
            let id = self.by_tag.remove(&tag)?;
            self.slab.remove(id).map(|it| it.value)
        }

        pub(crate) fn by_id(&self, id: Id<T>) -> Option<(Tag, &T)> {
            self.slab.get(id).map(|it| (it.tag, &it.value))
        }

        pub(crate) fn by_id_mut(&mut self, id: Id<T>) -> Option<(Tag, &mut T)> {
            self.slab.get_mut(id).map(|it| (it.tag, &mut it.value))
        }

        /// The value `id` names, taken out with its tag.
        pub(crate) fn remove_id(&mut self, id: Id<T>) -> Option<(Tag, T)> {
            let entry = self.slab.remove(id)?;
            if self.by_tag.get(&entry.tag) == Some(&id) {
                self.by_tag.remove(&entry.tag);
            }
            Some((entry.tag, entry.value))
        }

        /// In slot order: the same for the same inserts and removes.
        pub(crate) fn iter(&self) -> impl Iterator<Item = (Id<T>, Tag, &T)> {
            self.slab.iter().map(|(id, it)| (id, it.tag, &it.value))
        }

        #[cfg(target_os = "macos")]
        pub(crate) fn iter_mut(&mut self) -> impl Iterator<Item = (Id<T>, Tag, &mut T)> {
            self.slab.iter_mut().map(|(id, it)| (id, it.tag, &mut it.value))
        }

        pub(crate) fn len(&self) -> usize {
            self.slab.len()
        }

        pub(crate) fn is_empty(&self) -> bool {
            self.slab.is_empty()
        }

        pub(crate) fn clear(&mut self) {
            self.slab.clear();
            self.by_tag.clear();
        }
    }

    #[cfg(test)]
    mod tests {
        use blaze_hash::{FixedState, Map, MapOpts};
        use std::alloc::Global;

        use super::Tagged;
        use crate::{Tag, sim::Rng};

        #[test]
        fn tagged_answers_as_a_map_of_tags_did() {
            for seed in 0..50 {
                let mut rng = Rng::new(seed);
                let mut tagged = Tagged::new(4);
                let mut model: Map<Tag, u64, FixedState, Global> = Map::new(MapOpts { hasher: FixedState, alloc: Global, capacity: None });
                let mut ids = Vec::new();
                for step in 0..2000u64 {
                    let tag = Tag(rng.below(16));
                    match rng.below(4) {
                        0 | 1 => {
                            let (id, old) = tagged.insert(tag, step);
                            assert_eq!(old, model.insert(tag, step), "seed {seed} step {step}");
                            ids.push(id);
                        }
                        2 => assert_eq!(
                            tagged.remove(tag),
                            model.remove(&tag),
                            "seed {seed} step {step}"
                        ),
                        _ if !ids.is_empty() => {
                            let id = ids[rng.below(ids.len() as u64) as usize];
                            let live = tagged.by_id(id).map(|(tag, &value)| (tag, value));
                            if let Some((tag, value)) = live {
                                assert_eq!(
                                    model.get(&tag),
                                    Some(&value),
                                    "seed {seed} step {step}"
                                );
                                assert_eq!(tagged.id(tag), Some(id), "seed {seed} step {step}");
                                if rng.one_in(2) {
                                    assert_eq!(tagged.remove_id(id), Some((tag, value)));
                                    model.remove(&tag);
                                }
                            }
                        }
                        _ => {}
                    }
                    assert_eq!(tagged.len(), model.len(), "seed {seed} step {step}");
                    assert_eq!(tagged.get(tag), model.get(&tag), "seed {seed} step {step}");
                }
            }
        }

        #[test]
        fn a_warm_tagged_allocates_nothing() {
            let mut tagged = Tagged::new(64);
            for n in 0..64 {
                tagged.insert(Tag(n), n);
            }
            tagged.clear();
            blaze_alloc_count::assert_at_most(0, "a warm insert, lookup and remove", || {
                for n in 0..64 {
                    let (id, _) = tagged.insert(Tag(n), n);
                    assert_eq!(tagged.by_id(id), Some((Tag(n), &n)));
                }
                for n in 0..64 {
                    assert_eq!(tagged.remove(Tag(n)), Some(n));
                }
            });
        }
    }
}

#[cfg(unix)]
use tagged::Id;
use tagged::Tagged;

fn lock<T>(mutex: &Lock<T>) -> LockGuard<'_, T> {
    mutex.lock()
}

/// A queue many threads put into and one or a few take from, under a lock. A put never
/// blocks, and wakes a taker only when one waits.
struct Mailbox<T> {
    state: Lock<Inbox<T>>,
    ready: Signal,
}

struct Inbox<T> {
    items: VecDeque<T>,
    waiting: usize,
    closed: bool,
}

impl<T> Mailbox<T> {
    fn new(room: usize) -> Mailbox<T> {
        // alloc: once per driver, the room of what is told between two polls.
        let items = VecDeque::with_capacity(room);
        let state = Lock::new("core.threads.inbox", Inbox { items, waiting: 0, closed: false });
        state.prewarm_contention();
        Mailbox {
            state,
            ready: Signal::new("core.threads.inbox_ready"),
        }
    }

    /// `item` put in, or back once the mailbox is closed.
    fn push(&self, item: T) -> Result<(), T> {
        let mut state = lock(&self.state);
        if state.closed {
            return Err(item);
        }
        state.items.push_back(item);
        if state.waiting > 0 {
            self.ready.notify_one();
        }
        Ok(())
    }

    /// The next item, waiting for one; `None` once it is closed and empty.
    fn pop(&self) -> Option<T> {
        let mut state = lock(&self.state);
        loop {
            if let Some(item) = state.items.pop_front() {
                return Some(item);
            }
            if state.closed {
                return None;
            }
            state.waiting += 1;
            // wakes: a push and the queue's close each notify `ready`; a worker serves until `closed`
            self.ready.wait(&mut state);
            state.waiting -= 1;
        }
    }

    /// Everything in it moved to `into`, waiting up to `wait` for something when it is empty:
    /// swapped for `into`'s queue when that is empty, so both keep their room.
    fn take_all(&self, into: &mut VecDeque<T>, wait: Duration) {
        let mut state = lock(&self.state);
        if state.items.is_empty() && !state.closed && !wait.is_zero() {
            state.waiting += 1;
            self.ready.wait_while_for(&mut state, |it| it.items.is_empty() && !it.closed, wait);
            state.waiting -= 1;
        }
        match into.is_empty() {
            true => core::mem::swap(&mut state.items, into),
            false => into.append(&mut state.items),
        }
    }

    fn close(&self) {
        lock(&self.state).closed = true;
        self.ready.notify_all();
    }
}

/// What a thread tells the driver.
enum Told {
    /// A completion that ends the effect of its tag.
    Done(Completion),
    /// What a watch of FSEvents' heard: a batch of the watch's, or a flush's end.
    #[cfg(target_os = "macos")]
    Heard(Completion),
    /// What the watch `watch` heard, or its end.
    #[cfg(target_os = "linux")]
    Watch { watch: Id<Watching>, completion: Completion },
    /// A successful flush depends on delivery of the preceding watch batches.
    #[cfg(target_os = "linux")]
    Flushed { watch: Id<Watching>, tag: Tag },
    /// How the watch `watch` started: in place, or failed. Told before anything it hears.
    #[cfg(target_os = "linux")]
    Started { watch: Id<Watching>, started: io::Result<()> },
    /// The spawn `spawn` ended.
    #[cfg(unix)]
    Exited { spawn: Id<Arc<Life>>, completion: Completion },
    #[cfg(unix)]
    Connected { tag: Tag, socket: crate::net::Socket },
    /// A connection the listen `listen` accepted.
    #[cfg(unix)]
    Accepted { listen: Id<Listening>, tag: Tag, socket: crate::net::Socket },
    /// The listen `listen` ended.
    #[cfg(unix)]
    Listened { listen: Id<Listening>, completion: Completion },
}

/// What the driver's threads share with it.
struct Shared {
    root: PathBuf,
    done: Mailbox<Told>,
    files: Mailbox<Effect>,
    #[cfg(unix)]
    errands: Lock<Errands>,
    #[cfg(unix)]
    errand: Signal,
    #[cfg(test)]
    off: OffThread,
    /// The descriptors the threads keep for reads into memory: a file opened once.
    descriptors: Descriptors,
}

/// What the driver's threads allocated, for the allocation-budget tests: each file effect and
/// each errand is measured on the thread that runs it, and what a completion carries apart.
#[cfg(test)]
#[derive(Default)]
struct OffThread {
    allocations: core::sync::atomic::AtomicU64,
    payload: core::sync::atomic::AtomicU64,
}

impl Shared {
    /// Runs `f`, a file effect or an errand: counted in the allocation-budget tests.
    #[inline]
    fn counted<R>(&self, f: impl FnOnce() -> R) -> R {
        #[cfg(test)]
        {
            let (result, used) = blaze_alloc_count::measure(f);
            self.off.allocations.fetch_add(used.allocations, core::sync::atomic::Ordering::Relaxed);
            result
        }
        #[cfg(not(test))]
        f()
    }

    /// Runs `f`, which makes what a completion carries: counted apart in the
    /// allocation-budget tests.
    #[inline]
    #[cfg(unix)]
    fn payload<R>(&self, f: impl FnOnce() -> R) -> R {
        #[cfg(test)]
        {
            let (result, used) = blaze_alloc_count::measure(f);
            self.off.payload.fetch_add(used.allocations, core::sync::atomic::Ordering::Relaxed);
            result
        }
        #[cfg(not(test))]
        f()
    }
}

pub struct Threads {
    start: Instant,
    /// The machine's boot, read once as the driver is made ([`crate::Driver::boot`]).
    boot: Result<crate::Boot, crate::NoBoot>,
    shared: Arc<Shared>,
    /// What the threads told, taken from their mailbox at once.
    inbox: VecDeque<Told>,
    /// Completions to hand out at the next poll, in order.
    ready: Vec<Completion>,
    /// How many of `ready` end an effect in flight.
    ready_ends: usize,
    workers: io::Result<Vec<JoinHandle<()>>>,
    /// By ticks since `start`.
    timers: Wheel<Tag>,
    watches: Tagged<Watching>,
    /// Stopped watches kept for the next.
    #[cfg(target_os = "linux")]
    spare: Vec<Arc<linux::Control>>,
    /// Watches whose errand has not yet told how they started ([`Told::Started`]): a start
    /// is a walk of the tree under inotify, run on the errand, never on the submitting thread.
    #[cfg(target_os = "linux")]
    starting: Vec<Starting>,
    /// Effects that wait for a start ([`Threads::holds`]), in the order they were submitted:
    /// counted in flight, and submitted again as a start is told.
    #[cfg(target_os = "linux")]
    held: Vec<Effect>,
    /// A test's hold on the walks of watches' starts ([`crate::watch::Gate`]), each errand
    /// given a handle of it.
    #[cfg(all(test, target_os = "linux"))]
    walk_gate: crate::watch::Gate,
    #[cfg(target_os = "macos")]
    spare: Vec<crate::fsevents::Watch<Sink>>,
    /// Flushes a watch being stopped had not told.
    #[cfg(target_os = "macos")]
    untold: Vec<Tag>,
    // dyn: the platform's sandbox, given by whoever owns it; called once per spawn.
    confine: Option<Arc<dyn Confine>>,
    /// Where each sandboxed spawn gets a directory of its own: the root, or the directory
    /// [`Threads::scratch`] made.
    spawn_dirs: Arc<Path>,
    #[cfg(unix)]
    spawns: Tagged<Arc<Life>>,
    #[cfg(unix)]
    listens: Tagged<Listening>,
    /// Each connection's [`crate::Conn`] is its handle's bits.
    #[cfg(unix)]
    conns: Result<Slab<Connection>, blaze_mem::MemError>,
    /// The file locks of [`Effect::Lock`], each taken as it is asked for.
    locks: crate::locks::Locks,
    /// The datagrams, the standard streams, the clock and randomness ([`crate::host`]).
    #[cfg(unix)]
    host: crate::host::Host,
    in_flight: usize,
}

/// Where the host's effects are told: the driver's mailbox.
#[cfg(unix)]
struct HostSink(Arc<Shared>);

#[cfg(unix)]
impl crate::host::Sink for HostSink {
    fn tell(&self, completion: Completion) {
        // A closed mailbox is a driver dropped: nobody asks any more.
        _ = self.0.done.push(Told::Done(completion));
    }
}

impl Threads {
    /// A driver whose files are under `root`, with `threads` threads for blocking calls.
    pub fn new(root: impl Into<PathBuf>, threads: usize) -> Threads {
        // alloc: once per driver, the state its threads share.
        let shared = Arc::new(Shared {
            root: root.into(),
            done: Mailbox::new(RESERVE),
            files: Mailbox::new(RESERVE),
            #[cfg(unix)]
            // alloc: once per driver, the room of the errands asked for at once.
            errands: Lock::new("core.threads.errands", Errands { errands: VecDeque::with_capacity(RESERVE), idle: 0, closed: false }),
            #[cfg(unix)]
            errand: Signal::new("core.threads.errand_ready"),
            #[cfg(test)]
            off: OffThread::default(),
            descriptors: Descriptors::new(),
        });
        // alloc: once per driver, shared with each spawn's errand.
        let spawn_dirs: Arc<Path> = Arc::from(shared.root.as_path());
        // clone: a count of the state the host's threads tell through; alloc: once per driver.
        #[cfg(unix)]
        let host = crate::host::Host::new(Arc::new(HostSink(Arc::clone(&shared))));
        // Construct the queue owner before starting workers.
        let mut driver = Threads {
            start: Instant::now(),
            boot: crate::boot::system(),
            shared,
            // alloc: once per driver, swapped with the mailbox's queue.
            inbox: VecDeque::with_capacity(RESERVE),
            // alloc: once per driver.
            ready: Vec::with_capacity(RESERVE),
            ready_ends: 0,
            workers: Ok(Vec::new()),
            timers: Wheel::new(),
            watches: Tagged::new(RESERVE),
            #[cfg(any(target_os = "linux", target_os = "macos"))]
            // alloc: once per driver.
            spare: Vec::with_capacity(SPARE),
            #[cfg(target_os = "linux")]
            starting: Vec::with_capacity_in(SPARE, Global),
            #[cfg(target_os = "linux")]
            held: Vec::new_in(Global),
            #[cfg(all(test, target_os = "linux"))]
            walk_gate: None,
            #[cfg(target_os = "macos")]
            // alloc: once per driver.
            untold: Vec::with_capacity(4),
            confine: None,
            spawn_dirs,
            locks: crate::locks::Locks::new(),
            #[cfg(unix)]
            host,
            #[cfg(unix)]
            spawns: Tagged::new(RESERVE),
            #[cfg(unix)]
            listens: Tagged::new(RESERVE),
            #[cfg(unix)]
            // alloc: none, address space reserved.
            conns: Slab::new(CONNECTIONS, MemTag::Io),
            in_flight: 0,
        };
        // Grow only as workers start. On failure, release any workers already
        // waiting and report the cause on file requests through the driver.
        let Ok(workers) = &mut driver.workers else { return driver };
        for n in 0..threads.max(1) {
            let worker = Arc::clone(&driver.shared); // clone: once per worker
            match std::thread::Builder::new()
                // alloc: once per worker, its name.
                .name(format!("blaze-io-{n}"))
                .spawn(move || work_on(&worker))
            {
                Ok(handle) => workers.push(handle),
                Err(error) => {
                    driver.shared.files.close();
                    for worker in workers.drain(..) {
                        _ = worker.join();
                    }
                    driver.workers = Err(error);
                    break;
                }
            }
        }
        driver
    }

    /// How many files the threads opened for reads into memory, and closed.
    pub fn opens(&self) -> crate::Opens {
        self.shared.descriptors.opens()
    }

    /// The table of kept descriptors, for the tests that count and bypass it.
    #[cfg(test)]
    pub(crate) fn descriptors(&self) -> &Descriptors {
        &self.shared.descriptors
    }

    /// The same driver, making the sandbox of each spawn whose sandbox is on with `confine`.
    // dyn: as `Threads::confine`.
    pub fn confined(mut self, confine: Arc<dyn Confine>) -> Threads {
        self.confine = Some(confine);
        self
    }

    /// The same driver, making each sandboxed spawn's own directory under `dir`, made here,
    /// as [`crate::Native`]'s other drivers do.
    pub fn scratch(mut self, dir: impl Into<PathBuf>) -> io::Result<Threads> {
        let dir = dir.into();
        std::fs::create_dir_all(&dir)?;
        // alloc: once per driver.
        self.spawn_dirs = Arc::from(dir);
        Ok(self)
    }

    /// The address the TCP listen `listen` was given (its port, where it asked for port 0);
    /// `None` for a Unix socket or a listen not in flight.
    #[cfg(unix)]
    pub fn local_addr(&self, listen: Tag) -> Option<core::net::SocketAddr> {
        self.listens.get(listen)?.local
    }

    /// What the driver's threads allocated since last asked, and how much of it completions
    /// carry.
    #[cfg(test)]
    pub(crate) fn off_thread(&self) -> (u64, u64) {
        use core::sync::atomic::Ordering;
        let off = &self.shared.off;
        (off.allocations.swap(0, Ordering::Relaxed), off.payload.swap(0, Ordering::Relaxed))
    }

    /// `completion`, which ends an effect in flight, for the next poll.
    fn end(&mut self, completion: Completion) {
        self.ready.push(completion);
        self.ready_ends += 1;
    }

    /// Says `done` of `tag`, an effect that ends as it is asked for.
    fn tell(&mut self, tag: Tag, done: Done) {
        self.in_flight += 1;
        self.end(Completion { tag, done });
    }

    fn fire_timers(&mut self) {
        let (ready, ends) = (&mut self.ready, &mut self.ready_ends);
        self.timers.advance(wheel::ticks(self.start.elapsed()), |_, tag| {
            ready.push(Completion { tag, done: Done::Fired });
            *ends += 1;
        });
    }

    /// Takes in what the threads told.
    fn take_told(&mut self) {
        while let Some(told) = self.inbox.pop_front() {
            self.took(told);
        }
    }

    fn took(&mut self, told: Told) {
        match told {
            Told::Done(completion) => self.end(completion),
            #[cfg(target_os = "macos")]
            Told::Heard(completion) => {
                if matches!(completion.done, Done::Flushed) {
                    self.end(completion);
                } else {
                    // A watch's batches are all taken in before it is stopped (`retire`).
                    self.ready.push(completion);
                }
            }
            #[cfg(target_os = "linux")]
            Told::Started { watch, started } => self.started(watch, started),
            #[cfg(target_os = "linux")]
            Told::Flushed { watch, tag } => {
                let done = if self.watches.by_id(watch).is_some() {
                    Done::Flushed
                } else {
                    // The replaced watch's batches were discarded too.
                    Done::Failed(IoError("the watch was replaced before the flush".into()))
                };
                self.end(Completion { tag, done });
            }
            #[cfg(target_os = "linux")]
            Told::Watch { watch, completion } => {
                // A watch replaced by another of its tag tells nothing more.
                if self.watches.by_id(watch).is_none() {
                    return;
                }
                if matches!(completion.done, Done::Changed { .. } | Done::Journaled(_)) {
                    self.ready.push(completion);
                } else {
                    if let Some((_, watching)) = self.watches.remove_id(watch) {
                        self.keep(watching.control);
                    }
                    self.end(completion);
                }
            }
            #[cfg(unix)]
            Told::Exited { spawn, completion } => {
                self.spawns.remove_id(spawn);
                self.end(completion);
            }
            #[cfg(unix)]
            Told::Connected { tag, socket } => {
                let done = match self.connection(socket) {
                    Ok(conn) => Done::Connected { conn },
                    Err(error) => Done::Failed(error),
                };
                self.end(Completion { tag, done });
            }
            #[cfg(unix)]
            Told::Accepted { listen, tag, socket } => {
                // Of a listen replaced by another of its tag: closed as it is dropped.
                if self.listens.by_id(listen).is_some() {
                    match self.connection(socket) {
                        Ok(conn) => self.ready.push(Completion { tag, done: Done::Accepted { conn } }),
                        Err(error) => {
                            // Failure ends the listen. Ignore its later worker completion.
                            if let Some((_, listening)) = self.listens.remove_id(listen) {
                                listening.stop();
                                self.end(Completion { tag, done: Done::Failed(error) });
                            }
                        }
                    }
                }
            }
            #[cfg(unix)]
            Told::Listened { listen, completion } => {
                if self.listens.remove_id(listen).is_some() {
                    self.end(completion);
                }
            }
        }
    }

    #[cfg(unix)]
    fn connection(&mut self, socket: crate::net::Socket) -> Result<crate::Conn, IoError> {
        // alloc: once per connection, shared with the errands that read and write it.
        let socket = Arc::new(socket);
        let conns = self.conns.as_mut().map_err(|error| IoError(error.to_string()))?;
        let id = conns.try_insert(Connection { socket }).map_err(|error| IoError(error.to_string()))?;
        Ok(crate::Conn(id.to_bits()))
    }

    #[cfg(unix)]
    fn socket(&self, conn: crate::Conn) -> Option<Arc<crate::net::Socket>> {
        // clone: the connection's socket, for the errand that reads or writes it.
        let Ok(conns) = &self.conns else { return None };
        conns.get(blaze_mem::Handle::from_bits(conn.0)).map(|it| Arc::clone(&it.socket))
    }

    #[cfg(unix)]
    fn dispatch(&mut self, errand: Errand) {
        dispatch(&self.shared, errand);
    }

    /// A stopped watch's control kept for the next, once its errand has let go of it.
    #[cfg(target_os = "linux")]
    fn keep(&mut self, control: Arc<linux::Control>) {
        if self.spare.len() < SPARE && Arc::strong_count(&control) == 1 {
            self.spare.push(control);
        }
    }

    /// Watches `dir` as `tag`, a journal of it from `since`. A watch of `tag` already ends
    /// first, telling nothing more. Returns at once, whatever the tree's size: the start (under
    /// inotify a walk of the whole tree) runs on the watch's errand, which tells it
    /// ([`Told::Started`]); until then a look under `dir` waits ([`Threads::holds`]) and so
    /// does a flush of the watch (its errand answers flushes only once it reads), so a change
    /// made after either is answered is heard.
    #[cfg(target_os = "linux")]
    fn watch(
        &mut self,
        dir: crate::DirName,
        since: Option<crate::Cursor>,
        tag: Tag,
    ) -> io::Result<()> {
        let starts = self.starting.len();
        if let Some(old) = self.watches.remove(tag) {
            old.control.stop();
            self.in_flight -= 1;
            // Even a failed start is ignored once its generation is replaced.
            // Take its pending flushes now, under the same lock as the worker.
            old.control.unanswered(|flush| {
                let done = Done::Failed(IoError("the watch was replaced before the flush".into()));
                self.end(Completion { tag: flush, done });
            });
            self.starting.retain(|it| it.tag != tag);
        }
        let replaced_start = self.starting.len() != starts;
        let result = self.start_watch(dir, since, tag);
        if replaced_start {
            // Check looks against the new watch set, even if setup failed.
            self.release_held();
        }
        result
    }

    #[cfg(target_os = "linux")]
    fn start_watch(
        &mut self,
        dir: crate::DirName,
        since: Option<crate::Cursor>,
        tag: Tag,
    ) -> io::Result<()> {
        // The inotify walk names each folder under a named one; bstd asks no journal on Linux
        // (it keeps none), so the root is refused by name ([`crate::journal::root_not_journaled`]'s rule).
        let crate::DirName::Named(dir) = dir else {
            return Err(io::Error::new(
                io::ErrorKind::Unsupported,
                "a journal of the driver's root: the threads driver journals named directories only on Linux",
            ));
        };
        let control = match self.spare.pop() {
            Some(control) => control,
            None => linux::Control::new()?,
        };
        control.reset();
        let first = since.as_ref().map(crate::journal::first_on_linux);
        // clone: the watch's control, kept by the driver.
        let (watch, _) = self.watches.insert(tag, Watching { control: control.clone() });
        #[cfg(test)]
        // clone: a test's gate, a handle of it for the errand.
        let gate = self.walk_gate.clone();
        #[cfg(not(test))]
        let gate = ();
        let errand = Errand::Watch {
            // clone: the watched directory, kept while the watch starts.
            dir: dir.clone(),
            journal: since.is_some(),
            control,
            tag,
            watch,
            gate,
        };
        self.starting.push(Starting { tag, watch, dir, first });
        self.in_flight += 1;
        self.dispatch(errand);
        Ok(())
    }

    /// Whether `effect` waits for a watch's start: a look at the disk at or under the directory
    /// of a watch whose errand has not yet told its start.
    ///
    /// The invariant: a look under a watched directory asked after its watch is answered only
    /// once the watch is in place, so a change made after the look was answered is heard
    /// ([`Effect::Watch`]'s guarantee). Tested by
    /// `the_threads_driver_holds_a_look_under_a_starting_watch`, whose control holds nothing.
    #[cfg(target_os = "linux")]
    fn holds(&self, effect: &Effect) -> bool {
        !self.starting.is_empty()
            && crate::watch::looks_under(effect, |name| {
                self.starting.iter().any(|it| crate::watch::is_under(name, it.dir.as_str()))
            })
    }

    /// The watch `watch` started as `started` says: in place (a journal's first batch told), or
    /// failed naming its directory. Then what was held for a start goes, in the order it was
    /// asked; what waits for a start still out is held again.
    #[cfg(target_os = "linux")]
    fn started(&mut self, watch: Id<Watching>, started: io::Result<()>) {
        let at = self.starting.iter().position(|it| it.watch.to_bits() == watch.to_bits());
        // Of a watch replaced by another of its tag meanwhile: nothing to tell.
        let Some(at) = at else { return };
        let Starting { tag, dir, first, .. } = self.starting.remove(at);
        match started {
            Ok(()) => {
                if let Some(first) = first {
                    self.ready.push(Completion { tag, done: first });
                }
            }
            Err(error) => {
                if let Some((_, watching)) = self.watches.remove_id(watch) {
                    let ready = &mut self.ready;
                    let ends = &mut self.ready_ends;
                    watching.control.unanswered(|flush| {
                        // alloc: an error path, a flush of a watch that never started.
                        let why = IoError(format!("watching {dir} failed before the flush"));
                        ready.push(Completion { tag: flush, done: Done::Failed(why) });
                        *ends += 1;
                    });
                    self.keep(watching.control);
                }
                // alloc: an error path.
                let why = IoError(format!("watching {dir}: {error}"));
                self.end(Completion { tag, done: Done::Failed(why) });
            }
        }
        self.release_held();
    }

    #[cfg(target_os = "linux")]
    fn release_held(&mut self) {
        if self.held.is_empty() {
            return;
        }
        let mut held = core::mem::take(&mut self.held);
        // Counted in flight as they were held; `submit` counts each again.
        self.in_flight -= held.len();
        self.submit(&mut held);
        if self.held.is_empty() {
            self.held = held;
        }
    }

    /// Watches `dir` as `tag`, a journal of it from `since`: on a stopped watch kept from an
    /// earlier one where there is one. A watch of `tag` already ends first, telling nothing
    /// more.
    #[cfg(target_os = "macos")]
    fn watch(
        &mut self,
        dir: crate::DirName,
        since: Option<crate::Cursor>,
        tag: Tag,
    ) -> io::Result<()> {
        if self.watches.get(tag).is_some() {
            self.retire(tag, false);
        }
        let watch = match self.spare.pop() {
            Some(watch) => watch,
            // clone: once per watch made, the state its sink tells into.
            None => crate::fsevents::Watch::new(Sink(Arc::clone(&self.shared)), &self.shared.root)?,
        };
        let (id, _) = self.watches.insert(tag, Watching(watch));
        let (_, Watching(watch)) = self.watches.by_id_mut(id)
            .ok_or_else(|| io::Error::other("new watch missing from driver"))?;
        let mut first = None;
        let started = match since {
            None => watch.start(&self.shared.root, dir, tag),
            Some(since) => watch.journal(&self.shared.root, dir, since, tag, |it| first = Some(it)),
        };
        let started = started.map(|()| first);
        match started {
            Ok(first) => {
                self.in_flight += 1;
                if let Some(first) = first {
                    // alloc: the batch's payload.
                    let done = Done::Journaled(Box::new(first));
                    self.ready.push(Completion { tag, done });
                }
                Ok(())
            }
            Err(error) => {
                let Some((_, Watching(watch))) = self.watches.remove_id(id) else { return Err(error) };
                if self.spare.len() < SPARE {
                    self.spare.push(watch);
                }
                Err(error)
            }
        }
    }

    /// Stops the watch of `tag` in place and takes it out: what it told is taken in first,
    /// then each flush it had not told fails, then its end, where `told`.
    #[cfg(target_os = "macos")]
    fn retire(&mut self, tag: Tag, told: bool) {
        let Some(Watching(watch)) = self.watches.get_mut(tag) else { return };
        let untold = &mut self.untold;
        watch.stop(|flush| untold.push(flush));
        #[cfg(test)]
        self.shared
            .off
            .allocations
            .fetch_add(watch.take_overhead(), core::sync::atomic::Ordering::Relaxed);
        self.shared.done.take_all(&mut self.inbox, Duration::ZERO);
        self.take_told();
        while let Some(flush) = self.untold.pop() {
            // alloc: an error path, a flush its watch ended before.
            let why = IoError("the watch ended before the flush".into());
            self.end(Completion { tag: flush, done: Done::Failed(why) });
        }
        match told {
            true => self.end(Completion { tag, done: Done::Unwatched }),
            false => self.in_flight -= 1,
        }
        let Some(Watching(watch)) = self.watches.remove(tag) else { return };
        if self.spare.len() < SPARE {
            self.spare.push(watch);
        }
    }

    /// Stops the watch of `tag`, whose errand tells its end: `false` for a watch not in flight.
    #[cfg(target_os = "linux")]
    fn unwatch(&mut self, tag: Tag) -> bool {
        let Some(watching) = self.watches.get(tag) else { return false };
        watching.control.stop();
        true
    }

    /// Stops the watch of `tag` and tells its end: `false` for a watch not in flight.
    #[cfg(target_os = "macos")]
    fn unwatch(&mut self, tag: Tag) -> bool {
        if self.watches.get(tag).is_none() {
            return false;
        }
        self.retire(tag, true);
        true
    }

    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    fn watch(
        &mut self,
        _: crate::DirName,
        since: Option<crate::Cursor>,
        _: Tag,
    ) -> io::Result<()> {
        Err(io::Error::new(
            io::ErrorKind::Unsupported,
            match since {
                None => {
                    "watching files is built on Linux (inotify, fanotify) and macOS (FSEvents) only"
                }
                Some(_) => {
                    "the threads driver reads journals of changes on Linux and macOS only; on \
                     Windows the USN journal is read by the IOCP driver"
                }
            },
        ))
    }

    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    fn unwatch(&mut self, _: Tag) -> bool {
        false
    }

    /// Asks the watch `watch` for a flush `tag`: `false` for a watch not in flight.
    #[cfg(target_os = "linux")]
    fn flush(&mut self, watch: Tag, tag: Tag) -> bool {
        let Some(watching) = self.watches.get(watch) else { return false };
        self.in_flight += 1;
        if !watching.control.flush(tag) {
            // alloc: an error path, a flush its watch ended before.
            let why = IoError("the watch ended before the flush".into());
            self.end(Completion { tag, done: Done::Failed(why) });
        }
        true
    }

    #[cfg(target_os = "macos")]
    fn flush(&mut self, watch: Tag, tag: Tag) -> bool {
        let Some(Watching(watching)) = self.watches.get(watch) else { return false };
        self.in_flight += 1;
        if let Err(error) = watching.flush(tag) {
            // alloc: an error path.
            let why = IoError(format!("flushing the watch: {error}"));
            self.end(Completion { tag, done: Done::Failed(why) });
        }
        true
    }

    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    fn flush(&mut self, _: Tag, _: Tag) -> bool {
        false
    }

    #[cfg(unix)]
    fn listen(&mut self, at: &crate::Address, options: &crate::sockopt::Tcp, tag: Tag) -> io::Result<()> {
        use std::os::fd::AsFd as _;
        let listener = crate::net::listen(&self.shared.root, at, options)?;
        let (read_end, write_end) = crate::raw::pipe()?;
        // Repeated unlisten requests must never block the driver on a full stop pipe.
        crate::raw::set_nonblocking(write_end.as_fd())?;
        listener.set_nonblocking(true)?;
        let local = listener.local_addr();
        let (listen, old) = self.listens.insert(tag, Listening { stop: write_end, local });
        if let Some(old) = old {
            old.stop();
            self.in_flight -= 1;
        }
        self.in_flight += 1;
        self.dispatch(Errand::Listen { listener, stop: read_end, tag, listen });
        Ok(())
    }
}

impl Drop for Threads {
    fn drop(&mut self) {
        // Processing a late Started while stopping watches must not resubmit
        // looks into the closed file queue. Their caller has gone away.
        #[cfg(target_os = "linux")]
        self.held.clear();
        self.shared.files.close();
        #[cfg(target_os = "linux")]
        for (_, _, watching) in self.watches.iter() {
            watching.control.stop();
        }
        #[cfg(target_os = "macos")]
        {
            for (_, _, Watching(watch)) in self.watches.iter_mut() {
                watch.stop(|_| {});
            }
            // Stopped in place: they may move now.
            self.watches.clear();
        }
        #[cfg(unix)]
        {
            for (_, _, listening) in self.listens.iter() {
                listening.stop();
            }
            for (_, _, life) in self.spawns.iter() {
                life.kill();
            }
            for (_, connection) in self.conns.iter().flat_map(|conns| conns.iter()) {
                _ = connection.socket.shutdown();
            }
            // What a watch or a listen holds (a socket's file, a watched tree) is let go of
            // before the driver is gone: their errands end once stopped.
            while !self.watches.is_empty() || !self.listens.is_empty() {
                self.shared.done.take_all(&mut self.inbox, Duration::from_secs(1));
                self.take_told();
            }
            let mut errands = lock(&self.shared.errands);
            errands.closed = true;
            drop(errands);
            self.shared.errand.notify_all();
        }
        self.shared.done.close();
        if let Ok(workers) = &mut self.workers {
            for worker in workers.drain(..) {
                let _ = worker.join();
            }
        }
    }
}

/// Runs the file effects this thread takes off the driver's queue until it is closed.
fn work_on(shared: &Shared) {
    while let Some(effect) = shared.files.pop() {
        if !work(shared, effect) {
            return;
        }
    }
}

/// Runs one file effect on an IO thread and tells the driver how it went. `false` once the
/// driver's mailbox is closed.
fn work(shared: &Shared, effect: Effect) -> bool {
    let tag = effect.tag();
    let done = shared.counted(|| {
        // alloc: an error's message.
        run(&shared.root, &shared.descriptors, effect)
            .unwrap_or_else(|error| Done::Failed(IoError(error.to_string())))
    });
    shared.done.push(Told::Done(Completion { tag, done })).is_ok()
}

/// `f` of `file` under `root`, joined in the thread's path buffer.
pub(crate) fn at<R>(
    root: &Path,
    file: &crate::FileName,
    f: impl FnOnce(&Path) -> io::Result<R>,
) -> io::Result<R> {
    blaze_mem::scratch::with_path(|path| {
        path.push(root);
        path.push(file.as_str());
        f(path)
    })
}

/// `f` of the directory `dir` under `root` ([`crate::DirName::Root`] is `root` itself), joined
/// in the thread's path buffer.
pub(crate) fn at_dir<R>(
    root: &Path,
    dir: &crate::DirName,
    f: impl FnOnce(&Path) -> io::Result<R>,
) -> io::Result<R> {
    blaze_mem::scratch::with_path(|path| {
        path.push(root);
        if let Some(name) = dir.name() {
            path.push(name.as_str());
        }
        f(path)
    })
}

/// A file effect done with blocking calls, for this driver's threads and for the drivers that
/// keep their file calls on threads. Allocates only what its completion carries. Reads into
/// memory read through `kept`'s descriptors; an effect that changes what is under a name closes
/// that name's descriptor once it is done, so the next read opens the file there then.
pub(crate) fn run(root: &Path, kept: &Descriptors, effect: Effect) -> io::Result<Done> {
    let changed = changes(&effect);
    let done = run_kept(root, kept, effect);
    for name in changed.iter().flatten() {
        kept.forget(name);
    }
    done
}

// Shared by the dispatcher and the outlined handlers so that a new effect
// must be assigned explicitly and cannot silently fall through a handler.
macro_rules! read_effects {
    () => {
        Effect::ReadAll { .. }
        | Effect::ReadLink { .. }
        | Effect::Read { .. }
        | Effect::ReadInto { .. }
        | Effect::ReadMany { .. }
    };
}

macro_rules! write_effects {
    () => {
        Effect::WriteFrom { .. }
        | Effect::Append { .. }
        | Effect::Sync { .. }
        | Effect::SyncExisting { .. }
        | Effect::SyncDir { .. }
        | Effect::Barrier { .. }
        | Effect::WriteBack { .. }
        | Effect::Truncate { .. }
        | Effect::TruncateExisting { .. }
        | Effect::Allocate { .. }
        | Effect::Discard { .. }
        | Effect::Write { .. }
        | Effect::WriteUnsynced { .. }
        | Effect::WriteAt { .. }
        | Effect::WriteMany { .. }
    };
}

macro_rules! metadata_effects {
    () => {
        Effect::Rename { .. }
        | Effect::RenameUnsynced { .. }
        | Effect::Swap { .. }
        | Effect::Mode { .. }
        | Effect::Seal { .. }
        | Effect::Private { .. }
        | Effect::Times { .. }
        | Effect::Clone { .. }
        | Effect::CopyData { .. }
        | Effect::Prewarm { .. }
        | Effect::ReadAdvise { .. }
        | Effect::Link { .. }
        | Effect::Stat { .. }
        | Effect::Lstat { .. }
    };
}

macro_rules! directory_effects {
    () => {
        Effect::Stamp { .. }
        | Effect::Entries { .. }
        | Effect::List { .. }
        | Effect::Remove { .. }
        | Effect::MakeDir { .. }
        | Effect::RemoveDir { .. }
        | Effect::Ancestors { .. }
        | Effect::Above { .. }
        | Effect::Map { .. }
        | Effect::MapWrite { .. }
    };
}

/// The names `effect` changes what is under: whose kept descriptors no longer read what the
/// name holds. A write in place (`WriteAt`, `WriteFrom`) changes the bytes of the inode a
/// descriptor reads, which it then reads too, so it closes none.
pub(crate) fn changes(effect: &Effect) -> [Option<crate::FileName>; 2] {
    // clone: each a refcount
    match effect {
        Effect::Write { file, .. }
        | Effect::WriteUnsynced { file, .. }
        | Effect::Truncate { file, .. }
        | Effect::TruncateExisting { file, .. }
        | Effect::SyncExisting { file, .. }
        | Effect::Allocate { file, .. }
        | Effect::Remove { file, .. }
        | Effect::Prewarm { file, .. } => [Some(file.share()), None],
        Effect::RemoveDir { dir, .. } => [Some(dir.share()), None],
        Effect::Rename { from, to, .. } | Effect::RenameUnsynced { from, to, .. } => {
            [Some(from.share()), Some(to.share())]
        }
        Effect::Swap { a, b, .. } => [Some(a.share()), Some(b.share())],
        Effect::Clone { to, .. } | Effect::CopyData { to, .. } | Effect::Link { to, .. } => {
            [Some(to.share()), None]
        }
        read_effects!()
        | driver_effects!()
        | Effect::Lock { .. }
        | Effect::Unlock { .. }
        | Effect::WriteFrom { .. }
        | Effect::Append { .. }
        | Effect::Sync { .. }
        | Effect::SyncDir { .. }
        | Effect::Barrier { .. }
        | Effect::WriteBack { .. }
        | Effect::Discard { .. }
        | Effect::WriteAt { .. }
        | Effect::WriteMany { .. }
        | Effect::Mode { .. }
        | Effect::Seal { .. }
        | Effect::Private { .. }
        | Effect::Times { .. }
        | Effect::ReadAdvise { .. }
        | Effect::Stat { .. }
        | Effect::Lstat { .. }
        | Effect::Stamp { .. }
        | Effect::Entries { .. }
        | Effect::List { .. }
        | Effect::MakeDir { .. }
        | Effect::Ancestors { .. }
        | Effect::Above { .. }
        | Effect::Map { .. }
        | Effect::MapWrite { .. } => [None, None],
    }
}

/// The most parts of one run read by one `preadv`: 1 KiB of `iovec`s on the stack, far below
/// `IOV_MAX` (1024 on Linux and macOS). A longer run is more calls of this many.
pub(crate) const RUN_MOST: usize = 64;

fn require_valid_span(valid: bool) -> io::Result<()> {
    if valid {
        Ok(())
    } else {
        Err(io::Error::new(io::ErrorKind::InvalidInput, "file span exceeds i64::MAX"))
    }
}

fn valid_part(part: &crate::ReadPart) -> bool {
    usize::try_from(part.into.len).is_ok_and(|len| crate::valid_positional_span(part.at, len))
}

/// The parts of an [`Effect::ReadMany`] read through `kept`'s descriptors, each part's `got`
/// set: a run of parts of one file, each at where the last ended, is one `preadv` on Unix. A
/// part fails alone: its span refused, its file missing, or the call of its run failed.
fn read_many(root: &Path, kept: &Descriptors, parts: &mut [crate::ReadPart], cache: crate::Cache) {
    let mut rest = parts;
    while let Some((part, tail)) = rest.split_first() {
        if let Err(error) = require_valid_span(valid_part(part)) {
            let Some((part, tail)) = rest.split_first_mut() else { break };
            part.got = crate::Got::Failed(part_error(part, &error));
            rest = tail;
            continue;
        }
        let mut count = 1;
        let mut next = part.at + u64::from(part.into.len);
        for other in tail.iter().take(RUN_MOST - 1) {
            if other.file != part.file || other.at != next || !valid_part(other) {
                break;
            }
            next += u64::from(other.into.len);
            count += 1;
        }
        let (run, remaining) = rest.split_at_mut(count);
        read_run(root, kept, run, cache);
        rest = remaining;
    }
}

/// One run of parts of one file, adjacent in it, read: its spans resolved (one refused fails
/// alone and splits the run), its file's kept descriptor taken once, and each stretch of
/// resolved spans read by one call.
fn read_run(root: &Path, kept: &Descriptors, run: &mut [crate::ReadPart], cache: crate::Cache) {
    use crate::{Got, ReadPart};
    let Some(first) = run.first() else { return };
    let file = first.file.share(); // clone: a refcount
    let opened = match kept.file(root, &file, cache) {
        Ok(opened) => opened,
        Err(error) => {
            for part in run.iter_mut() {
                part.got = Got::Failed(part_error(part, &error));
            }
            return;
        }
    };
    let mut resolved = [None; RUN_MOST];
    for (slot, part) in resolved.iter_mut().zip(run.iter_mut()) {
        match crate::spans::resolve(&part.into, &part.file, part.at, cache, "a batched read into memory of") {
            Ok(span) => *slot = Some(span),
            Err(why) => part.got = Got::Failed(why),
        }
    }
    // Each stretch of parts whose spans resolved, read by one call.
    let mut rest: &mut [ReadPart] = run;
    let mut entries = resolved.iter().take(rest.len()).peekable();
    while let Some(entry) = entries.next() {
        let Some(head) = *entry else {
            let Some((_, tail)) = rest.split_first_mut() else { break };
            rest = tail;
            continue;
        };
        let mut spans = [head; RUN_MOST];
        let mut count = 1;
        for slot in spans.iter_mut().skip(1) {
            let Some(Some(span)) = entries.peek().copied() else { break };
            *slot = *span;
            let _ = entries.next();
            count += 1;
        }
        // The iterator covers exactly one entry per remaining part.
        let (stretch, remaining) = rest.split_at_mut(count);
        let (spans, _) = spans.split_at(count);
        let read = read_stretch(&opened, stretch, spans, cache);
        match read {
            Ok(mut left) => {
                for (part, span) in stretch.iter_mut().zip(spans) {
                    let got = u32::try_from(left).unwrap_or(u32::MAX).min(part.into.len);
                    part.got = Got::Read(got);
                    left = left.saturating_sub(span.len());
                }
            }
            Err(error) => {
                for part in stretch.iter_mut() {
                    part.got = Got::Failed(part_error(part, &error));
                }
            }
        }
        rest = remaining;
    }
}

/// The parts of a stretch read into their spans, adjacent in the file from its first part's
/// offset: one `preadv` on Unix (more where it is cut short before the end); how many bytes in
/// all, fewer only at the file's end.
#[cfg(unix)]
fn read_stretch(
    opened: &std::fs::File,
    stretch: &[crate::ReadPart],
    spans: &[crate::spans::Resolved],
    cache: crate::Cache,
) -> io::Result<usize> {
    let Some(first) = stretch.first() else { return Ok(0) };
    crate::spans::read_run(opened, first.at, spans.iter().copied(), cache)
}

/// Windows and WASI have no `preadv` blaze calls: each part is one read of the kept descriptor.
#[cfg(not(unix))]
fn read_stretch(
    opened: &std::fs::File,
    stretch: &[crate::ReadPart],
    spans: &[crate::spans::Resolved],
    cache: crate::Cache,
) -> io::Result<usize> {
    let mut read = 0usize;
    for (part, &span) in stretch.iter().zip(spans) {
        let got = span.with_mut(|bytes| fs::read_into(opened, bytes, part.at, cache))?;
        read = read.checked_add(got).ok_or_else(|| io::Error::other("batched read length overflow"))?;
        if got < span.len() {
            break;
        }
    }
    Ok(read)
}

/// `error` of `part`, naming its file and offset.
fn part_error(part: &crate::ReadPart, error: &io::Error) -> IoError {
    // alloc: an error path.
    IoError(format!("{} at {} ({} bytes): {error}", part.file, part.at, part.into.len))
}

fn run_kept(root: &Path, kept: &Descriptors, effect: Effect) -> io::Result<Done> {
    match effect {
        read_effects!() => run_kept_read(root, kept, effect),

        write_effects!() => run_kept_write(root, effect),

        metadata_effects!() => run_kept_meta(root, effect),

        directory_effects!() => run_kept_dir_map(root, effect),

        Effect::Lock { .. } | Effect::Unlock { .. } => {
            Err(io::Error::other("file locks are kept by the driver, which takes each as it is asked for"))
        }
        driver_effects!() => Err(io::Error::other(
            "timers, watches, processes, sockets, the standard streams, the clock and \
             randomness are kept by the driver",
        )),
    }
}

#[inline(never)]
fn run_kept_read(root: &Path, kept: &Descriptors, effect: Effect) -> io::Result<Done> {
    match effect {
        Effect::ReadAll { file, .. } => match at(root, &file, |path| std::fs::read(path)) {
            Ok(bytes) => Ok(Done::Read(bytes)),
            // alloc: none, an empty read.
            Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(Done::Read(Vec::new())),
            Err(error) => Err(error),
        },
        Effect::ReadLink { file, .. } => read_link(root, &file),
        Effect::Read { file, at: from, len, .. } => {
            require_valid_span(crate::valid_positional_span(from, len))?;
            Ok(Done::Read(at(root, &file, |path| fs::read(path, from, len))?))
        }
        Effect::ReadInto { file, at: from, into, cache, priority, .. } => {
            let span = crate::spans::resolve(&into, &file, from, cache, "a read into memory of")
                // alloc: an error path.
                .map_err(|why| io::Error::other(why.0))?;
            // The kept descriptor: an open only at the file's first read (`descriptors`).
            let opened = kept.file(root, &file, cache)?;
            let read = at_priority(priority, || {
                span.with_mut(|bytes| fs::read_into(&opened, bytes, from, cache))
            })
            .map_err(|error| named(&file, &error))?;
            let len = u32::try_from(read).map_err(io::Error::other)?;
            Ok(Done::ReadInto { len })
        }
        Effect::ReadMany { mut parts, cache, priority, .. } => {
            at_priority(priority, || {
                read_many(root, kept, &mut parts, cache);
                Ok(())
            })?;
            Ok(Done::ReadMany(parts))
        }
        write_effects!()
        | metadata_effects!()
        | directory_effects!()
        | driver_effects!()
        | Effect::Lock { .. }
        | Effect::Unlock { .. } => Err(io::Error::other("unexpected effect dispatched to run_kept_read")),
    }
}

#[inline(never)]
fn run_kept_write(root: &Path, effect: Effect) -> io::Result<Done> {
    match effect {
        Effect::WriteFrom { file, at: offset, from, cache, .. } => {
            let span = crate::spans::resolve(&from, &file, offset, cache, "a write from memory to")
                // alloc: an error path.
                .map_err(|why| io::Error::other(why.0))?;
            at(root, &file, |path| {
                let opened = fs::open_positional(path, true, cache)?;
                span.with(|bytes| fs::write_from(&opened, bytes, offset))
            })
            .map_err(|error| named(&file, &error))?;
            Ok(Done::Written)
        }
        Effect::Append { file, bytes, .. } => at(root, &file, |path| {
            fs::append(path, &bytes)?;
            Ok(Done::Appended)
        }),
        Effect::Sync { file, .. } => at(root, &file, |path| {
            fs::sync(path)?;
            Ok(Done::Synced)
        }),
        Effect::SyncExisting { file, .. } => at(root, &file, |path| {
            fs::sync_existing(path)?;
            Ok(Done::Synced)
        }),
        Effect::SyncDir { dir, .. } => at_dir(root, &dir, |path| {
            fs::sync_dir(path)?;
            Ok(Done::Synced)
        }),
        Effect::Barrier { file, .. } => at(root, &file, |path| {
            fs::barrier(path)?;
            Ok(Done::Ordered)
        }),
        // Waited for on this thread; the asker waits for nothing, and nothing is durable.
        Effect::WriteBack { file, .. } => at(root, &file, |path| {
            fs::write_back(path)?;
            Ok(Done::WrittenBack)
        }),
        Effect::Truncate { file, len, .. } => at(root, &file, |path| {
            fs::truncate(path, len)?;
            Ok(Done::Truncated)
        }),
        Effect::TruncateExisting { file, len, .. } => at(root, &file, |path| {
            fs::truncate_existing(path, len)?;
            Ok(Done::Truncated)
        }),
        Effect::Allocate { file, len, .. } => at(root, &file, |path| {
            fs::allocate(path, len)?;
            Ok(Done::Allocated)
        })
        .map_err(|error| named(&file, &error)),
        Effect::Discard { file, offset, len, .. } => at(root, &file, |path| {
            fs::discard(path, offset, len)?;
            Ok(Done::Discarded)
        })
        .map_err(|error| named(&file, &error)),
        Effect::Write { file, bytes, .. } => at(root, &file, |path| {
            // durable: carries out `Effect::Write`, whose asker said why
            fs::write_atomically(path, &bytes)?;
            Ok(Done::Written)
        }),
        // No sync of the file or its directory: derived data, checked by its reader.
        Effect::WriteUnsynced { file, bytes, .. } => at(root, &file, |path| {
            fs::write_unsynced(path, &bytes)?;
            Ok(Done::Written)
        }),
        Effect::WriteAt { file, at: offset, bytes, .. } => at(root, &file, |path| {
            require_valid_span(crate::valid_positional_span(offset, bytes.len()))?;
            fs::write_at(path, offset, &bytes)?;
            Ok(Done::Written)
        }),
        Effect::WriteMany { file, at: offset, chunks, .. } => at(root, &file, |path| {
            require_valid_span(crate::valid_write_many(offset, &chunks))?;
            let bytes = fs::write_many(path, offset, &chunks)?;
            Ok(Done::WrittenMany { bytes })
        })
        .map_err(|error| named(&file, &error)),
        read_effects!()
        | metadata_effects!()
        | directory_effects!()
        | driver_effects!()
        | Effect::Lock { .. }
        | Effect::Unlock { .. } => Err(io::Error::other("unexpected effect dispatched to run_kept_write")),
    }
}

#[inline(never)]
fn run_kept_meta(root: &Path, effect: Effect) -> io::Result<Done> {
    match effect {
        Effect::Rename { from, to, .. } => at(root, &from, |from| {
            at(root, &to, |to| fs::rename(from, to))?;
            Ok(Done::Renamed)
        }),
        Effect::RenameUnsynced { from, to, .. } => at(root, &from, |from| {
            at(root, &to, |to| fs::rename_unsynced(from, to))?;
            Ok(Done::Renamed)
        }),
        Effect::Swap { a, b, .. } => at(root, &a, |pa| {
            at(root, &b, |pb| fs::swap(pa, pb))?;
            Ok(Done::Swapped)
        })
        .map_err(|error| io::Error::new(error.kind(), format!("swapping {a} and {b}: {error}"))),
        Effect::Mode { file, mode, .. } => at(root, &file, |path| {
            fs::set_mode(path, mode)?;
            Ok(Done::Moded)
        }),
        Effect::Seal { file, mode, .. } => at(root, &file, |path| {
            fs::seal(path, mode)?;
            Ok(Done::Moded)
        }),
        Effect::Private { dir, .. } => {
            Ok(Done::Private(at(root, &dir, |path| fs::private(path, &dir))?))
        }
        Effect::Times { file, modified_ns, .. } => at(root, &file, |path| {
            fs::set_times(path, modified_ns)?;
            Ok(Done::Timed)
        }),
        Effect::Clone { from, to, .. } => at(root, &from, |from| {
            at(root, &to, |to| fs::clone(from, to))?;
            Ok(Done::Cloned)
        }),
        Effect::CopyData { from, to, .. } => at(root, &from, |from| {
            let bytes = at(root, &to, |to| fs::copy_data(from, to))?;
            Ok(Done::Copied { bytes })
        }),
        Effect::Prewarm { like, file, .. } => at(root, &like, |like| {
            let bytes = at(root, &file, |file| fs::prewarm(like, file, crate::PREWARM_MOST))?;
            Ok(Done::Prewarmed { bytes })
        }),
        Effect::ReadAdvise { file, offset, len, .. } => at(root, &file, |path| {
            fs::read_advise(path, offset, len)?;
            Ok(Done::Advised)
        })
        .map_err(|error| named(&file, &error)),
        Effect::Link { from, to, .. } => at(root, &from, |from| {
            at(root, &to, |to| fs::link(from, to))?;
            Ok(Done::Linked)
        }),
        Effect::Stat { file, .. } => Ok(Done::Stat(at(root, &file, |path| fs::stat(path, true))?)),
        Effect::Lstat { file, .. } => {
            Ok(Done::Stat(at(root, &file, |path| fs::stat(path, false))?))
        }
        read_effects!()
        | write_effects!()
        | directory_effects!()
        | driver_effects!()
        | Effect::Lock { .. }
        | Effect::Unlock { .. } => Err(io::Error::other("unexpected effect dispatched to run_kept_meta")),
    }
}

#[inline(never)]
fn run_kept_dir_map(root: &Path, effect: Effect) -> io::Result<Done> {
    match effect {
        #[cfg(unix)]
        Effect::Stamp { files, .. } => {
            crate::journal::stamp_rows(&files)?;
            Ok(Done::Stamped(fs::stamps(root, &files)?))
        }
        #[cfg(unix)]
        Effect::Entries { dir, .. } => {
            Ok(Done::Entries(Box::new(at_dir(root, &dir, |path| fs::entries(path, &dir))?)))
        }
        #[cfg(windows)]
        Effect::Stamp { files, .. } => {
            crate::journal::stamp_rows(&files)?;
            Ok(Done::Stamped(crate::iocp::stamps(root, &files)?))
        }
        #[cfg(windows)]
        Effect::Entries { dir, .. } => {
            Ok(Done::Entries(Box::new(at_dir(root, &dir, |path| crate::iocp::entries(path, &dir))?)))
        }
        Effect::List { dir, .. } => Ok(Done::Listed(at_dir(root, &dir, |path| fs::list(path, &dir))?)),
        Effect::Remove { file, .. } => at(root, &file, |path| {
            fs::remove(path)?;
            Ok(Done::Removed)
        }),
        // `mkdir`: its parent must be there, and nothing at its name.
        Effect::MakeDir { dir, .. } => at(root, &dir, |path| std::fs::create_dir(path))
            .map(|()| Done::MadeDir)
            .map_err(|error| named(&dir, &error)),
        // `rmdir`: of an empty directory alone, never what is under it or a link to one.
        Effect::RemoveDir { dir, .. } => at(root, &dir, |path| std::fs::remove_dir(path))
            .map(|()| Done::RemovedDir)
            .map_err(|error| named(&dir, &error)),
        Effect::Ancestors { most, .. } => Ok(Done::Ancestors(fs::ancestors(root, most)?)),
        Effect::Above { op, name, .. } => fs::above(root, op, &name),
        Effect::Map { file, extent, .. } => Ok(Done::Mapped(
            at(root, &file, |path| fs::map_extent(path, extent)).map_err(|error| named(&file, &error))?,
        )),
        Effect::MapWrite { file, len, .. } => Ok(Done::MappedWrite(
            at(root, &file, |path| fs::map_write(path, len)).map_err(|error| named(&file, &error))?,
        )),
        #[cfg(not(any(unix, windows)))]
        Effect::Stamp { .. } | Effect::Entries { .. } => {
            Err(io::Error::other("stamps and entries require Unix or Windows"))
        }
        read_effects!()
        | write_effects!()
        | metadata_effects!()
        | driver_effects!()
        | Effect::Lock { .. }
        | Effect::Unlock { .. } => Err(io::Error::other("unexpected effect dispatched to run_kept_dir_map")),
    }
}

/// `error` of `file`, saying which.
fn named(file: &crate::FileName, error: &io::Error) -> io::Error {
    // alloc: an error path.
    io::Error::new(error.kind(), format!("{file}: {error}"))
}

/// `f`, a read of [`crate::Priority`] `priority`, on this thread: at idle priority where asked.
fn at_priority<R>(
    priority: crate::Priority,
    f: impl FnOnce() -> io::Result<R>,
) -> io::Result<R> {
    match priority {
        crate::Priority::Demand => f(),
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        crate::Priority::Idle => crate::raw::idle_io(f),
        // alloc: an error path.
        #[cfg(not(any(target_os = "linux", target_os = "macos")))]
        crate::Priority::Idle => Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "a read at idle priority: this system has no IO class per read (Linux's \
             IOPRIO_CLASS_IDLE and macOS's IOPOL_THROTTLE are blaze's); it is not read at \
             normal priority instead",
        )),
    }
}

/// [`Effect::ReadLink`] of `file` under `root`.
pub(crate) fn read_link(root: &Path, file: &crate::FileName) -> io::Result<Done> {
    match at(root, file, |path| std::fs::read_link(path)) {
        Ok(target) => Ok(Done::Read(link_bytes(file, target)?)),
        // alloc: an error path.
        Err(error) => Err(io::Error::new(error.kind(), format!("{file}: {error}"))),
    }
}

/// The bytes of the symbolic link `file`'s `target`, as [`Effect::ReadLink`] gives them.
#[cfg(unix)]
fn link_bytes(_: &crate::FileName, target: PathBuf) -> io::Result<Vec<u8>> {
    Ok(std::os::unix::ffi::OsStringExt::into_vec(target.into_os_string()))
}

/// The bytes of the symbolic link `file`'s `target`, as [`Effect::ReadLink`] gives them.
#[cfg(windows)]
fn link_bytes(file: &crate::FileName, target: PathBuf) -> io::Result<Vec<u8>> {
    match target.into_os_string().into_string() {
        Ok(target) => Ok(target.replace('\\', "/").into_bytes()),
        // alloc: an error path.
        Err(_) => Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("{file}: a link's target that is not UTF-8"),
        )),
    }
}

/// A connection: its socket, shared with the errands reading and writing it.
#[cfg(unix)]
struct Connection {
    socket: Arc<crate::net::Socket>,
}

/// A listen's errand, and how to stop it: a byte to its pipe, or the pipe's end dropped.
#[cfg(unix)]
struct Listening {
    stop: std::os::fd::OwnedFd,
    local: Option<core::net::SocketAddr>,
}

#[cfg(unix)]
impl Listening {
    fn stop(&self) {
        use std::os::fd::AsFd as _;
        // A full pipe fails it, and is readable already: the stop is seen either way.
        _ = crate::raw::write(self.stop.as_fd(), b"x");
    }
}

/// Where a spawn is, shared by the driver, which kills it, and its errand, which starts and
/// reaps it.
#[cfg(unix)]
struct Life(Lock<Stage>);

#[cfg(unix)]
impl Default for Life {
    fn default() -> Life {
        Life(Lock::new("core.threads.spawn_life", Stage::default()))
    }
}

#[cfg(unix)]
#[derive(Default)]
enum Stage {
    /// Asked for and not yet started.
    #[default]
    Starting,
    /// Not yet started, and a kill came first: killed as it starts.
    Killed,
    /// Started and not yet reaped: its pid is no one else's.
    Running(blaze_sys::posix::types::pid_t),
    /// Exited, or never started: nothing to kill.
    Exited,
}

#[cfg(unix)]
impl Life {
    fn kill(&self) {
        let mut stage = lock(&self.0);
        match *stage {
            Stage::Starting => *stage = Stage::Killed,
            Stage::Running(pid) => crate::process::kill(pid),
            Stage::Killed | Stage::Exited => {}
        }
    }

    /// `pid` started: killed at once where a kill came first.
    fn started(&self, pid: blaze_sys::posix::types::pid_t) {
        let mut stage = lock(&self.0);
        if let Stage::Killed = *stage {
            crate::process::kill(pid);
        }
        *stage = Stage::Running(pid);
    }

    /// Exited, before it is reaped: no kill reaches its pid after.
    fn exited(&self) {
        *lock(&self.0) = Stage::Exited;
    }
}

/// The errands asked for and not yet taken, and the threads waiting for one.
#[cfg(unix)]
struct Errands {
    errands: VecDeque<Errand>,
    /// Threads that will take an errand without one more being started.
    idle: usize,
    closed: bool,
}

/// Work that may wait on a peer as long as the peer likes, run on a thread of the pool. Kept
/// by value: asking for one allocates nothing.
#[cfg(unix)]
enum Errand {
    Spawn {
        command: Box<crate::Command>,
        // dyn: as `Threads::confine`.
        confine: Option<Arc<dyn Confine>>,
        /// [`Threads::spawn_dirs`].
        dirs: Arc<Path>,
        life: Arc<Life>,
        spawn: Id<Arc<Life>>,
        tag: Tag,
    },
    Connect {
        at: crate::Address,
        options: crate::sockopt::Tcp,
        tag: Tag,
    },
    Recv {
        socket: Arc<crate::net::Socket>,
        most: usize,
        into: Vec<u8>,
        tag: Tag,
    },
    Send {
        socket: Arc<crate::net::Socket>,
        bytes: Vec<u8>,
        tag: Tag,
    },
    Listen {
        listener: crate::net::Listener,
        stop: std::os::fd::OwnedFd,
        listen: Id<Listening>,
        tag: Tag,
    },
    #[cfg(target_os = "linux")]
    Watch {
        dir: crate::FileName,
        /// Told as [`Done::Journaled`].
        journal: bool,
        control: Arc<linux::Control>,
        watch: Id<Watching>,
        tag: Tag,
        /// A test's hold on the start's walk.
        gate: crate::watch::Gate,
    },
}

/// What an errand thread keeps across errands.
#[cfg(unix)]
#[derive(Default)]
struct Room {
    /// Of the watches it reads: grown once to [`crate::watch::BUFFER`].
    #[cfg(target_os = "linux")]
    buffer: Vec<u8>,
    /// Flushes taken from a watch's control.
    #[cfg(target_os = "linux")]
    taken: Vec<Tag>,
}

/// `errand` to an idle thread of the pool, or to a thread more when none is idle.
#[cfg(unix)]
fn dispatch(shared: &Arc<Shared>, errand: Errand) {
    let tag = errand.tag();
    let mut errands = lock(&shared.errands);
    errands.errands.push_back(errand);
    if errands.idle > 0 {
        errands.idle -= 1;
        drop(errands);
        shared.errand.notify_one();
        return;
    }
    drop(errands);
    let pool = Arc::clone(shared); // clone: the state a thread more shares.
    // alloc: a thread more, for the most errands at once; kept for the next.
    let started =
        std::thread::Builder::new().name("blaze-errand".into()).spawn(move || errand_thread(&pool));
    if let Err(error) = started {
        let mut errands = lock(&shared.errands);
        let at = errands.errands.iter().rposition(|it| it.tag() == tag);
        let errand = at.and_then(|at| errands.errands.remove(at));
        drop(errands);
        if let Some(told) = errand.and_then(|it| it.failed(error)) {
            _ = shared.done.push(told);
        }
    }
}

/// An errand thread: runs errands until the driver is gone.
#[cfg(unix)]
fn errand_thread(shared: &Shared) {
    let mut room = Room::default();
    let mut next = shared.next_errand(false);
    while let Some(errand) = next {
        let told = shared.counted(|| errand.run(shared, &mut room));
        next = shared.next_errand_after(told);
    }
}

#[cfg(unix)]
impl Shared {
    /// The next errand, waiting for one; `None` once the pool is closed.
    fn next_errand(&self, idle: bool) -> Option<Errand> {
        let mut errands = lock(&self.errands);
        loop {
            if let Some(errand) = errands.errands.pop_front() {
                return Some(errand);
            }
            if errands.closed {
                if idle {
                    errands.idle -= 1;
                }
                return None;
            }
            // wakes: an errand queued and the pool's close each notify `errand`; an idle errand thread serves until `closed`
            self.errand.wait(&mut errands);
        }
    }

    /// Tells what an errand ended with, then the next errand: the thread is idle before the
    /// driver hears, so an errand it asks for next starts no thread more.
    fn next_errand_after(&self, told: Option<Told>) -> Option<Errand> {
        lock(&self.errands).idle += 1;
        if let Some(told) = told {
            _ = self.done.push(told);
        }
        self.next_errand(true)
    }
}

#[cfg(unix)]
impl Errand {
    fn tag(&self) -> Tag {
        match self {
            Errand::Spawn { tag, .. }
            | Errand::Connect { tag, .. }
            | Errand::Recv { tag, .. }
            | Errand::Send { tag, .. }
            | Errand::Listen { tag, .. } => *tag,
            #[cfg(target_os = "linux")]
            Errand::Watch { tag, .. } => *tag,
        }
    }

    /// What says it could not run, for `why`.
    fn failed(self, why: io::Error) -> Option<Told> {
        // alloc: an error path.
        let done = Done::Failed(IoError(why.to_string()));
        match self {
            Errand::Spawn { life, spawn, tag, .. } => {
                life.exited();
                Some(Told::Exited { spawn, completion: Completion { tag, done } })
            }
            Errand::Connect { tag, .. } => Some(Told::Done(Completion { tag, done })),
            Errand::Recv { into, tag, .. } => {
                Some(Told::Done(Completion { tag, done: Done::unread(into, why) }))
            }
            Errand::Send { bytes, tag, .. } => {
                Some(Told::Done(Completion { tag, done: Done::unsent(bytes, why) }))
            }
            Errand::Listen { listen, tag, .. } => {
                Some(Told::Listened { listen, completion: Completion { tag, done } })
            }
            #[cfg(target_os = "linux")]
            Errand::Watch { control, watch, .. } => {
                control.close();
                Some(Told::Started { watch, started: Err(why) })
            }
        }
    }

    /// Runs the errand to its end: what it ends with, `None` when there is nothing to tell.
    fn run(self, shared: &Shared, room: &mut Room) -> Option<Told> {
        #[cfg(not(target_os = "linux"))]
        let _ = room;
        let failed = |tag: Tag, error: io::Error| {
            // alloc: an error path.
            Told::Done(Completion { tag, done: Done::Failed(IoError(error.to_string())) })
        };
        match self {
            Errand::Spawn { command, confine, dirs, life, spawn, tag } => {
                let done = match run_process(&dirs, command, confine.as_ref(), &life) {
                    // alloc: the exit's payload.
                    Ok(exit) => Done::Exited(Box::new(exit)),
                    // alloc: an error path.
                    Err(error) => Done::Failed(IoError(error.to_string())),
                };
                Some(Told::Exited { spawn, completion: Completion { tag, done } })
            }
            Errand::Connect { at, options, tag } => Some(match crate::net::connect(&shared.root, &at, &options) {
                Ok(socket) => Told::Connected { tag, socket },
                Err(error) => failed(tag, error),
            }),
            Errand::Recv { socket, most, mut into, tag } => {
                // The asker's buffer, grown only where it has no room for `most` more.
                let done = match shared.payload(|| socket.read_into(&mut into, most)) {
                    Ok(_) => Done::Read(into),
                    Err(error) => Done::unread(into, error),
                };
                Some(Told::Done(Completion { tag, done }))
            }
            Errand::Send { socket, mut bytes, tag } => {
                let done = match socket.write_all(&bytes) {
                    Ok(()) => {
                        bytes.clear();
                        Done::Sent(bytes)
                    }
                    Err(error) => Done::unsent(bytes, error),
                };
                Some(Told::Done(Completion { tag, done }))
            }
            Errand::Listen { listener, stop, listen, tag } => {
                let done = accept_until_stopped(shared, &listener, &stop, listen, tag)?;
                Some(Told::Listened { listen, completion: Completion { tag, done } })
            }
            #[cfg(target_os = "linux")]
            Errand::Watch { dir, journal, control, watch, tag, gate } => {
                crate::watch::pass(&gate);
                linux::watch(shared, room, &dir, journal, control, watch, tag)
            }
        }
    }
}

/// `command` started, fed its input, read and reaped, on this thread.
#[cfg(unix)]
fn run_process(
    root: &Path,
    command: Box<crate::Command>,
    // dyn: as `Threads::confine`.
    confine: Option<&Arc<dyn Confine>>,
    life: &Life,
) -> io::Result<crate::Exit> {
    let started = match crate::process::start(root, command, confine) {
        Ok(started) => started,
        Err(error) => {
            life.exited();
            return Err(error);
        }
    };
    let pid = started.pid;
    life.started(pid);
    let crate::process::Started { stdin, stdout, stderr, mut finish, .. } = started;
    let input = core::mem::take(&mut finish.command.stdin);
    let communicated = crate::process::communicate(stdin, &input, stdout, stderr);
    if communicated.is_err() {
        crate::process::kill(pid);
    }
    let waited = crate::process::wait_exited(pid);
    life.exited();
    match (communicated, waited) {
        (Ok((output, errors)), Ok(())) => finish.exited(pid, output, errors),
        (Err(error), _) | (_, Err(error)) => {
            // Reaped, and what was made for it removed; the error is what is told.
            // alloc: none, empty outputs.
            _ = finish.exited(pid, Vec::new(), Vec::new());
            Err(error)
        }
    }
}

/// A listen's errand: accepts until its pipe is written or closed. What ends it; `None` once
/// the driver is gone.
#[cfg(unix)]
fn accept_until_stopped(
    shared: &Shared,
    listener: &crate::net::Listener,
    stop: &std::os::fd::OwnedFd,
    listen: Id<Listening>,
    tag: Tag,
) -> Option<Done> {
    use blaze_sys::{Fd, posix::io::{PollEvents, PollFd}};
    use std::os::fd::AsRawFd as _;
    // alloc: an error path.
    let failed = |error: io::Error| Some(Done::Failed(IoError(error.to_string())));
    loop {
        let mut fds = [
            PollFd::new(Fd::new(listener.fd()), PollEvents::IN),
            PollFd::new(Fd::new(stop.as_raw_fd()), PollEvents::IN),
        ];
        match crate::raw::poll(&mut fds, -1) {
            Ok(_) => {}
            Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
            Err(error) => return failed(error),
        }
        let [_, stopping] = &fds;
        if stopping.found() != PollEvents::NONE {
            return Some(Done::Unlistened);
        }
        match listener.accept() {
            Ok(socket) => {
                if let Err(error) = socket.set_nonblocking(false) {
                    return failed(error);
                }
                if shared.done.push(Told::Accepted { listen, tag, socket }).is_err() {
                    return None;
                }
            }
            Err(error)
                if matches!(
                    error.kind(),
                    io::ErrorKind::WouldBlock
                        | io::ErrorKind::Interrupted
                        | io::ErrorKind::ConnectionAborted
                ) => {}
            Err(error) => return failed(error),
        }
    }
}

/// A watch on Linux: its tree read on an errand, told through the driver's mailbox.
#[cfg(target_os = "linux")]
struct Watching {
    control: Arc<linux::Control>,
}

/// What the tests of a watch's start look at.
#[cfg(all(test, target_os = "linux"))]
impl Threads {
    /// Each watch's start from here waits at `gate` ([`crate::watch::Gate`]).
    pub(crate) fn gate_walks(&mut self, gate: crate::chan::Receiver<()>) {
        self.walk_gate = Some(gate);
    }

    /// Whether the watch `tag`'s errand has not yet told how it started.
    pub(crate) fn is_starting(&self, tag: Tag) -> bool {
        self.starting.iter().any(|it| it.tag == tag)
    }

    /// Whether the effect `tag` is held for a watch's start.
    pub(crate) fn is_held(&self, tag: Tag) -> bool {
        self.held.iter().any(|it| it.tag() == tag)
    }
}

#[cfg(all(test, target_os = "linux"))]
#[test]
fn failed_watch_replacement_releases_looks_and_ends_each_flush_once() {
    let root = crate::temp::TempDir::for_test("threads-replaced-watch-");
    let mut driver = Threads::new(root.path(), 1);
    let (open, gate) = crate::chan::unbounded();
    driver.gate_walks(gate);
    let name = || crate::FileName::new("missing").unwrap();
    driver.submit(&mut vec![
        Effect::Watch { dir: name(), tag: Tag(1) },
        Effect::Stat { file: name(), tag: Tag(2) },
        Effect::Flush { watch: Tag(1), tag: Tag(3) },
    ]);
    let watch = driver.watches.id(Tag(1)).unwrap();
    assert!(driver.is_held(Tag(2)));
    // The unsupported root fails synchronously, like failing to allocate
    // the replacement's control. No later start can release the stat.
    driver.submit(&mut vec![Effect::Journal {
        dir: crate::DirName::Root,
        since: crate::Cursor::None,
        tag: Tag(1),
    }]);
    assert!(!driver.is_held(Tag(2)));
    assert_eq!(driver.in_flight(), 3);
    // A delayed failure from the removed generation owns no more flushes.
    driver.started(watch, Err(io::Error::other("old walk failed")));
    drop(open);
    let mut seen = Vec::new();
    crate::run_until_idle(&mut driver, &mut Vec::new(), |completion, _| {
        if completion.tag == Tag(2) {
            assert!(matches!(completion.done, Done::Stat(None)));
        } else {
            assert!(matches!(completion.done, Done::Failed(_)));
        }
        seen.push(completion.tag.0);
    })
    .unwrap();
    seen.sort_unstable();
    assert_eq!(seen, [1, 2, 3]);
}

#[cfg(all(test, target_os = "linux"))]
#[test]
fn dropping_a_starting_watch_does_not_resubmit_held_looks() {
    let root = crate::temp::TempDir::for_test("threads-drop-watch-");
    let mut driver = Threads::new(root.path(), 1);
    let name = || crate::FileName::new("missing").unwrap();
    driver.submit(&mut vec![
        Effect::Watch { dir: name(), tag: Tag(1) },
        Effect::Stat { file: name(), tag: Tag(2) },
    ]);
    // No poll has taken the start, even if the worker has already finished.
    assert!(driver.is_held(Tag(2)));
    drop(driver);
}

/// A watch whose errand has not yet told how it started ([`Threads::starting`]).
#[cfg(target_os = "linux")]
struct Starting {
    tag: Tag,
    watch: Id<Watching>,
    dir: crate::FileName,
    /// An [`Effect::Journal`]'s first batch, told once the watch is in place.
    first: Option<Done>,
}

#[cfg(target_os = "linux")]
mod linux {
    use blaze_sys::{Errno, Fd, linux::{PollEvents, PollFd}};
    use std::{
        io,
        os::fd::{AsFd as _, AsRawFd as _, BorrowedFd, OwnedFd},
        sync::Arc,
    };

    use crate::lock::Lock;

    use super::{Id, Room, Shared, Told, Watching, lock};
    use crate::{Completion, Done, FileName, IoError, Tag};

    /// How the driver stops a watch's errand and asks it for flushes: made once, and kept
    /// for the next watch once the errand has let go of it. How the watch started is told
    /// through the driver's mailbox ([`Told::Started`]), never waited for.
    pub(super) struct Control {
        stop: OwnedFd,
        /// Written once flushes are added.
        wake: OwnedFd,
        state: Lock<State>,
    }

    struct State {
        /// Asked for and not yet taken by the errand: a flush asked while the watch starts
        /// waits here until the errand reads, so it is answered by the watch in place.
        flushes: Vec<Tag>,
        /// Whether the errand takes flushes: a flush asked after it ends fails rather than
        /// waiting for nothing.
        open: bool,
        /// What the last tree watched with it left for the next.
        spare: Option<crate::watch::Spare>,
    }

    /// One added to an eventfd's count. A full count (2^64 - 2) fails with `EAGAIN`, which
    /// still leaves it readable: the signal is seen either way.
    fn signal(fd: BorrowedFd<'_>) {
        _ = crate::raw::write(fd, &1u64.to_ne_bytes());
    }

    /// An eventfd's count read, which resets it; nothing to read fails with `EAGAIN` and
    /// changes nothing.
    fn reset(fd: BorrowedFd<'_>) {
        _ = crate::raw::read(fd, &mut [0; 8]);
    }

    impl Control {
        pub(super) fn new() -> io::Result<Arc<Control>> {
            let (stop, wake) = (crate::raw::eventfd()?, crate::raw::eventfd()?);
            // alloc: once per watch at once, kept for the next: room for a few flushes at once.
            let flushes = Vec::with_capacity(4);
            let state = State { flushes, open: false, spare: None };
            // alloc: as above.
            Ok(Arc::new(Control { stop, wake, state: Lock::new("core.test.threads.control", state) }))
        }

        /// Ready for a watch: nothing signalled, nothing asked for.
        pub(super) fn reset(&self) {
            reset(self.stop.as_fd());
            reset(self.wake.as_fd());
            let mut state = lock(&self.state);
            state.flushes.clear();
            state.open = true;
        }

        pub(super) fn stop(&self) {
            signal(self.stop.as_fd());
        }

        /// Asks for a flush `tag`, which the errand answers: `false` once it ended.
        pub(super) fn flush(&self, tag: Tag) -> bool {
            let mut state = lock(&self.state);
            if !state.open {
                return false;
            }
            state.flushes.push(tag);
            signal(self.wake.as_fd());
            true
        }

        /// The watch did not start: a flush asked from here fails at once. One asked before,
        /// which no errand will answer, the driver fails as it hears the start failed
        /// ([`Control::unanswered`]).
        pub(super) fn close(&self) {
            lock(&self.state).open = false;
        }

        /// Each flush asked and not taken by an errand, handed to `each` and forgotten.
        pub(super) fn unanswered(&self, mut each: impl FnMut(Tag)) {
            let mut state = lock(&self.state);
            state.open = false;
            for tag in state.flushes.drain(..) {
                each(tag);
            }
        }
    }

    /// A watch's errand: watches `dir` (under inotify a walk of the whole tree, here, off the
    /// driver's thread), tells how it started ([`Told::Started`]), then reads its events until
    /// it is stopped, answering each flush once it has read every event queued when the flush
    /// was taken. What ends the watch: its start's failure, its end, or `None` where the
    /// driver is gone.
    pub(super) fn watch(
        shared: &Shared,
        room: &mut Room,
        dir: &FileName,
        journal: bool,
        control: Arc<Control>,
        watch: Id<Watching>,
        tag: Tag,
    ) -> Option<Told> {
        let spare = lock(&control.state).spare.take();
        let mut tree = match crate::watch::Tree::reusing(spare, &shared.root, dir, false) {
            Ok(tree) => tree,
            Err(error) => {
                control.close();
                return Some(Told::Started { watch, started: Err(error) });
            }
        };
        if shared.done.push(Told::Started { watch, started: Ok(()) }).is_err() {
            return None;
        }
        if room.buffer.is_empty() {
            // alloc: once per errand thread that reads a watch, kept for the next.
            room.buffer = vec![0; crate::watch::BUFFER];
        }
        let tell = |done: Done| {
            let completion = Completion { tag, done };
            shared.done.push(Told::Watch { watch, completion }).is_ok()
        };
        let heard = |done: Done| match journal {
            true => crate::journal::live(dir, done),
            false => done,
        };
        let end = read_until_stopped(shared, room, &mut tree, &control, watch, &tell, &heard);
        let mut state = lock(&control.state);
        state.open = false;
        state.spare = Some(tree.end());
        for flush in state.flushes.drain(..).chain(room.taken.drain(..)) {
            // alloc: an error path, a flush its watch ended before.
            let why = IoError("the watch ended before the flush".into());
            _ = shared.done.push(Told::Done(Completion { tag: flush, done: Done::Failed(why) }));
        }
        drop(state);
        // Let go of before the end is told, so the driver may keep it for the next watch.
        drop(control);
        let completion = Completion { tag, done: end? };
        Some(Told::Watch { watch, completion })
    }

    fn read_until_stopped(
        shared: &Shared,
        room: &mut Room,
        tree: &mut crate::watch::Tree,
        control: &Control,
        watch: Id<Watching>,
        tell: &impl Fn(Done) -> bool,
        heard: &impl Fn(Done) -> Done,
    ) -> Option<Done> {
        let (stop, wake) = (control.stop.as_raw_fd(), control.wake.as_raw_fd());
        loop {
            let mut fds = [
                PollFd::new(Fd::new(tree.raw()), PollEvents::IN),
                PollFd::new(Fd::new(stop), PollEvents::IN),
                PollFd::new(Fd::new(wake), PollEvents::IN),
            ];
            match crate::raw::poll(&mut fds, -1) {
                Ok(_) => {}
                Err(error) if error.raw_os_error() == Some(i32::from(Errno::Intr.raw())) => continue,
                // alloc: an error path.
                Err(error) => return Some(Done::Failed(IoError(error.to_string()))),
            }
            let [events, stopping, waking] = &fds;
            if waking.found() != PollEvents::NONE {
                reset(control.wake.as_fd());
                // Drained, not taken: both lists keep their room, so a flush allocates nothing.
                room.taken.extend(lock(&control.state).flushes.drain(..));
                let mut gone = false;
                // What a drain allocates is the batches it reads; `tell` allocates nothing. The
                // directories it heard made are watched before the flushes are answered, so what
                // was made in them first is told before them (`crate::watch`'s invariant).
                let drained = shared.payload(|| {
                    tree.drain(&mut room.buffer, |done| gone |= !tell(heard(done)))?;
                    tree.grow_here(|done| gone |= !tell(heard(done)))
                });
                if gone {
                    return None;
                }
                for flush in room.taken.drain(..) {
                    let told = match &drained {
                        Ok(()) => Told::Flushed { watch, tag: flush },
                        // alloc: an error path.
                        Err(error) => {
                            let done = Done::Failed(IoError(format!("flushing the watch: {error}")));
                            Told::Done(Completion { tag: flush, done })
                        }
                    };
                    if shared.done.push(told).is_err() {
                        return None;
                    }
                }
                continue;
            }
            if stopping.found() != PollEvents::NONE {
                return Some(Done::Unwatched);
            }
            if events.found() != PollEvents::NONE {
                let buffer = &mut room.buffer;
                // A failed read is looked at again by the next poll, as one that read nothing.
                if let Ok(n @ 1..) = tree.read(buffer) {
                    let Some(bytes) = buffer.get(..n) else {
                        return Some(Done::Failed(IoError("watch read exceeded its buffer".into())));
                    };
                    let done = shared.payload(|| heard(tree.take(bytes)));
                    if !tell(done) {
                        return None;
                    }
                    // The directories it heard made, watched here: this is the errand's thread,
                    // not the driver's.
                    let mut gone = false;
                    let grown = shared.payload(|| tree.grow_here(|done| gone |= !tell(heard(done))));
                    if gone {
                        return None;
                    }
                    if grown.is_err() && !tell(heard(crate::watch::lost())) {
                        return None;
                    }
                }
            }
        }
    }
}

/// A watch of FSEvents', which tells on a queue of its own.
#[cfg(target_os = "macos")]
struct Watching(crate::fsevents::Watch<Sink>);

/// Where a watch of FSEvents' tells: the driver's mailbox, which always has room.
#[cfg(target_os = "macos")]
struct Sink(Arc<Shared>);

#[cfg(target_os = "macos")]
impl crate::fsevents::Tell for Sink {
    fn tell(&self, completion: Completion, _: Duration) -> Result<(), Option<Completion>> {
        self.0.done.push(Told::Heard(completion)).map_err(|_| None)
    }
}

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
enum Watching {}

/// Why a flush of a watch not in flight fails.
#[cfg(any(target_os = "linux", target_os = "macos"))]
fn no_watch(watch: Tag) -> String {
    // alloc: an error path.
    format!("nothing is watched as {watch:?}")
}

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
fn no_watch(watch: Tag) -> String {
    // alloc: an error path.
    format!(
        "nothing is watched as {watch:?}: watching files, and so flushing a watch, is built on \
         Linux (inotify, fanotify) and macOS (FSEvents) only"
    )
}

impl Threads {
    /// [`Driver::now`]'s clock as a value read with no `&self` (`Kqueue::clock`'s doc).
    pub fn clock(&self) -> crate::wait::Monotonic {
        crate::wait::Monotonic::since(self.start)
    }
}

impl Driver for Threads {
    fn submit(&mut self, effects: &mut Vec<Effect>) {
        // The one now of every timer in this submit, as the ring driver's: timers asked
        // together fire in the order of their `after`s however long the thread is kept from
        // running between two of them.
        let now = wheel::ticks(self.start.elapsed());
        for effect in effects.drain(..) {
            #[cfg(target_os = "linux")]
            if self.holds(&effect) {
                self.in_flight += 1;
                self.held.push(effect);
                continue;
            }
            match effect {
                Effect::Timer { after, tag } => {
                    match self.timers.try_insert(now.saturating_add(wheel::ticks(after)), tag) {
                        Ok(_) => self.in_flight += 1,
                        // alloc: an error path.
                        Err(error) => self.tell(tag, Done::Failed(IoError(error.to_string()))),
                    }
                }
                Effect::Watch { dir, tag } => {
                    if let Err(error) = self.watch(crate::DirName::Named(dir), None, tag) {
                        // alloc: an error path.
                        self.tell(tag, Done::Failed(IoError(error.to_string())));
                    }
                }
                Effect::Journal { dir, since, tag } => {
                    if let Err(error) = self.watch(dir, Some(since), tag) {
                        // alloc: an error path.
                        self.tell(tag, Done::Failed(IoError(error.to_string())));
                    }
                }
                Effect::Unwatch { tag } => {
                    if !self.unwatch(tag) {
                        // alloc: an error path.
                        self.tell(
                            tag,
                            Done::Failed(IoError(format!("nothing is watched as {tag:?}"))),
                        );
                    }
                }
                Effect::Flush { watch, tag } => {
                    if !self.flush(watch, tag) {
                        self.tell(tag, Done::Failed(IoError(no_watch(watch))));
                    }
                }
                // The driver of no target the daemon runs on: its memory pressure is the
                // native driver's (kqueue's on macOS, io_uring's on Linux), so it ends here.
                Effect::Pressure { tag } => self.tell(
                    tag,
                    Done::Failed(IoError(
                        "the threads driver watches no memory pressure: only kqueue (macOS) and \
                         io_uring (Linux) do"
                            .to_owned(), // alloc: an error path.
                    )),
                ),
                // A lock never waits, so it is taken here rather than on an IO thread.
                Effect::Lock { file, mode, tag } => {
                    let done = self.locks.lock(&self.shared.root, &file, mode, tag);
                    self.tell(tag, done.unwrap_or_else(|error| crate::locks::failed(&error)));
                }
                Effect::Unlock { lock, tag } => {
                    let done = self.locks.unlock(lock);
                    self.tell(tag, done.unwrap_or_else(|error| crate::locks::failed(&error)));
                }
                #[cfg(unix)]
                Effect::Spawn { command, tag } => {
                    self.in_flight += 1;
                    // alloc: once per spawn, where it is, shared with its errand.
                    let life = Arc::new(Life::default());
                    // clone: as above.
                    let (spawn, _) = self.spawns.insert(tag, Arc::clone(&life));
                    // clone: the driver's sandbox maker, for the spawn.
                    let confine = self.confine.clone();
                    // clone: a count of where spawns get their directories, for the errand.
                    let dirs = Arc::clone(&self.spawn_dirs);
                    self.dispatch(Errand::Spawn { command, confine, dirs, life, spawn, tag });
                }
                #[cfg(unix)]
                Effect::Kill { tag } => {
                    if let Some(life) = self.spawns.get(tag) {
                        life.kill();
                    }
                }
                #[cfg(unix)]
                Effect::Listen { at, options, tag } => {
                    if let Err(error) = self.listen(&at, &options, tag) {
                        // alloc: an error path.
                        self.tell(tag, Done::Failed(IoError(error.to_string())));
                    }
                }
                #[cfg(unix)]
                Effect::Unlisten { tag } => match self.listens.get(tag) {
                    Some(listening) => listening.stop(),
                    None => self.tell(
                        tag,
                        // alloc: an error path.
                        Done::Failed(IoError(format!("nothing is listened on as {tag:?}"))),
                    ),
                },
                #[cfg(unix)]
                Effect::Connect { at, options, tag } => {
                    self.in_flight += 1;
                    self.dispatch(Errand::Connect { at, options, tag });
                }
                #[cfg(unix)]
                Effect::Recv { conn, most, into, tag } => match self.socket(conn) {
                    Some(socket) => {
                        self.in_flight += 1;
                        self.dispatch(Errand::Recv { socket, most, into, tag });
                    }
                    None => {
                        self.tell(tag, Done::unread(into, format_args!("no connection {conn:?}")))
                    }
                },
                #[cfg(unix)]
                Effect::Send { conn, bytes, tag } => match self.socket(conn) {
                    Some(socket) => {
                        self.in_flight += 1;
                        self.dispatch(Errand::Send { socket, bytes, tag });
                    }
                    None => {
                        self.tell(tag, Done::unsent(bytes, format_args!("no connection {conn:?}")))
                    }
                },
                #[cfg(unix)]
                Effect::Hangup { conn, tag } => {
                    let connection = match &mut self.conns {
                        Ok(conns) => conns.remove(blaze_mem::Handle::from_bits(conn.0)),
                        Err(error) => {
                            let done = Done::Failed(IoError(error.to_string()));
                            self.tell(tag, done);
                            continue;
                        }
                    };
                    let done = match connection {
                        // A receive in flight on it ends with nothing.
                        Some(connection) => match connection.socket.shutdown() {
                            Ok(()) => Done::HungUp,
                            // alloc: an error path.
                            Err(error) => Done::Failed(IoError(error.to_string())),
                        },
                        // alloc: an error path.
                        None => Done::Failed(IoError(format!("no connection {conn:?}"))),
                    };
                    self.tell(tag, done);
                }
                #[cfg(unix)]
                effect if crate::host::Host::takes(&effect) => {
                    self.in_flight += 1;
                    self.host.submit(effect);
                }
                #[cfg(not(unix))]
                Effect::Now { tag } => self.tell(tag, crate::host::wall()),
                #[cfg(not(unix))]
                Effect::Random { len, tag } => self.tell(tag, crate::host::random(len)),
                // Refused by name where `crate::trust` reads no store (Windows).
                #[cfg(not(unix))]
                Effect::Roots { cert_file, cert_dir, tag } => self.tell(tag, crate::host::roots(cert_file, cert_dir)),
                #[cfg(not(unix))]
                effect @ (Effect::Bind { .. }
                | Effect::SendTo { .. }
                | Effect::RecvFrom { .. }
                | Effect::Unbind { .. }
                | Effect::Resolve { .. }
                | Effect::ReadStdin { .. }
                | Effect::WriteOut { .. }) => {
                    let tag = effect.tag();
                    self.tell(tag, crate::host::refused(effect));
                }
                #[cfg(not(unix))]
                Effect::Kill { .. } => {}
                #[cfg(not(unix))]
                Effect::Recv { into, tag, .. } => self.tell(tag, Done::unread(into, UNIX_ONLY)),
                #[cfg(not(unix))]
                Effect::Send { bytes, tag, .. } => self.tell(tag, Done::unsent(bytes, UNIX_ONLY)),
                #[cfg(not(unix))]
                effect @ (Effect::Spawn { .. }
                | Effect::Listen { .. }
                | Effect::Unlisten { .. }
                | Effect::Connect { .. }
                | Effect::Hangup { .. }) => {
                    // alloc: an error path.
                    self.tell(effect.tag(), Done::Failed(IoError(UNIX_ONLY.into())))
                }
                effect => {
                    if let Err(effect) = self.shared.files.push(effect) {
                        // alloc: the worker startup error, once per refused file request.
                        let why = match &self.workers {
                            Err(error) => format!("starting an IO thread: {error}"),
                            Ok(_) => "the IO threads' queue is closed".to_owned(),
                        };
                        let tag = effect.tag();
                        let done = if let Effect::ReadMany { mut parts, .. } = effect {
                            let error = io::Error::other(why);
                            for part in &mut parts {
                                part.got = crate::Got::Failed(part_error(part, &error));
                            }
                            Done::ReadMany(parts)
                        } else {
                            Done::Failed(IoError(why))
                        };
                        self.tell(tag, done);
                    } else {
                        self.in_flight += 1;
                    }
                }
            }
        }
    }

    fn poll(&mut self, out: &mut Vec<Completion>, until: Deadline) -> usize {
        let before = out.len();
        self.fire_timers();
        // The caller's deadline or the next timer's, whichever is sooner, on the driver's clock.
        let until = match self.ready.is_empty() {
            true => self
                .timers
                .next_deadline()
                .map_or(until, |at| until.min(Deadline::at(Duration::from_nanos(at)))),
            false => Deadline::PASSED,
        };
        self.shared.done.take_all(&mut self.inbox, until.left(self.start.elapsed()));
        self.take_told();
        self.fire_timers();
        self.in_flight -= self.ready_ends;
        self.ready_ends = 0;
        out.append(&mut self.ready);
        out.len() - before
    }

    fn in_flight(&self) -> usize {
        self.in_flight
    }

    fn now(&self) -> Duration {
        self.start.elapsed()
    }

    fn wall_ns(&self) -> u64 {
        crate::system_wall_ns()
    }

    fn boot(&self) -> Result<crate::Boot, crate::NoBoot> {
        self.boot.clone()
    }

    fn direct_mmap_root(&self) -> Option<String> {
        self.shared.root.to_str().map(str::to_owned)
    }
}
