//! The recording path: a span's edges and an event as fixed 32-byte entries in the calling
//! thread's ring ([`crate::ring`], 4-word slots), timed by the CPU's counter, formatted by the
//! reader later.
//!
//! - **A site** ([`Site`]) is a `static` the macro writes beside its [`Metadata`]: the metadata
//!   and one atomic word, its state: its 32-bit id in the process's site table ([`site`]) and
//!   its cached ring decision. Each call consults the thread's sink first, so changing
//!   sinks never requires a scan of the table. The ring filter runs lazily after installation.
//! - **An entry** is three payload words (the ring adds the stamp): word 0 the kind, a tag, a
//!   16-bit depth or field index and the 32-bit site id; word 1 the tick; word 2 the span. A
//!   span has one open entry that gives it a stable id across threads, then two entries per
//!   scope, one at enter and one at exit. A span with fields or a later `record` writes one
//!   [`Entry::Field`] per field. Numbers are raw words. Text
//!   (`%`, `?`, `&str`) is the one thing formatted at the site, into [`Entry::Text`] entries of
//!   16 bytes, at most [`TraceLimits::most_text`] bytes a field ([`MOST_TEXT`] shipped), the
//!   rest counted as cut.
//! - **The clock** is the CPU's counter, read in user space (`cntvct_el0` on arm64, `rdtsc` on
//!   x86-64); the reader turns ticks to time ([`counter_hz`], or two (tick, time) pairs where
//!   the counter's rate is not readable). A simulation passes its clock in
//!   ([`RingConfig::clock`]): a `fn` the config holds, so the counter path costs one more
//!   predictable branch on a word already loaded.
//! - **CPU time** is never read per span (it is a system call on macOS): the driver writes it
//!   at a task's boundaries ([`task_boundary`]) and the reader shares a task's CPU among the
//!   spans inside it by their wall time.
//! - **A thread's ring** is claimed on its first entry and given back when the thread exits
//!   (the thread-exit hook of the platform's C runtime). A thread that finds every lane held
//!   records nothing, counted exactly ([`unrecorded`]).
//!
//! # The process's profile ring: the one static (C3)
//!
//! D170's C3 allows three statics with state, each named and capped: the allocator, the profile
//! ring and the signal handler. This module holds the profile ring's, and nothing else of this
//! crate has state in a `static`:
//!
//! - [`PROFILE`] ([`Profile`]): what the program's entry installed once (the rings' config and the
//!   entry's sink, the flight recorder), the site table (capped at [`MOST_SITES`] rows, a site
//!   past it recorded by nobody and counted in [`refused_sites`]), and its counters. Capped: its
//!   size is fixed at compile time and it never allocates.
//! - [`THREAD`], the ring's per-thread half (`#[thread_local]`): the calling thread's producer of
//!   one lane of the installed rings (capped by the rings' lanes, [`crate::ring::MOST_LANES`] at
//!   most), its span depth, and the sink it set for itself. It is part of the profile ring, not a
//!   fourth static: a producer is a lane of the one ring, held by the thread that writes it.
//!
//! Everything else is a value: the rings themselves are made by the entry from its allocator
//! (`Rings::new_in(lanes, len, alloc)`) and handed in by reference ([`RingConfig::rings`]); the
//! clock is a value of the config ([`RingConfig::clock`]); the caps of a text field are the
//! config's [`TraceLimits`]; a sink is handed in by the entry ([`crate::install`]) or by a test
//! ([`crate::with_thread_sink`]), or straight to [`crate::Span::new`] and
//! [`crate::Event::dispatch`]. The sites are `static`s the macros write, but constant data: their
//! one word of state is the site's row in [`PROFILE`]'s table and who records it.

use core::cell::{Cell, RefCell, UnsafeCell};
use core::fmt;
use core::ptr;
use core::sync::atomic::{AtomicPtr, AtomicU8, AtomicU32, AtomicU64, Ordering};

use blaze_own::{Int as _, SharedAlloc, blaze_int::{Cast, idx}};

use crate::ring::{Emitter, Producer};
use crate::{Installed, Metadata, Parent, Sink, Value, Values};

/// The words of a slot: the stamp and three payload words, 32 bytes.
pub const SLOT: usize = 4;
/// The payload words of an entry.
pub const WORDS: usize = SLOT - 1;

/// The allocator the rings are in: the process's, handed by the entry as a handle that crosses
/// threads (every thread pushes to its lane of them), named here because the rings are reached
/// from the profile ring's static and so cannot be generic.
pub type RingsAlloc = SharedAlloc<'static>;

/// The rings spans are recorded into.
pub type Rings = Emitter<RingsAlloc, SLOT>;

/// The most sites a process records: 2^15, 256 KB of table: the cap of [`PROFILE`]'s site table,
/// fixed at compile time because the table is the static itself.
pub const MOST_SITES: usize = 1 << 15;

/// The most bytes of one text field kept; the rest are counted as cut: [`TraceLimits::SHIPPED`]'s.
pub const MOST_TEXT: u64 = 256;

/// The recording path's caps as one value (D165), carried by the [`RingConfig`] the entry
/// installs; a simulation draws them down ([`TraceLimits::SHIPPED`] is the shipped instance).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TraceLimits {
    /// Bytes kept per text field, capped at [`MOST_TEXT`]. The rest are cut.
    pub most_text: u64,
}

impl TraceLimits {
    /// The caps shipped: [`MOST_TEXT`] bytes a text field.
    pub const SHIPPED: TraceLimits = TraceLimits { most_text: MOST_TEXT };
}

const UNSEEN: u32 = 0;
const REFUSED: u32 = 2;
const ID_SHIFT: u32 = 2;
const RING: u32 = 1;
const SKIP: u32 = 2;

// --- Sites ------------------------------------------------------------------------------

/// A site as the macros write it: its metadata and its state word.
pub struct Site {
    meta: &'static Metadata<'static>,
    state: AtomicU32,
}

impl Site {
    pub const fn new(meta: &'static Metadata<'static>) -> Site {
        Site { meta, state: AtomicU32::new(UNSEEN) }
    }

    /// Only the ring filter is static. A sink's interest can change between calls.
    #[inline(always)]
    pub fn how(&'static self) -> Option<How> {
        if Callback::active() {
            PROFILE.unrecorded.fetch_add(1, Ordering::Relaxed);
            return None;
        }
        let mut state = self.state.load(Ordering::Acquire);
        if state == UNSEEN {
            state = register(self);
        }
        if state == REFUSED {
            return None;
        }
        if let Some(sink) = THREAD.sink.get() {
            let _guard = Callback::begin();
            return sink.enabled(self.meta).then_some(How::Sink(sink));
        }
        if let Some(config) = PROFILE.rings.get() {
            let id = state >> ID_SHIFT;
            if state == id << ID_SHIFT {
                let _guard = Callback::begin();
                let decision = if (config.wants)(self.meta) { RING } else { SKIP };
                // Concurrent first calls can both run the filter. Use the first published
                // decision on both, without holding the registration lock over user code.
                state = match self.state.compare_exchange(state, state | decision, Ordering::AcqRel, Ordering::Acquire) {
                    Ok(old) => old | decision,
                    Err(other) => other,
                };
            }
            if state & RING != 0 {
                return Some(How::Ring(config, id));
            }
        }
        let sink = crate::entry()?;
        let _guard = Callback::begin();
        sink.enabled(self.meta).then_some(How::Sink(sink))
    }

    #[inline(always)]
    pub const fn metadata(&self) -> &'static Metadata<'static> {
        self.meta
    }

    /// Its id in the site table ([`site`]); 0 until its first call.
    #[inline(always)]
    pub fn id(&self) -> u32 {
        self.state.load(Ordering::Relaxed) >> ID_SHIFT
    }

    /// Public dispatch can pair a site's metadata with another site's ring decision.
    #[inline]
    pub(crate) fn accepts_id(&self, id: u32) -> bool {
        if id != 0 && self.id() == id {
            return true;
        }
        PROFILE.unrecorded.fetch_add(1, Ordering::Relaxed);
        false
    }
}

/// Who records a site's call ([`Site::how`]).
#[derive(Clone, Copy)]
pub enum How {
    /// The rings, under the site's id.
    Ring(&'static RingConfig, u32),
    Sink(&'static dyn Sink),
}

// --- The profile ring's static ----------------------------------------------------------

/// The process's profile ring: the one `static` with state of blaze's tracing (the module's
/// "The process's profile ring"), capped at compile time and never allocating.
pub struct Profile {
    /// The rings' config, written once by [`install_rings`].
    rings: Once<RingConfig>,
    /// The entry's sink (the flight recorder), written once by [`crate::install`].
    pub(crate) entry: Once<&'static dyn Sink>,
    /// The site table: row `id` is the site of that id, row 0 none.
    sites: [AtomicPtr<Site>; MOST_SITES],
    refused_sites: AtomicU64,
    /// Entries refused by the recorder.
    pub(crate) unrecorded: AtomicU64,
    /// Process-wide unique id assigned lazily to each [`crate::capture::Capture`] instance so the
    /// thread-local lane cache never aliases a dropped & reused `Capture` address.
    pub(crate) next_capture_id: AtomicU64,
    /// Process-wide unique id assigned once to each thread touching a [`crate::capture::Capture`].
    pub(crate) next_thread_id: AtomicU64,
}

impl Profile {
    const fn new() -> Profile {
        Profile {
            rings: Once::new(),
            entry: Once::new(),
            sites: [const { AtomicPtr::new(ptr::null_mut()) }; MOST_SITES],
            refused_sites: AtomicU64::new(0),
            unrecorded: AtomicU64::new(0),
            next_capture_id: AtomicU64::new(1),
            next_thread_id: AtomicU64::new(1),
        }
    }
}

/// The process's profile ring (C3's second allowed static): named, capped ([`Profile`]).
pub static PROFILE: Profile = Profile::new();

/// The site of id `id`, as the entries name it.
pub fn site(id: u32) -> Option<&'static Metadata<'static>> {
    let found = PROFILE.sites.get(idx(id))?.load(Ordering::Acquire);
    // SAFETY: only `register` stores here, and only `&'static Site` pointers.
    unsafe { found.as_ref() }.map(|it| it.meta)
}

/// Sites past [`MOST_SITES`], which record nothing.
pub fn refused_sites() -> u64 {
    PROFILE.refused_sites.load(Ordering::Relaxed)
}

/// Rows never move or become empty. Concurrent first calls for the same site follow
/// the same probe sequence and stop at the same row, even if its owner is suspended.
#[cold]
#[inline(never)]
fn register(site: &'static Site) -> u32 {
    let pointer = ptr::from_ref(site).cast_mut();
    let mut id = 1 + (pointer.addr() / align_of::<Site>()) % (MOST_SITES - 1);
    for _ in 1..MOST_SITES {
        let Some(row) = PROFILE.sites.get(id) else { break };
        let Ok(site_id) = u32::try_from(id) else { break };
        let occupant = match row.compare_exchange(ptr::null_mut(), pointer, Ordering::AcqRel, Ordering::Acquire) {
            Ok(_) => pointer,
            Err(other) => other,
        };
        if occupant == pointer {
            let state = site_id << ID_SHIFT;
            return match site.state.compare_exchange(UNSEEN, state, Ordering::AcqRel, Ordering::Acquire) {
                Ok(_) => state,
                Err(other) => other,
            };
        }
        id = if id + 1 == MOST_SITES { 1 } else { id + 1 };
    }
    if site.state.compare_exchange(UNSEEN, REFUSED, Ordering::AcqRel, Ordering::Acquire).is_ok() {
        PROFILE.refused_sites.fetch_add(1, Ordering::Relaxed);
    }
    REFUSED
}

// --- Written once -----------------------------------------------------------------------

/// A value written once, then only read: the entry's sink and the rings' config.
pub(crate) struct Once<T> {
    state: AtomicU8,
    value: UnsafeCell<Option<T>>,
}

const EMPTY: u8 = 0;
const WRITING: u8 = 1;
const READY: u8 = 2;

// SAFETY: written once, by the one `set` that moved `state` from EMPTY to WRITING, and read
// only after `state` is READY (release, then acquire), so no read races the write.
// Send permits transfer from the setter to the owner, Sync permits shared reads.
unsafe impl<T: Send + Sync> Sync for Once<T> {}

impl<T> Once<T> {
    pub(crate) const fn new() -> Once<T> {
        Once { state: AtomicU8::new(EMPTY), value: UnsafeCell::new(None) }
    }

    pub(crate) fn set(&self, value: T) -> Result<(), Installed> {
        if self.state.compare_exchange(EMPTY, WRITING, Ordering::Acquire, Ordering::Relaxed).is_err() {
            return Err(Installed);
        }
        // SAFETY: this call alone moved the state to WRITING, and no reader reads before READY.
        unsafe { *self.value.get() = Some(value) };
        self.state.store(READY, Ordering::Release);
        Ok(())
    }

    #[inline(always)]
    pub(crate) fn get(&self) -> Option<&T> {
        if self.state.load(Ordering::Acquire) != READY {
            return None;
        }
        // SAFETY: READY was stored after the one write, with release, and read here with acquire;
        // nothing writes it again.
        unsafe { (*self.value.get()).as_ref() }
    }
}

// --- The rings' config ------------------------------------------------------------------

/// What the program's entry gives [`install_rings`]: every input of the recording path as a
/// value (C3): the rings it made from its allocator, which sites they record, the clock and the
/// caps.
#[derive(Clone, Copy)]
pub struct RingConfig {
    pub rings: &'static Rings,
    /// Which sites the rings record. Concurrent first calls can evaluate this more than
    /// once, but all callers use the first published decision.
    pub wants: fn(&'static Metadata<'static>) -> bool,
    pub clock: Clock,
    /// The recording path's caps: [`TraceLimits::SHIPPED`] in a program.
    pub limits: TraceLimits,
}

/// Where an entry's tick comes from: a value of the [`RingConfig`] the entry installs, so time
/// enters the recording path as the entry chose it, never read from anywhere else. `Counter` is
/// the CPU's counter, the profile ring's own clock (a register read in user space, part of the
/// allowed static's mechanism, as the ring's stamps are). `Sim` is a simulation's clock, a `fn`
/// the simulation hands in; it exists only with the `sim-clock` feature (and in this crate's
/// tests) so a program's tick is one `mrs`/`rdtsc` a read, no branch and no call.
#[derive(Clone, Copy)]
pub enum Clock {
    Counter,
    /// A simulation's clock, a call a read.
    #[cfg(any(test, feature = "sim-clock"))]
    Sim(fn() -> u64),
}

impl RingConfig {
    #[inline(always)]
    fn tick(&self) -> u64 {
        match self.clock {
            Clock::Counter => counter(),
            #[cfg(any(test, feature = "sim-clock"))]
            Clock::Sim(clock) => {
                if Callback::active() {
                    // A callback cannot publish a nested entry or invoke its own clock.
                    return 0;
                }
                let _guard = Callback::begin();
                clock()
            }
        }
    }
}

/// Why the rings could not be installed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RingsRefused {
    /// The process has its rings already.
    Installed,
    /// No CPU counter is readable on this target and no clock was given.
    NoCounter,
}

impl fmt::Display for RingsRefused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            RingsRefused::Installed => "blaze_trace::install_rings: the process has its rings already",
            RingsRefused::NoCounter => {
                "blaze_trace::install_rings: this target has no user-space CPU counter; pass a clock"
            }
        })
    }
}

/// Makes `config` the process's rings, once: from then on every site it wants is recorded
/// there, and a sink installed beside it gets only the sites the rings do not.
pub fn install_rings(config: RingConfig) -> Result<(), RingsRefused> {
    if matches!(config.clock, Clock::Counter) && !HAS_COUNTER {
        return Err(RingsRefused::NoCounter);
    }
    PROFILE.rings.set(config).map_err(|Installed| RingsRefused::Installed)?;
    Ok(())
}

/// The process's rings, for their reader.
pub fn rings() -> Option<&'static Rings> {
    PROFILE.rings.get().map(|it| it.rings)
}

/// The tick the rings' clock reads now: what an entry's word 1 is in.
pub fn ticks() -> u64 {
    PROFILE.rings.get().map_or_else(counter, RingConfig::tick)
}

// --- The counter ------------------------------------------------------------------------

const HAS_COUNTER: bool = cfg!(any(target_arch = "aarch64", target_arch = "x86_64"));

/// The CPU's counter, read in user space; 0 on a target without one ([`install_rings`] then
/// wants a clock).
#[inline(always)]
pub fn counter() -> u64 {
    #[cfg(target_arch = "aarch64")]
    {
        let t: u64;
        // SAFETY: `cntvct_el0` is readable at EL0 on every arm64 host blaze runs on (macOS and
        // Linux enable it); the read has no side effect and writes only `t`.
        unsafe { core::arch::asm!("mrs {t}, cntvct_el0", t = out(reg) t, options(nomem, nostack, preserves_flags)) };
        t
    }
    #[cfg(target_arch = "x86_64")]
    {
        let (lo, hi): (u32, u32);
        // SAFETY: `rdtsc` is unprivileged unless CR4.TSD is set, which no host blaze runs on
        // sets; it writes only eax and edx.
        unsafe { core::arch::asm!("rdtsc", out("eax") lo, out("edx") hi, options(nomem, nostack, preserves_flags)) };
        u64::from(hi) << 32 | u64::from(lo)
    }
    #[cfg(not(any(target_arch = "aarch64", target_arch = "x86_64")))]
    {
        0
    }
}

/// The counter's ticks a second where the CPU says it (`cntfrq_el0` on arm64); `None` on
/// x86-64, where the reader times the counter against a clock instead.
pub fn counter_hz() -> Option<u64> {
    #[cfg(target_arch = "aarch64")]
    {
        let hz: u64;
        // SAFETY: as for `cntvct_el0`: `cntfrq_el0` is readable at EL0 and has no side effect.
        unsafe { core::arch::asm!("mrs {hz}, cntfrq_el0", hz = out(reg) hz, options(nomem, nostack, preserves_flags)) };
        Some(hz)
    }
    #[cfg(not(target_arch = "aarch64"))]
    {
        None
    }
}

// --- The thread -------------------------------------------------------------------------

/// Whether a thread may still claim a lane: a typed state, not a flag beside the producer.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Claim {
    /// It has not tried, or holds a lane.
    Open,
    /// Every lane was held when it tried: it records nothing more, each entry counted.
    Refused,
}

/// The calling thread's state: the profile ring's per-thread half (the module's "The process's
/// profile ring"), the one thread-local of blaze's tracing. Its sink (when it set one), its
/// lane's producer and its depth.
pub(crate) struct Thread {
    pub(crate) sink: Cell<Option<&'static dyn Sink>>,
    producer: RefCell<Option<Producer<'static, RingsAlloc, SLOT>>>,
    claim: Cell<Claim>,
    depth: Cell<u16>,
    busy: Cell<bool>,
    /// Lazy per-thread id for [`crate::capture::Capture`] lanes.
    pub(crate) capture_tid: Cell<u64>,
    /// 1-entry cache `(capture_id, lane_ptr)` for O(1), 0-atomic [`crate::capture::Capture`] lookup.
    pub(crate) capture_lane: Cell<(u64, *const ())>,
}

/// The calling thread's half of [`PROFILE`]: capped by the rings' lanes (a thread past them
/// holds no producer and counts what it would have recorded, [`unrecorded`]).
#[thread_local]
pub(crate) static THREAD: Thread = Thread {
    sink: Cell::new(None),
    producer: RefCell::new(None),
    claim: Cell::new(Claim::Open),
    depth: Cell::new(0),
    busy: Cell::new(false),
    capture_tid: Cell::new(0),
    capture_lane: Cell::new((0, ptr::null())),
};

/// Suppress recursive tracing from callbacks and restore the state on unwind.
pub(crate) struct Callback(bool, core::marker::PhantomData<*const ()>);

impl Callback {
    pub(crate) fn active() -> bool {
        THREAD.busy.get()
    }

    pub(crate) fn begin() -> Self {
        Self(THREAD.busy.replace(true), core::marker::PhantomData)
    }
}

impl Drop for Callback {
    fn drop(&mut self) {
        THREAD.busy.set(self.0);
    }
}

/// Entries refused for lack of a lane, recursive tracing or an unrepresentable value.
pub fn unrecorded() -> u64 {
    PROFILE.unrecorded.load(Ordering::Relaxed)
}

/// The bit a span id's lane starts at: lanes are under 2^12, entries under 2^51.
const LANE_SHIFT: u32 = 51;

/// The span id of entry `n` of `lane`. Zero denotes an unrepresentable id.
#[inline(always)]
pub const fn span_id(lane: u32, n: u64) -> u64 {
    if idx(lane) >= crate::ring::MOST_LANES || n >= 1 << LANE_SHIFT {
        return 0;
    }
    (Cast::<u32, u64>::widen(lane) + 1) << LANE_SHIFT | n
}

/// A span id's lane and entry number.
pub const fn span_parts(span: u64) -> Option<(u32, u64)> {
    match span >> LANE_SHIFT {
        lane if lane > 0 && lane <= Cast::<usize, u64>::widen(crate::ring::MOST_LANES) => {
            Some((Cast::<u64, u32>::narrow_or_stop(lane - 1), span & ((1 << LANE_SHIFT) - 1)))
        }
        _ => None,
    }
}

/// The calling thread's state, found once a span edge and passed down: on macOS every access
/// to a thread-local is a call through its descriptor, so a span takes one, at its enter, and
/// its guard keeps the pointer for the exit.
#[inline(always)]
pub(crate) fn here() -> *const Thread {
    &raw const THREAD
}

/// The calling thread's state's address, for `examples/cost.rs`'s ladder alone: what one
/// thread-local access costs.
#[doc(hidden)]
#[inline(always)]
pub fn thread_state() -> *const u8 {
    here().cast()
}

/// Pushes `payload` into `thread`'s ring (the calling thread's): its span id, `None` when
/// nothing was recorded.
#[inline(always)]
fn push(config: &RingConfig, thread: &Thread, payload: &[u64; WORDS]) -> Option<u64> {
    if thread.busy.get() {
        PROFILE.unrecorded.fetch_add(1, Ordering::Relaxed);
        return None;
    }
    push_part(config, thread, payload)
}

/// An entry or a text chunk emitted by the active formatter itself.
#[inline(always)]
fn push_part(config: &RingConfig, thread: &Thread, payload: &[u64; WORDS]) -> Option<u64> {
    // The borrow ends before claim_and_push calls the platform's thread-exit hook.
    if let Some(producer) = thread.producer.borrow_mut().as_mut() {
        // How::Ring is public. A manually constructed configuration must not inject its
        // entries into the thread's existing lane in a different emitter.
        if !producer.belongs_to(config.rings) {
            PROFILE.unrecorded.fetch_add(1, Ordering::Relaxed);
            return None;
        }
        return write_entry(producer, payload);
    }
    claim_and_push(config, thread, payload)
}

#[inline(always)]
fn write_entry(producer: &mut Producer<'static, RingsAlloc, SLOT>, payload: &[u64; WORDS]) -> Option<u64> {
    if producer.next() >= 1 << LANE_SHIFT {
        PROFILE.unrecorded.fetch_add(1, Ordering::Relaxed);
        return None;
    }
    Some(span_id(producer.lane().0, producer.push(payload)))
}

#[cold]
#[inline(never)]
fn claim_and_push(config: &RingConfig, thread: &Thread, payload: &[u64; WORDS]) -> Option<u64> {
    if thread.claim.get() == Claim::Open {
        if let Ok(producer) = config.rings.claim() {
            let _guard = Callback::begin();
            if at_thread_exit() {
                let mut slot = thread.producer.borrow_mut();
                return write_entry(slot.insert(producer), payload);
            }
        }
        thread.claim.set(Claim::Refused);
    }
    PROFILE.unrecorded.fetch_add(1, Ordering::Relaxed);
    None
}

/// Gives the exiting thread's lane back.
extern "C" fn ended(_: *mut u8) {
    // Later TLS destructors may still trace. Do not reacquire a lane during teardown.
    THREAD.claim.set(Claim::Refused);
    drop(THREAD.producer.take());
}

#[cfg(target_os = "macos")]
// SAFETY: dyld takes a C destructor and forwards the opaque argument unchanged.
unsafe extern "C" {
    /// dyld's thread-exit hook for thread-locals (what std's `thread_local!` destructors use;
    /// private to the platform, rule 45): `dtor(arg)` runs as the thread exits. The link is the
    /// test that the symbol exists.
    fn _tlv_atexit(dtor: unsafe extern "C" fn(*mut u8), arg: *mut u8);
}

#[cfg(all(target_os = "linux", target_env = "gnu"))]
// SAFETY: glibc takes a C destructor, its argument and the DSO address, returning
// a C int. Only the address of the linker symbol is used, never its contents.
unsafe extern "C" {
    /// glibc's thread-exit hook (what std's `thread_local!` destructors use).
    fn __cxa_thread_atexit_impl(dtor: unsafe extern "C" fn(*mut u8), arg: *mut u8, dso: *mut u8) -> i32;
    static __dso_handle: u8;
}

/// Has the calling thread give its lane back as it exits. On a target with no such hook (wasm,
/// one thread) the lane is held until the process ends.
fn at_thread_exit() -> bool {
    #[cfg(target_os = "macos")]
    // SAFETY: `ended` is a valid destructor for the life of the process and ignores `arg`.
    unsafe {
        _tlv_atexit(ended, ptr::null_mut());
    }
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    // SAFETY: glibc invokes ended on this same thread before releasing its TLS.
    // It ignores the null argument, and the DSO address identifies this object's code.
    unsafe {
        __cxa_thread_atexit_impl(ended, ptr::null_mut(), (&raw const __dso_handle).cast_mut()) == 0
    }
    #[cfg(not(all(target_os = "linux", target_env = "gnu")))]
    {
        true
    }
}

// --- Entries ----------------------------------------------------------------------------

/// The kinds of entry, word 0's low byte.
mod kind {
    pub const ENTER: u8 = 1;
    pub const EXIT: u8 = 2;
    pub const OPEN: u8 = 3;
    pub const EVENT: u8 = 4;
    pub const FIELD: u8 = 5;
    pub const TEXT: u8 = 6;
    pub const RECORD: u8 = 7;
    pub const CPU: u8 = 8;
}

/// The value tags of a field entry.
mod tag {
    pub const I64: u8 = 1;
    pub const U64: u8 = 2;
    pub const F64: u8 = 3;
    pub const BOOL: u8 = 4;
    pub const I128: u8 = 5;
    pub const U128: u8 = 6;
    pub const TEXT: u8 = 7;
}

#[inline(always)]
fn head(kind: u8, tag: u8, small: u16, site: u32) -> u64 {
    u64::from(site) << 32 | u64::from(small) << 16 | u64::from(tag) << 8 | u64::from(kind)
}

/// A parent as an entry's word 2: 0 the thread's innermost span, `u64::MAX` none.
#[inline]
fn parent_word(parent: Parent) -> u64 {
    match parent {
        Parent::Current => 0,
        Parent::Root => u64::MAX,
        Parent::Explicit(id) => id.into_u64(),
    }
}

// Preserve explicit sink IDs that coincide with the two implicit parent sentinels.
fn parent_tag(parent: Parent) -> u8 {
    match parent {
        Parent::Current | Parent::Root => 0,
        Parent::Explicit(id) => u8::from(matches!(id.into_u64(), 0 | u64::MAX)),
    }
}

/// One entry, as the reader reads it.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Entry {
    /// The thread entered `span` of `site` at `depth` (0 outermost).
    Enter { site: u32, depth: u16, tick: u64, span: u64 },
    Exit { site: u32, depth: u16, tick: u64, span: u64 },
    /// A span of `site` began. Its id is this entry's and any fields follow.
    Open { site: u32, tick: u64, parent: Parent },
    /// An event of `site`; its fields follow.
    Event { site: u32, depth: u16, tick: u64, parent: Parent },
    /// `span` of `site` was given a field later; it follows.
    Record { site: u32, span: u64 },
    /// Field `index` of the open, event or record before it.
    Field { index: u16, value: Raw },
    /// 16 bytes (or `len`) of the text field that follows.
    Text { len: u8, bytes: [u8; 16] },
    /// The driver's CPU time of the thread at a task's boundary.
    Cpu { tick: u64, cpu_ns: u64 },
    /// A kind no writer of this version makes.
    Unknown { word: u64 },
}

/// A field's value as an entry holds it.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Raw {
    I64(i64),
    U64(u64),
    F64(f64),
    Bool(bool),
    I128(i128),
    U128(u128),
    /// The preceding chunks held `kept` bytes. A cut of MAX denotes an unknown or
    /// saturated omitted length, including formatter failure.
    Text { kept: u64, cut: u64 },
    Unknown { tag: u8 },
}

fn parent_of_word(tag: u8, word: u64) -> Parent {
    if tag == 1 {
        return Parent::Explicit(crate::Id::from_u64(word));
    }
    match word {
        0 => Parent::Current,
        u64::MAX => Parent::Root,
        id => Parent::Explicit(crate::Id::from_u64(id)),
    }
}

/// Reads an entry's three payload words.
pub fn decode(words: [u64; WORDS]) -> Entry {
    let [w0, w1, w2] = words;
    let [kind, tag, a, b, c, d, e, f] = w0.to_le_bytes();
    let small = u16::from_le_bytes([a, b]);
    let site = u32::from_le_bytes([c, d, e, f]);
    match kind {
        kind::OPEN | kind::EVENT | kind::ENTER | kind::EXIT | kind::RECORD
            if site == 0 || idx(site) >= MOST_SITES => Entry::Unknown { word: w0 },
        // Unlike an explicit parent, these references always name a ring open.
        kind::ENTER | kind::EXIT | kind::RECORD if span_parts(w2).is_none() => Entry::Unknown { word: w0 },
        // The writer needs room for the entered depth as well as its parent depth.
        kind::ENTER | kind::EXIT if small == u16::MAX => Entry::Unknown { word: w0 },
        kind::OPEN | kind::EVENT if tag > 1 || (tag == 1 && !matches!(w2, 0 | u64::MAX)) => {
            Entry::Unknown { word: w0 }
        }
        kind::ENTER if tag == 0 => Entry::Enter { site, depth: small, tick: w1, span: w2 },
        kind::EXIT if tag == 0 => Entry::Exit { site, depth: small, tick: w1, span: w2 },
        kind::OPEN if small == 0 => Entry::Open { site, tick: w1, parent: parent_of_word(tag, w2) },
        kind::EVENT => Entry::Event { site, depth: small, tick: w1, parent: parent_of_word(tag, w2) },
        kind::RECORD if tag == 0 && small == 0 && w1 == 0 => Entry::Record { site, span: w2 },
        kind::FIELD if site == 0 => Entry::Field {
            index: small,
            value: match tag {
                tag::I64 if w2 == 0 => Raw::I64(i64::from_le_bytes(w1.to_le_bytes())),
                tag::U64 if w2 == 0 => Raw::U64(w1),
                tag::F64 if w2 == 0 => Raw::F64(f64::from_bits(w1)),
                tag::BOOL if w1 <= 1 && w2 == 0 => Raw::Bool(w1 == 1),
                tag::I128 => Raw::I128(i128::from_le_bytes((u128::from(w2) << 64 | u128::from(w1)).to_le_bytes())),
                tag::U128 => Raw::U128(u128::from(w2) << 64 | u128::from(w1)),
                tag::TEXT if w1 <= MOST_TEXT => Raw::Text { kept: w1, cut: w2 },
                tag => Raw::Unknown { tag },
            },
        },
        kind::TEXT if small == 0 && site == 0 && (1..=16).contains(&tag) => {
            let bytes = (u128::from(w2) << 64 | u128::from(w1)).to_le_bytes();
            if bytes.iter().skip(usize::from(tag)).any(|&byte| byte != 0) {
                return Entry::Unknown { word: w0 };
            }
            Entry::Text { len: tag, bytes }
        }
        kind::CPU if w0 == head(kind::CPU, 0, 0, 0) => Entry::Cpu { tick: w1, cpu_ns: w2 },
        _ => Entry::Unknown { word: w0 },
    }
}

/// Text written into 16-byte entries as it is formatted, at most the config's
/// [`TraceLimits::most_text`] bytes.
struct Text<'c> {
    config: &'c RingConfig,
    chunk: [u8; 16],
    len: usize,
    kept: u64,
    cut: u64,
}

/// Each 16-byte payload is stored low word first, independent of host endianness.
fn payload_words(tag: u8, bytes: [u8; 16]) -> (u8, u64, u64) {
    let [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p] = bytes;
    (tag, u64::from_le_bytes([a, b, c, d, e, f, g, h]), u64::from_le_bytes([i, j, k, l, m, n, o, p]))
}

impl Text<'_> {
    fn flush(&mut self) {
        if self.len == 0 {
            return;
        }
        let (len, low, high) = payload_words(self.len.saturate::<u8>(), self.chunk);
        push_part(self.config, &THREAD, &[head(kind::TEXT, len, 0, 0), low, high]);
        self.chunk = [0; 16];
        self.len = 0;
    }
}

impl fmt::Write for Text<'_> {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        let room = if self.cut == 0 { self.config.limits.most_text.min(MOST_TEXT) - self.kept } else { 0 };
        let mut take = room.saturate::<usize>().min(text.len());
        while !text.is_char_boundary(take) {
            take -= 1;
        }
        self.cut = self.cut.saturating_add((text.len() - take).widen_to::<u64>());
        for byte in text.bytes().take(take) {
            *self.chunk.get_mut(self.len).ok_or(fmt::Error)? = byte;
            self.len += 1;
            self.kept += 1;
            if self.len == 16 {
                self.flush();
            }
        }
        Ok(())
    }
}

/// Writes each value given as a field entry (text first as its text entries).
fn fields(config: &RingConfig, values: Values<'_>) {
    for (index, value) in values.iter().enumerate() {
        if let Some(value) = value {
            match u16::try_from(index) {
                Ok(index) => field(config, index, value),
                Err(_) => {
                    PROFILE.unrecorded.fetch_add(1, Ordering::Relaxed);
                }
            }
        }
    }
}

fn formatted(config: &RingConfig, args: fmt::Arguments<'_>) -> (u8, u64, u64) {
    let _guard = Callback::begin();
    let mut text = Text { config, chunk: [0; 16], len: 0, kept: 0, cut: 0 };
    if fmt::write(&mut text, args).is_err() {
        // No byte count exists for the missing suffix of a failed formatter.
        PROFILE.unrecorded.fetch_add(1, Ordering::Relaxed);
        text.cut = u64::MAX;
    }
    text.flush();
    (tag::TEXT, text.kept, text.cut)
}

fn field(config: &RingConfig, index: u16, value: &Value<'_>) {
    let (tag, low, high) = match *value {
        Value::I64(it) => (tag::I64, u64::from_le_bytes(it.to_le_bytes()), 0),
        Value::U64(it) => (tag::U64, it, 0),
        Value::F64(it) => (tag::F64, it.to_bits(), 0),
        Value::Bool(it) => (tag::BOOL, u64::from(it), 0),
        Value::I128(it) => payload_words(tag::I128, it.to_le_bytes()),
        Value::U128(it) => payload_words(tag::U128, it.to_le_bytes()),
        Value::Str(it) => formatted(config, format_args!("{it}")),
        Value::Debug(it) => formatted(config, format_args!("{it:?}")),
        Value::Display(it) => formatted(config, format_args!("{it}")),
    };
    push(config, &THREAD, &[head(kind::FIELD, tag, index, 0), low, high]);
}

/// A span begins. Write the open entry and any fields, returning its id.
pub(crate) fn open(config: &RingConfig, site: u32, parent: Parent, values: Values<'_>) -> u64 {
    let words = [head(kind::OPEN, parent_tag(parent), 0, site), config.tick(), parent_word(parent)];
    let Some(id) = push(config, &THREAD, &words) else { return 0 };
    fields(config, values);
    id
}

/// An event: its entry and fields.
pub(crate) fn event(config: &RingConfig, site: u32, parent: Parent, values: Values<'_>) {
    let thread = &THREAD;
    let words = [head(kind::EVENT, parent_tag(parent), thread.depth.get(), site), config.tick(), parent_word(parent)];
    if push(config, thread, &words).is_some() {
        fields(config, values);
    }
}

/// `span` was given field `index` its site names.
pub(crate) fn record(config: &RingConfig, site: u32, span: u64, index: usize, value: &Value<'_>) {
    let Ok(index) = u16::try_from(index) else {
        PROFILE.unrecorded.fetch_add(1, Ordering::Relaxed);
        return;
    };
    if push(config, &THREAD, &[head(kind::RECORD, 0, 0, site), 0, span]).is_some() {
        field(config, index, value);
    }
}

/// Returns the thread for a matching exit, or null if no edge was written.
#[inline(always)]
pub(crate) fn enter(config: &RingConfig, site: u32, span: u64) -> *const Thread {
    let thread = &THREAD;
    let tick = config.tick();
    let Some(depth) = thread.depth.get().checked_add(1) else {
        PROFILE.unrecorded.fetch_add(1, Ordering::Relaxed);
        return ptr::null();
    };
    if push(config, thread, &[head(kind::ENTER, 0, depth - 1, site), tick, span]).is_none() {
        return ptr::null();
    }
    thread.depth.set(depth);
    thread
}

/// The thread whose state `here` is leaves `span`.
///
/// # Safety
///
/// `here` is what [`enter`] returned on the calling thread.
#[inline(always)]
pub(crate) unsafe fn exit(config: &RingConfig, here: *const Thread, site: u32, span: u64) {
    // SAFETY: the caller's promise: the calling thread's own state, live while it is.
    let thread = unsafe { &*here };
    let Some(depth) = thread.depth.get().checked_sub(1) else {
        PROFILE.unrecorded.fetch_add(1, Ordering::Relaxed);
        return;
    };
    thread.depth.set(depth);
    push(config, thread, &[head(kind::EXIT, 0, depth, site), config.tick(), span]);
}

/// A task's boundary on the calling thread, with the thread's CPU time as the driver read it:
/// the reader shares the CPU between two boundaries among the spans between them by wall time.
pub fn task_boundary(cpu_ns: u64) {
    if let Some(config) = PROFILE.rings.get() {
        push(config, &THREAD, &[head(kind::CPU, 0, 0, 0), config.tick(), cpu_ns]);
    }
}

/// Pushes three words of the caller's into the thread's ring, as an entry of kind 0x80 and up
/// (the caller's to define): a driver's own records, and the comparison in `examples/cost.rs`.
/// Its span id, `None` when nothing was recorded.
#[inline(always)]
pub fn emit(words: [u64; WORDS]) -> Option<u64> {
    let config = PROFILE.rings.get()?;
    push(config, &THREAD, &words)
}

#[cfg(test)]
mod tests {
    extern crate std;

    use super::{
        Clock, Entry, Parent, Raw, RingConfig, Rings, TraceLimits, decode, head, kind, parent_tag, parent_word, tag,
    };
    use crate::ring::{Got, Lane};
    use crate::{Id, Value};
    use core::fmt;

    #[test]
    fn concurrent_registration_claims_one_row() {
        static SITE: super::Site = super::Site::new(&crate::Metadata::new(
            "race",
            "registration",
            crate::Level::INFO,
            None,
            None,
            None,
            crate::field::FieldSet::new(&[]),
            crate::Kind::EVENT,
        ));
        std::thread::scope(|scope| {
            for _ in 0..8 {
                scope.spawn(|| {
                    let state = super::register(&SITE);
                    assert_eq!(state >> super::ID_SHIFT, SITE.id());
                });
            }
        });
        let rows = super::PROFILE.sites.iter().filter(|row| {
            core::ptr::eq(row.load(core::sync::atomic::Ordering::Acquire), &SITE)
        });
        assert_eq!(rows.count(), 1);
    }

    #[test]
    fn mismatched_ring_decisions_cannot_publish_different_open_and_edge_sites() {
        static SITE: super::Site = super::Site::new(&crate::Metadata::new(
            "unregistered", "dispatch", crate::Level::INFO, None, None, None,
            crate::field::FieldSet::new(&[]), crate::Kind::SPAN,
        ));
        let alloc = blaze_own::testing::heap().shared();
        let rings: &'static Rings =
            blaze_own::Box::leak_static(blaze_own::Box::new_in(Rings::new_in(1, 8, alloc).unwrap(), alloc));
        let config = RingConfig {
            rings,
            wants: |_| true,
            clock: Clock::Sim(|| 1),
            limits: TraceLimits::SHIPPED,
        };
        let config: &'static RingConfig = blaze_own::Box::leak_static(blaze_own::Box::new_in(config, alloc));
        for id in [0, 1] {
            let how = super::How::Ring(config, id);
            assert!(crate::Span::open(&SITE, how, Parent::Root, &[]).is_none());
            crate::Event::emit(&SITE, how, Parent::Root, &[]);
        }
        assert_eq!(rings.head(Lane(0)), 0);
    }

    #[test]
    fn impossible_sites_span_references_and_edge_depths_are_unknown() {
        let span = super::span_id(0, 0);
        for kind in [kind::OPEN, kind::EVENT, kind::ENTER, kind::EXIT, kind::RECORD] {
            for site in [0, u32::MAX] {
                let word = head(kind, 0, 0, site);
                assert_eq!(decode([word, 0, span]), Entry::Unknown { word });
            }
        }
        for kind in [kind::ENTER, kind::EXIT, kind::RECORD] {
            let word = head(kind, 0, 0, 1);
            for id in [0, 1, u64::MAX] {
                assert_eq!(decode([word, 0, id]), Entry::Unknown { word });
            }
            assert_ne!(decode([word, 0, span]), Entry::Unknown { word });
        }
        for kind in [kind::ENTER, kind::EXIT] {
            let word = head(kind, 0, u16::MAX, 1);
            assert_eq!(decode([word, 0, span]), Entry::Unknown { word });
        }
        assert!(matches!(decode([head(kind::EVENT, 0, u16::MAX, 1), 0, 0]), Entry::Event { .. }));
    }

    #[test]
    fn explicit_parents_and_invalid_tags() {
        for id in [0, 1, u64::MAX] {
            let parent = Parent::Explicit(Id::from_u64(id));
            let words = [head(kind::OPEN, parent_tag(parent), 0, 1), 2, parent_word(parent)];
            assert_eq!(decode(words), Entry::Open { site: 1, tick: 2, parent });
        }
        for word in [
            head(kind::OPEN, 2, 0, 1),
            head(kind::TEXT, 17, 0, 0),
            head(kind::ENTER, 1, 0, 1),
            head(kind::FIELD, tag::U64, 0, 1),
        ] {
            assert_eq!(decode([word, 0, 0]), Entry::Unknown { word });
        }
        let word = head(kind::TEXT, 1, 0, 0);
        assert_eq!(decode([word, 256, 0]), Entry::Unknown { word });
        for (tag, low, high) in [(tag::TEXT, super::MOST_TEXT + 1, 0), (tag::U64, 0, 1)] {
            assert_eq!(
                decode([head(kind::FIELD, tag, 1, 0), low, high]),
                Entry::Field { index: 1, value: Raw::Unknown { tag } }
            );
        }
        assert_eq!(
            decode([head(kind::FIELD, tag::BOOL, 1, 0), 2, 0]),
            Entry::Field { index: 1, value: Raw::Unknown { tag: tag::BOOL } }
        );
    }

    #[test]
    fn nested_formatting_keeps_one_utf8_prefix() {
        struct Nested<'a>(&'a RingConfig);

        impl fmt::Display for Nested<'_> {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("0123456789abcdef")?;
                super::event(self.0, 2, Parent::Root, &[]);
                f.write_str("é")?;
                f.write_str("x")
            }
        }

        std::thread::spawn(|| {
            let alloc = blaze_own::testing::heap().shared();
            let rings: &'static Rings =
                blaze_own::Box::leak_static(blaze_own::Box::new_in(Rings::new_in(1, 8, alloc).unwrap(), alloc));
            let config = RingConfig {
                rings,
                wants: |_| true,
                clock: Clock::Sim(|| 1),
                limits: TraceLimits { most_text: 17 },
            };
            super::event(&config, 1, Parent::Root, &[Some(Value::Display(&Nested(&config)))]);
            let mut entries = [None; 3];
            let next = rings.drain::<3>(Lane(0), 0, |got| match got {
                Got::Entry { n, words } => entries[usize::try_from(n).expect("entry index")] = Some(decode(words)),
                Got::Lost { .. } => panic!("three entries fit in eight slots"),
            }).unwrap();
            assert_eq!(next, 3);
            assert_eq!(entries[1], Some(Entry::Text { len: 16, bytes: *b"0123456789abcdef" }));
            assert_eq!(entries[2], Some(Entry::Field { index: 0, value: Raw::Text { kept: 16, cut: 3 } }));
        }).join().unwrap();
    }
}
