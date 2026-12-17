//! Code placed at run time made findable by the system's unwinder, through ONE lookup over the
//! placed records' unwind entries (docs/plan/design/backend-next.md, the critic's point 10;
//! run.md piece 11, part C; what lifts D91's stop at a raised panic).
//!
//! Every tier's record carries its unwind rows (blaze-tier `Emitted::unwind_frame`,
//! `Emitted::unwind`). [`eh_bytes`] makes them the one `.eh_frame` entry blaze-code eh.rs writes
//! (a CIE, its FDE, the ending zero, the LSDA), for the address they will live at; the placer
//! copies them there and tells this file the [`Span`]: the code's range and the entry's.
//!
//! **macOS: a lookup callback, not one registration a function.** The system's libunwind takes
//! a finder, `__unw_add_find_dynamic_unwind_sections(find)`, and asks it, for a pc no loaded image
//! holds, for the `.eh_frame` bytes that cover it ([`find`] answers from the [`Registry`] by a
//! binary search per active run). One callback covers the life of the process.
//! Rule 45 (a private API where it is better): the symbol is exported by
//! libSystem's libunwind (macOS 14 and later, from LLVM's libunwind, `libunwind.h`'s
//! `unw_find_dynamic_unwind_sections`) but is in no public SDK header: it is looked up at run
//! time with `dlsym`, and when it is missing `RunRegistry::install` refuses by name ([`RegError::Missing`]):
//! there is no second route (`__register_frame` a function is code_unwind.rs's path today, and
//! this one replaces it, rule 3). `tests::the_dynamic_sections_finder_exists` checks the symbol.
//!
//! libunwind caches an FDE it found through a finder in its `DwarfFDECache`, keyed by the
//! sections' `dso_base`: [`find`] gives each record's first code byte as its `dso_base`, and
//! [`Writer::remove`] and run teardown drop cached rows with `__deregister_frame(dso_base)`, which in LLVM's
//! libunwind is `__unw_remove_dynamic_fde`, "remove all with that mh" (UnwindLevel1-gcc-ext.c).
//! TO VERIFY by a test on a real machine: that a record placed where a freed one was is unwound
//! by its own entry (the cache row gone).
//!
//! **Linux:** libgcc's `__register_frame` takes a run of entries ended by a zero length, which
//! eh.rs's bytes are: [`Writer::add`] registers each record's entry (crate::unwind), and
//! [`Writer::remove`] or run teardown takes it back. libgcc sorts its objects' FDEs on the first search, so a
//! throw is a binary search there too. The [`Registry`] is kept on both hosts: backtraces and the
//! debugger interface (jit_debug.rs) read it.
//!
//! **Windows ARM64:** a native run uses only SEH tables. The writer registers each
//! table before publication. The last run owner withdraws any tables not already
//! retired, after all guest threads and their TLS callbacks have finished.
//!
//! **The callback runs during a throw**, on any thread, possibly one that holds any lock of the
//! program's: it allocates nothing and takes no lock. The registry is a left-right pair of sorted
//! arrays of fixed capacity: the one writer (the control thread, [`Writer`]) edits the side no
//! reader can be in, publishes it with one store of `current`, and drains readers before reusing
//! the old side or releasing a removed span. A reader
//! counts itself on the side it read `current` as, then reads `current` again: if it moved, it
//! backs off without reading (the side may be under edit). All of `current` and the counts are
//! `SeqCst`, which is what makes "the reader saw `current == side` after counting itself" mean
//! "the writer's drain will see the count".

use core::cell::UnsafeCell;
use core::fmt;
use core::marker::PhantomData;
use core::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::Arc;

use blaze_code::eh::{self, EhError, Entry, Placed};
use blaze_code::unwind::{self, UnwindError};
use blaze_own::{Alloc, DropWith, LinearGuard, SharedAlloc, cap};
use blaze_tier::Emitted;

use crate::guarded::guard;

/// How many times a reader re-counts itself when the writer flipped sides under it. A flip
/// happens once an edit, so this is never reached unless a writer edits in a tight loop while a
/// throw runs; then the throw is told "not found" and [`Registry::missed`] counts it (the stop
/// line reports it): never a silent loss.
pub const READ_TRIES: u32 = 1 << 10;

/// How many spins the writer waits for the old side's readers (rule 18: a bound). A reader is
/// a binary search: thousands of spins are already a stuck reader.
pub const DRAIN_SPINS: u32 = 1 << 22;

/// One placed record: its code `[code_lo, code_hi)` and its unwind entry
/// at `[eh_at, eh_at + eh_len)`. DWARF entries contain CIE, FDE and the ending
/// zero, excluding the LSDA. Windows ARM64 entries contain .pdata then .xdata.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Span {
    pub code_lo: u64,
    pub code_hi: u64,
    pub eh_at: u64,
    pub eh_len: u64,
    /// The placer's own name for the record (an index into its table): what a backtrace or the
    /// debugger interface reads its positions from.
    pub id: u64,
}

/// What [`eh_bytes`] made.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Made {
    /// Where the FDE and the LSDA are in the bytes.
    pub entry: Entry,
    /// The `.eh_frame` part's length: a [`Span::eh_len`].
    pub eh_len: u64,
}

/// Why a record could not be registered, or the registry could not be made or installed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RegError {
    /// The system's unwinder lacks the symbol (rule 45: looked up at run time, refused by name).
    Missing { symbol: &'static str },
    /// The symbol refused the call with libunwind's code (`UNW_EINVAL`, `UNW_ENOMEM`).
    Refused { symbol: &'static str, code: i32 },
    /// Another writer holds the registry (there is one: the control thread).
    WriterTaken,
    #[cfg(all(windows, target_arch = "aarch64"))]
    MixedUnwindFormats,
    /// The registry or its arrays could not be allocated.
    Alloc { cap: usize },
    /// The registry holds `cap` records (rule 18: a table has a cap; it is sized at start).
    Full { cap: usize },
    /// A span covers no code, or its unwind extent is empty or wraps.
    Empty { code_lo: u64, code_hi: u64 },
    /// A span overlaps one registered.
    Overlaps { code_lo: u64, other_lo: u64 },
    /// No record starts at `code_lo`.
    NotRegistered { code_lo: u64 },
    /// The spare side remained busy for [`DRAIN_SPINS`] spins. No change was published.
    ReadersHeld { code_lo: u64 },
    /// A record's code is past what an entry's length holds.
    CodeTooLarge { len: usize },
    /// The record's rows were refused (blaze-code unwind.rs).
    Rows(UnwindError),
    /// The entry could not be made (blaze-code eh.rs).
    Eh(EhError),
}

impl fmt::Display for RegError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let rule = "(blaze-launch-rt unwind_reg.rs)";
        match *self {
            RegError::Missing { symbol } => write!(
                f,
                "the system's unwinder has no `{symbol}`, through which placed code is found when a panic unwinds (rule 45; macOS 14 or later has it) {rule}"
            ),
            RegError::Refused { symbol, code } => write!(f, "`{symbol}` refused the registry's finder with code {code} {rule}"),
            RegError::WriterTaken => write!(f, "the unwind registry's writer is taken: the control thread is its one writer {rule}"),
            #[cfg(all(windows, target_arch = "aarch64"))]
            RegError::MixedUnwindFormats => write!(f, "a run cannot mix Windows ARM64 function tables and DWARF entries {rule}"),
            RegError::Alloc { cap } => write!(f, "the unwind registry for {cap} records could not be allocated {rule}"),
            RegError::Full { cap } => write!(f, "the unwind registry holds its {cap} records: it is sized when the launcher starts (rule 18) {rule}"),
            RegError::Empty { code_lo, code_hi } => write!(f, "the placed record at {code_lo:#x}..{code_hi:#x} has no code or an empty or overflowing unwind extent {rule}"),
            RegError::Overlaps { code_lo, other_lo } => {
                write!(f, "the placed record at {code_lo:#x} overlaps the one registered at {other_lo:#x} {rule}")
            }
            RegError::NotRegistered { code_lo } => write!(f, "no placed record is registered at {code_lo:#x} {rule}"),
            RegError::ReadersHeld { code_lo } => write!(
                f,
                "a throw held the unwind registry for {DRAIN_SPINS} spins before editing the record at {code_lo:#x} {rule}"
            ),
            RegError::CodeTooLarge { len } => write!(f, "a placed record's {len} bytes of code are past what its unwind entry holds {rule}"),
            RegError::Rows(error) => write!(f, "{error}"),
            RegError::Eh(error) => write!(f, "{error}"),
        }
    }
}

impl core::error::Error for RegError {}

/// Writes `record`'s unwind entry into `out` (cleared first) for the address `at` says, from the
/// record's rows: blaze-code eh.rs's bytes, through `unwind::of_rows`, so every tier's record is
/// unwound by the one entry writer. `out`'s bytes are then copied to `at.entry_at` by the placer.
pub fn eh_bytes(record: &Emitted<'_>, at: Placed, out: &mut cap::Vec<u8>) -> Result<Made, RegError> using alloc: Alloc<'_> {
    let len = record.code.len();
    let code_len = u32::try_from(len).map_err(|_| RegError::CodeTooLarge { len })?;
    let of_rows = if record.is_x86_64 { unwind::of_rows_x86_64 } else { unwind::of_rows };
    let rows = of_rows(record.unwind_frame, record.unwind.as_slice(), code_len).map_err(RegError::Rows)?;
    let entry = eh::entry(&rows, at, &mut (&mut *out, alloc)).map_err(RegError::Eh)?;
    let eh_len = crate::wide(entry.lsda.unwrap_or(out.len()));
    Ok(Made { entry, eh_len })
}

/// The span whose code holds `pc` in `spans` (sorted by `code_lo`, disjoint): a binary search.
/// Allocates nothing, so the finder may call it during a throw.
pub fn find(spans: &[Span], pc: u64) -> Option<Span> {
    let past = spans.partition_point(|span| span.code_lo <= pc);
    let span = *spans.get(past.checked_sub(1)?)?;
    (pc < span.code_hi).then_some(span)
}

/// Puts `span` in `spans` at its place: refused when it is empty, overlaps a neighbour, or the
/// array is at its capacity (it never grows: the reader's side must not move).
pub fn insert(spans: &mut cap::Vec<Span>, span: Span) -> Result<(), RegError> using alloc: Alloc<'_> {
    let at = insertion_at(spans.as_slice(), spans.capacity(), span)?;
    insert_at(spans, at, span);
    Ok(())
}

fn insert_at(spans: &mut cap::Vec<Span>, at: usize, span: Span) using alloc: Alloc<'_> {
    if at == spans.len() {
        spans.push(span);
    } else {
        spans.insert_shift(at, span);
    }
}

fn insertion_at(spans: &[Span], capacity: usize, span: Span) -> Result<usize, RegError> {
    if span.code_lo >= span.code_hi || span.eh_len == 0 || span.eh_at.checked_add(span.eh_len).is_none() {
        return Err(RegError::Empty { code_lo: span.code_lo, code_hi: span.code_hi });
    }
    // Fast path for monotonic bump allocation (`Region::Area`): O(1) append with zero shifting.
    if spans.last().is_none_or(|before| before.code_hi <= span.code_lo) {
        if spans.len() == capacity {
            return Err(RegError::Full { cap: capacity });
        }
        return Ok(spans.len());
    }
    let at = spans.partition_point(|other| other.code_lo < span.code_lo);
    if let Some(next) = spans.get(at).filter(|next| next.code_lo < span.code_hi) {
        return Err(RegError::Overlaps { code_lo: span.code_lo, other_lo: next.code_lo });
    }
    if let Some(before) = at.checked_sub(1).and_then(|i| spans.get(i)).filter(|before| before.code_hi > span.code_lo) {
        return Err(RegError::Overlaps { code_lo: span.code_lo, other_lo: before.code_lo });
    }
    if spans.len() == capacity {
        return Err(RegError::Full { cap: capacity });
    }
    Ok(at)
}

/// Takes the span starting at `code_lo` out of `spans`.
pub fn remove(spans: &mut cap::Vec<Span>, code_lo: u64) -> Result<Span, RegError> {
    match spans.binary_search_by_key(&code_lo, |span| span.code_lo) {
        Ok(at) => Ok(spans.remove_shift(at)),
        Err(_) => Err(RegError::NotRegistered { code_lo }),
    }
}

/// One incremental Left-Right edit applied to the live side and owed to the spare side.
#[derive(Clone, Copy)]
enum PendingEdit {
    Add(Span),
    Remove(u64),
}

/// How the spare side relates to the live side (owned by the one writer).
#[derive(Clone, Copy)]
enum SpareState {
    /// Both sides hold identical spans.
    Synced,
    /// The spare side is behind the live side by one `add` or `remove` edit (replayed in O(1)
    /// for monotonic appends instead of copying the entire table).
    Behind(PendingEdit),
}

/// The placed records, read by a throw on any thread and written by one [`Writer`] (the module
/// says how).
pub struct Registry {
    #[cfg(any(target_os = "macos", test))]
    next: core::sync::atomic::AtomicPtr<Registry>,
    sides: [UnsafeCell<core::mem::ManuallyDrop<cap::Vec<Span>>>; 2],
    /// A shared capability preserves the registry's `Send` contract across allocator teardown.
    alloc: SharedAlloc<'static>,
    /// State of the non-live side relative to the live side; only accessed by the one writer.
    spare_state: UnsafeCell<SpareState>,
    /// The side readers read: 0 or 1.
    current: AtomicUsize,
    /// How many readers are counted on each side.
    readers: [AtomicUsize; 2],
    writer: AtomicBool,
    // Only the writer and final owner consult this. A Windows registry may
    // also hold DWARF-only spans, which were never registered with the OS.
    #[cfg(all(windows, target_arch = "aarch64"))]
    arm64: AtomicBool,
    /// Lookups that gave up after [`READ_TRIES`].
    missed: AtomicU64,
    cap: usize,
}

// SAFETY: the sides and `spare_state` are written only by the one `Writer` (claimed by `writer`),
// and only the side no reader is on (the module's protocol: a reader reads a side only after
// counting itself on it and seeing `current` still name it, and the writer edits the side
// `current` does not name and drains a side before its next edit of it); everything else is
// atomics. The vectors and the shared allocator are themselves `Send + Sync`.
unsafe impl Sync for Registry {}

impl Drop for Registry {
    fn drop(&mut self) {
        for side in &mut self.sides {
            // SAFETY: `Drop::drop` runs at most once; each side's `cap::Vec<Span>` is taken once
            // and torn down via `DropWith<Alloc>`.
            let spans = unsafe { core::mem::ManuallyDrop::take(side.get_mut()) };
            spans.drop_with(self.alloc.local());
        }
    }
}

#[inline]
fn wrap_side<T>(#[blaze::consumes] value: T) -> core::mem::ManuallyDrop<T> {
    core::mem::ManuallyDrop::new(value)
}

// Both selectors start at zero and only toggle the low bit.
#[inline]
fn side_of<T>([left, right]: &[T; 2], index: usize) -> &T {
    if index == 0 { left } else { right }
}

impl Registry {
    /// A registry for at most `cap` records, its two arrays in `alloc`.
    pub fn new_in(cap: usize, alloc: SharedAlloc<'static>) -> Result<Registry, RegError> {
        let shared = alloc;
        let local = alloc.local();
        with alloc = local {
        let first = guard(cap::Vec::try_with_capacity(cap).map_err(|_| RegError::Alloc { cap })?, local);
        let second = guard(cap::Vec::try_with_capacity(cap).map_err(|_| RegError::Alloc { cap })?, local);
        let (first, _) = first.dismiss();
        let (second, _) = second.dismiss();
        Ok(Registry {
            #[cfg(any(target_os = "macos", test))]
            next: core::sync::atomic::AtomicPtr::new(core::ptr::null_mut()),
            sides: [
                UnsafeCell::new(wrap_side(first)),
                UnsafeCell::new(wrap_side(second)),
            ],
            alloc: shared,
            spare_state: UnsafeCell::new(SpareState::Synced),
            current: AtomicUsize::new(0),
            readers: [AtomicUsize::new(0), AtomicUsize::new(0)],
            writer: AtomicBool::new(false),
            #[cfg(all(windows, target_arch = "aarch64"))]
            arm64: AtomicBool::new(false),
            missed: AtomicU64::new(0),
            cap,
        })
        }
    }

    pub fn cap(&self) -> usize {
        self.cap
    }

    /// Lookups that gave up (the stop line names the count when a throw found nothing).
    pub fn missed(&self) -> u64 {
        self.missed.load(Ordering::Relaxed)
    }

    /// The span whose code holds `pc`. No allocation, no lock: safe in a throw.
    pub fn lookup(&self, pc: u64) -> Option<Span> {
        for _ in 0..READ_TRIES {
            let side = self.current.load(Ordering::SeqCst) & 1;
            let readers = side_of(&self.readers, side);
            readers.fetch_add(1, Ordering::SeqCst);
            if self.current.load(Ordering::SeqCst) == side {
                // SAFETY: counted on `side` and `current` still names it, so the writer's drain
                // of `side` (before any edit of it) waits for this count: nothing writes the
                // array while it is read here.
                let spans = unsafe { &*side_of(&self.sides, side).get() };
                let found = find(spans.as_slice(), pc);
                readers.fetch_sub(1, Ordering::SeqCst);
                return found;
            }
            readers.fetch_sub(1, Ordering::SeqCst);
        }
        self.missed.fetch_add(1, Ordering::Relaxed);
        None
    }

    /// The one writer, or [`RegError::WriterTaken`].
    pub fn writer(&self) -> Result<Writer<'_>, RegError> {
        Writer::claim(Owner::Borrowed(self))
    }
}

/// A run keeps its entries until both control and the guest (including TLS destructors)
/// have finished. Only the finder itself survives the last run.
pub(crate) struct RunRegistry {
    registry: LinearGuard<cap::Box<Registry>, fn(cap::Box<Registry>)>,
}

impl RunRegistry {
    pub(crate) fn install(cap: usize, alloc: SharedAlloc<'static>) -> Result<Arc<Self>, RegError> {
        fn release(#[blaze::consumes] registry: cap::Box<Registry>) {
            let local = registry.alloc.local();
            registry.drop_with(local);
        }
        #[cfg(target_os = "macos")]
        macos::install()?;
        let made = Registry::new_in(cap, alloc)?;
        let registry = with alloc = alloc.local() { cap::Box::try_new(made) }
            .map_err(|_| RegError::Alloc { cap })?;
        let run = Arc::new(Self { registry: LinearGuard::new(registry, release) });
        #[cfg(any(target_os = "macos", test))]
        // SAFETY: the box stays at a stable address until Drop detaches it and drains readers.
        unsafe { active::attach(&run.registry) };
        Ok(run)
    }

    pub(crate) fn writer(self: &Arc<Self>) -> Result<Writer<'static>, RegError> {
        Writer::claim(Owner::Run(Arc::clone(self)))
    }
}

impl Drop for RunRegistry {
    fn drop(&mut self) {
        let registry: &Registry = &self.registry;
        #[cfg(any(target_os = "macos", test))]
        active::detach(registry);
        let live = registry.current.load(Ordering::SeqCst);
        // SAFETY: the last owner has no writer and detach drained all finder readers.
        // Only successfully registered spans remain on the published side.
        let spans = unsafe { &*side_of(&registry.sides, live).get() };
        for &span in spans.as_slice() {
            #[cfg(all(windows, target_arch = "aarch64"))]
            if registry.arm64.load(Ordering::Relaxed) {
                // SAFETY: add_arm64 registered this exact pointer. No thread
                // can still execute or walk the run. Never return storage to
                // the caller while Windows might still reference its bytes.
                if unsafe { unregister_arm64(span) }.is_err() {
                    std::process::abort();
                }
                continue;
            }
            // SAFETY: the run has ended and its mappings are still live. Each live row
            // had one os_add and has not been individually removed.
            unsafe { os_remove(span) };
        }
    }
}

enum Owner<'r> {
    Borrowed(&'r Registry),
    Run(Arc<RunRegistry>),
}

impl Owner<'_> {
    fn registry(&self) -> &Registry {
        match self {
            Self::Borrowed(registry) => registry,
            Self::Run(run) => &run.registry,
        }
    }
}

/// The registry's one writer: the control thread's, never sent to another (`!Send`).
pub struct Writer<'r> {
    owner: Owner<'r>,
    _one_thread: PhantomData<*const ()>,
}

impl Drop for Writer<'_> {
    fn drop(&mut self) {
        self.owner.registry().writer.store(false, Ordering::Release);
    }
}

impl<'r> Writer<'r> {
    fn claim(owner: Owner<'r>) -> Result<Self, RegError> {
        owner.registry().writer.compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed)
            .map_err(|_| RegError::WriterTaken)?;
        Ok(Self { owner, _one_thread: PhantomData })
    }

    /// Brings `spare` up to date with `live`, applies `change`, flips `current`, records
    /// `next_state` for the newly-spare side. A timeout must precede publication so the
    /// published table and OS registrations cannot disagree on an error path.
    fn run_edit<T>(
        &mut self,
        code_lo: u64,
        next_state: SpareState,
        change: impl FnOnce(&mut cap::Vec<Span>, Alloc<'static>) -> Result<T, RegError>,
    ) -> Result<T, RegError> {
        let registry = self.owner.registry();
        with alloc = registry.alloc.local() {
        let live = registry.current.load(Ordering::SeqCst) & 1;
        let spare = live ^ 1;
        for spin in 0..DRAIN_SPINS {
            if side_of(&registry.readers, spare).load(Ordering::SeqCst) == 0 {
                break;
            }
            if spin + 1 == DRAIN_SPINS {
                return Err(RegError::ReadersHeld { code_lo });
            }
            core::hint::spin_loop();
        }
        // SAFETY: `spare` is the side `current` does not name, drained above.
        // A reader that counts itself on it now sees `current == live` on
        // its second load and backs off without reading. So nothing reads it, and this writer is
        // the one writer.
        let next = unsafe { &mut *side_of(&registry.sides, spare).get() };
        // SAFETY: `spare_state` is owned exclusively by the one writer while `writer` is true.
        let spare_state = unsafe { &mut *registry.spare_state.get() };
        match *spare_state {
            SpareState::Synced => {}
            // Invariant `spare-is-live-minus-one-edit`: `spare` held what `live` held before its
            // last edit, and that edit succeeded on `live`, so replaying it here cannot be
            // refused; a refusal means the two sides drifted apart, a registry bug.
            SpareState::Behind(PendingEdit::Add(span)) => {
                insert(next, span)?;
            }
            SpareState::Behind(PendingEdit::Remove(prev_lo)) => {
                remove(next, prev_lo)?;
            }
        }
        *spare_state = SpareState::Synced;
        let out = change(next, registry.alloc.local())?;
        *spare_state = next_state;
        registry.current.store(spare, Ordering::SeqCst);
        if matches!(next_state, SpareState::Behind(PendingEdit::Remove(_))) {
            // A removed entry's storage cannot be released until pre-flip readers
            // finish. DWARF deregistration follows this drain. ARM64's OS lookup
            // is independent of these readers, which only copy Span values.
            drain(side_of(&registry.readers, live));
        }
        Ok(out)
        }
    }

    /// Internal table-only add (without calling OS unwinder registration).
    fn add_table(&mut self, span: Span) -> Result<(), RegError> {
        self.run_edit(span.code_lo, SpareState::Behind(PendingEdit::Add(span)), |spans, alloc| with alloc = alloc { insert(spans, span) })
    }

    /// Internal table-only remove (without calling OS unwinder deregistration).
    fn remove_table(&mut self, code_lo: u64) -> Result<Span, RegError> {
        self.run_edit(code_lo, SpareState::Behind(PendingEdit::Remove(code_lo)), |spans, _| remove(spans, code_lo))
    }

    /// Register the run view's ARM64 .pdata with Windows before publishing its slot.
    ///
    /// # Safety
    ///
    /// The table at `span.eh_at` contains `count` sorted ARM64 entries followed by
    /// valid .xdata, with RVAs from `base`. Both code and table stay pinned and
    /// unchanged until a successful [`Writer::remove_arm64`] or the last run
    /// owner drops. A borrowed registry requires explicit retirement or
    /// process-lifetime storage. Finish all stack walks before retirement.
    #[cfg(all(windows, target_arch = "aarch64"))]
    pub unsafe fn add_arm64(&mut self, span: Span, count: u32, base: usize) -> Result<(), RegError> {
        use blaze_sys::windows::diagnostics::add_function_table;

        let native = self.owner.registry().arm64.load(Ordering::Relaxed);
        self.run_edit(span.code_lo, SpareState::Behind(PendingEdit::Add(span)), |spans, alloc| {
            if !native && !spans.is_empty() {
                return Err(RegError::MixedUnwindFormats);
            }
            let at = insertion_at(spans, spans.capacity(), span)?;
            // SAFETY: the caller pinned a complete table in the same image as its code.
            // After validation, inserting into the reserved slot cannot fail.
            unsafe { add_function_table(span.eh_at as *mut _, count, base) }
                .map_err(|why| RegError::Refused { symbol: "RtlAddFunctionTable", code: why.code().cast_signed() })?;
            with alloc = alloc { insert_at(spans, at, span); }
            Ok(())
        })?;
        self.owner.registry().arm64.store(true, Ordering::Relaxed);
        Ok(())
    }

    /// Withdraw an explicitly retired ARM64 table. Merely replacing a slot is
    /// insufficient: an old generation can still have frames on other stacks.
    ///
    /// # Safety
    ///
    /// `code_lo` names a table registered by [`Writer::add_arm64`]. No thread
    /// may execute, unwind through or retain a pointer into this generation.
    /// On any error, keep its code and table pinned.
    #[cfg(all(windows, target_arch = "aarch64"))]
    pub unsafe fn remove_arm64(&mut self, code_lo: u64) -> Result<Span, RegError> {
        if !self.owner.registry().arm64.load(Ordering::Relaxed) {
            return Err(RegError::NotRegistered { code_lo });
        }
        self.run_edit(code_lo, SpareState::Behind(PendingEdit::Remove(code_lo)), |spans, _| {
            let at = spans.binary_search_by_key(&code_lo, |span| span.code_lo)
                .map_err(|_| RegError::NotRegistered { code_lo })?;
            // SAFETY: the caller has quiesced execution and stack walks.
            // Windows does not use this registry's finder. Withdraw the OS
            // registration before publication so a refusal changes neither
            // side. The table bytes stay pinned through run_edit's drain.
            unsafe { unregister_arm64(spans[at]) }?;
            Ok(spans.remove_shift(at))
        })
    }

    /// Registers `span`: from the return, a throw through its code finds its entry.
    ///
    /// # Safety
    ///
    /// The entry's bytes ([`eh_bytes`]'s, made for `span.eh_at` and the code at `span.code_lo`)
    /// are at `span.eh_at`, and they and the code stay as they are until [`Writer::remove`]
    /// succeeds or the last run owner drops. A borrowed `Registry::writer` has no run owner,
    /// so it requires explicit removal or process-lifetime storage. Before either teardown,
    /// finish all execution and stack walks through the code. The finder pins the table
    /// only until it returns, while libunwind may still be consuming the returned bytes.
    // SAFETY: The caller supplies complete, aligned, addressable frame bytes
    // with exposed provenance, valid for the registration lifetime above.
    pub unsafe fn add(&mut self, span: Span) -> Result<(), RegError> {
        #[cfg(all(windows, target_arch = "aarch64"))]
        if self.owner.registry().arm64.load(Ordering::Relaxed) {
            return Err(RegError::MixedUnwindFormats);
        }
        self.add_table(span)?;
        // SAFETY: the caller's contract, passed on.
        unsafe { os_add(span) };
        Ok(())
    }

    /// Takes the record at `code_lo` back. From an `Ok` return no throw reads its entry, and the
    /// caller may free the entry and the code (when no thread is in the code: the caller's).
    ///
    /// # Safety
    ///
    /// No thread executes or walks the record, including after this call.
    // SAFETY: The caller must quiesce all executions and stack walks before removal.
    pub unsafe fn remove(&mut self, code_lo: u64) -> Result<Span, RegError> {
        #[cfg(all(windows, target_arch = "aarch64"))]
        if self.owner.registry().arm64.load(Ordering::Relaxed) {
            return Err(RegError::MixedUnwindFormats);
        }
        let span = self.remove_table(code_lo)?;
        // SAFETY: the span was in the registry, so `add` registered it, once; no thread is in
        // its code (the caller's contract).
        unsafe { os_remove(span) };
        Ok(span)
    }
}

/// # Safety
///
/// The live table was registered by add_arm64 and all its users have quiesced.
#[cfg(all(windows, target_arch = "aarch64"))]
unsafe fn unregister_arm64(span: Span) -> Result<(), RegError> {
    // SAFETY: exact pointer registered with RtlAddFunctionTable, as required above.
    unsafe { blaze_sys::windows::diagnostics::delete_function_table(span.eh_at as *mut _) }
        .map_err(|why| RegError::Refused { symbol: "RtlDeleteFunctionTable", code: why.code().cast_signed() })
}

/// Linux: the record's entry told to libgcc (macOS: nothing; the finder answers).
///
/// # Safety
///
/// As [`Writer::add`].
#[cfg(target_os = "linux")]
// SAFETY: Writer::add requires an unregistered, live, zero-terminated entry.
unsafe fn os_add(span: Span) {
    // SAFETY: the caller's contract: an ended run of entries at `eh_at` that outlives its
    // registration (crate::unwind::register's own contract; on Linux its `fde` is unused).
    unsafe { crate::unwind::register(usize::from_ne_bytes(span.eh_at.to_ne_bytes()), 0) }
}

#[cfg(any(target_os = "macos", target_os = "windows"))]
// SAFETY: Same lifetime contract as Writer::add across all platform hooks.
unsafe fn os_add(_span: Span) {}

/// Linux: the entry taken back from libgcc. macOS: libunwind's cached FDE rows of the record
/// dropped. Windows: DWARF `.eh_frame` is unused (SEH uses `RtlAddFunctionTable`).
///
/// # Safety
///
/// `span` was registered by [`os_add`], once, and no thread is in its code.
#[cfg(target_os = "linux")]
// SAFETY: The caller owns a live registration with no outstanding walks.
unsafe fn os_remove(span: Span) {
    // SAFETY: the caller's contract (crate::unwind::deregister's own).
    unsafe { crate::unwind::deregister(usize::from_ne_bytes(span.eh_at.to_ne_bytes()), 0) }
}

#[cfg(target_os = "macos")]
// SAFETY: No outstanding walk may use or recache this image's FDE.
unsafe fn os_remove(span: Span) {
    // SAFETY: `__deregister_frame(p)` only drops libunwind's cached FDE rows whose image base
    // is `p` (LLVM libunwind: `__unw_remove_dynamic_fde`, "remove all with that mh"); it reads
    // nothing at `p`. `p` is the `dso_base` the finder gave for this span.
    unsafe { macos::__deregister_frame(core::ptr::with_exposed_provenance(usize::from_ne_bytes(span.code_lo.to_ne_bytes()))) }
}

#[cfg(target_os = "windows")]
// SAFETY: Same quiescence requirement as Writer::remove across platforms.
unsafe fn os_remove(_span: Span) {}

/// After unlinking, reclamation cannot time out and free memory under a reader.
fn drain(readers: &AtomicUsize) {
    while readers.load(Ordering::SeqCst) != 0 {
        std::thread::yield_now();
    }
}

/// Only run startup and teardown take the lock. The finder may interrupt either one.
/// A reader pins the list before loading any link. Unlink switches epochs so throws
/// in other runs cannot keep the retiring run alive indefinitely.
#[cfg(any(target_os = "macos", test))]
mod active {
    use super::{AtomicUsize, Ordering::SeqCst, Registry, Span, drain};
    use blaze_core::lock::Lock;
    use core::sync::atomic::AtomicPtr;

    static EDIT: Lock<()> = Lock::unrecorded("launch.unwind.runs", ());
    static HEAD: AtomicPtr<Registry> = AtomicPtr::new(core::ptr::null_mut());
    static EPOCH: AtomicUsize = AtomicUsize::new(0);
    static READERS: [AtomicUsize; 2] = [const { AtomicUsize::new(0) }; 2];

    /// # Safety
    /// Attach once, keeping the registry alive and immovable until detach returns.
    // SAFETY: HEAD borrows this unique list node through the final epoch drain.
    pub(super) unsafe fn attach(registry: &Registry) {
        let _edit = EDIT.lock();
        registry.next.store(HEAD.load(SeqCst), SeqCst);
        HEAD.store(core::ptr::from_ref(registry).cast_mut(), SeqCst);
    }

    pub(super) fn detach(registry: &Registry) {
        let _edit = EDIT.lock();
        let mut link = &HEAD;
        // Ensure the node is absent, then drain even if already unlinked.
        while let Some(node) = core::ptr::NonNull::new(link.load(SeqCst)) {
            if core::ptr::eq(node.as_ptr(), registry) {
                link.store(registry.next.load(SeqCst), SeqCst);
                break;
            }
            // SAFETY: every linked node is boxed until detach finishes under EDIT.
            link = unsafe { &node.as_ref().next };
        }
        let old = EPOCH.fetch_xor(1, SeqCst);
        drain(super::side_of(&READERS, old));
    }

    pub(super) struct Reader(&'static AtomicUsize);

    impl Reader {
        pub(super) fn pin() -> Self {
            loop {
                let epoch = EPOCH.load(SeqCst);
                let count = super::side_of(&READERS, epoch);
                count.fetch_add(1, SeqCst);
                if EPOCH.load(SeqCst) == epoch {
                    return Self(count);
                }
                count.fetch_sub(1, SeqCst);
            }
        }

        pub(super) fn lookup(&self, pc: u64) -> Option<Span> {
            let mut node = HEAD.load(SeqCst);
            while !node.is_null() {
                // SAFETY: the epoch recheck precedes every link load. A detach either
                // unlinked this node before we read it or must drain our count first.
                let registry = unsafe { &*node };
                if let Some(span) = registry.lookup(pc) {
                    return Some(span);
                }
                node = registry.next.load(SeqCst);
            }
            None
        }
    }

    impl Drop for Reader {
        fn drop(&mut self) {
            self.0.fetch_sub(1, SeqCst);
        }
    }

    #[cfg(test)]
    pub(super) fn lookup(pc: u64) -> Option<Span> {
        Reader::pin().lookup(pc)
    }
}

#[cfg(target_os = "macos")]
pub use macos::FINDER_SYMBOL;

#[cfg(target_os = "macos")]
mod macos {
    use blaze_sys::posix::thread::{RTLD_DEFAULT, dlsym};
    use core::ffi::{c_int, c_void};
    use super::{RegError, active};

    /// The finder's registration (rule 45: private by convention, looked up at run time).
    pub const FINDER_SYMBOL: &str = "__unw_add_find_dynamic_unwind_sections";
    const FINDER_C: &core::ffi::CStr = c"__unw_add_find_dynamic_unwind_sections";

    // SAFETY: Apple's libunwind takes the cache key as a single pointer.
    unsafe extern "C" {
        pub(super) fn __deregister_frame(entry: *const u8);
    }

    /// libunwind.h's `unw_dynamic_unwind_sections` (LLVM libunwind, the form Apple's has): five
    /// words (`unw_word_t` and `size_t` are both 64 bits on arm64 macOS), as an array so that
    /// the fields only C reads are no dead fields here.
    pub(super) type DynamicSections = [usize; 5];

    /// libunwind.h's `unw_find_dynamic_unwind_sections`.
    type Find = unsafe extern "C" fn(addr: usize, info: *mut DynamicSections) -> c_int;
    /// `__unw_add_find_dynamic_unwind_sections`'s type.
    type AddFind = unsafe extern "C" fn(find: Find) -> c_int;

    pub(super) fn install() -> Result<(), RegError> {
        use blaze_core::lock::Lock;

        static INSTALLED: Lock<bool> = Lock::unrecorded("launch.unwind.finder", false);
        let mut installed = INSTALLED.lock();
        if !*installed {
            install_finder()?;
            *installed = true;
        }
        Ok(())
    }

    fn install_finder() -> Result<(), RegError> {
        // SAFETY: `dlsym` with `RTLD_DEFAULT` and a NUL-ended name only reads the name.
        let symbol = unsafe { dlsym(RTLD_DEFAULT, FINDER_C.as_ptr()) };
        if symbol.is_null() {
            return Err(RegError::Missing { symbol: FINDER_SYMBOL });
        }
        // SAFETY: the symbol is libunwind's `__unw_add_find_dynamic_unwind_sections`, whose C
        // type (libunwind.h) is `int (unw_find_dynamic_unwind_sections)`: `AddFind`.
        let add: AddFind = unsafe { core::mem::transmute::<*mut c_void, AddFind>(symbol) };
        // SAFETY: `find` has the finder's C type and stays valid for the process (a fn item).
        let code = unsafe { add(find) };
        if code != 0 {
            return Err(RegError::Refused { symbol: FINDER_SYMBOL, code });
        }
        Ok(())
    }

    /// The finder libunwind calls during a throw (or a backtrace) for a pc no image holds: the
    /// record's `.eh_frame` part, its first code byte as the image base. Allocates nothing,
    /// takes no lock, cannot panic (a `find` of slices and atomics).
    // SAFETY: A non-null info must exclusively designate one writable,
    // aligned unw_dynamic_unwind_sections for the duration of the callback.
    unsafe extern "C" fn find(addr: usize, info: *mut DynamicSections) -> c_int {
        if info.is_null() {
            return 0;
        }
        let reader = active::Reader::pin();
        let Some(span) = reader.lookup(crate::wide(addr)) else {
            return 0;
        };
        // DSO base, DWARF section and length, empty compact-unwind section.
        let sections: DynamicSections = [span.code_lo, span.eh_at, span.eh_len, 0, 0]
            .map(|word| usize::from_ne_bytes(word.to_ne_bytes()));
        // SAFETY: libunwind passes its own `unw_dynamic_unwind_sections` to fill (non-null:
        // checked above), writable and aligned as the C struct `DynamicSections` mirrors.
        unsafe { info.write(sections) };
        1
    }

    /// For the tests: the finder as libunwind calls it.
    #[cfg(test)]
    pub(super) fn call_find(addr: u64) -> Option<DynamicSections> {
        let mut out: DynamicSections = [0; 5];
        // SAFETY: `out` is a valid `DynamicSections` for the call.
        let found = unsafe { find(usize::from_ne_bytes(addr.to_ne_bytes()), &mut out) };
        (found != 0).then_some(out)
    }
}

#[cfg(test)]
#[path = "unwind_reg_tests.rs"]
mod tests;
