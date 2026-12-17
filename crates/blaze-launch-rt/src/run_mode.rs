//! The launcher's run mode (docs/plan/design/run.md, "End state (corrected 2026-11-16)",
//! piece 5; bottom.md section 11): the program's process under `blaze run`, its parent on the
//! socket pair at descriptor 3, its code placed one record at a time on first call.
//!
//! No executable is written and nothing is compiled before the first instruction. The launcher
//! numbers the entry's slot, points its word at its stub, and calls it; the stub fires, the
//! control thread asks the parent (`Up::Need`, blaze-launch wire/run.rs), and the parent answers
//! with the slots it numbers (`Down::Declare`) and the record to place (`Down::Publish`), or why
//! there is none (`Down::Failed`). A record's targets are named by symbol; placing it completes
//! every site against the run's slot words (blaze-code `place::place`), registers its unwind
//! entry, and only then stores the slot's word (crate::code_unwind::publish's order). Every
//! thread waiting in the stub is then woken to load the word again.
//!
//! **Statics** (run.md, "Statics in the run"): a static has no stub, so the parent sends each
//! one a record names (`Down::Data`, its symbol and datum record) before that record. One
//! message is one batch ([`Act::Statics`], [`RunMode::place_statics`]): every datum in it is
//! read and given its room first, so a word naming another static of the batch resolves; then
//! each is filled (blaze-code `datum::fill`), copied, and only then its word stored
//! ([`Memory::publish_static`]). A read-only datum's room is in the code area, read-only in the
//! run view as a relro part is. A code record's load of a static reads that word.
//!
//! Two parts:
//!
//! - [`RunMode`], sans-IO: events in ([`Event`]), actions out ([`Act`]), the wire's bytes in an
//!   outbox the driver writes. The first-call machine is blaze-run's
//!   [`blaze_run::first_call::FirstCall`] (one ask, one placement, however many threads fire one
//!   stub). [`RunMode::place`] does one placement through the [`Memory`] seam, so the simulation
//!   (run_mode/tests.rs) and the process run the same order.
//! - [`run`], the thin driver: the one mapping (slot words, address words, outside words, stubs,
//!   entry thunks, the code area: one reservation, so every `adrp` reaches), the control thread,
//!   the socket's reader thread, and the program's entry called on the process's first thread.
//!
//! **Slots.** The child numbers its own slots as symbols first appear (FirstCall's rule); the
//! parent numbers its own in `Declare`. Each local slot keeps the parent's number once declared
//! ([`RunMode`]'s two maps), and a need names the parent's slot when there is one, else the
//! symbol (`Needed::Symbol`). The entry is numbered first: slot 0.
//!
//! **What is refused by name**, never guessed (rule 3): a record at the optimized tier for a slot
//! whose fast code is not bound yet (a bound one is promoted: [`Act::Promote`]); a target that is a vtable or a
//! thread-local, or a writable static (run.md, "Statics in the run", steps 3 and 4); a record naming a
//! static the parent did not send before it ([`RunModeError::StaticNotTold`]); a record whose pads land placed
//! before the parent's `Down::Personality` named the program's personality routine
//! ([`EhError::NoPersonality`]; run_mode/personality.rs); an outside name the run's binder
//! does not bind, naming the record, the symbol and the name ([`RunModeError::Outside`]); an
//! entry form none of `unit`, `c-main`, `hosted` and `comptime` ([`Start::parse`]); run
//! mode outside AArch64 and Linux x86-64. A parent's `Failed` stops the program with
//! [`STOPPED`] (D86) naming the function.
//!
//! **C names** (THE BINDER SEAM, run_mode/bind.rs): a record's `Space::Outside` target, from a
//! call, a load of its word or a datum's word, resolves first to what the program defines (a
//! declared slot or a told static of the name's own symbol), then through the run's strategy,
//! a type parameter: [`Dlsym`] for an ordinary run, [`Table`] (blaze-comptime-sys) for a
//! compile-time one.
//!
//! **A hosted entry** (`hosted:<symbol>`, bstd's `bstd_hosted_start`; run.md, "Every program
//! runs in the child") is called with bstd's host table, which the launcher makes in this
//! process over its own world before [`run`] ([`Handed::Hosted`]); this crate never names bstd.
//!
//! **A compile-time entry** (`comptime:<symbol>`, D175) is called as C `main` with the
//! compile-time host's arguments ([`Handed::Comptime`]), its C names bound through the table,
//! and [`run`] returns its status ([`End::Return`]): the launcher owns the process (G5).
//!
//! **TO VERIFY BY A TEST** (listed in the piece's report): (1) the two-view code area
//! (`sys::Code`) runs placed code under the launcher's current signature (run.md, "Executable
//! memory": ad hoc signed runs, the hardened runtime kills it); (2) an unwind entry's length does
//! not depend on the addresses it is made for (eh.rs writes every address as an 8-byte absptr),
//! which [`RunMode::place`] relies on to size the entry before it has its address; (3) the
//! hello-world rung's entry is `extern "C" fn()`, C `main(argc, argv)` or bstd's hosted
//! `extern "C" fn(*const HostTable) -> i32`, the three forms [`EntryForm`] has.
//!
//! The simulation (run_mode/tests.rs) prints "run_mode: one need, one placement; plant
//! StoreBeforeRegister caught".

use core::fmt;
use core::sync::atomic::{AtomicU8, AtomicU64, Ordering};
use std::thread;

use blaze_code::datum::{self, DatumError, DatumView, FillError, Place as DatumPlace};
use blaze_code::eh::{self, EhError, Entry, Placed};
use blaze_code::image::ImageError;
use blaze_code::place::{At, PlaceError, Words};
use blaze_code::record::{Space, Symbol as CodeSymbol, Target};
use blaze_tier::record::{FormError, RecordView, place_resolved};
use blaze_code::unwind::UnwindError;
use blaze_launch::observe::{Kind as ObserveKind, Observe, ObserveWrite, Slotword};
use blaze_launch::wire::run::{
    BYTES_HELD_MOST, Declared, Down, Failure, FnSigHash, HookKind, HotPatchRefuse, HotPatchUp,
    MAX_HOT_BLOB_BYTES, MAX_PATCH_BINDS, Needed, PatchBind, SlotSig, Symbol as WireSymbol, Up,
};
use blaze_launch::wire::tier_up::{TierUpDown, TierUpReady, TierUpRequest, TierUpUp, is_tier_up_frame};
use blaze_launch::wire::{List, RecordId, WireError, split};
use blaze_launch::{MOST_BOOT_IMAGE_BYTES, Slot, Thread, Tier, Txn};
use blaze_own::blaze_int::idx as index_of;
use blaze_own::{Alloc, cap};
use blaze_run::first_call::{self, Do, FirstCall, Woken};
use blaze_run::{CodeRef, FindingsRef, Nanos, SlotId, ThreadId, Why};

use crate::code_unwind::{self, Step};
use crate::wide;
use crate::guarded::{Covariant, Guarded, guard};
use crate::native_lib::{NativeError, PATH_MOST, RecordFiles};

/// Minimum stack headroom (32 MiB) guaranteed for JIT guest execution so large fast-tier JIT
/// frames or deep recursive passes (such as `blaze-scripts ratchets`, AST/MIR walkers) do not
/// hit macOS's tiny 8 MiB default main-thread stack guard (`si_addr == sp`).
pub const JIT_MIN_STACK_BYTES: usize = 32 << 20;
/// Dedicated stack size (64 MiB) requested via `RLIMIT_STACK` on Linux or a scoped entry thread
/// when the calling thread has less than [`JIT_MIN_STACK_BYTES`] (macOS's 8 MiB main thread).
pub const JIT_ENTRY_STACK_BYTES: usize = 64 << 20;

/// Raises the soft `RLIMIT_STACK` up to `min(JIT_ENTRY_STACK_BYTES, rlim_max)` on Linux where
/// raising `RLIMIT_STACK` grows the main thread's stack ceiling immediately. Never lowers an
/// already-larger limit and never fails startup if the kernel refuses; returns whether the soft
/// limit was raised.
pub fn ensure_jit_rlimit_stack() -> bool {
    #[cfg(target_os = "linux")]
    {
        let target = u64::try_from(JIT_ENTRY_STACK_BYTES).unwrap_or(u64::MAX);
        let Ok(cur) = blaze_sys::linux::host::prlimit64(0, blaze_sys::linux::host::Resource::STACK, None) else {
            return false;
        };
        if cur.rlim_cur != blaze_sys::linux::host::RLIM_INFINITY && cur.rlim_cur < target {
            let raised = if cur.rlim_max == blaze_sys::linux::host::RLIM_INFINITY {
                target
            } else {
                target.min(cur.rlim_max)
            };
            if raised > cur.rlim_cur {
                let next = blaze_sys::linux::host::Rlimit { rlim_cur: raised, rlim_max: cur.rlim_max };
                return blaze_sys::linux::host::prlimit64(
                    0,
                    blaze_sys::linux::host::Resource::STACK,
                    Some(&next),
                )
                .is_ok();
            }
        }
    }
    false
}

/// Returns the calling thread's effective stack size in bytes (`None` when unavailable).
pub fn current_thread_stack_bytes() -> Option<usize> {
    #[cfg(target_os = "macos")]
    {
        blaze_sys::posix::thread::this_thread_stack()
            .ok()
            .map(|range| range.high.saturating_sub(range.low))
    }
    #[cfg(target_os = "linux")]
    {
        if blaze_sys::linux::sample::gettid() == blaze_sys::posix::thread::getpid() {
            // The Linux main thread's `[stack]` VMA grows lazily on page faults up to `RLIMIT_STACK`.
            return blaze_sys::linux::host::prlimit64(0, blaze_sys::linux::host::Resource::STACK, None)
                .ok()
                .map(|lim| {
                    if lim.rlim_cur == blaze_sys::linux::host::RLIM_INFINITY {
                        usize::MAX
                    } else {
                        usize::try_from(lim.rlim_cur).unwrap_or(usize::MAX)
                    }
                });
        }
        blaze_sys::posix::thread::this_thread_stack()
            .ok()
            .map(|range| range.high.saturating_sub(range.low))
    }
    #[cfg(target_os = "windows")]
    {
        let (low, high) = blaze_sys::windows::threading::current_thread_stack_limits();
        Some(high.saturating_sub(low))
    }
    #[cfg(not(any(target_os = "macos", target_os = "linux", target_os = "windows")))]
    {
        None
    }
}

/// Pure decision for whether guest entry execution must move onto a dedicated
/// [`JIT_ENTRY_STACK_BYTES`] (64 MiB) thread:
/// - `Handed::Comptime` stays on the calling thread (host-layer TLS is bound there).
/// - `force_main` (`BLAZE_JIT_MAIN_THREAD=1`) keeps the OS main thread when explicitly requested.
/// - Otherwise moves to a 64 MiB stack thread whenever the current stack is below
///   [`JIT_MIN_STACK_BYTES`] (32 MiB), preventing macOS's 8 MiB main-thread stack overflow.
pub(crate) fn should_use_large_entry_thread(
    handed: &Handed,
    current_stack_bytes: Option<usize>,
    force_main: bool,
) -> bool {
    if matches!(handed, Handed::Comptime(_)) || force_main {
        return false;
    }
    current_stack_bytes.is_some_and(|bytes| bytes < JIT_MIN_STACK_BYTES)
}

/// Only the exact value `1` opts out of a dedicated entry thread.
#[cfg(unix)]
fn jit_main_thread_forced() -> bool {
    std::env::var_os("BLAZE_JIT_MAIN_THREAD").is_some_and(|value| value == "1")
}

/// Runs `f` on a dedicated [`JIT_ENTRY_STACK_BYTES`] (64 MiB) thread whenever the calling thread
/// has less than [`JIT_MIN_STACK_BYTES`] (32 MiB) of stack headroom (e.g. macOS's 8 MiB default
/// main thread) and `allow_large_thread` is true; otherwise runs `f` directly inline.
pub fn run_with_jit_stack<F, R>(allow_large_thread: bool, f: F) -> Result<R, &'static str>
where
    F: FnOnce() -> R + Send,
    R: Send,
{
    let _raised = ensure_jit_rlimit_stack();
    let needs_large = allow_large_thread
        && current_thread_stack_bytes().is_some_and(|bytes| bytes < JIT_MIN_STACK_BYTES);
    if !needs_large {
        return Ok(f());
    }
    thread::scope(|scope| {
        let handle = thread::Builder::new()
            .name("blaze-jit-main".to_owned())
            .stack_size(JIT_ENTRY_STACK_BYTES)
            .spawn_scoped(scope, f)
            .map_err(|_| "failed to spawn 64 MiB JIT entry thread")?;
        handle.join().map_err(|_| "64 MiB JIT entry thread panicked")
    })
}

#[cfg(test)]
pub(crate) fn run_on_tiny_stack<F, R>(f: F) -> R
where
    F: FnOnce() -> R + Send + 'static,
    R: Send + 'static,
{
    thread::Builder::new()
        .name("tiny-caller-test".to_owned())
        .stack_size(1 << 20)
        .spawn(f)
        .expect("spawn tiny caller")
        .join()
        .expect("tiny caller thread must complete without stack overflow")
}

/// The exit status of a program blaze stopped: it could not build or start it, or stopped it
/// at a function it cannot build (decision D86: what `env` and `timeout` use for the tool's
/// own failure; Rust's 101 stays the program's panic).
pub const STOPPED: i32 = 125;

/// The most slots a run's reservation holds: words, stubs and thunks for each.
pub const MOST_SLOTS: u32 = 1 << 20;
/// The most C names one run binds (`dlsym`), each a word.
pub const MOST_OUTSIDE: u32 = 1 << 14;
/// The most statics one run places, each a word holding its address (run.md, "Statics in the
/// run").
pub const MOST_STATICS: u32 = 1 << 16;
/// The most threads waiting in stubs at once (single source of truth in `stub_wait`).
pub const MOST_WAITERS: u32 = crate::stub_wait::MOST_WAITERS_COUNT;
/// How long an ask may go unanswered before its waiters fail (rule 18): the parent's own
/// compile has a shorter deadline, so this fires only when the parent is stuck.
pub const ASK_BOUND: Nanos = Nanos(crate::stub_wait::ASK_BOUND_NS);
/// The reader thread's wait for the parent's bytes: each one that passes gives the control
/// thread a tick, so its own wait is bounded by this.
pub const TICK_MS: i32 = 5;
/// Call count threshold at which a `-O0` JIT'd function queues a non-blocking opt tier-up.
pub const TIER_UP_CALL_THRESHOLD: u32 = blaze_launch::wire::tier_up::TIER_UP_CALL_THRESHOLD;
/// Hard bound on concurrent in-flight background opt tier-up requests (Rule 18).
pub const MAX_INFLIGHT_TIERUP: usize = blaze_launch::wire::tier_up::MAX_INFLIGHT_TIERUP;
/// Hard bound on active count stubs armed for cold functions in one process (Rule 18).
const MAX_COUNTED_SLOTS: usize = 16_384;
/// Hard bound on pre-armed count stubs when `TierUpDown::Enable` arrives on a boot image.
const MAX_PREARM_COUNT_STUBS: usize = 16_384;

/// Per-symbol JIT tiering lifecycle state (`Cold -> Queued -> Opt | Skipped`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum TierState {
    /// Executing `-O0` fast-tier code.
    Cold = 0,
    /// Threshold reached; non-blocking `TierUpRequest` sent to parent.
    Queued = 1,
    /// Promoted to opt optimized machine code; slot word atomically swapped.
    Opt = 2,
    /// Parent declined opt tier-up (`TierUpDown::Skip`); stays on `-O0` with inflight slot freed.
    Skipped = 3,
}

impl TierState {
    const fn as_u8(self) -> u8 {
        match self {
            TierState::Cold => 0,
            TierState::Queued => 1,
            TierState::Opt => 2,
            TierState::Skipped => 3,
        }
    }

    const fn from_u8(raw: u8) -> TierState {
        match raw {
            1 => TierState::Queued,
            2 => TierState::Opt,
            3 => TierState::Skipped,
            _ => TierState::Cold,
        }
    }
}

/// Where code records come from when the parent files them: the store's folder the parent wrote
/// them into. A run whose parent sends them inline
/// (`Down::Bytes`) reads none from here (run_mode/received.rs: one run reads one way).
pub trait RecordSource {
    /// An optional preauthenticated backing for repeated in-process launches.
    /// A supplied backing must match the requested digest or launch fails.
    #[cfg(target_os = "linux")]
    fn sealed_image(&self) -> Option<&crate::bzex::SealedImage> {
        None
    }

    /// The bytes of record `id`, whole, checked to be that record's (once, when first read).
    fn bytes(&self, id: RecordId) -> Result<&[u8], RunModeError>;

    /// Reads record `id` into `scratch` when backed by files, or borrows directly when in-memory.
    /// Reuse the buffer for transient records to avoid retaining each one for the process lifetime.
    fn read_into<'a>(&'a self, id: RecordId, scratch: &'a mut cap::Vec<u8>) -> Result<&'a [u8], RunModeError> using alloc: Alloc<'_> {
        let _ = scratch;
        self.bytes(id)
    }
}

/// What the run mode is told.
#[derive(Clone, Copy, Debug)]
pub enum Event<'e> {
    /// Bytes the parent wrote, as the socket gave them (any part of any number of frames).
    Frame(&'e [u8]),
    /// `thread` called `slot` and waits in its stub.
    Fired { thread: Thread, slot: SlotId },
    /// The driver's clock reads this.
    Tick(Nanos),
    /// The parent's socket ended.
    Closed,
}

/// Why the program is stopped.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Stop {
    /// `symbol`'s function, called through `slot`, has no code, for `why` (for `NotBuilt`, the
    /// parent's words are [`RunMode::parent_said`]).
    Failed { slot: SlotId, symbol: CodeSymbol, why: Why },
    /// A thread needs code and the parent is gone.
    ParentGone { waiting: usize },
}

/// One thing for the driver to do, in the order given.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Act {
    /// A slot is new: its words are made to name its stub ([`Memory::stub`]).
    Stub { slot: SlotId },
    /// Place `record` as `slot`'s body ([`RunMode::place`]).
    Place { slot: SlotId, record: RecordId },
    /// Place `record`, `slot`'s optimized code, in the hot region and publish it by one store of
    /// the slot word ([`RunMode::promote`]); no thread waits on it.
    Promote { slot: SlotId, record: RecordId },
    /// Place `record`, a compiled `Opt` mid-loop OSR entry variant for `(slot, header)`, in the
    /// hot region, register it in [`crate::poll::global_osr_registry`], and arm `blaze_poll_page`
    /// ([`RunMode::install_osr`]).
    InstallOsr { slot: SlotId, header: u32, record: RecordId },
    /// Wake `thread`, waiting in `slot`'s stub, to load the word again: it names the body.
    Wake { thread: Thread, slot: SlotId },
    /// End the process with [`STOPPED`], saying why.
    Stop(Stop),
    /// Load the program's native library `record` ([`RunMode::load_native`]): its slots are
    /// stubbed, its words and pointer cells filled; its init list goes to the first thread.
    Native { record: RecordId },
    /// Place the statics the parent's last `Data` told, together ([`RunMode::place_statics`]):
    /// before the acts after it, so before any record that names them.
    Statics,
    /// Make the run's thread-local descriptor and key, as the parent's `ThreadLocals` said
    /// ([`RunMode::make_thread_locals`]): before any record naming a thread-local.
    ThreadLocals,
    /// Toggle a live observe stub on or off for `slot` (`Down::Hooks`): installs/removes the
    /// stub and automatically retreats/re-promotes any optimized caller that inlined `slot`.
    Hook { slot: SlotId, kind: HookKind },
    /// Apply the next queued live [`Down::PatchSlot`] transaction atomically
    /// ([`RunMode::apply_hot_patch`]).
    HotPatch,
    /// Apply the next queued live [`Down::UpdateBlob`] update atomically
    /// ([`RunMode::apply_update_blob`]).
    UpdateBlob,
}

/// Where a record's code is placed: the area in first-call order, or the hot region in the order
/// promotions come (D100 point 13).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Region {
    Area,
    Hot,
}

/// Promotion and OSR replies identify the original run's slots without a generation.
#[derive(Clone, Copy, PartialEq, Eq)]
enum FastBody {
    Original,
    Pinned(u64),
    Patched,
}

/// A safeguard taken out, for the simulation's planted-bug control (rule 43).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Plant {
    None,
    /// The slot's word is stored before the record's unwind entry is registered.
    StoreBeforeRegister,
}

/// A C name as an error keeps it: its first [`CName::MOST`] bytes, cut at a character, and
/// whether it was cut. An error is `Copy` and outlives the record whose bytes name it, so it
/// holds the bytes, not a borrow; [`CName::NONE`] where the record keeps no name.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CName {
    bytes: [u8; CName::MOST],
    len: u8,
    cut: bool,
}

impl CName {
    /// The most bytes of a name an error keeps: every C name a std program binds is shorter.
    pub const MOST: usize = 96;
    /// No name: the record keeps none for the symbol.
    pub const NONE: CName = CName { bytes: [0; CName::MOST], len: 0, cut: false };

    /// `name`'s first [`CName::MOST`] bytes, cut back to a character boundary.
    pub fn new(name: &str) -> CName {
        let mut len = name.len().min(CName::MOST);
        while !name.is_char_boundary(len) {
            len -= 1;
        }
        let mut bytes = [0u8; CName::MOST];
        let mut kept = 0u8;
        for (byte, &src) in bytes.iter_mut().zip(name.as_bytes()).take(len) {
            *byte = src;
            kept += 1;
        }
        CName { bytes, len: kept, cut: len < name.len() }
    }
}

impl fmt::Display for CName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.len == 0 && !self.cut {
            return f.write_str("(unnamed)");
        }
        // The bytes are a prefix of a `&str` cut at a character boundary (`CName::new`).
        let text = core::str::from_utf8(self.bytes.get(..usize::from(self.len)).ok_or(fmt::Error)?).map_err(|_| fmt::Error)?;
        write!(f, "`{text}{}`", if self.cut { "..." } else { "" })
    }
}

/// A C name bound for a run: the word a site loads, and the address it holds.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Outside {
    pub word: u64,
    pub value: u64,
}

/// One record on its way in: what [`Memory::carry`] copies, registers and stores.
#[derive(Clone, Copy, Debug)]
pub struct Placing<'p> {
    pub(crate) slot: SlotId,
    pub(crate) code_at: u64,
    pub(crate) code: &'p [u8],
    pub(crate) relro_at: u64,
    pub(crate) relro: &'p [u8],
    /// The unwind entry's address, bytes and parts; `None` for a record with no frame
    /// description (blaze-code unwind.rs: the frame word 0 has nothing to unwind through).
    pub(crate) entry: Option<(u64, &'p [u8], Entry)>,
    #[cfg(all(windows, target_arch = "aarch64"))]
    arm64: Option<Arm64Table<'p>>,
}

#[cfg(all(windows, target_arch = "aarch64"))]
#[derive(Clone, Copy, Debug)]
struct Arm64Table<'p> {
    at: u64,
    count: u32,
    bytes: &'p [u8],
}

/// Plan before publication, including tier-up, OSR and transaction bodies.
/// The Windows run view holds both code and tables within one 2 GiB mapping.
/// Simulations without a native mapping continue to exercise DWARF placement.
fn prepare_placing<'p>(
    memory: &mut impl Memory,
    slot: SlotId,
    record: RecordId,
    _symbol: CodeSymbol,
    _view: RecordView<'_>,
    unwind: &blaze_code::unwind::Unwind<'_>,
    at: At,
    code: &'p [u8],
    relro: &'p [u8],
    personality: Option<u64>,
    bytes: &'p mut Guarded<'_, cap::Vec<u8>>,
) -> Result<Placing<'p>, RunModeError> {
    let alloc = bytes.get().1;
    let bytes = &mut bytes.get_mut().0;
    let mut placing = Placing {
        slot, code_at: at.code, code, relro_at: at.relro, relro, entry: None,
        #[cfg(all(windows, target_arch = "aarch64"))]
        arm64: None,
    };
    // The guest personality's immutable function address is a cookie only.
    // Allocate the resident handler before asking where the table will go.
    #[cfg(all(windows, target_arch = "aarch64"))]
    let handler = if unwind.lands() && memory.arm64_table_location().is_some()
        && let Some(cookie) = personality && cookie != memory.thunk(slot)
    {
        Some(memory.arm64_dispatcher(cookie)?)
    } else {
        None
    };
    #[cfg(all(windows, target_arch = "aarch64"))]
    if let Some((base, table)) = memory.arm64_table_location() {
        use blaze_export::pe::{PeEmitError, arm64_jit_unwind_with_handler};
        let error = |why| RunModeError::Arm64Unwind { record, why };
        let rva = |addr: u64| addr.checked_sub(base).and_then(|n| u32::try_from(n).ok())
            .ok_or_else(|| error(PeEmitError::UnwindOutOfBounds));
        let code_rva = rva(at.code)?;
        let table_rva = rva(table)?;
        let handler_rva = handler.map(rva).transpose()?;
        let count = with alloc = alloc {
            arm64_jit_unwind_with_handler(_symbol, _view, code, code_rva, table_rva, handler_rva, bytes)
        }.map_err(error)?;
        if count != 0 {
            let reserved = memory.reserve(bytes.len(), 8)?;
            if reserved != table { return Err(error(PeEmitError::UnwindOutOfBounds)); }
            placing.arm64 = Some(Arm64Table { at: table, count, bytes });
        }
        return Ok(placing);
    }
    if unwind.frame().is_some() {
        let error = |why| RunModeError::Eh { record, why };
        let code_at = at.code;
        // Every DWARF address is an 8-byte absptr. Size once, then relocate.
        eh::entry(unwind, Placed { entry_at: 0, code_at, personality }, &mut (&mut *bytes, alloc)).map_err(error)?;
        let entry_at = memory.reserve(bytes.len(), 8)?;
        let parts = eh::entry(unwind, Placed { entry_at, code_at, personality }, &mut (&mut *bytes, alloc)).map_err(error)?;
        placing.entry = Some((entry_at, bytes, parts));
    }
    Ok(placing)
}

/// The run's memory, as the driver has it: the slot words, their stubs and thunks, the C
/// names' words, the code area. The simulation's impl records what a reader would see.
pub trait Memory {
    /// Architecture that will execute published records. Simulated memory
    /// can inspect records for either architecture without executing them.
    fn execution_arch(&self) -> Option<blaze_tier::Arch> {
        None
    }

    /// Run-view base and next 8-byte aligned reservation, only for native Windows ARM64.
    #[cfg(all(windows, target_arch = "aarch64"))]
    fn arm64_table_location(&self) -> Option<(u64, u64)> { None }
    /// One pinned SEH tail thunk per run, shared by every protected generation.
    #[cfg(all(windows, target_arch = "aarch64"))]
    fn arm64_dispatcher(&mut self, _cookie: u64) -> Result<u64, RunModeError> {
        Err(RunModeError::NotBuilt { what: "resident ARM64 SEH on this memory implementation" })
    }
    /// Writes `slot`'s stub and entry thunk, then stores its word (the stub's address) and its
    /// address word (the thunk's): before any placed code names the slot.
    fn stub(&mut self, slot: SlotId) -> Result<(), RunModeError>;
    /// The mutable target word, loaded by x86 calls and by AArch64 entry thunks.
    fn word(&self, slot: SlotId) -> u64;
    /// The address of the word holding `slot`'s entry thunk: what a load of the function's
    /// address reads. Native AArch64 calls also read this word.
    fn address_word(&self, slot: SlotId) -> u64;
    /// The address of `slot`'s entry thunk: the function's address.
    fn thunk(&self, slot: SlotId) -> u64;
    /// Binds the C name `name` of symbol `symbol`, which record `record` names, through the
    /// run's strategy (run_mode/bind.rs; once a run; again gives the same). When `weak` is true
    /// (`Space::WeakOutside`), a missing symbol (`BindError::NotFound`) binds to 0 (null) instead
    /// of failing. A C name the program defines never comes here: the binder resolves it to its
    /// slot or static first.
    fn outside(&mut self, record: RecordId, symbol: CodeSymbol, name: &str, weak: bool) -> Result<Outside, RunModeError>;
    /// `len` bytes of the code area on `align`: their run-view address.
    fn reserve(&mut self, len: usize, align: usize) -> Result<u64, RunModeError>;
    /// `len` bytes of the hot region on `align`, where promoted code is laid out in the order the
    /// parent publishes it (its sampled call edges' order, blaze-run promote.rs).
    fn reserve_hot(&mut self, len: usize, align: usize) -> Result<u64, RunModeError>;
    /// One step of a publication (code_unwind's order).
    fn carry(&mut self, step: Step, placing: &Placing<'_>) -> Result<(), RunModeError>;
    /// `len` bytes on `align` of the run's writable data area, every byte zero: read-write in
    /// the run view, for the statics the program writes (`static mut`, interior mutability).
    /// No code is placed there and no site reaches it by `adrp`: code finds a static by its
    /// word, so the area may lie anywhere.
    fn reserve_data(&mut self, len: usize, align: usize) -> Result<u64, RunModeError>;
    /// The address of static number `index`'s word: what a load of the static's address reads.
    fn static_word(&self, index: u32) -> u64;
    /// Copies static number `index`'s filled `bytes` to `at` (room [`Memory::reserve`] gave for
    /// [`Room::Code`], [`Memory::reserve_data`] for [`Room::Data`]), then stores `at` in its
    /// word: nothing names the static before both hold.
    fn publish_static(&mut self, index: u32, at: u64, bytes: &[u8], room: Room) -> Result<(), RunModeError>;
    /// Makes the run's one pthread key with the function at `ender` (the ender's entry thunk)
    /// as its destructor: the key and the descriptor's `root` word (run_mode/thread_locals.rs).
    fn thread_key(&mut self, ender: u64) -> Result<ThreadKey, RunModeError>;
    /// Simulators issue synthetic keys that must never reach pthread_key_delete.
    fn pending_thread_key(&mut self, ender: u64) -> Result<PendingThreadKey, RunModeError> {
        self.thread_key(ender).map(PendingThreadKey::simulated)
    }
    fn reserve_tls_descriptor(&mut self) -> Result<u64, RunModeError> {
        self.reserve(thread_locals::DESCRIPTOR_LEN, 16)
    }
    fn reserve_tls_index(&mut self) -> Result<u64, RunModeError> {
        self.reserve(8, 8)
    }
    /// Publish one TLS row, its index word, then the descriptor count, in order.
    fn write(&mut self, at: u64, bytes: &[u8]) -> Result<(), RunModeError>;
    /// Told after each publication: what now lies at `row.at`, for the crash report
    /// (run_mode/fault_report.rs). The native memory keeps it; a simulation has no crash to
    /// report, and its memory keeps nothing (the one method with a body here: an observer).
    fn note(&mut self, row: fault_report::Row) {
        let _ = row;
    }
    /// Ensures an observe stub of `kind` exists for `slot` and returns its run-view address.
    /// Emitted once per `(slot, kind)`; its body word is updated separately by
    /// [`Memory::store_body_word`].
    fn ensure_observe_stub(&mut self, slot: SlotId, kind: ObserveKind) -> Result<u64, RunModeError> {
        let _ = (slot, kind);
        Err(RunModeError::NotBuilt { what: "observe stubs on this memory implementation" })
    }
    /// Atomically stores `body` into the body word of every observe stub emitted for `slot`.
    fn store_body_word(&mut self, slot: SlotId, body: u64) -> Result<(), RunModeError> {
        let _ = (slot, body);
        Ok(())
    }
    /// Atomically stores `target` (a plain body address or an observe stub address) into
    /// `slot`'s slot word.
    fn store_slot_word(&mut self, slot: SlotId, target: u64) -> Result<(), RunModeError> {
        let _ = (slot, target);
        Ok(())
    }
    /// Sets the countdown threshold used when emitting new `ObserveKind::Count` stubs.
    fn set_count_threshold(&mut self, _threshold: u32) {}
    /// Opens a code-patch batch so subsequent executable writes (`stub`, `Step::Copy`,
    /// `ensure_observe_stub`) stage without per-helper `sys_icache_invalidate` calls and flush
    /// together at `Step::Flush` / [`Memory::finish_code_batch`].
    fn begin_code_batch(&mut self) {}
    /// Closes the active code-patch batch, flushing any remaining staged executable spans.
    fn finish_code_batch(&mut self) -> Result<(), RunModeError> {
        Ok(())
    }
    /// Batched pre-arming of `ObserveKind::Count` stubs for `(slot, body)` pairs, appending each
    /// stub's run-view address into `out_addrs` (1:1 with `slots`). Implementations may batch the
    /// code allocation and issue a single `flush_range` for the entire slice.
    fn prearm_count_stubs(
        &mut self,
        slots: &[(SlotId, u64)],
        out_addrs: &mut cap::Vec<u64>,
    ) -> Result<(), RunModeError> using alloc: Alloc<'_> {
        for &(slot, _) in slots {
            out_addrs.push(self.ensure_observe_stub(slot, ObserveKind::Count)?);
        }
        Ok(())
    }
    /// Reports hot counters without consuming them, so backpressure never loses heat.
    fn peek_hot_counters(&self, _hot: &mut cap::Vec<SlotId>) using alloc: Alloc<'_> {}
    /// Stops reporting this counter as hot while retaining its call count for exit.
    fn ack_hot_counter(&mut self, _slot: SlotId) {}
    /// Drains non-zero observed call counts (`threshold - counter.left > 0`) from all remaining
    /// `ObserveKind::Count` stubs on child exit so persisted `BPG1` ranks real execution heat.
    fn drain_call_counts(&mut self, _out: &mut cap::Vec<(SlotId, u32)>) using alloc: Alloc<'_> {}
    /// Allocates and flushes a transactional multi-function commit gate (`flag = 0` followed by
    /// one `arch::gate_entry` per `(old_addr, new_addr)` pair), appending each entry's run-view
    /// address into `out_entries` and returning the gate flag's run-view address.
    fn install_gate(
        &mut self,
        pairs: &[(u64, u64)],
        out_entries: &mut cap::Vec<u64>,
    ) -> Result<u64, RunModeError> using alloc: Alloc<'_> {
        let _ = (pairs, out_entries);
        Err(RunModeError::NotBuilt { what: "transactional hot-patch gate on this memory implementation" })
    }
    /// Atomically flips the gate flag at `gate_at` from `0` to `1` (`SeqCst`), switching every
    /// gated function in the transaction to its new body simultaneously.
    fn commit_gate(&mut self, gate_at: u64) -> Result<(), RunModeError> {
        let _ = gate_at;
        Err(RunModeError::NotBuilt { what: "transactional hot-patch gate commit on this memory implementation" })
    }
    /// Atomically publishes a live comptime/shader blob under `asset_id`, returning its new
    /// generation.
    fn publish_hot_blob(&mut self, asset_id: u64, bytes: &[u8]) -> Result<u64, RunModeError> {
        let _ = (asset_id, bytes);
        Ok(1)
    }
}

/// Where a static's datum lies (blaze-code datum.rs `Place`): never written, in the code area
/// (read-only in the run view, written once through the write view); written by the program,
/// in the writable data area.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Room {
    Code,
    Data,
}

/// Why the run mode stopped, naming the thing.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RunModeError {
    /// The parent's bytes are no message of the run wire.
    Wire(WireError),
    /// The first-call machine refused an answer: the wire is out of step.
    FirstCall(first_call::Error),
    /// A placement was carried out of order with the inputs supplied by its publication.
    PositionOrder { placement: Act, queued: Option<Act> },
    /// The parent named a slot it never declared.
    Undeclared { slot: Slot },
    /// The parent declared `slot` for `symbol`, which runs through another slot already, or
    /// declared one slot twice for two symbols.
    Redeclared { slot: Slot, symbol: WireSymbol },
    /// A tier-up message named a symbol that does not match the slot's declaration.
    TierUpSlotMismatch { message: &'static str, slot: Slot, symbol: WireSymbol },
    /// A slot number past what the run's reservation holds.
    SlotPast { slot: Slot, most: u32 },
    /// The parent failed a need nobody asked.
    FailedUnasked { symbol: WireSymbol },
    /// Something the run mode does not do yet, by name.
    NotBuilt { what: &'static str },
    /// A record's target of a kind the run mode does not bind yet.
    Target { record: RecordId, space: Space, symbol: CodeSymbol },
    /// A record names static `symbol`, which no `Data` message sent before it.
    StaticNotTold { record: RecordId, symbol: CodeSymbol },
    /// The parent sent static `symbol` twice.
    StaticTwice { symbol: WireSymbol },
    /// More statics than [`MOST_STATICS`].
    StaticsFull,
    /// A static's datum record does not read.
    Datum { record: RecordId, why: DatumError },
    /// A static's datum could not be filled at its address.
    Fill { record: RecordId, why: FillError },
    /// The store has no record `record`, or its bytes do not read.
    Missing { record: RecordId, errno: i32 },
    /// The bytes read as `record` hash to `got`.
    Hash { record: RecordId, got: [u8; 32] },
    /// The store's folder path with a record's name is longer than a path holds.
    StorePath { len: usize },
    /// The bytes are not a code record.
    Decode { record: RecordId, why: FormError },
    /// The record's unwind rows are refused.
    Unwind { record: RecordId, why: UnwindError },
    /// The record's unwind entry could not be made.
    Eh { record: RecordId, why: EhError },
    /// A native ARM64 Windows frame is invalid or requires a language handler.
    #[cfg(all(windows, target_arch = "aarch64"))]
    Arm64Unwind { record: RecordId, why: blaze_export::pe::PeEmitError },
    /// The record could not be placed.
    Place { record: RecordId, why: PlaceError },
    /// A C name record `record` calls or reads: unnamed in the record, too long, not in this
    /// process, or (a compile-time run) not in blaze-comptime-sys's table, refused at bind time
    /// (run_mode/bind.rs). `name` is the C name as far as the record gave it ([`CName`]): the
    /// words name it, so a stop at `_tlv_atexit` says `_tlv_atexit`, not a hash.
    Outside { record: RecordId, symbol: CodeSymbol, name: CName, why: &'static str },
    /// The parent declared or told `symbol` (a C name the program defines) after a record's
    /// C name of that symbol was already bound by the run's strategy: two answers for one name
    /// in one run. Refused: the parent declares every program-defined C name before its first
    /// record (blaze-cli run_parent.rs `Needs::declare_c_defined`).
    DefinedAfterBound { symbol: CodeSymbol },
    /// More C names than [`MOST_OUTSIDE`].
    OutsideFull,
    /// The code area has no room for `want` more bytes.
    AreaFull { want: u64, left: u64 },
    /// The writable data area could not be mapped (`mmap`'s `errno`).
    DataMap { errno: i32 },
    /// The writable data area has no room for a static of `want` bytes.
    DataFull { want: u64, left: u64 },
    /// The `len` bytes at `at` are outside the reserved code or data region.
    DataPast { at: u64, len: u64 },
    /// A call of the system failed.
    Sys(crate::sys::SysError),
    /// The launcher's own code cannot reach what it must.
    Reach(crate::arch::OutOfReach),
    /// A call on the parent's socket failed (`errno`), in the wait or call named.
    Socket { call: &'static str, errno: i32 },
    /// A thread of the launcher's could not start.
    Thread { what: &'static str },
    /// The parent sent a second `Personality` (this one naming `slot`): an entry names one
    /// personality routine for the run.
    PersonalityTwice { slot: Slot },
    /// The run's unwind registry could not be made, installed or written (unwind_reg.rs).
    Unwinder(crate::unwind_reg::RegError),
    /// A record names C name `symbol` before the program's native library was loaded: names
    /// bind through it only (NATIVE.md 3.7).
    NoNativeLibrary { symbol: CodeSymbol },
    /// The program's native library could not be loaded (native_lib.rs).
    Native(NativeError),
    /// The parent sent a second `ThreadLocals`: a run has one descriptor and one key.
    ThreadLocalsTwice,
    /// Record `record` names thread-local `symbol` before the parent's `ThreadLocals`.
    ThreadLocalsUntold { record: RecordId, symbol: CodeSymbol },
    /// More thread-locals than the descriptor's rows (`blaze_code::tls::CAP`).
    ThreadLocalsFull,
    /// `pthread_key_create` failed with `errno`.
    ThreadKey { errno: i32 },
    /// The thread-local root's offset uses bit 63, which the access sequence clears.
    TlsRoot { offset: u64 },
    /// The parent's inline bytes for `record` (`Down::Bytes`) are refused, for `why`
    /// (run_mode/received.rs).
    Sent { record: RecordId, why: SentRefused },
    /// An uncaught guest exception unwound out of the program's entry under [`End::Return`].
    Unwound,
    /// The warm boot image (`BZEX01`, `BLAZE_LAUNCH_IMAGE`) could not be opened, mapped, or validated.
    BootImage { why: &'static str },
    /// The self-contained bundle archive (`BZBA01`) failed structural decoding or integrity verification.
    BundleArchive(blaze_launch::bundle_archive::BundleArchiveError),
    /// An embedded native library inside a self-contained bundle could not be verified, materialized, or opened.
    #[cfg(unix)]
    BundleNative(crate::bundle_native::BundleNativeError),
}

impl From<WireError> for RunModeError {
    fn from(why: WireError) -> RunModeError {
        RunModeError::Wire(why)
    }
}

impl From<first_call::Error> for RunModeError {
    fn from(why: first_call::Error) -> RunModeError {
        RunModeError::FirstCall(why)
    }
}

/// The first six bytes of an id in hex: how a message names a record or a symbol.
struct Short<'b>(&'b [u8; 32]);

impl fmt::Display for Short<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&blaze_hex::Hex(self.0.get(..6).ok_or(fmt::Error)?), f)
    }
}

impl fmt::Display for RunModeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            RunModeError::Wire(why) => write!(f, "the parent's message does not read: {why}"),
            RunModeError::FirstCall(why) => write!(f, "{why}"),
            RunModeError::PositionOrder { placement, queued } => write!(
                f, "source positions for {placement:?} were requested with {queued:?} next in publication order"
            ),
            RunModeError::Undeclared { slot } => {
                write!(f, "the parent named slot {}, which it never declared (run wire, `Declare`)", slot.0)
            }
            RunModeError::Redeclared { slot, symbol } => write!(
                f,
                "declare_pair: the parent declared slot {} for function {}, but the slot or function already has a different binding",
                slot.0,
                Short(&symbol.0)
            ),
            RunModeError::TierUpSlotMismatch { message, slot, symbol } => write!(
                f,
                "tier-up {message}: function {} does not match the declaration for slot {}",
                Short(&symbol.0),
                slot.0,
            ),
            RunModeError::SlotPast { slot, most } => {
                write!(f, "slot {} is past the {most} slots the run's reservation holds (run.md, \"Slot table\")", slot.0)
            }
            RunModeError::FailedUnasked { symbol } => {
                write!(f, "the parent failed function {}, which this program never asked for", Short(&symbol.0))
            }
            RunModeError::NotBuilt { what } => write!(f, "the launcher's run mode does not do this yet: {what}"),
            RunModeError::Target { record, space, symbol } => write!(
                f,
                "record {} names {space:?} {symbol} where the run mode binds no such target: functions, C names, statics, vtables and a load of a thread-local's index are bound; a call of a static, a vtable or a thread-local, and a thread-local's address in a static's value are not (run.md, \"Statics in the run\")",
                Short(&record.0)
            ),
            RunModeError::StaticNotTold { record, symbol } => write!(
                f,
                "record {} names static {symbol}, which the parent did not send before it (run wire `Data` comes before the record that names a static: run.md, \"Statics in the run\")",
                Short(&record.0)
            ),
            RunModeError::StaticTwice { symbol } => {
                write!(f, "the parent sent static {} a second time: a static is one allocation for the whole program (run wire, `Data`)", Short(&symbol.0))
            }
            RunModeError::StaticsFull => write!(f, "the program places more than {MOST_STATICS} statics (the run's reservation, run.md \"Slot table\")"),
            RunModeError::Datum { record, why } => write!(f, "static record {}: {why}", Short(&record.0)),
            RunModeError::Fill { record, why } => write!(f, "static record {}: {why}", Short(&record.0)),
            RunModeError::Missing { record, errno } => {
                write!(f, "the store has no readable record {} (errno {errno})", Short(&record.0))
            }
            RunModeError::Hash { record, got } => {
                write!(f, "the store's bytes for record {} hash to {}", Short(&record.0), Short(&got))
            }
            RunModeError::StorePath { len } => {
                write!(f, "the store's folder with a record's name is {len} bytes, longer than a path the launcher holds")
            }
            RunModeError::Decode { record, why } => write!(f, "record {}: {why}", Short(&record.0)),
            RunModeError::Unwind { record, why } => write!(f, "record {}: {why}", Short(&record.0)),
            RunModeError::Eh { record, why } => write!(f, "record {}: {why}", Short(&record.0)),
            #[cfg(all(windows, target_arch = "aarch64"))]
            RunModeError::Arm64Unwind { record, why } => {
                write!(f, "record {}: Windows ARM64 JIT unwind metadata refused ({why:?})", Short(&record.0))
            }
            RunModeError::Place { record, why } => write!(f, "record {}: {why}", Short(&record.0)),
            RunModeError::Outside { record, symbol, name, why } => {
                write!(f, "record {} names the C name {name} (symbol {symbol}): {why}", Short(&record.0))
            }
            RunModeError::OutsideFull => write!(f, "the program binds more than {MOST_OUTSIDE} C names"),
            RunModeError::DefinedAfterBound { symbol } => write!(
                f,
                "the parent declared the program's own C name of symbol {symbol} after a record's use of that name was bound outside the program: every program-defined C name is declared before the first record"
            ),
            RunModeError::AreaFull { want, left } => {
                write!(f, "the code area has {left} bytes left and a record needs {want} (the run's reservation, run.md \"Slot table\")")
            }
            RunModeError::DataMap { errno } => write!(f, "the run's writable data area ({DATA_BYTES} bytes) could not be mapped: errno {errno}"),
            RunModeError::DataFull { want, left } => {
                write!(f, "the run's writable data area has {left} bytes left and a static the program writes needs {want}")
            }
            RunModeError::DataPast { at, len } => {
                write!(f, "the {len} bytes at {at:#x} are outside the run's reserved code or data region")
            }
            RunModeError::Sys(why) => write!(f, "{why}"),
            RunModeError::Reach(why) => write!(f, "{why}"),
            RunModeError::Socket { call, errno } => write!(f, "{call} on the parent's socket failed with errno {errno}"),
            RunModeError::Thread { what } => write!(f, "the launcher's {what} thread did not start"),
            RunModeError::PersonalityTwice { slot } => write!(
                f,
                "the parent named the personality routine a second time (slot {}): an unwind entry names one routine for the run (run wire, `Personality`)",
                slot.0
            ),
            RunModeError::Unwinder(why) => write!(f, "the run's unwind registry: {why}"),
            RunModeError::NoNativeLibrary { symbol } => write!(
                f,
                "the C name of symbol {symbol} is asked before the program's native library was loaded (NATIVE.md 3.7: the parent's `Native` comes first)"
            ),
            RunModeError::Native(why) => write!(f, "{why}"),
            RunModeError::ThreadLocalsTwice => write!(
                f,
                "the parent named the thread-local descriptor a second time: a run has one descriptor and one key (run wire, `ThreadLocals`)"
            ),
            RunModeError::ThreadLocalsUntold { record, symbol } => write!(
                f,
                "record {} names thread-local {symbol} before the parent named the run's thread-local descriptor (run wire `ThreadLocals` comes before the record: run.md, \"Statics in the run\", step 4)",
                Short(&record.0)
            ),
            RunModeError::ThreadLocalsFull => {
                write!(f, "the program touches more than {} thread-locals (the descriptor's rows, blaze-code tls.rs)", blaze_code::tls::CAP)
            }
            RunModeError::ThreadKey { errno } => write!(f, "the run's thread-local key: pthread_key_create failed with errno {errno}"),
            RunModeError::TlsRoot { offset } => {
                write!(
                    f,
                    "the run's thread-local root slot is unavailable or invalid (offset/memsz {offset:#x}; Linux requires a 2-slot PT_TLS segment with memsz >= 16 and a root offset that preserves bit 63)"
                )
            }
            RunModeError::Sent { record, why } => {
                write!(f, "the parent's bytes for record {} (run wire `Bytes`): {why}", Short(&record.0))
            }
            RunModeError::Unwound => {
                write!(f, "an uncaught panic unwound out of the program's entry")
            }
            RunModeError::BootImage { why } => {
                write!(f, "could not load the cached program: {why}")
            }
            RunModeError::BundleArchive(why) => {
                write!(f, "bundle archive (BZBA01) failed: {why}")
            }
            #[cfg(unix)]
            RunModeError::BundleNative(why) => {
                write!(f, "bundle native library failed: {why}")
            }
        }
    }
}

impl core::error::Error for RunModeError {}

/// No slot: the value an empty row of a slot map holds.
const NONE: u32 = u32::MAX;

/// Append-only open-addressed O(1) map keyed by 32-byte BLAKE3 hashes (`Symbol` / `RecordId`).
/// Keys are cryptographic digests so the first 8 bytes are already uniformly distributed.
pub(super) struct HashIndexMap<'a, V> {
    entries: Covariant<'a, cap::Vec<([u8; 32], V)>>,
    /// Power-of-two table; 0 = empty, else `entry_index + 1`. Load factor <= 0.5.
    slots: Guarded<'a, cap::Vec<u32>>,
    alloc: Alloc<'a>,
}

impl<'a, V> HashIndexMap<'a, V> {
    pub(super) fn new_in(alloc: Alloc<'a>) -> Self {
        Self { entries: Covariant::new(cap::Vec::new(), alloc), slots: guard(cap::Vec::new(), alloc), alloc }
    }

    pub(super) fn len(&self) -> usize {
        self.entries.get().0.len()
    }

    pub(super) fn is_empty(&self) -> bool {
        self.entries.get().0.is_empty()
    }

    fn slot_of(key: &[u8; 32], mask: usize) -> usize {
        let &[a, b, c, d, e, f, g, h, ..] = key;
        usize::from_le_bytes([a, b, c, d, e, f, g, h]) & mask
    }

    fn find(&self, key: &[u8; 32]) -> Result<usize, usize> {
        let mask = self.slots.get().0.len().saturating_sub(1);
        let mut at = Self::slot_of(key, mask);
        loop {
            match self.slots.get().0.get(at).copied() {
                None | Some(0) => return Err(at),
                Some(n) => {
                    let idx = usize::try_from(n - 1).unwrap_or(usize::MAX);
                    if self.entries.get().0.get(idx).is_some_and(|entry| entry.0 == *key) {
                        return Ok(idx);
                    }
                    at = (at + 1) & mask;
                }
            }
        }
    }

    fn grow(&mut self) {
        let len = (self.slots.get().0.len() * 2).max(16);
        let mut slots = guard(with alloc = self.alloc { cap::Vec::from_elem(0u32, len) }, self.alloc);
        // The wire caps (at most BYTES_HELD_MOST distinct nonempty record
        // bytes, or MOST_SLOTS / MOST_STATICS / MOST_OUTSIDE) fit u32 rows.
        // Reinsert each distinct key once, with at least half the table free.
        for (number, (key, _)) in (1..=u32::MAX).zip(self.entries.get().0.iter()) {
            let start = Self::slot_of(key, len - 1);
            let (before, after) = slots.get_mut().0.as_mut_slice().split_at_mut(start);
            for cell in after.iter_mut().chain(before) {
                if *cell == 0 {
                    *cell = number;
                    break;
                }
            }
        }
        self.slots = slots;
    }

    pub(super) fn contains_key(&self, key: &[u8; 32]) -> bool {
        !self.slots.get().0.is_empty() && self.find(key).is_ok()
    }

    pub(super) fn get(&self, key: &[u8; 32]) -> Option<&V> {
        if self.slots.get().0.is_empty() {
            return None;
        }
        let idx = self.find(key).ok()?;
        self.entries.get().0.get(idx).map(|entry| &entry.1)
    }

    /// Inserts `(key, value)` if absent. Returns `true` if inserted, `false` if already present.
    pub(super) fn insert(&mut self, key: [u8; 32], value: V) -> bool {
        if (self.entries.get().0.len() + 1) * 2 > self.slots.get().0.len() {
            self.grow();
        }
        match self.find(&key) {
            Ok(_) => false,
            Err(at) => {
                let idx = self.entries.get().0.len();
                with alloc = self.alloc { self.entries.get_mut().0.push((key, value)); }
                if let Some(slot) = self.slots.get_mut().0.get_mut(at) {
                    *slot = u32::try_from(idx + 1).unwrap_or(u32::MAX);
                }
                true
            }
        }
    }
}

/// The run's slots: the first-call machine, each local slot's symbol, and the parent's numbers.
struct Numbering<'a> {
    first: FirstCall<'a>,
    /// By local slot: its symbol.
    symbols: Guarded<'a, cap::Vec<CodeSymbol>>,
    /// By local slot: the parent's slot, or [`NONE`].
    to_wire: Guarded<'a, cap::Vec<u32>>,
    /// By the parent's slot: the local slot, or [`NONE`].
    to_local: Guarded<'a, cap::Vec<u32>>,
    /// Every symbol the parent declared, with its local slot: how a C name the program
    /// defines (its symbol `Symbol::of_name`, run_mode/bind.rs) is found in O(1) without numbering it.
    declared: HashIndexMap<'a, SlotId>,
    /// Every C name symbol the run's strategy bound: a later declaration or static of
    /// one is [`RunModeError::DefinedAfterBound`], so no name has two answers in one run.
    bound_outside: HashIndexMap<'a, ()>,
    alloc: Alloc<'a>,
}

impl<'a> Numbering<'a> {
    /// The local slot of `symbol`, and whether it is new (its words must be made to name its
    /// stub before anything names it).
    fn number(&mut self, symbol: CodeSymbol) -> Result<(SlotId, bool), RunModeError> {
        let mut dos = guard(cap::Vec::<Do>::new(), self.alloc);
        let slot = self.first.slot_of(first_call::Symbol(symbol.0), &mut dos)?;
        let new = slot.index() == self.symbols.get().0.len();
        if new {
            with alloc = self.alloc {
                self.symbols.get_mut().0.push(symbol);
                self.to_wire.get_mut().0.push(NONE);
            }
        }
        Ok((slot, new))
    }

    fn symbol(&self, slot: SlotId) -> Result<CodeSymbol, RunModeError> {
        self.symbols.get().0.get(slot.index()).copied().ok_or_else(|| {
            RunModeError::FirstCall(first_call::Error::NoSlot { slot, slots: self.first.slots() })
        })
    }

    /// The local slot of `symbol` when the parent declared it; `None` numbers nothing.
    fn declared(&self, symbol: CodeSymbol) -> Option<SlotId> {
        self.declared.get(&symbol.0).copied()
    }

    fn wire(&self, slot: SlotId) -> Option<Slot> {
        match *self.to_wire.get().0.get(slot.index())? {
            NONE => None,
            wire => Some(Slot(wire)),
        }
    }

    fn local(&self, slot: Slot) -> Result<SlotId, RunModeError> {
        match self.to_local.get().0.get(index_of(slot.0)) {
            Some(&local) if local != NONE => Ok(SlotId(local)),
            Some(_) | None => Err(RunModeError::Undeclared { slot }),
        }
    }
}

enum HotDispatch {
    Queued,
    Skip,
    Backpressure,
}

/// Bounded sans-IO tracker for per-slot JIT tiering (`Cold -> Queued -> Opt`).
struct TierUpTracker<'a> {
    enabled: bool,
    config_dirty: bool,
    threshold: u32,
    max_inflight: usize,
    inflight: usize,
    counted: usize,
    promoted_count: usize,
    states: Guarded<'a, cap::Vec<AtomicU8>>,
}

impl<'a> TierUpTracker<'a> {
    fn new(alloc: Alloc<'a>) -> TierUpTracker<'a> {
        TierUpTracker {
            enabled: false,
            config_dirty: false,
            threshold: TIER_UP_CALL_THRESHOLD,
            max_inflight: MAX_INFLIGHT_TIERUP,
            inflight: 0,
            counted: 0,
            promoted_count: 0,
            states: guard(cap::Vec::new(), alloc),
        }
    }

    fn enable(&mut self, threshold: u32, max_inflight: u32) {
        self.enabled = true;
        self.config_dirty = true;
        self.threshold = threshold.max(1);
        let cap = usize::try_from(max_inflight).unwrap_or(MAX_INFLIGHT_TIERUP);
        self.max_inflight = cap.clamp(1, MAX_INFLIGHT_TIERUP);
    }

    fn ensure_slot(&mut self, slot: SlotId) {
        let want = slot.index().saturating_add(1);
        let (states, alloc) = self.states.get_mut();
        with alloc = *alloc {
            while states.len() < want {
                states.push(AtomicU8::new(TierState::Cold.as_u8()));
            }
        }
    }

    fn state(&self, slot: SlotId) -> TierState {
        match self.states.get().0.get(slot.index()) {
            Some(cell) => TierState::from_u8(cell.load(Ordering::Acquire)),
            None => TierState::Cold,
        }
    }

    fn try_queue(&mut self, slot: SlotId) -> bool {
        if !self.enabled || self.inflight >= self.max_inflight {
            return false;
        }
        self.ensure_slot(slot);
        let Some(cell) = self.states.get().0.get(slot.index()) else {
            return false;
        };
        if cell
            .compare_exchange(
                TierState::Cold.as_u8(),
                TierState::Queued.as_u8(),
                Ordering::AcqRel,
                Ordering::Acquire,
            )
            .is_ok()
        {
            self.inflight += 1;
            true
        } else {
            false
        }
    }

    fn mark_opt(&mut self, slot: SlotId) -> TierState {
        self.ensure_slot(slot);
        let Some(cell) = self.states.get().0.get(slot.index()) else {
            return TierState::Cold;
        };
        let prev = TierState::from_u8(cell.swap(TierState::Opt.as_u8(), Ordering::AcqRel));
        if prev == TierState::Queued {
            self.inflight = self.inflight.saturating_sub(1);
        }
        if prev != TierState::Opt {
            self.promoted_count = self.promoted_count.saturating_add(1);
        }
        prev
    }

    fn mark_skipped(&mut self, slot: SlotId) -> TierState {
        self.ensure_slot(slot);
        let Some(cell) = self.states.get().0.get(slot.index()) else {
            return TierState::Cold;
        };
        let cur = TierState::from_u8(cell.load(Ordering::Acquire));
        if cur == TierState::Opt {
            return cur;
        }
        let prev = TierState::from_u8(cell.swap(TierState::Skipped.as_u8(), Ordering::AcqRel));
        if prev == TierState::Queued {
            self.inflight = self.inflight.saturating_sub(1);
        }
        prev
    }

    fn reset_cold(&mut self, slot: SlotId) {
        self.ensure_slot(slot);
        if let Some(cell) = self.states.get().0.get(slot.index()) {
            let prev = TierState::from_u8(cell.swap(TierState::Cold.as_u8(), Ordering::AcqRel));
            if prev == TierState::Queued {
                self.inflight = self.inflight.saturating_sub(1);
            }
        }
    }

    fn can_arm_counter(&self) -> bool {
        self.enabled && self.counted < MAX_COUNTED_SLOTS
    }
}

/// Hard cap on retired code/gate entries retained in the hot-patch generation ring (Rule 18).
/// Replaced code remains pinned in the append-only JIT code area so any in-flight call frames
/// executing old instructions return safely.
pub const MAX_RETIRED_PAGES: usize = 1024;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct RetiredCodeEntry {
    generation: u64,
    slot: SlotId,
    addr: u64,
}

struct RetiredCodeRing<'a> {
    entries: Guarded<'a, cap::VecDeque<RetiredCodeEntry>>,
    total_retired: u64,
}

impl<'a> RetiredCodeRing<'a> {
    fn new(alloc: Alloc<'a>) -> RetiredCodeRing<'a> {
        RetiredCodeRing { entries: guard(cap::VecDeque::new(), alloc), total_retired: 0 }
    }

    fn push(&mut self, generation: u64, slot: SlotId, addr: u64) {
        if addr == 0 {
            return;
        }
        let entry = RetiredCodeEntry { generation, slot, addr };
        let (entries, alloc) = self.entries.get_mut();
        if entries.len() == MAX_RETIRED_PAGES {
            let _oldest = entries.pop_front();
        }
        with alloc = *alloc { entries.push_back(entry); }
        self.total_retired = self.total_retired.saturating_add(1);
    }

    fn len(&self) -> usize {
        self.entries.get().0.len()
    }
}

struct PendingPatch<'a> {
    txn: Txn,
    binds: Guarded<'a, cap::Vec<PatchBind>>,
    together: bool,
}

/// Verified opt `CodeRecord` bytes delivered via `TierUpDown::Ready`, held under `BYTES_HELD_MOST`.
struct TierUpRecords<'a> {
    held: HashIndexMap<'a, Guarded<'a, cap::Vec<u8>>>,
    counted: u64,
    alloc: Alloc<'a>,
}

impl<'a> TierUpRecords<'a> {
    fn new(alloc: Alloc<'a>) -> TierUpRecords<'a> {
        TierUpRecords { held: HashIndexMap::new_in(alloc), counted: 0, alloc }
    }

    fn insert_verified(&mut self, record: RecordId, bytes: &[u8]) -> Result<(), RunModeError> {
        if self.held.contains_key(&record.0) {
            return Ok(());
        }
        let got = blaze_blake3::hash(bytes);
        if got != record.0 {
            return Err(RunModeError::Sent { record, why: SentRefused::Digest { got } });
        }
        let total = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
        if total > BYTES_HELD_MOST.saturating_sub(self.counted) {
            return Err(RunModeError::Sent {
                record,
                why: SentRefused::HeldFull { total, held: self.counted },
            });
        }
        let mut owned = guard(cap::Vec::new(), self.alloc);
        with alloc = self.alloc {
        owned.get_mut().0
            .try_reserve_exact(bytes.len())
            .map_err(|_| RunModeError::Sent { record, why: SentRefused::NoRoom { total } })?;
        owned.get_mut().0.extend_from_slice(bytes);
        }
        self.counted = self.counted.saturating_add(total);
        self.held.insert(record.0, owned);
        Ok(())
    }

    fn get(&self, record: RecordId) -> Option<&[u8]> {
        self.held.get(&record.0).map(|bytes| bytes.get().0.as_slice())
    }
}

/// The run mode's state. See the module's documentation.
pub struct RunMode<'a> {
    slots: Numbering<'a>,
    /// The parent's bytes not yet a whole frame.
    inbox: Guarded<'a, cap::Vec<u8>>,
    /// One input per emitted placement, including ordinary publications with zero rows and
    /// optional inlined callee slots for optimized promotions.
    /// A repeated answer that FirstCall coalesces has no placement and takes no entry.
    position_inputs: Covariant<'a, cap::VecDeque<(Act, Guarded<'a, cap::Vec<u8>>, Guarded<'a, cap::Vec<Slot>>)>>,
    /// The unified two-word observe + inlining-deoptimization state machine for every slot.
    observe: Observe<Alloc<'a>>,
    /// Frames for the parent, written by the driver ([`RunMode::outbox`]).
    outbox: Guarded<'a, cap::Vec<u8>>,
    /// The parent's words in its last `Failed { NotBuilt }`.
    said: Guarded<'a, cap::Vec<u8>>,
    next_id: u64,
    now: Nanos,
    closed: bool,
    stopped: bool,
    /// The local slot of the program's `eh_personality` fn, once the parent's `Personality`
    /// named it (run_mode/personality.rs); every entry made after names its entry thunk.
    personality: Option<SlotId>,
    /// A generic personality message does not certify the Rust panic ABI.
    #[cfg(all(windows, target_arch = "aarch64"))]
    rust_arm64_seh: bool,
    /// The program's native library: waiting for the parent's `Native`, declared, or loaded
    /// (run_mode/native.rs).
    native: native::NativeState<'a>,
    /// Every static placed or being placed, indexed by symbol: its word's number and its address.
    statics: HashIndexMap<'a, StaticAt>,
    /// The statics the parent told and [`Act::Statics`] has not placed yet, in its order.
    told: HashIndexMap<'a, RecordId>,
    /// The run's thread-local descriptor and indexes (run_mode/thread_locals.rs).
    thread_locals: thread_locals::ThreadLocals<'a>,
    /// The records the parent sent inline, assembled, checked and held for the run
    /// (run_mode/received.rs, which says where they live and when they are freed).
    received: received::Received<'a>,
    /// Per-slot tiering state and bounded inflight queue for background opt tier-up.
    tier_up: TierUpTracker<'a>,
    /// Wire slots whose completed requests must release the shared ring's pending bit.
    cleared_promote_slots: Guarded<'a, cap::Vec<Slot>>,
    /// Membership by wire index, cleared alongside the ordered list on drain.
    cleared_promote_bits: Guarded<'a, cap::Vec<u64>>,
    /// Verified opt `CodeRecord` bytes delivered inline via `TierUpDown::Ready` / `OsrReady`.
    tier_up_records: TierUpRecords<'a>,
    /// Local slots, including patched boot-image slots that never pinned poll metadata.
    fast_code_at: Guarded<'a, cap::Vec<FastBody>>,
    /// Per-local-slot live `FnSigHash` enforced on every `Down::PatchSlot` transaction.
    sig_hashes: Guarded<'a, cap::Vec<Option<FnSigHash>>>,
    /// Queued live `Down::PatchSlot` transactions waiting for `Act::HotPatch`.
    pending_patches: Covariant<'a, cap::VecDeque<PendingPatch<'a>>>,
    /// Queued live `Down::UpdateBlob` updates waiting for `Act::UpdateBlob`.
    pending_blobs: Covariant<'a, cap::VecDeque<(u64, Guarded<'a, cap::Vec<u8>>)>>,
    /// Bounded generation ring of retired code/gate addresses pinned for in-flight call frames.
    retired_code: RetiredCodeRing<'a>,
    /// Monotonic hot-reload generation counter incremented on each committed `Down::PatchSlot`.
    hot_generation: u64,
    alloc: Alloc<'a>,
}

/// A static of the run: its word's number ([`Memory::static_word`]), its first byte, its
/// length and alignment (a thread-local's row is made from its template's).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct StaticAt {
    index: u32,
    at: u64,
    len: u64,
    align: u64,
}

/// Body placement metadata staged during `RunMode::apply_hot_patch` phase 2.
struct PlacedPatch {
    local: SlotId,
    wire: Slot,
    symbol: CodeSymbol,
    record: RecordId,
    sig_hash: FnSigHash,
    old_body: u64,
    new_body: u64,
    code_len: u64,
    relro_at: u64,
    relro_len: u64,
}

// The public action buffers are also used by blaze-ladder. Both drivers share
// the same state transitions, appending directly into their caller's storage.
impl<T> blaze_launch::sink::Items<T> for Guarded<'_, cap::Vec<T>> {
    fn push(&mut self, value: T) {
        let (items, alloc) = self.get_mut();
        with alloc = *alloc { items.push(value); }
    }
}

impl<'a> RunMode<'a> {
    pub fn new(alloc: Alloc<'a>) -> RunMode<'a> {
        let config = first_call::Config { most_slots: MOST_SLOTS, most_waiters: MOST_WAITERS, ask_bound: ASK_BOUND };
        RunMode {
            slots: Numbering {
                first: FirstCall::new(config, alloc),
                symbols: guard(cap::Vec::new(), alloc),
                to_wire: guard(cap::Vec::new(), alloc),
                to_local: guard(cap::Vec::new(), alloc),
                declared: HashIndexMap::new_in(alloc),
                bound_outside: HashIndexMap::new_in(alloc),
                alloc,
            },
            inbox: guard(cap::Vec::new(), alloc),
            position_inputs: Covariant::new(cap::VecDeque::new(), alloc),
            observe: Observe::new(0, alloc),
            outbox: guard(cap::Vec::new(), alloc),
            said: guard(cap::Vec::new(), alloc),
            next_id: 1,
            now: Nanos(0),
            closed: false,
            stopped: false,
            personality: None,
            #[cfg(all(windows, target_arch = "aarch64"))]
            rust_arm64_seh: false,
            native: native::NativeState::Waiting,
            statics: HashIndexMap::new_in(alloc),
            told: HashIndexMap::new_in(alloc),
            thread_locals: thread_locals::ThreadLocals::new(),
            received: received::Received::new(alloc),
            tier_up: TierUpTracker::new(alloc),
            cleared_promote_slots: guard(cap::Vec::new(), alloc),
            cleared_promote_bits: guard(cap::Vec::new(), alloc),
            tier_up_records: TierUpRecords::new(alloc),
            fast_code_at: guard(cap::Vec::new(), alloc),
            sig_hashes: guard(cap::Vec::new(), alloc),
            pending_patches: Covariant::new(cap::VecDeque::new(), alloc),
            pending_blobs: Covariant::new(cap::VecDeque::new(), alloc),
            retired_code: RetiredCodeRing::new(alloc),
            hot_generation: 0,
            alloc,
        }
    }

    /// Current live hot-patch generation (0 before any hot patch commits).
    pub fn hot_generation(&self) -> u64 {
        self.hot_generation
    }

    /// Number of retired code/gate entries currently pinned in the bounded generation ring.
    pub fn retired_code_count(&self) -> usize {
        self.retired_code.len()
    }

    /// Current tiering state of `slot` (`Cold`, `Queued`, or `Opt`).
    pub fn tier_state(&self, slot: SlotId) -> TierState {
        self.tier_up.state(slot)
    }

    /// Number of currently in-flight background opt tier-up requests.
    pub fn inflight_tierup(&self) -> usize {
        self.tier_up.inflight
    }

    /// Total distinct slots promoted from cold tier (`Fast` / witness trampoline) into optimized
    /// hot-region code via [`RunMode::promote`] (both runtime `TierUp` and proactive `BPG1` PGO).
    pub fn promoted_count(&self) -> usize {
        self.tier_up.promoted_count
    }

    /// Enables tiered JIT-on-call with the given call threshold and inflight cap.
    pub fn enable_tier_up(&mut self, threshold: u32, max_inflight: u32) {
        self.tier_up.enable(threshold, max_inflight);
    }

    /// Numbers the entry's slot (slot 0: nothing is numbered before it) and asks for its stub.
    pub fn start(&mut self, entry: CodeSymbol, out: &mut impl blaze_launch::sink::Items<Act>) -> Result<SlotId, RunModeError> {
        let (slot, new) = self.slots.number(entry)?;
        if new {
            out.push(Act::Stub { slot });
        }
        Ok(slot)
    }

    /// The frames for the parent made so far: the driver writes them, then calls
    /// [`RunMode::sent`].
    pub fn outbox(&self) -> &[u8] {
        self.outbox.as_slice()
    }

    pub fn sent(&mut self) {
        self.outbox.get_mut().0.clear();
    }

    /// The parent's words in the `NotBuilt` failure a [`Stop::Failed`] carries.
    pub fn parent_said(&self) -> &str {
        core::str::from_utf8(self.said.get().0.as_slice()).unwrap_or("(the parent's words are not UTF-8)")
    }

    /// Returns the symbol or a NoSlot error if this run has not numbered the slot.
    pub fn symbol(&self, slot: SlotId) -> Result<CodeSymbol, RunModeError> {
        self.slots.symbol(slot)
    }

    /// Processes an event and appends its actions in execution order.
    pub fn on(&mut self, ev: Event<'_>, out: &mut impl blaze_launch::sink::Items<Act>) -> Result<(), RunModeError> {
        match ev {
            Event::Tick(now) => {
                self.now = now;
                let mut dos = guard(cap::Vec::<Do>::new(), self.alloc);
                self.slots.first.tick(now, &mut dos);
                self.carry_dos(dos.as_slice(), None, &[], out)
            }
            Event::Fired { thread, slot } => {
                let mut dos = guard(cap::Vec::<Do>::new(), self.alloc);
                self.slots.first.fired(ThreadId(thread.0), slot, self.now, &mut dos)?;
                self.carry_dos(dos.as_slice(), Some(thread), &[], out)
            }
            Event::Closed => {
                self.closed = true;
                if let Some(cut) = self.received.assembling() {
                    return Err(cut);
                }
                if !self.inbox.as_slice().is_empty() {
                    return Err(WireError::Short { at: self.inbox.as_slice().len() }.into());
                }
                let waiting = self.slots.first.waiting();
                if waiting > 0 {
                    self.stop(Stop::ParentGone { waiting }, out);
                }
                Ok(())
            }
            Event::Frame(bytes) => {
                with alloc = self.alloc { self.inbox.get_mut().0.extend_from_slice(bytes); }
                // Taken out while its frames are read, so a message borrowing from it can be
                // handled with the rest of `self`.
                let inbox = core::mem::replace(&mut self.inbox, guard(cap::Vec::new(), self.alloc));
                let mut remaining = inbox.get().0.as_slice();
                let mut result = Ok(());
                while result.is_ok() {
                    match split(remaining) {
                        Ok(Some((item, took))) => {
                            let Some(tail) = remaining.get(took..) else {
                                result = Err(WireError::Short { at: inbox.as_slice().len() }.into());
                                break;
                            };
                            remaining = tail;
                            if is_tier_up_frame(item) {
                                result = TierUpDown::decode(item)
                                    .map_err(RunModeError::from)
                                    .and_then(|(_, msg)| self.on_tier_up_down(msg, out));
                            } else {
                                result = Down::decode(item).map_err(RunModeError::from).and_then(|(_, down)| self.down(down, out));
                            }
                        }
                        Ok(None) => break,
                        Err(why) => result = Err(why.into()),
                    }
                }
                let left = remaining.len();
                let used = inbox.as_slice().len() - left;
                self.inbox = inbox;
                self.inbox.get_mut().0.copy_within(used.., 0);
                self.inbox.get_mut().0.truncate(left);
                result
            }
        }
    }

    fn on_tier_up_down(&mut self, msg: TierUpDown<'_>, out: &mut impl blaze_launch::sink::Items<Act>) -> Result<(), RunModeError> {
        if let Some(cut) = self.received.assembling() {
            return Err(cut);
        }
        match msg {
            TierUpDown::Enable { threshold, max_inflight } => {
                self.tier_up.enable(threshold, max_inflight);
                Ok(())
            }
            TierUpDown::Ready(TierUpReady { slot, symbol, record, code_record, values, inlined }) => {
                let local = self.slots.local(slot)?;
                if self.slots.symbol(local)?.0 != symbol.0 {
                    return Err(RunModeError::TierUpSlotMismatch { message: "Ready", slot, symbol });
                }
                self.queue_promotion(local, record, Some(code_record), inlined, values, out)
            }
            TierUpDown::Skip { slot, symbol } => {
                let local = self.slots.local(slot)?;
                if self.slots.symbol(local)?.0 != symbol.0 {
                    return Err(RunModeError::TierUpSlotMismatch { message: "Skip", slot, symbol });
                }
                let _ = self.tier_up.mark_skipped(local);
                self.record_cleared_promote_slot(slot);
                Ok(())
            }
            TierUpDown::OsrReady { slot, symbol, header, record, code_record, values } => {
                let local = self.slots.local(slot)?;
                if self.slots.symbol(local)?.0 != symbol.0 {
                    return Err(RunModeError::TierUpSlotMismatch { message: "OsrReady", slot, symbol });
                }
                self.tier_up_records.insert_verified(record, code_record)?;
                self.queue_install_osr(local, header, record, values, out);
                Ok(())
            }
        }
    }

    fn down(&mut self, down: Down<'_>, out: &mut impl blaze_launch::sink::Items<Act>) -> Result<(), RunModeError> {
        // A record's parts come together: any other message while one is not whole is the
        // record cut short (run_mode/received.rs).
        if !matches!(down, Down::Bytes { .. }) {
            if let Some(cut) = self.received.assembling() {
                return Err(cut);
            }
        }
        match down {
            Down::Bytes { record, at, total, part } => self.received.part(record, at, total, part),
            Down::SlotSig { pairs } => {
                for SlotSig { slot, sig_hash } in pairs.iter() {
                    let local = self.slots.local(slot)?;
                    if self.sig_hash(local).is_some_and(|old| old != sig_hash) {
                        return Err(RunModeError::Wire(WireError::Range {
                            at: 0,
                            what: "SlotSig cannot change an existing slot's ABI signature",
                        }));
                    }
                    self.set_sig_hash(local, sig_hash)?;
                }
                Ok(())
            }
            Down::PatchSlot { txn, binds, together } => {
                let mut owned = guard(cap::Vec::new(), self.alloc);
                for bind in binds.iter() {
                    if owned.get().0.len() <= MAX_PATCH_BINDS {
                        with alloc = self.alloc { owned.get_mut().0.push(bind); }
                    }
                }
                with alloc = self.alloc { self.pending_patches.get_mut().0.push_back(PendingPatch { txn, binds: owned, together }); }
                out.push(Act::HotPatch);
                Ok(())
            }
            Down::UpdateBlob { asset_id, bytes } => {
                if bytes.len() > MAX_HOT_BLOB_BYTES {
                    return Err(RunModeError::Wire(WireError::Range {
                        at: 0,
                        what: "UpdateBlob payload exceeds MAX_HOT_BLOB_BYTES",
                    }));
                }
                let owned = guard(with alloc = self.alloc { cap::Vec::from_slice(bytes) }, self.alloc);
                with alloc = self.alloc { self.pending_blobs.get_mut().0.push_back((asset_id, owned)); }
                out.push(Act::UpdateBlob);
                Ok(())
            }
            Down::Declare { pairs } => {
                for Declared { symbol, slot: wire } in pairs.iter() {
                    let (local, new) = self.declare_pair(symbol, wire)?;
                    if new {
                        out.push(Act::Stub { slot: local });
                    }
                }
                Ok(())
            }
            Down::Native { library, words } => self.on_native(library, words, out),
            Down::Publish { slot, tier, record } => self.publication(slot, tier, record, &[], out),
            Down::Positioned { slot, tier, record, values } => self.publication(slot, tier, record, values, out),
            Down::Personality { slot } => self.bind_personality(slot),
            #[cfg(all(windows, target_arch = "aarch64"))]
            Down::RustArm64SehV1 { slot } => {
                self.bind_personality(slot)?;
                self.rust_arm64_seh = true;
                Ok(())
            }
            #[cfg(not(all(windows, target_arch = "aarch64")))]
            Down::RustArm64SehV1 { .. } => Err(RunModeError::NotBuilt { what: "Rust ARM64 SEH v1" }),
            Down::Data { data } => {
                for told in data.iter() {
                    let symbol = CodeSymbol(told.symbol.0);
                    if self.slots.bound_outside.contains_key(&symbol.0) {
                        return Err(RunModeError::DefinedAfterBound { symbol });
                    }
                    if self.statics.contains_key(&symbol.0) || self.told.contains_key(&symbol.0) {
                        return Err(RunModeError::StaticTwice { symbol: told.symbol });
                    }
                    if self.statics.len() + self.told.len() >= index_of(MOST_STATICS) {
                        return Err(RunModeError::StaticsFull);
                    }
                    self.told.insert(symbol.0, told.record);
                }
                if !self.told.is_empty() {
                    out.push(Act::Statics);
                }
                Ok(())
            }
            Down::ThreadLocals { descriptor, ender } => self.tell_thread_locals(descriptor, ender, out),
            Down::Hooks { slot, kind } => {
                let local = self.slots.local(slot)?;
                out.push(Act::Hook { slot: local, kind });
                Ok(())
            }
            Down::Promote { slot, record, inlined, values } => {
                let local = self.slots.local(slot)?;
                self.queue_promotion(local, record, None, inlined, values, out)
            }
            Down::Failed { need, why } => {
                let local = match need {
                    Needed::Slot(slot) => self.slots.local(slot)?,
                    Needed::Symbol(symbol) => {
                        // Only on the way to a stop: a scan, not a second map.
                        match self.slots.symbols.get().0.iter().position(|it| it.0 == symbol.0) {
                            Some(index) => SlotId(u32::try_from(index).map_err(|_| RunModeError::FailedUnasked { symbol })?),
                            None => return Err(RunModeError::FailedUnasked { symbol }),
                        }
                    }
                };
                let why = match why {
                    Failure::Unresolved => {
                        Why::Unresolved { symbol: first_call::Symbol(self.slots.symbol(local)?.0) }
                    }
                    Failure::Refused { findings } => Why::Refused(FindingsRef(findings)),
                    Failure::Panicked => Why::Panicked,
                    Failure::NotBuilt { what } => {
                        self.said.get_mut().0.clear();
                        with alloc = self.alloc { self.said.get_mut().0.extend_from_slice(what.as_bytes()); }
                        Why::NotBuilt { what: "the parent's words follow" }
                    }
                    Failure::Overran { bound } => Why::Overran { bound: Nanos(bound) },
                };
                let mut dos = guard(cap::Vec::<Do>::new(), self.alloc);
                self.slots.first.answered(local, Err(why), &mut dos)?;
                self.carry_dos(dos.as_slice(), None, &[], out)
            }
        }
    }

    fn publication(&mut self, slot: Slot, tier: Tier, record: RecordId, values: &[u8], out: &mut impl blaze_launch::sink::Items<Act>) -> Result<(), RunModeError> {
        if tier == Tier::Optimized {
            return Err(RunModeError::NotBuilt {
                what: "optimized promotion requires Down::Promote or TierUpDown::Ready with explicit inlined callee slots",
            });
        }
        let local = self.slots.local(slot)?;
        let state = self.slots.first.state(local)?;
        let code = CodeRef(record.0);
        let mut dos = guard(cap::Vec::<Do>::new(), self.alloc);
        match state {
            first_call::State::Asked { .. } => self.slots.first.answered(local, Ok(code), &mut dos)?,
            first_call::State::Stub | first_call::State::Known(_) | first_call::State::Publishing(_)
            | first_call::State::Bound(_) | first_call::State::Failed(_) => {
                // An unasked offer or a repeat. FirstCall emits a placement only for new work.
                let symbol = first_call::Symbol(self.slots.symbol(local)?.0);
                self.slots.first.know(symbol, code, true, &mut dos)?;
            }
        }
        self.carry_dos(dos.as_slice(), None, values, out)
    }

    fn queue_promotion(
        &mut self,
        local: SlotId,
        record: RecordId,
        code_record: Option<&[u8]>,
        inlined: List<'_, Slot>,
        values: &[u8],
        out: &mut impl blaze_launch::sink::Items<Act>,
    ) -> Result<(), RunModeError> {
        // A proactive promotion can follow a fast publication in the same batch.
        // FIFO order ensures its pending Place executes before Promote.
        let state = self.slots.first.state(local)?;
        if !matches!(state, first_call::State::Bound(_) | first_call::State::Publishing(_)) {
            return Err(RunModeError::NotBuilt {
                what: "a record at the optimized tier for a slot whose fast code is not bound yet",
            });
        }
        let mut local_inlined = guard(cap::Vec::new(), self.alloc);
        for callee_wire in inlined.iter() {
            let callee_local = self.slots.local(callee_wire)?;
            with alloc = self.alloc { local_inlined.get_mut().0.push(Slot(callee_local.0)); }
        }
        if let Some(bytes) = code_record {
            self.tier_up_records.insert_verified(record, bytes)?;
        }
        self.queue_placement_with_inlined(Act::Promote { slot: local, record }, values, local_inlined, out);
        Ok(())
    }

    fn queue_place(&mut self, slot: SlotId, record: RecordId, values: &[u8], out: &mut impl blaze_launch::sink::Items<Act>) {
        let empty = guard(cap::Vec::new(), self.alloc);
        self.queue_placement_with_inlined(Act::Place { slot, record }, values, empty, out);
    }

    fn queue_install_osr(&mut self, slot: SlotId, header: u32, record: RecordId, values: &[u8], out: &mut impl blaze_launch::sink::Items<Act>) {
        let empty = guard(cap::Vec::new(), self.alloc);
        self.queue_placement_with_inlined(Act::InstallOsr { slot, header, record }, values, empty, out);
    }

    fn queue_placement_with_inlined(
        &mut self,
        act: Act,
        values: &[u8],
        inlined: Guarded<'a, cap::Vec<Slot>>,
        out: &mut impl blaze_launch::sink::Items<Act>,
    ) {
        let values = guard(with alloc = self.alloc { cap::Vec::from_slice(values) }, self.alloc);
        with alloc = self.alloc { self.position_inputs.get_mut().0.push_back((act, values, inlined)); }
        out.push(act);
    }

    /// One pair the parent declared (in `Declare` or `Native`): `symbol` runs through the
    /// parent's slot `wire`, fixed for the run. The local slot, and whether it is new (its
    /// words must name its stub before anything names it: the caller stubs it).
    fn declare_pair(&mut self, symbol: WireSymbol, wire: Slot) -> Result<(SlotId, bool), RunModeError> {
        if wire.0 >= MOST_SLOTS {
            return Err(RunModeError::SlotPast { slot: wire, most: MOST_SLOTS });
        }
        let (local, new) = self.slots.number(CodeSymbol(symbol.0))?;
        let at = index_of(wire.0);
        if self.slots.to_local.get().0.len() <= at {
            with alloc = self.alloc { self.slots.to_local.get_mut().0.resize(at + 1, NONE); }
        }
        let missing = RunModeError::Undeclared { slot: wire };
        let to_local = self.slots.to_local.get_mut().0.get_mut_at(at).ok_or(missing)?;
        let to_wire = self.slots.to_wire.get_mut().0.get_mut_at(local.index()).ok_or(missing)?;
        match (*to_local, *to_wire) {
            (NONE, NONE) => {
                let symbol = CodeSymbol(symbol.0);
                if self.slots.bound_outside.contains_key(&symbol.0) {
                    return Err(RunModeError::DefinedAfterBound { symbol });
                }
                *to_local = local.0;
                *to_wire = wire.0;
                // Not found: `to_wire` was NONE, so this symbol was never declared before.
                self.slots.declared.insert(symbol.0, local);
            }
            (l, w) if l == local.0 && w == wire.0 => {}
            _ => return Err(RunModeError::Redeclared { slot: wire, symbol }),
        }
        Ok((local, new))
    }

    /// The first-call machine's effects as acts and wire frames. `asker` is the thread whose
    /// stub made them (an ask comes only from a fired stub).
    fn carry_dos(&mut self, dos: &[Do], asker: Option<Thread>, values: &[u8], out: &mut impl blaze_launch::sink::Items<Act>) -> Result<(), RunModeError> {
        for &step in dos {
            match step {
                Do::Stub { slot } => out.push(Act::Stub { slot }),
                Do::Ask { slot, symbol } => {
                    if self.closed {
                        let waiting = self.slots.first.waiting();
                        self.stop(Stop::ParentGone { waiting }, out);
                        continue;
                    }
                    let need = match self.slots.wire(slot) {
                        Some(wire) => Needed::Slot(wire),
                        None => Needed::Symbol(WireSymbol(symbol.0)),
                    };
                    // FirstCall asks only from `fired`, which names its thread.
                    let thread = asker.unwrap_or(Thread(0));
                    Up::Need { need, thread }.encode(self.next_id, &mut (&mut self.outbox.get_mut().0, self.alloc))?;
                    self.next_id += 1;
                }
                Do::Publish { slot, code } => self.queue_place(slot, RecordId(code.0), values, out),
                Do::Wake { thread, slot, woken: Woken::Again } => out.push(Act::Wake { thread: Thread(thread.0), slot }),
                Do::Wake { slot, woken: Woken::Fail(why), .. } => {
                    let symbol = self.slots.symbol(slot)?;
                    self.stop(Stop::Failed { slot, symbol, why }, out);
                }
            }
        }
        Ok(())
    }

    /// One stop: the process ends at the first, so later ones say nothing new.
    fn stop(&mut self, stop: Stop, out: &mut impl blaze_launch::sink::Items<Act>) {
        if !self.stopped {
            self.stopped = true;
            out.push(Act::Stop(stop));
        }
    }

    /// Carries [`Act::Place`]: reads `record`, places it at room the memory reserves, completes
    /// its sites against the run's words (a target first seen gets its slot and stub here,
    /// before any word names it), makes its unwind entry, then publishes in code_unwind's order
    /// (copy, cache maintenance, register, store), and tells the first-call machine: the
    /// waiting threads' [`Act::Wake`]s follow in `out`.
    pub fn place(
        &mut self,
        slot: SlotId,
        record: RecordId,
        source: &impl RecordSource,
        memory: &mut impl Memory,
        plant: Plant,
        out: &mut impl blaze_launch::sink::Items<Act>,
    ) -> Result<(), RunModeError> {
        self.lay(slot, record, source, memory, plant, Region::Area)?;
        let mut dos = guard(cap::Vec::<Do>::new(), self.alloc);
        self.slots.first.published(slot, &mut dos)?;
        self.carry_dos(dos.as_slice(), None, &[], out)?;
        if self.tier_up.can_arm_counter()
            && self.tier_up.state(slot) == TierState::Cold
            && slot.0 < self.observe.len()
            && matches!(self.observe.word(Slot(slot.0)), Slotword::Body(_))
        {
            self.hook(slot, HookKind::Count, memory)?;
            self.tier_up.counted += 1;
        }
        Ok(())
    }

    /// Carries [`Act::Promote`]: places `record` in the hot region and publishes it in
    /// code_unwind's order (copy, cache maintenance, register, store): the store of the slot word
    /// is the promotion. The fast body it replaces stays placed (the area is append-only), so a
    /// frame still in it returns through code that is still there.
    pub fn promote(
        &mut self,
        slot: SlotId,
        record: RecordId,
        source: &impl RecordSource,
        memory: &mut impl Memory,
        plant: Plant,
    ) -> Result<(), RunModeError> {
        // A patch can commit between decoding and carrying this action. Neither
        // Ready nor Promote proves that the body or its inlined copies are current.
        let patched = |s: SlotId| self.fast_code_at.get().0.get(s.index()) == Some(&FastBody::Patched);
        let stale = self.position_inputs.get().0.front().is_some_and(|(act, _, inlined)| {
            *act == (Act::Promote { slot, record })
                && (patched(slot) || inlined.as_slice().iter().any(|s| patched(SlotId(s.0))))
        });
        if stale {
            let _ = self.position_inputs.get_mut().0.pop_front().ok_or(RunModeError::PositionOrder {
                placement: Act::Promote { slot, record },
                queued: None,
            })?;
            let _ = self.tier_up.mark_skipped(slot);
        } else {
            self.lay(slot, record, source, memory, plant, Region::Hot)?;
            let _ = self.tier_up.mark_opt(slot);
        }
        // Disarm any active `Count` stub even when a proactive PGO `TierUpDown::Ready` arrives
        // on a `TierState::Cold` slot, so promoted opt calls pay zero countdown overhead.
        if slot.0 < self.observe.len()
            && matches!(self.observe.word(Slot(slot.0)), Slotword::Stub { kind: ObserveKind::Count, .. })
        {
            self.hook(slot, HookKind::Plain, memory)?;
        }
        if let Some(wire) = self.slots.wire(slot) {
            self.record_cleared_promote_slot(wire);
        }
        Ok(())
    }

    /// Marks `slot` hot when it crossed `TIER_UP_CALL_THRESHOLD`: transitions `Cold -> Queued`
    /// atomically (under `MAX_INFLIGHT_TIERUP`), removes any active `Count` stub so the function
    /// pays zero counting overhead while waiting for opt, and enqueues a non-blocking
    /// `TierUpUp::Request` onto the outbox. Returns `Ok(true)` if queued now, `Ok(false)` if
    /// already queued/opt, unavailable, or blocked by the inflight cap.
    pub fn notify_hot(&mut self, slot: SlotId, memory: &mut impl Memory) -> Result<bool, RunModeError> {
        if !self.tier_up.enabled || self.closed || self.stopped {
            return Ok(false);
        }
        if self.tier_up.state(slot) != TierState::Cold {
            return Ok(false);
        }
        let Some(wire_slot) = self.slots.wire(slot) else {
            return Ok(false);
        };
        if self.tier_up.inflight >= self.tier_up.max_inflight {
            return Ok(false);
        }
        if !self.tier_up.try_queue(slot) {
            return Ok(false);
        }
        if slot.0 < self.observe.len()
            && matches!(self.observe.word(Slot(slot.0)), Slotword::Stub { kind: ObserveKind::Count, .. })
        {
            self.hook(slot, HookKind::Plain, memory)?;
        }
        let symbol = WireSymbol(self.slots.symbol(slot)?.0);

        TierUpUp::Request(TierUpRequest { slot: wire_slot, symbol }).encode_into(self.next_id, &mut (&mut self.outbox.get_mut().0, self.alloc))?;
        self.next_id += 1;
        Ok(true)
    }

    fn set_fast_body(&mut self, slot: SlotId, body: FastBody) -> Result<(), RunModeError> {
        let idx = slot.index();
        if self.fast_code_at.get().0.len() <= idx {
            with alloc = self.alloc { self.fast_code_at.get_mut().0.resize(idx + 1, FastBody::Original); }
        }
        *self.fast_code_at.get_mut().0.get_mut_at(idx).ok_or(RunModeError::Undeclared { slot: Slot(slot.0) })? = body;
        Ok(())
    }

    /// OSR replies name a slot and header, without a generation. Only the original
    /// fast body has a known poll layout. A hot patch retires it permanently.
    fn osr_base(&self, slot: SlotId) -> Option<u64> {
        let FastBody::Pinned(base) = *self.fast_code_at.get().0.get(slot.index())? else {
            return None;
        };
        if base == 0 || slot.0 >= self.observe.len() {
            return None;
        }
        self.observe.fast_body(Slot(slot.0)).filter(|&live| live == base)
    }

    /// Enqueues a non-blocking `TierUpUp::OsrRequest` asking the parent to compile an `Opt`
    /// loop-entry OSR variant for `(slot, header)` at `loop_depth` and `urgency`.
    pub fn request_osr(
        &mut self,
        slot: SlotId,
        header: u32,
        loop_depth: u8,
        urgency: u8,
    ) -> Result<bool, RunModeError> {
        if !self.tier_up.enabled || self.closed || self.stopped || self.osr_base(slot).is_none() {
            return Ok(false);
        }
        let Some(wire_slot) = self.slots.wire(slot) else {
            return Ok(false);
        };
        let symbol = WireSymbol(self.slots.symbol(slot)?.0);
        let clamped_urgency = urgency.min(blaze_launch::wire::tier_up::OSR_URGENCY_MAX);

        TierUpUp::OsrRequest {
            slot: wire_slot,
            symbol,
            header,
            loop_depth,
            urgency: clamped_urgency,
        }
        .encode_into(self.next_id, &mut (&mut self.outbox.get_mut().0, self.alloc))?;
        self.next_id += 1;
        Ok(true)
    }

    /// Carries [`Act::InstallOsr`]: places the compiled `Opt` loop-entry variant `record` into
    /// `Region::Hot` (`Copy -> Flush -> Register`, leaving `slot`'s main entry word untouched),
    /// registers `(fast_base, header) -> variant_entry` in [`crate::poll::global_osr_registry`],
    /// and arms `blaze_poll_page` (`mprotect PROT_NONE`) so the running loop transitions mid-loop.
    pub fn install_osr(
        &mut self,
        slot: SlotId,
        header: u32,
        record: RecordId,
        source: &impl RecordSource,
        memory: &mut impl Memory,
    ) -> Result<(), RunModeError> {
        let placement = Act::InstallOsr { slot, header, record };
        let queued = self.position_inputs.get().0.front().map(|(act, _, _)| *act);
        if queued != Some(placement) {
            return Err(RunModeError::PositionOrder { placement, queued });
        }
        let (_, values, _) = self
            .position_inputs
            .get_mut().0
            .pop_front()
            .ok_or(RunModeError::PositionOrder { placement, queued: None })?;
        // A patch may have committed while this reply was in flight or queued.
        // Consume its FIFO entry but never install a variant for the retired layout.
        let Some(fast_base) = self.osr_base(slot) else {
            return Ok(());
        };
        let mut scratch = guard(cap::Vec::new(), self.alloc);
        let bytes = match self.tier_up_records.get(record) {
            Some(bytes) => bytes,
            None => self.received.bytes_of(record, source, &mut scratch)?,
        };
        let view = read_executable_record(bytes, memory.execution_arch()).map_err(|why| RunModeError::Decode { record, why })?;
        let unwind = view.unwind().map_err(|why| RunModeError::Unwind { record, why })?;
        let code_at = memory.reserve_hot(view.code().len(), 1 << view.code_align())?;
        let relro_at = memory.reserve(view.relro().len(), 1 << view.relro_align())?;
        let mut code = guard(with alloc = self.alloc { cap::Vec::from_elem(0, view.code().len()) }, self.alloc);
        let mut code = code.get_mut().0.as_mut_slice();
        let mut relro = guard(with alloc = self.alloc { cap::Vec::from_elem(0, view.relro().len()) }, self.alloc);
        let mut relro = relro.get_mut().0.as_mut_slice();
        let symbol = self.slots.symbol(slot)?;
        {
            let mut binder = Binder {
                slots: &mut self.slots,
                statics: &self.statics,
                thread_locals: &mut self.thread_locals,
                memory: &mut *memory,
                names: Names::Code(view),
                record,
                refused: None,
            };
            let placed = place_resolved(
                &view,
                symbol,
                At { code: code_at, relro: relro_at },
                &mut binder,
                &mut code,
                &mut relro,
                values.get().0.as_slice(),
            );
            if let Some(why) = binder.refused {
                return Err(why);
            }
            placed.map_err(|why| RunModeError::Place { record, why })?;
        }
        let mut entry_bytes = guard(cap::Vec::new(), self.alloc);
        let personality = self.personality_at(&*memory);
        let entry = match unwind.frame() {
            None => None,
            Some(_) => {
                let eh = |why| RunModeError::Eh { record, why };
                eh::entry(&unwind, Placed { entry_at: 0, code_at, personality }, &mut (&mut entry_bytes.get_mut().0, self.alloc))
                    .map_err(eh)?;
                let entry_at = memory.reserve(entry_bytes.as_slice().len(), 8)?;
                let parts =
                    eh::entry(&unwind, Placed { entry_at, code_at, personality }, &mut (&mut entry_bytes.get_mut().0, self.alloc))
                        .map_err(eh)?;
                Some((entry_at, parts))
            }
        };
        let placing = Placing {
            slot,
            code_at,
            code: &code,
            relro_at,
            relro: &relro,
            entry: entry.map(|(at, parts)| (at, entry_bytes.as_slice(), parts)),
        };
        // Exact `code_unwind` ordering before exposing the variant entry to the poll handler:
        // Copy -> Flush -> Register (do NOT overwrite `slot`'s main entry word).
        memory.carry(Step::Copy, &placing)?;
        memory.carry(Step::Flush, &placing)?;
        memory.carry(Step::Register, &placing)?;

        memory.note(fault_report::Row::new(
            fault_report::Kind::Code,
            code_at,
            wide(code.len()),
            symbol,
            record,
        ));
        if !relro.is_empty() {
            memory.note(fault_report::Row::new(
                fault_report::Kind::Relro,
                relro_at,
                wide(relro.len()),
                symbol,
                record,
            ));
        }

        Self::publish_osr(crate::poll::global_osr_registry(), fast_base, header, code_at, || {
            #[cfg(unix)]
            crate::poll::arm_poll_page()?;
            Ok(())
        })
    }

    /// A poll can fault immediately on arming. Its target must already be visible.
    fn publish_osr(
        registry: &crate::poll::OsrRegistry,
        fast_base: u64,
        header: u32,
        code_at: u64,
        arm: impl FnOnce() -> Result<(), crate::sys::SysError>,
    ) -> Result<(), RunModeError> {
        if !registry.register_variant(fast_base, header, code_at) {
            return Err(RunModeError::NotBuilt { what: "OSR variant registry full or invalid entry address" });
        }
        arm().map_err(RunModeError::Sys)
    }

    fn prearm_counters(&mut self, memory: &mut impl Memory) -> Result<(), RunModeError> {
        if self.tier_up.config_dirty {
            self.tier_up.config_dirty = false;
            memory.set_count_threshold(self.tier_up.threshold);
            let bound_slots = self.observe.len().min(u32::try_from(MAX_PREARM_COUNT_STUBS).unwrap_or(u32::MAX));
            let room = MAX_COUNTED_SLOTS.saturating_sub(self.tier_up.counted);
            let mut batch_slots = guard(cap::Vec::new(), self.alloc);
            for idx in 0..bound_slots {
                if batch_slots.get().0.len() >= room {
                    break;
                }
                let slot = SlotId(idx);
                if self.tier_up.state(slot) == TierState::Cold {
                    if let Slotword::Body(body) = self.observe.word(Slot(idx)) {
                        with alloc = self.alloc { batch_slots.get_mut().0.push((slot, body)); }
                    }
                }
            }
            if !batch_slots.get().0.is_empty() {
                let mut stub_addrs = guard(with alloc = self.alloc {
                    cap::Vec::with_capacity(batch_slots.get().0.len())
                }, self.alloc);
                with alloc = self.alloc { memory.prearm_count_stubs(batch_slots.get().0.as_slice(), &mut stub_addrs.get_mut().0)?; }
                let mut writes = guard(cap::Vec::new(), self.alloc);
                for (&(slot, _), &stub_addr) in batch_slots.get().0.iter().zip(stub_addrs.as_slice().iter()) {
                    self.observe.observe(&[Slot(slot.0)], ObserveKind::Count, |_| stub_addr, &mut writes);
                }
                apply_observe_writes(memory, writes.as_slice())?;
                self.tier_up.counted += batch_slots.get().0.len();
            }
        }
        Ok(())
    }

    /// A hot counter stays visible until accepted or skipped. Stop at the first blocked slot.
    fn poll_hot_with<M: Memory>(
        &mut self,
        memory: &mut M,
        mut dispatch: impl FnMut(&mut Self, SlotId, &mut M) -> Result<HotDispatch, RunModeError>,
    ) -> Result<usize, RunModeError> {
        if !self.tier_up.enabled || self.closed || self.stopped {
            return Ok(0);
        }
        self.prearm_counters(memory)?;
        if self.tier_up.inflight >= self.tier_up.max_inflight {
            return Ok(0);
        }
        let mut hot = guard(cap::Vec::new(), self.alloc);
        with alloc = self.alloc { memory.peek_hot_counters(&mut hot.get_mut().0); }
        let mut queued = 0;
        for &slot in hot.as_slice().iter() {
            if self.tier_up.inflight >= self.tier_up.max_inflight {
                break;
            }
            if self.tier_up.state(slot) != TierState::Cold {
                memory.ack_hot_counter(slot);
                continue;
            }
            match dispatch(self, slot, memory)? {
                HotDispatch::Queued => queued += 1,
                HotDispatch::Skip => {}
                HotDispatch::Backpressure => break,
            }
            memory.ack_hot_counter(slot);
        }
        Ok(queued)
    }

    fn record_cleared_promote_slot(&mut self, slot: Slot) {
        // Only declared wire slots reach this point, so storage is bounded by MOST_SLOTS / 8.
        let word = index_of(slot.0) / 64;
        let mask = 1u64 << (slot.0 % 64);
        let bits = &mut self.cleared_promote_bits.get_mut().0;
        if let Some(existing) = bits.get_mut_at(word) {
            if *existing & mask != 0 {
                return;
            }
            *existing |= mask;
        } else {
            with alloc = self.alloc {
                bits.resize(word, 0);
                bits.push(mask);
            }
        }
        with alloc = self.alloc { self.cleared_promote_slots.get_mut().0.push(slot); }
    }

    pub(crate) fn drain_cleared_promote_slots(&mut self, mut f: impl FnMut(Slot)) {
        for &slot in self.cleared_promote_slots.as_slice().iter() {
            if let Some(bits) = self.cleared_promote_bits.get_mut().0.get_mut_at(index_of(slot.0) / 64) {
                *bits &= !(1u64 << (slot.0 % 64));
            }
            f(slot);
        }
        self.cleared_promote_slots.get_mut().0.clear();
    }

    /// Enqueues non-blocking `TierUpUp::Request` frames without stalling mutators.
    pub fn poll_hot_counters(&mut self, memory: &mut impl Memory) -> Result<usize, RunModeError> {
        self.drain_cleared_promote_slots(|_| {});
        self.poll_hot_with(memory, |mode, slot, memory| {
            Ok(if mode.notify_hot(slot, memory)? { HotDispatch::Queued } else { HotDispatch::Skip })
        })
    }

    /// Zero-socket counterpart of [`Self::poll_hot_counters`]: reads hot-function call counters
    /// from `memory` and pushes non-blocking [`crate::PromoteReq`] entries directly into
    /// [`crate::ShmPromoteRing`] (`ring`), avoiding Unix-socket `TierUpUp::Request` serialization.
    ///
    /// Invokes `before_enqueue(wire_slot, symbol)` strictly BEFORE `ring.try_enqueue_nonblocking`
    /// so any consumer observing the `Release`-published `PromoteReq` via `Acquire` is guaranteed
    /// to see the full 32-byte symbol mapping.
    pub fn poll_hot_counters_into_ring(
        &mut self,
        memory: &mut impl Memory,
        ring: &crate::ShmPromoteRing,
        mut before_enqueue: impl FnMut(Slot, CodeSymbol),
    ) -> Result<usize, RunModeError> {
        self.drain_cleared_promote_slots(|wire| ring.clear_pending(wire.0));
        self.poll_hot_with(memory, |mode, slot, memory| {
            mode.enqueue_hot_into_ring(slot, memory, ring, &mut before_enqueue)
        })
    }

    fn enqueue_hot_into_ring(
        &mut self,
        slot: SlotId,
        memory: &mut impl Memory,
        ring: &crate::ShmPromoteRing,
        before_enqueue: &mut impl FnMut(Slot, CodeSymbol),
    ) -> Result<HotDispatch, RunModeError> {
        let Some(wire_slot) = self.slots.wire(slot) else {
            return Ok(HotDispatch::Skip);
        };
        let symbol = self.slots.symbol(slot)?;
        let item_key = *symbol.0.first_chunk::<16>().ok_or(RunModeError::NotBuilt {
            what: "short promotion symbol",
        })?;
        // Publish wire_slot -> symbol mapping BEFORE `ShmPromoteRing::try_enqueue_nonblocking`
        // so the consumer's `Acquire` pop is guaranteed to observe the full 32-byte symbol.
        before_enqueue(wire_slot, symbol);
        let req = crate::PromoteReq {
            slot_idx: wire_slot.0,
            item_key,
            priority_hits: self.tier_up.threshold,
            kind: crate::PromoteKind::HotCall,
        };
        let outcome = match ring.try_enqueue_nonblocking(req) {
            crate::EnqueueStatus::Queued => HotDispatch::Queued,
            crate::EnqueueStatus::AlreadyPending => HotDispatch::Skip,
            crate::EnqueueStatus::RingFullDropped => return Ok(HotDispatch::Backpressure),
            crate::EnqueueStatus::SlotOutOfRange { .. } => {
                // Slots outside the ring bitset still have the outbox path.
                return Ok(if self.notify_hot(slot, memory)? { HotDispatch::Queued } else { HotDispatch::Skip });
            }
        };
        // The poll checked both capacity and Cold under the same exclusive borrow.
        if !self.tier_up.try_queue(slot) {
            return Err(RunModeError::NotBuilt { what: "inconsistent tier state after ring enqueue" });
        }
        if slot.0 < self.observe.len()
            && matches!(self.observe.word(Slot(slot.0)), Slotword::Stub { kind: ObserveKind::Count, .. })
        {
            self.hook(slot, HookKind::Plain, memory)?;
        }
        Ok(outcome)
    }

    /// Synchronously flushes any remaining hot counters (`TierUpUp::Request`) and observed
    /// real per-slot call counts (`threshold - counter.left > 0`, encoded as `TierUpUp::Heat`)
    /// onto `self.outbox` right before the child process exits.
    pub fn flush_exit_counters(&mut self, memory: &mut impl Memory) -> Result<(), RunModeError> {
        if !self.tier_up.enabled || self.closed || self.stopped {
            return Ok(());
        }
        let _ = self.poll_hot_counters(memory)?;
        let mut counts = guard(cap::Vec::new(), self.alloc);
        with alloc = self.alloc { memory.drain_call_counts(&mut counts.get_mut().0); }
        if counts.as_slice().is_empty() {
            return Ok(());
        }
        let max_entries = blaze_launch::wire::tier_up::MAX_HEAT_ENTRIES;
        let mut packed = with alloc = self.alloc {
            guard(cap::Vec::with_capacity(counts.as_slice().len().min(max_entries) * blaze_launch::wire::tier_up::HEAT_ENTRY_LEN), self.alloc)
        };
        let mut emitted = 0usize;
        for &(slot, calls) in counts.as_slice().iter() {
            if calls == 0 || emitted >= max_entries {
                continue;
            }
            let Some(wire_slot) = self.slots.wire(slot) else {
                continue;
            };
            with alloc = self.alloc {
                packed.get_mut().0.extend_from_slice(&wire_slot.0.to_le_bytes());
                packed.get_mut().0.extend_from_slice(&calls.to_le_bytes());
            }
            emitted += 1;
        }
        if !packed.get().0.is_empty() {
            TierUpUp::Heat { entries: packed.get().0.as_slice() }.encode_into(self.next_id, &mut (&mut self.outbox.get_mut().0, self.alloc))?;
            self.next_id += 1;
        }
        Ok(())
    }

    /// Carries [`Act::Statics`]: every static told since the last one, placed together (the
    /// module doc, "Statics"). Each datum is read and given its room and its word's number
    /// first, so a word naming another static of the batch resolves (a cycle included); then
    /// each is filled against the run's words and published ([`Memory::publish_static`]: the
    /// bytes, then the word).
    pub fn place_statics(&mut self, source: &impl RecordSource, memory: &mut impl Memory) -> Result<(), RunModeError> {
        let room_for = |place: DatumPlace| match place {
            DatumPlace::ReadOnly => Room::Code,
            DatumPlace::Writable | DatumPlace::Zeroed { .. } => Room::Data,
        };
        let count = self.told.len();
        let mut scratch = guard(with alloc = self.alloc { cap::Vec::with_capacity(count) }, self.alloc);
        with alloc = self.alloc { scratch.get_mut().0.extend_from_iter((0..count).map(|_| guard(cap::Vec::new(), self.alloc))); }
        let scratch = scratch.get_mut().0.as_mut_slice();
        let mut metas = guard(with alloc = self.alloc { cap::Vec::with_capacity(count) }, self.alloc);
        for (&(key, record), buffer) in self.told.entries.get().0.iter().zip(scratch.iter_mut()) {
            let symbol = CodeSymbol(key);
            let raw = self.received.bytes_of(record, source, buffer)?;
            let view = DatumView::read(raw).map_err(|why| RunModeError::Datum { record, why })?;
            let index = u32::try_from(self.statics.len()).map_err(|_| RunModeError::StaticsFull)?;
            if index >= MOST_STATICS {
                return Err(RunModeError::StaticsFull);
            }
            let len = usize::try_from(view.len()).map_err(|_| RunModeError::NotBuilt { what: "static size past address space" })?;
            let align = usize::try_from(view.align()).map_err(|_| RunModeError::NotBuilt { what: "static alignment past address space" })?;
            let room = room_for(view.place());
            let at = match room {
                Room::Code => memory.reserve(len, align)?,
                // A zeroed datum keeps no bytes: its room is zero as reserved.
                Room::Data => memory.reserve_data(len, align)?,
            };
            let row = StaticAt { index, at, len: view.len(), align: view.align() };
            if !self.statics.insert(symbol.0, row) {
                return Err(RunModeError::StaticTwice { symbol: WireSymbol(symbol.0) });
            }
            with alloc = self.alloc { metas.get_mut().0.push((symbol, record, row, room)); }
        }
        self.told = HashIndexMap::new_in(self.alloc);
        for (&(symbol, record, row, room), buffer) in metas.get().0.iter().zip(scratch.iter()) {
            let raw = self.received.again(record, source, buffer.as_slice())?;
            let view = DatumView::read(raw).map_err(|why| RunModeError::Datum { record, why })?;
            // A source can return a different borrowed record on the second read.
            if view.len() != row.len || view.align() != row.align || room_for(view.place()) != room {
                return Err(RunModeError::NotBuilt { what: "a static whose size, alignment, or storage area changed after reservation" });
            }
            let mut bytes = guard(with alloc = self.alloc { cap::Vec::from_elem(0, view.bytes().len()) }, self.alloc);
            let bytes = bytes.get_mut().0.as_mut_slice();
            {
                let mut binder = Binder {
                    slots: &mut self.slots,
                    statics: &self.statics,
                    thread_locals: &mut self.thread_locals,
                    memory: &mut *memory,
                    names: Names::Datum(view),
                    record,
                    refused: None,
                };
                let filled = datum::fill(&view, symbol, row.at, &mut binder, bytes);
                if let Some(why) = binder.refused {
                    return Err(why);
                }
                filled.map_err(|why| RunModeError::Fill { record, why })?;
            }
            memory.publish_static(row.index, row.at, bytes, room)?;
            let kind = match room {
                Room::Code => fault_report::Kind::ReadOnlyDatum,
                Room::Data => fault_report::Kind::WritableDatum,
            };
            memory.note(fault_report::Row::new(kind, row.at, u64::from(row.len), symbol, record));
        }
        Ok(())
    }

    /// Carries [`Act::Hook`]: installs or removes an observe stub on `slot` through the unified
    /// `Observe` overlay, automatically retreating/re-promoting any optimized caller whose
    /// inlined read list includes `slot`.
    pub fn hook(&mut self, slot: SlotId, kind: HookKind, memory: &mut impl Memory) -> Result<(), RunModeError> {
        let obs_slot = Slot(slot.0);
        let mut writes = guard(cap::Vec::new(), self.alloc);
        let obs_kind = match kind {
            HookKind::Plain => {
                self.observe.plain(&[obs_slot], &mut writes);
                return apply_observe_writes(memory, writes.as_slice());
            }
            HookKind::Count => ObserveKind::Count,
            HookKind::Mark => ObserveKind::Mark,
            HookKind::Hook => ObserveKind::Hook,
            HookKind::Span => ObserveKind::Span,
            HookKind::Alloc(ak) => ObserveKind::Alloc(ak),
        };
        // A declared slot can precede its first publication. Observe::body
        // indexes the published table directly, unlike Observe::plain.
        if slot.0 < self.observe.len() && self.observe.body(obs_slot).is_some() {
            let stub_addr = memory.ensure_observe_stub(slot, obs_kind)?;
            self.observe.observe(&[obs_slot], obs_kind, |_| stub_addr, &mut writes);
        }
        apply_observe_writes(memory, writes.as_slice())
    }

    /// Places `record` as `slot`'s code in `region` and publishes it, batching all executable
    /// writes (callee stubs + thunks + code + Count observe stub) into a single coalesced
    /// [`crate::sys::CodePatchBatch`] flush (Rule 16, Rule 54).
    fn lay(
        &mut self,
        slot: SlotId,
        record: RecordId,
        source: &impl RecordSource,
        memory: &mut impl Memory,
        plant: Plant,
        region: Region,
    ) -> Result<(), RunModeError> {
        if plant == Plant::StoreBeforeRegister && memory.execution_arch().is_some() {
            return Err(RunModeError::NotBuilt { what: "store before unwind registration outside simulation" });
        }
        memory.begin_code_batch();
        let res = self.lay_batched(slot, record, source, memory, plant, region);
        let flush_res = memory.finish_code_batch();
        res?;
        flush_res
    }

    fn lay_batched(
        &mut self,
        slot: SlotId,
        record: RecordId,
        source: &impl RecordSource,
        memory: &mut impl Memory,
        plant: Plant,
        region: Region,
    ) -> Result<(), RunModeError> {
        let placement = match region {
            Region::Area => Act::Place { slot, record },
            Region::Hot => Act::Promote { slot, record },
        };
        let queued = self.position_inputs.get().0.front().map(|(act, _, _)| *act);
        if queued != Some(placement) {
            return Err(RunModeError::PositionOrder { placement, queued });
        }
        let (_, values, inlined) = self.position_inputs.get_mut().0.pop_front()
            .ok_or(RunModeError::PositionOrder { placement, queued: None })?;
        let mut scratch = guard(cap::Vec::new(), self.alloc);
        let bytes = match region {
            Region::Hot => match self.tier_up_records.get(record) {
                Some(bytes) => bytes,
                None => self.received.bytes_of(record, source, &mut scratch)?,
            },
            Region::Area => self.received.bytes_of(record, source, &mut scratch)?,
        };
        let view = read_executable_record(bytes, memory.execution_arch()).map_err(|why| RunModeError::Decode { record, why })?;
        let unwind = view.unwind().map_err(|why| RunModeError::Unwind { record, why })?;
        let code_at = match region {
            // The record states its own alignments (blaze-code record.rs, form `bzcode06`: a
            // datum aligned past 16 raises the code part's; log2 in the head).
            Region::Area => memory.reserve(view.code().len(), 1 << view.code_align())?,
            Region::Hot => memory.reserve_hot(view.code().len(), 1 << view.code_align())?,
        };
        let relro_at = memory.reserve(view.relro().len(), 1 << view.relro_align())?;
        let mut code = guard(with alloc = self.alloc { cap::Vec::from_elem(0, view.code().len()) }, self.alloc);
        let mut code = code.get_mut().0.as_mut_slice();
        let mut relro = guard(with alloc = self.alloc { cap::Vec::from_elem(0, view.relro().len()) }, self.alloc);
        let mut relro = relro.get_mut().0.as_mut_slice();
        let symbol = self.slots.symbol(slot)?;
        {
            let mut binder = Binder {
                slots: &mut self.slots,
                statics: &self.statics,
                thread_locals: &mut self.thread_locals,
                memory: &mut *memory,
                names: Names::Code(view),
                record,
                refused: None,
            };
            let placed = place_resolved(&view, symbol, At { code: code_at, relro: relro_at }, &mut binder, &mut code, &mut relro, values.get().0.as_slice());
            if let Some(why) = binder.refused {
                return Err(why);
            }
            placed.map_err(|why| RunModeError::Place { record, why })?;
        }
        let mut entry_bytes = guard(cap::Vec::new(), self.alloc);
        // The program's personality routine (its slot's entry thunk), once the parent named it;
        // `None` before, and a record whose rows land is then `EhError::NoPersonality`.
        let personality = self.personality_at(&*memory);
        let entry = match unwind.frame() {
            None => None,
            Some(_) => {
                let eh = |why| RunModeError::Eh { record, why };
                // Sized at address 0, then made at its own: an entry's length does not depend
                // on its addresses (every one is an 8-byte absptr; TO VERIFY BY A TEST).
                eh::entry(&unwind, Placed { entry_at: 0, code_at, personality }, &mut (&mut entry_bytes.get_mut().0, self.alloc)).map_err(eh)?;
                let entry_at = memory.reserve(entry_bytes.as_slice().len(), 8)?;
                let parts = eh::entry(&unwind, Placed { entry_at, code_at, personality }, &mut (&mut entry_bytes.get_mut().0, self.alloc)).map_err(eh)?;
                Some((entry_at, parts))
            }
        };
        let placing = Placing {
            slot,
            code_at,
            code: &code,
            relro_at,
            relro: &relro,
            entry: entry.map(|(at, parts)| (at, entry_bytes.as_slice(), parts)),
        };
        // Decide the exact body-word / slot-word stores through the unified Observe overlay
        // (preserving active observe stubs and keeping callers on fast tier while any inlined
        // callee is observed).
        let mut obs_writes = guard(cap::Vec::new(), self.alloc);
        match region {
            Region::Area => self.observe.publish(Slot(slot.0), code_at, &mut obs_writes),
            Region::Hot => self.observe.publish_optimized(Slot(slot.0), code_at, inlined.get().0.as_slice(), &mut obs_writes),
        }
        // When placing a cold Area function eligible for tier-up counting, arm its `Count` observe
        // stub BEFORE `Step::Flush` inside this open `CodePatchBatch` so `code_at` and the adjacent
        // `count_stub` coalesce into ONE `sys_icache_invalidate` and `words[slot]` is stored ONCE.
        if region == Region::Area
            && self.tier_up.can_arm_counter()
            && self.tier_up.state(slot) == TierState::Cold
            && slot.0 < self.observe.len()
            && matches!(self.observe.word(Slot(slot.0)), Slotword::Body(_))
        {
            let stub_addr = memory.ensure_observe_stub(slot, ObserveKind::Count)?;
            obs_writes.get_mut().0.clear();
            self.observe.observe(&[Slot(slot.0)], ObserveKind::Count, |_| stub_addr, &mut obs_writes);
            self.tier_up.counted += 1;
        }
        let plain_store = obs_writes.as_slice().iter().any(|w| matches!(w, ObserveWrite::Slot { slot: s, to: Slotword::Body(addr) } if *s == Slot(slot.0) && *addr == code_at));
        let mut publication = Publication { memory, placing: &placing, obs_writes: obs_writes.as_slice(), plain_store, failed: None };
        let order = match plant {
            Plant::None => code_unwind::Plant::None,
            Plant::StoreBeforeRegister => code_unwind::Plant::RegisterAfterStore,
        };
        code_unwind::publish(&mut publication, order);
        if let Some(why) = publication.failed {
            return Err(why);
        }
        if region == Region::Area {
            let pinned = view.polls() > 0
                && pin_osr_fast_record(
                    crate::poll::global_osr_registry(),
                    code_at,
                    wide(code.len()),
                    bytes,
                    blaze_launch::KEPT,
                );
            if pinned {
                self.set_fast_body(slot, FastBody::Pinned(code_at))?;
            }
        }
        memory.note(fault_report::Row::new(fault_report::Kind::Code, code_at, wide(code.len()), symbol, record));
        if !relro.is_empty() {
            memory.note(fault_report::Row::new(fault_report::Kind::Relro, relro_at, wide(relro.len()), symbol, record));
        }
        Ok(())
    }

    fn set_sig_hash(&mut self, slot: SlotId, sig_hash: FnSigHash) -> Result<(), RunModeError> {
        let idx = slot.index();
        if self.sig_hashes.get().0.len() <= idx {
            with alloc = self.alloc { self.sig_hashes.get_mut().0.resize(idx + 1, None); }
        }
        *self.sig_hashes.get_mut().0.get_mut_at(idx).ok_or(RunModeError::Undeclared { slot: Slot(slot.0) })? = Some(sig_hash);
        Ok(())
    }

    fn sig_hash(&self, slot: SlotId) -> Option<FnSigHash> {
        self.sig_hashes.get().0.get(slot.index()).copied().flatten()
    }

    fn emit_hot_patch_up(&mut self, msg: HotPatchUp) -> Result<(), RunModeError> {
        msg.encode(self.next_id, &mut (&mut self.outbox.get_mut().0, self.alloc))?;
        self.next_id += 1;
        Ok(())
    }

    /// Carries [`Act::HotPatch`]: validates every bind in the queued [`Down::PatchSlot`]
    /// transaction (including the [`FnSigHash`] ABI safety gate) BEFORE mutating any live slot,
    /// places new machine code into fresh code-area pages (`Step::Copy -> Flush -> Register`),
    /// swaps slot words atomically (via a commit gate when `together && binds.len() > 1`),
    /// retreats any opt caller that inlined an edited callee, pins retired body/gate addresses
    /// in the bounded generation ring, and emits [`HotPatchUp::HotPatchAck`] or
    /// [`HotPatchUp::HotPatchRefused`] without killing the running child process.
    pub fn apply_hot_patch(
        &mut self,
        source: &impl RecordSource,
        memory: &mut impl Memory,
        plant: Plant,
    ) -> Result<(), RunModeError> {
        let Some(pending) = self.pending_patches.get_mut().0.pop_front() else {
            return Ok(());
        };
        let txn = pending.txn;
        let binds = pending.binds;
        let binds = binds.get().0.as_slice();
        let together = pending.together;

        if binds.is_empty() || binds.len() > MAX_PATCH_BINDS {
            return self.emit_hot_patch_up(HotPatchUp::HotPatchRefused {
                txn,
                slot: Slot(0),
                reason: HotPatchRefuse::InvalidBatch,
            });
        }

        // Phase 1: Validate ALL binds atomically before placing or mutating anything.
        let mut resolved = guard(with alloc = self.alloc { cap::Vec::with_capacity(binds.len()) }, self.alloc);
        let mut seen = guard(cap::BTreeMap::new(), self.alloc);
        for &bind in binds.iter() {
            let Ok(local) = self.slots.local(bind.slot) else {
                return self.emit_hot_patch_up(HotPatchUp::HotPatchRefused {
                    txn,
                    slot: bind.slot,
                    reason: HotPatchRefuse::SlotNotDeclared,
                });
            };
            let previous = with alloc = self.alloc { seen.get_mut().0.insert(local.0, ()) };
            if previous.is_some() {
                return self.emit_hot_patch_up(HotPatchUp::HotPatchRefused {
                    txn,
                    slot: bind.slot,
                    reason: HotPatchRefuse::DuplicateSlot,
                });
            }
            let Some(expected) = self.sig_hash(local) else {
                return self.emit_hot_patch_up(HotPatchUp::HotPatchRefused {
                    txn,
                    slot: bind.slot,
                    reason: HotPatchRefuse::SigMismatch { expected: FnSigHash::ZERO, got: bind.sig_hash },
                });
            };
            if expected != bind.sig_hash {
                return self.emit_hot_patch_up(HotPatchUp::HotPatchRefused {
                    txn,
                    slot: bind.slot,
                    reason: HotPatchRefuse::SigMismatch { expected, got: bind.sig_hash },
                });
            }
            // Patches replace live bodies. Publishing over a lazy slot would
            // leave FirstCall unaware of the edit: a pending (or subsequent)
            // first-call answer could silently restore the original code.
            let old_body = (local.0 < self.observe.len())
                .then(|| self.observe.body(Slot(local.0)))
                .flatten()
                .filter(|&addr| addr != 0);
            let Some(old_body) = old_body else {
                return self.emit_hot_patch_up(HotPatchUp::HotPatchRefused {
                    txn,
                    slot: bind.slot,
                    reason: HotPatchRefuse::InvalidBatch,
                });
            };
            // Verify record bytes exist and decode cleanly before reserving or modifying anything.
            let mut scratch = guard(cap::Vec::new(), self.alloc);
            let raw = match self.tier_up_records.get(bind.record) {
                Some(bytes) => bytes,
                None => match self.received.bytes_of(bind.record, source, &mut scratch) {
                    Ok(bytes) => bytes,
                    Err(_) => {
                        return self.emit_hot_patch_up(HotPatchUp::HotPatchRefused {
                            txn,
                            slot: bind.slot,
                            reason: HotPatchRefuse::RecordUnavailable,
                        });
                    }
                },
            };
            let Ok(view) = read_executable_record(raw, memory.execution_arch()) else {
                return self.emit_hot_patch_up(HotPatchUp::HotPatchRefused {
                    txn,
                    slot: bind.slot,
                    reason: HotPatchRefuse::RecordInvalid,
                });
            };
            let invalid = match view.unwind() {
                Err(_) => true,
                #[cfg(all(windows, target_arch = "aarch64"))]
                Ok(unwind) if memory.arm64_table_location().is_some() => {
                    view.is_x86_64() || (unwind.lands() && (!self.rust_arm64_seh || self.personality == Some(local)))
                }
                Ok(_) => false,
            };
            if invalid {
                return self.emit_hot_patch_up(HotPatchUp::HotPatchRefused {
                    txn,
                    slot: bind.slot,
                    reason: HotPatchRefuse::RecordInvalid,
                });
            }
            with alloc = self.alloc { resolved.get_mut().0.push((local, bind, old_body)); }
        }

        // Phase 2: Place every new body into fresh code pages (`Copy -> Flush -> Register`),
        // without changing any live slot word yet.
        let mut placed = guard(with alloc = self.alloc { cap::Vec::with_capacity(resolved.get().0.len()) }, self.alloc);
        let personality = self.personality_at(&*memory);
        for &(local, bind, old_body) in resolved.get().0.iter() {
            let mut scratch = guard(cap::Vec::new(), self.alloc);
            let raw = match self.tier_up_records.get(bind.record) {
                Some(bytes) => bytes,
                None => match self.received.bytes_of(bind.record, source, &mut scratch) {
                    Ok(bytes) => bytes,
                    Err(_) => {
                        return self.emit_hot_patch_up(HotPatchUp::HotPatchRefused {
                            txn,
                            slot: bind.slot,
                            reason: HotPatchRefuse::RecordUnavailable,
                        });
                    }
                },
            };
            let Ok(view) = read_executable_record(raw, memory.execution_arch()) else {
                return self.emit_hot_patch_up(HotPatchUp::HotPatchRefused {
                    txn,
                    slot: bind.slot,
                    reason: HotPatchRefuse::RecordInvalid,
                });
            };
            let Ok(unwind) = view.unwind() else {
                return self.emit_hot_patch_up(HotPatchUp::HotPatchRefused {
                    txn,
                    slot: bind.slot,
                    reason: HotPatchRefuse::RecordInvalid,
                });
            };
            let code_at = match memory.reserve(view.code().len(), 1 << view.code_align()) {
                Ok(at) => at,
                Err(RunModeError::AreaFull { .. }) => {
                    return self.emit_hot_patch_up(HotPatchUp::HotPatchRefused {
                        txn,
                        slot: bind.slot,
                        reason: HotPatchRefuse::AreaFull,
                    });
                }
                Err(why) => return Err(why),
            };
            let relro_at = match memory.reserve(view.relro().len(), 1 << view.relro_align()) {
                Ok(at) => at,
                Err(RunModeError::AreaFull { .. }) => {
                    return self.emit_hot_patch_up(HotPatchUp::HotPatchRefused {
                        txn,
                        slot: bind.slot,
                        reason: HotPatchRefuse::AreaFull,
                    });
                }
                Err(why) => return Err(why),
            };
            let mut code = guard(with alloc = self.alloc { cap::Vec::from_elem(0, view.code().len()) }, self.alloc);
            let mut code = code.get_mut().0.as_mut_slice();
            let mut relro = guard(with alloc = self.alloc { cap::Vec::from_elem(0, view.relro().len()) }, self.alloc);
            let mut relro = relro.get_mut().0.as_mut_slice();
            let symbol = self.slots.symbol(local)?;
            {
                let mut binder = Binder {
                    slots: &mut self.slots,
                    statics: &self.statics,
                    thread_locals: &mut self.thread_locals,
                    memory: &mut *memory,
                    names: Names::Code(view),
                    record: bind.record,
                    refused: None,
                };
                let ok = place_resolved(
                    &view,
                    symbol,
                    At { code: code_at, relro: relro_at },
                    &mut binder,
                    &mut code,
                    &mut relro,
                    &[],
                );
                if binder.refused.is_some() || ok.is_err() {
                    return self.emit_hot_patch_up(HotPatchUp::HotPatchRefused {
                        txn,
                        slot: bind.slot,
                        reason: HotPatchRefuse::RecordInvalid,
                    });
                }
            }
            let mut entry_bytes = guard(cap::Vec::new(), self.alloc);
            let entry = match unwind.frame() {
                None => None,
                Some(_) => {
                    if eh::entry(&unwind, Placed { entry_at: 0, code_at, personality }, &mut (&mut entry_bytes.get_mut().0, self.alloc)).is_err() {
                        return self.emit_hot_patch_up(HotPatchUp::HotPatchRefused {
                            txn,
                            slot: bind.slot,
                            reason: HotPatchRefuse::RecordInvalid,
                        });
                    }
                    let entry_at = match memory.reserve(entry_bytes.as_slice().len(), 8) {
                        Ok(at) => at,
                        Err(RunModeError::AreaFull { .. }) => {
                            return self.emit_hot_patch_up(HotPatchUp::HotPatchRefused {
                                txn,
                                slot: bind.slot,
                                reason: HotPatchRefuse::AreaFull,
                            });
                        }
                        Err(why) => return Err(why),
                    };
                    let Ok(parts) = eh::entry(&unwind, Placed { entry_at, code_at, personality }, &mut (&mut entry_bytes.get_mut().0, self.alloc)) else {
                        return self.emit_hot_patch_up(HotPatchUp::HotPatchRefused {
                            txn,
                            slot: bind.slot,
                            reason: HotPatchRefuse::RecordInvalid,
                        });
                    };
                    Some((entry_at, parts))
                }
            };
            let placing = Placing {
                slot: local,
                code_at,
                code: &code,
                relro_at,
                relro: &relro,
                entry: entry.map(|(at, parts)| (at, entry_bytes.as_slice(), parts)),
            };
            // Exact `code_unwind` ordering: Copy -> Flush -> Register before ANY slot store.
            let _ = plant;
            memory.carry(Step::Copy, &placing)?;
            memory.carry(Step::Flush, &placing)?;
            memory.carry(Step::Register, &placing)?;

            with alloc = self.alloc { placed.get_mut().0.push(PlacedPatch {
                local,
                wire: bind.slot,
                symbol,
                record: bind.record,
                sig_hash: bind.sig_hash,
                old_body,
                new_body: code_at,
                code_len: wide(code.len()),
                relro_at,
                relro_len: wide(relro.len()),
            }); }
        }

        // Phase 3: Atomic slot-word commit!
        // Every multi-slot `together` transaction installs a
        // transactional commit gate (`flag = 0 -> point slots to gate -> store 1 -> direct slots`)
        // so all patched functions switch together in one atomic `SeqCst` store.
        let placed = placed.get().0.as_slice();
        let mut gate_to_retire = None;
        if let (true, [first, _, ..]) = (together, placed) {
            let mut pairs = guard(with alloc = self.alloc { cap::Vec::with_capacity(placed.len()) }, self.alloc);
            for p in placed.iter() {
                with alloc = self.alloc { pairs.get_mut().0.push((p.old_body, p.new_body)); }
            }
            let mut gate_entries = guard(with alloc = self.alloc { cap::Vec::with_capacity(placed.len()) }, self.alloc);
            let gate = with alloc = self.alloc { memory.install_gate(pairs.get().0.as_slice(), &mut gate_entries.get_mut().0) };
            let gate_at = match gate {
                Ok(at) => at,
                Err(RunModeError::AreaFull { .. }) => {
                    return self.emit_hot_patch_up(HotPatchUp::HotPatchRefused {
                        txn,
                        slot: first.wire,
                        reason: HotPatchRefuse::AreaFull,
                    });
                }
                Err(why) => return Err(why),
            };
            let mut obs_writes = guard(cap::Vec::new(), self.alloc);
            for (p, &entry_addr) in placed.iter().zip(gate_entries.as_slice().iter()) {
                self.observe.route_via_gate(Slot(p.local.0), entry_addr, &mut obs_writes);
            }
            apply_observe_writes(memory, obs_writes.as_slice())?;
            gate_to_retire = Some((gate_at, first.local));
        }

        // Plan all replacements in the overlay first. This removes patched callers from
        // the inliner set without exposing a new body or bypassing an uncommitted gate.
        let mut replacements = guard(cap::Vec::new(), self.alloc);
        for p in placed {
            self.observe.publish(Slot(p.local.0), p.new_body, &mut replacements);
        }
        // A new call after commit must never enter an old optimized caller. Retreat
        // surviving inliners while their fast calls still resolve to the old callees.
        let mut retreated_total = 0u32;
        let mut retreats = guard(cap::Vec::new(), self.alloc);
        for p in placed {
            retreated_total = retreated_total.saturating_add(
                self.observe.invalidate_inliners(Slot(p.local.0), &mut retreats),
            );
        }
        apply_observe_writes(memory, retreats.as_slice())?;
        if let Some((gate_at, _)) = gate_to_retire {
            memory.commit_gate(gate_at)?;
        }
        apply_observe_writes(memory, replacements.as_slice())?;
        self.hot_generation = self.hot_generation.saturating_add(1);
        let generation = self.hot_generation;
        // A caller can emit both a body write and a slot write. Reset it once,
        // using the local index for tier state and the wire index for the ring.
        for &write in retreats.as_slice().iter() {
            let caller = match write {
                ObserveWrite::Body { slot, .. } | ObserveWrite::Slot { slot, .. } => SlotId(slot.0),
            };
            if self.tier_up.state(caller) == TierState::Opt {
                self.tier_up.reset_cold(caller);
                if let Some(wire) = self.slots.wire(caller) {
                    self.record_cleared_promote_slot(wire);
                }
            }
        }
        for p in placed.iter() {
            self.set_sig_hash(p.local, p.sig_hash)?;
            self.set_fast_body(p.local, FastBody::Patched)?;
            self.tier_up.reset_cold(p.local);
            self.record_cleared_promote_slot(p.wire);
            self.retired_code.push(generation, p.local, p.old_body);
            memory.note(fault_report::Row::new(
                fault_report::Kind::Code,
                p.new_body,
                p.code_len,
                p.symbol,
                p.record,
            ));
            if p.relro_len > 0 {
                memory.note(fault_report::Row::new(
                    fault_report::Kind::Relro,
                    p.relro_at,
                    p.relro_len,
                    p.symbol,
                    p.record,
                ));
            }
        }
        if let Some((gate_at, owner)) = gate_to_retire {
            self.retired_code.push(generation, owner, gate_at);
        }

        let patched_count = u32::try_from(placed.len()).unwrap_or(u32::MAX);
        self.emit_hot_patch_up(HotPatchUp::HotPatchAck {
            txn,
            generation,
            patched: patched_count,
            retreated: retreated_total,
        })
    }

    /// Carries [`Act::UpdateBlob`]: atomically swaps the live comptime/shader blob under
    /// `asset_id` and emits [`HotPatchUp::BlobUpdated`].
    pub fn apply_update_blob(&mut self, memory: &mut impl Memory) -> Result<(), RunModeError> {
        let Some((asset_id, bytes)) = self.pending_blobs.get_mut().0.pop_front() else {
            return Ok(());
        };
        let generation = memory.publish_hot_blob(asset_id, bytes.get().0.as_slice())?;
        self.emit_hot_patch_up(HotPatchUp::BlobUpdated { asset_id, generation })
    }
}

pub(crate) const fn native_arch() -> blaze_tier::Arch {
    if cfg!(target_arch = "x86_64") { blaze_tier::Arch::X86_64 } else { blaze_tier::Arch::Arm64 }
}

fn read_executable_record(bytes: &[u8], arch: Option<blaze_tier::Arch>) -> Result<RecordView<'_>, FormError> {
    let view = blaze_tier::record::read(bytes)?;
    validate_executable_record(&view, arch)?;
    Ok(view)
}

/// A valid container may have no instructions. Never publish an entry pointing
/// into the next reservation. Only the entry needs a full instruction on Arm,
/// since inline data can leave the end of the code section unaligned.
pub(crate) fn validate_executable_record(view: &RecordView<'_>, arch: Option<blaze_tier::Arch>) -> Result<(), FormError> {
    // Even a leaf with no relocations must match the executing machine.
    let actual = if view.is_x86_64() { blaze_tier::Arch::X86_64 } else { blaze_tier::Arch::Arm64 };
    if let Some(expected) = arch {
        if actual != expected {
            let section = match expected {
                blaze_tier::Arch::Arm64 => "architecture flag for AArch64 execution",
                blaze_tier::Arch::X86_64 => "architecture flag for x86-64 execution",
                blaze_tier::Arch::Nvptx64 | blaze_tier::Arch::Amdgpu => "architecture flag for GPU execution",
            };
            return Err(FormError::Tag { section, row: 0, byte: u8::from(view.is_x86_64()) });
        }
    }
    let need = if view.is_x86_64() { 1 } else { 4 };
    let have = wide(view.code().len());
    if have < need {
        return Err(FormError::Length { need, have });
    }
    Ok(())
}

/// Only published records need process-lifetime storage for signal handlers.
fn pin_osr_fast_record<A: core::alloc::Allocator + 'static>(
    registry: &crate::poll::OsrRegistry,
    code_at: u64,
    code_len: u64,
    bytes: &[u8],
    alloc: A,
) -> bool {
    if code_len == 0 || bytes.is_empty() || registry.record_count() >= crate::poll::MAX_OSR_RECORDS {
        return false;
    }
    let storage = blaze_own::Erased::new(alloc);
    let alloc = storage.handle();
    let pinned = guard(with alloc = alloc { cap::Vec::from_slice(bytes) }, alloc);
    // SAFETY: the initialized bytes and their 'static allocator stay pinned forever on
    // publication. A failed registration retains no reference, so only then can we free them.
    let record: &'static [u8] = unsafe { core::slice::from_raw_parts(pinned.as_slice().as_ptr(), bytes.len()) };
    if registry.register_fast_record(code_at, code_len, record) {
        let (bytes, _) = pinned.dismiss();
        let _ = bytes.into_raw_parts();
        let _provider = core::mem::ManuallyDrop::new(storage);
        return true;
    }
    false
}

/// The run's words as blaze-code's placement and a datum's fill ask for them. A refusal is kept
/// whole in `refused` (the trait's error type is the image's); the caller returns it.
struct Binder<'s, 'a, M: Memory> {
    slots: &'s mut Numbering<'a>,
    /// The statics placed (or given their room in this batch), indexed by symbol.
    statics: &'s HashIndexMap<'a, StaticAt>,
    /// The run's thread-local indexes: a load of a thread-local's index numbers it.
    thread_locals: &'s mut thread_locals::ThreadLocals<'a>,
    memory: &'s mut M,
    /// The record whose C names' texts this placement reads: a code record's, or a datum's.
    names: Names<'s>,
    record: RecordId,
    refused: Option<RunModeError>,
}

/// Where a placement finds a C name's text: the record being placed keeps it.
#[derive(Clone, Copy)]
enum Names<'s> {
    Code(RecordView<'s>),
    Datum(DatumView<'s>),
}

impl<'s> Names<'s> {
    fn name(self, symbol: CodeSymbol) -> Option<&'s str> {
        match self {
            Names::Code(view) => view.name(symbol),
            Names::Datum(view) => view.name(symbol),
        }
    }
}

/// What a C name target is bound to: THE BINDER SEAM's three answers (run_mode/bind.rs), one
/// for every space that asks (a call, a load of its word, a datum's word).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Bound {
    /// A C name the program defines as a function, through the slot the parent declared.
    Slot(SlotId),
    /// A C name the program defines as data, the static the parent told.
    Static(StaticAt),
    /// A C name bound by the run's strategy ([`Bind`]): its word and the address in it.
    Outside(Outside),
}

impl<M: Memory> Binder<'_, '_, M> {
    fn function_word(&self, slot: SlotId, call: bool) -> u64 {
        // An AArch64 GOT site uses plain LDR. Load the immutable thunk address
        // so its LDAR acquires every live replacement of the mutable target.
        if call && self.memory.execution_arch() != Some(blaze_tier::Arch::Arm64) {
            self.memory.word(slot)
        } else {
            self.memory.address_word(slot)
        }
    }

    fn func(&mut self, symbol: CodeSymbol) -> Result<SlotId, RunModeError> {
        let (slot, new) = self.slots.number(symbol)?;
        if new {
            self.memory.stub(slot)?;
        }
        Ok(slot)
    }

    /// THE BINDER SEAM (run_mode/bind.rs): C name target `symbol` of the record being placed,
    /// checked against its name before looking up a declared slot, a told static or a
    /// binding through the memory's strategy.
    fn outside(&mut self, symbol: CodeSymbol, weak: bool) -> Result<Bound, RunModeError> {
        let Some(name) = self.names.name(symbol) else {
            return Err(RunModeError::Outside { record: self.record, symbol, name: CName::NONE, why: "the record keeps no name for it" });
        };
        if CodeSymbol::of_name(name) != symbol {
            return Err(RunModeError::Outside {
                record: self.record,
                symbol,
                name: CName::new(name),
                why: "the outside symbol does not match its C name",
            });
        }
        if let Some(slot) = self.slots.declared(symbol) {
            return Ok(Bound::Slot(slot));
        }
        if let Some(&at) = self.statics.get(&symbol.0) {
            return Ok(Bound::Static(at));
        }
        let bound = self.memory.outside(self.record, symbol, name, weak)?;
        self.slots.bound_outside.insert(symbol.0, ());
        Ok(Bound::Outside(bound))
    }

    /// The word a C name target's site loads: for a call the word holding the code to run, for
    /// a load the word holding its address.
    fn outside_word(&mut self, symbol: CodeSymbol, call: bool, weak: bool) -> Result<u64, RunModeError> {
        match self.outside(symbol, weak)? {
            Bound::Slot(slot) => Ok(self.function_word(slot, call)),
            Bound::Static(at) if !call => Ok(self.memory.static_word(at.index)),
            // A call of data the program defines: no code is there.
            Bound::Static(_) => Err(RunModeError::Target {
                record: self.record,
                space: if weak { Space::WeakOutside } else { Space::Outside },
                symbol,
            }),
            Bound::Outside(it) => Ok(it.word),
        }
    }

    /// A C name target's address, as a datum's word holds it.
    fn outside_value(&mut self, symbol: CodeSymbol, weak: bool) -> Result<u64, RunModeError> {
        Ok(match self.outside(symbol, weak)? {
            Bound::Slot(slot) => self.memory.thunk(slot),
            Bound::Static(at) => at.at,
            Bound::Outside(it) => it.value,
        })
    }

    /// Static `symbol`, which the parent sent before the record naming it.
    fn static_at(&self, symbol: CodeSymbol) -> Result<StaticAt, RunModeError> {
        match self.statics.get(&symbol.0) {
            Some(&at) => Ok(at),
            None => Err(RunModeError::StaticNotTold { record: self.record, symbol }),
        }
    }

    /// Keeps `why` and gives the image's error naming the target.
    fn refuse(&mut self, target: Target, why: RunModeError) -> ImageError {
        if self.refused.is_none() {
            self.refused = Some(why);
        }
        ImageError::Unbound { target }
    }
}

impl<M: Memory> Words for Binder<'_, '_, M> {
    fn word(&mut self, target: Target, call: bool) -> Result<u64, ImageError> {
        let found = match target.space {
            Space::Func => self.func(target.symbol).map(|slot| self.function_word(slot, call)),
            Space::Outside | Space::WeakOutside => self.outside_word(target.symbol, call, target.space == Space::WeakOutside),
            // A load of the static's address reads its word; nothing calls a static. A vtable is
            // a datum the parent sent as a static's (code_records.rs `VtableDatum`), bound alike.
            Space::Static | Space::Vtable if !call => self.static_at(target.symbol).map(|it| self.memory.static_word(it.index)),
            // A load of a thread-local's index reads a word holding it (run_mode/thread_locals.rs).
            Space::Tls if !call => {
                let template = self.static_at(target.symbol);
                thread_locals::made(self.thread_locals, self.record, target.symbol)
                    .and_then(|made| made.index_word(target.symbol, template, &mut *self.memory))
            }
            Space::Static | Space::Vtable | Space::Tls => {
                Err(RunModeError::Target { record: self.record, space: target.space, symbol: target.symbol })
            }
        };
        found.map_err(|why| self.refuse(target, why))
    }

    fn value(&mut self, target: Target) -> Result<u64, ImageError> {
        let found = match target.space {
            Space::Func => self.func(target.symbol).map(|slot| self.memory.thunk(slot)),
            Space::Outside | Space::WeakOutside => self.outside_value(target.symbol, target.space == Space::WeakOutside),
            // A vtable's first word (a supertrait's table, in a vtable's datum) is its datum's.
            Space::Static | Space::Vtable => self.static_at(target.symbol).map(|it| it.at),
            Space::Tls => {
                Err(RunModeError::Target { record: self.record, space: target.space, symbol: target.symbol })
            }
        };
        found.map_err(|why| self.refuse(target, why))
    }
}

/// Applies `ObserveWrite` operations in the exact order emitted by `Observe`: body words
/// before any slot word pointing at a stub.
fn apply_observe_writes(memory: &mut impl Memory, writes: &[ObserveWrite]) -> Result<(), RunModeError> {
    for &write in writes {
        match write {
            ObserveWrite::Body { slot, body } => memory.store_body_word(SlotId(slot.0), body)?,
            ObserveWrite::Slot { slot, to } => match to {
                Slotword::Body(addr) | Slotword::Stub { at: addr, .. } => {
                    memory.store_slot_word(SlotId(slot.0), addr)?
                }
                Slotword::Lazy => {}
            },
        }
    }
    Ok(())
}

/// code_unwind's four steps over a [`Memory`]: the first failure is kept and every later step
/// is skipped (a word is never stored over code that was not copied).
struct Publication<'m, 'p, M: Memory> {
    memory: &'m mut M,
    placing: &'m Placing<'p>,
    obs_writes: &'m [ObserveWrite],
    plain_store: bool,
    failed: Option<RunModeError>,
}

impl<M: Memory> code_unwind::Effects for Publication<'_, '_, M> {
    fn step(&mut self, step: Step) {
        if self.failed.is_some() {
            return;
        }
        let res = match step {
            Step::Store if !self.plain_store => apply_observe_writes(self.memory, self.obs_writes),
            Step::Store => {
                // Keep every body word updated before the plain slot-word store.
                for &w in self.obs_writes {
                    if let ObserveWrite::Body { slot, body } = w {
                        if let Err(why) = self.memory.store_body_word(SlotId(slot.0), body) {
                            self.failed = Some(why);
                            return;
                        }
                    }
                }
                self.memory.carry(Step::Store, self.placing)
            }
            Step::Copy | Step::Flush | Step::Register => self.memory.carry(step, self.placing),
        };
        if let Err(why) = res {
            self.failed = Some(why);
        }
    }
}

// ---------------------------------------------------------------------------------------------
// The driver: the process's memory, threads and socket.

/// How the entry is called (TO VERIFY BY A TEST: the hello-world rung's entry is one of these).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum EntryForm {
    /// `extern "C" fn()`: the status is 0 when it returns.
    Unit,
    /// C `main`: `extern "C" fn(c_int, *const *const c_char) -> c_int`.
    CMain,
    /// bstd's hosted entry, `extern "C" fn(*const HostTable) -> i32` (`bstd_hosted_start`,
    /// crates/blaze-std entry.rs; the table is bstd's `wire::HostTable`, which the launcher makes
    /// in this process over its own world: run.md, "Every program runs in the child").
    Hosted,
    /// A compile-time program's entry (D175, `comptime:<symbol>`): C `main`'s form,
    /// `extern "C" fn(c_int, *const *const c_char) -> c_int`, called with the arguments the
    /// compile-time host sent (blaze-comptime-sys `child::argv`), never the process's own; for a
    /// proc macro the symbol is `comptime:blaze_proc_macro_expand`'s. Its C names are bound
    /// through blaze-comptime-sys's table ([`Table`]) and the run RETURNS its status
    /// ([`End::Return`]): the launcher owns the process (G5).
    Comptime,
}

/// How [`run`] ends once the entry returns (G5).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum End {
    /// An ordinary program: the process ends through `exit` with the entry's status, on the
    /// entry's thread with the control thread alive, so the program's `atexit` functions (its
    /// code) can still reach code not yet placed.
    Exit,
    /// A test entry with an unwind marker (`BLAZE_LAUNCH_UNWOUND_FILE`): on normal return, ends
    /// through C `exit(status)` with the control thread alive so TLS destructors and `atexit`
    /// handlers (e.g. tokio runtime TLS) can still JIT-resolve unplaced destructors; on an
    /// uncaught guest panic unwind, stops the control thread and returns [`RunModeError::Unwound`]
    /// so the launcher records the unwind marker and ends with `_exit(101)`.
    ExitOrReturnUnwound,
    /// A compile-time program: the control thread is stopped and joined and [`run`] returns the
    /// status to its caller, which owns the process (blaze-launcher's `comptime:` branch, which
    /// ends it through the compile-time transport's `end`). The program's `atexit` functions
    /// do not run here: a compile-time program's `exit` is the layer's, which never returns.
    Return,
}

/// A compile-time entry's `argc` and `argv`: the arguments the compile-time host sent. Made
/// only by [`ComptimeArgs::new`], whose contract is the words' life.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ComptimeArgs {
    argc: core::ffi::c_int,
    argv: *const *const core::ffi::c_char,
}

impl ComptimeArgs {
    /// # Safety
    /// `argc` is nonnegative. `argv` points to an aligned array of `argc` pointers to
    /// NUL-terminated strings followed by a null pointer. The array and strings must
    /// remain readable across threads and unchanged for the life of the process.
    // SAFETY: The caller supplies the layer's stable words. Private fields keep the
    // count paired with that array when copied into a compile-time entry.
    pub unsafe fn new(argc: core::ffi::c_int, argv: *const *const core::ffi::c_char) -> ComptimeArgs {
        ComptimeArgs { argc, argv }
    }
}

/// What the program starts at.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Start {
    pub entry: CodeSymbol,
    pub form: EntryForm,
}

/// The address of bstd's host table (`bstd::wire::HostTable`) a hosted entry is called with.
/// Made only by [`HostTableAt::new`], whose contract is the table's life.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct HostTableAt(core::ptr::NonNull<core::ffi::c_void>);

impl HostTableAt {
    /// # Safety
    /// `table` is a `bstd::wire::HostTable` made by a `bstd::hosting::Hosting` of this process,
    /// and both live, unmoved, until [`run`] returns or the process ends: the program calls the
    /// table's entries, which read the `Hosting` behind its `host` pointer, at any time it runs.
    /// The table must stay immutable and its callbacks and backing state must permit use
    /// on the scoped entry thread. Synchronize any shared access to the exchange buffer.
    // SAFETY: The caller guarantees the erased pointer's type, lifetime and thread
    // access. The private field preserves that contract through entry dispatch.
    pub unsafe fn new(table: core::ptr::NonNull<core::ffi::c_void>) -> HostTableAt {
        HostTableAt(table)
    }
}

/// What the entry is handed, by its form: [`EntryForm`] with a hosted entry's table. The launcher
/// makes it from [`Start::form`] (one `match`, so a form never meets another's arguments).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Handed {
    /// [`EntryForm::Unit`]: nothing.
    Unit,
    /// [`EntryForm::CMain`]: the process's `argc` and `argv`, made in [`run`].
    CMain,
    /// [`EntryForm::Hosted`]: the host's table.
    Hosted(HostTableAt),
    /// [`EntryForm::Comptime`]: the compile-time host's arguments.
    Comptime(ComptimeArgs),
}

/// Why `BLAZE_LAUNCH_ENTRY`'s text names no entry.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct EntryRefused {
    pub why: &'static str,
}

impl fmt::Display for EntryRefused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "BLAZE_LAUNCH_ENTRY is `<form>:<64 hex digits of the entry's symbol>` with the form `unit`, `c-main`, `hosted` or `comptime`: {}",
            self.why
        )
    }
}

impl Start {
    /// Reads the parent's `BLAZE_LAUNCH_ENTRY`: `unit:<symbol>`, `c-main:<symbol>`,
    /// `hosted:<symbol>` (bstd's hosted entry, `bstd_hosted_start`) or `comptime:<symbol>` (a
    /// compile-time program, D175), the symbol in 64 lowercase or uppercase hex digits. Any
    /// other form is refused by name.
    pub fn parse(text: &[u8]) -> Result<Start, EntryRefused> {
        let (form, hex) = match text {
            [b'u', b'n', b'i', b't', b':', hex @ ..] => (EntryForm::Unit, hex),
            [b'c', b'-', b'm', b'a', b'i', b'n', b':', hex @ ..] => (EntryForm::CMain, hex),
            [b'h', b'o', b's', b't', b'e', b'd', b':', hex @ ..] => (EntryForm::Hosted, hex),
            [b'c', b'o', b'm', b'p', b't', b'i', b'm', b'e', b':', hex @ ..] => (EntryForm::Comptime, hex),
            _ => return Err(EntryRefused { why: "the form is none of `unit`, `c-main`, `hosted` and `comptime`" }),
        };
        if hex.len() != 64 {
            return Err(EntryRefused { why: "the symbol is not 64 hex digits" });
        }
        let Ok(symbol) = blaze_hex::decode_array::<32>(hex) else {
            return Err(EntryRefused { why: "the symbol holds a character that is no hex digit" });
        };
        Ok(Start { entry: CodeSymbol(symbol), form })
    }
}

/// The store's records as files named by their id's 64 hex digits. Verify a private copy
/// so later writes or truncation cannot change the checked bytes. Each call to
/// [`RecordSource::bytes`] retains its copy for the process lifetime.
pub struct Folder<'p> {
    #[cfg(target_os = "linux")]
    image: Option<&'p crate::bzex::SealedImage>,
    path: &'p [u8],
}

impl<'p> Folder<'p> {
    /// `path` is the folder, without a trailing `/`.
    pub fn new(path: &'p [u8]) -> Folder<'p> {
        Folder {
            path,
            #[cfg(target_os = "linux")]
            image: None,
        }
    }

    /// Pin an image once for repeated launches from this store.
    #[cfg(target_os = "linux")]
    pub fn with_sealed_image(mut self, image: &'p crate::bzex::SealedImage) -> Self {
        self.image = Some(image);
        self
    }
}

/// The native library's file is `dlopen`ed in place from the same folder (native_lib.rs).
impl RecordFiles for Folder<'_> {
    fn folder(&self) -> &[u8] {
        self.path
    }
}

use crate::PROCESS_ALLOC;

impl RecordSource for Folder<'_> {
    #[cfg(target_os = "linux")]
    fn sealed_image(&self) -> Option<&crate::bzex::SealedImage> {
        self.image
    }

    fn bytes(&self, id: RecordId) -> Result<&[u8], RunModeError> {
        let alloc = PROCESS_ALLOC.handle();
        let mut bytes = guard(cap::Vec::new(), alloc);
        with alloc = alloc { self.read_into(id, &mut bytes.get_mut().0)?; }
        let (bytes, _) = bytes.dismiss();
        let (ptr, len, _) = bytes.into_raw_parts();
        // SAFETY: read_into initialized and verified the entire slice. The process
        // allocator and the leaked block outlive every borrower, with no writers.
        Ok(unsafe { core::slice::from_raw_parts(ptr.as_ptr(), len) })
    }

    fn read_into<'a>(&'a self, id: RecordId, scratch: &'a mut cap::Vec<u8>) -> Result<&'a [u8], RunModeError> using alloc: Alloc<'_> {
        let mut path = [0u8; PATH_MOST];
        let len = crate::native_lib::record_path(self.path, id, &mut path)?;
        let missing = |errno| RunModeError::Missing { record: id, errno };
        #[cfg(unix)]
        let invalid = i32::from(blaze_sys::Errno::Inval.raw());
        #[cfg(target_os = "windows")]
        let invalid = 87;
        #[cfg(unix)]
        let (fd, size, no_mem) = {
            use blaze_sys::posix::{io, proc};
            use blaze_sys::{Errno, Path};

            let bytes = path.get(..=len).ok_or_else(|| missing(invalid))?;
            let cpath = core::ffi::CStr::from_bytes_with_nul(bytes).map_err(|_| missing(invalid))?;
            let fd = io::open(Path::new(cpath), io::OpenFlags::READ | io::OpenFlags::CLOSE_ON_EXEC, 0)
                .map_err(|err| missing(i32::from(err.raw())))?;
            let stat = proc::stat_fd(fd.fd()).map_err(|err| missing(i32::from(err.raw())))?;
            let size = usize::try_from(stat.st_size).map_err(|_| missing(invalid))?;
            (fd, size, i32::from(Errno::NoMem.raw()))
        };
        #[cfg(target_os = "windows")]
        let io_error = |err: std::io::Error| missing(err.raw_os_error().unwrap_or(30));
        #[cfg(target_os = "windows")]
        let (mut file, size, no_mem) = {
            let bytes = path.get(..len).ok_or_else(|| missing(invalid))?;
            let path_str = core::str::from_utf8(bytes).map_err(|_| missing(invalid))?;
            let file = std::fs::File::open(path_str).map_err(io_error)?;
            let size = usize::try_from(file.metadata().map_err(io_error)?.len()).map_err(|_| missing(invalid))?;
            (file, size, 8)
        };
        if size == 0 || wide(size) > crate::drive::REACH {
            return Err(missing(invalid));
        }
        scratch.clear();
        scratch.try_reserve_exact(size).map_err(|_| missing(no_mem))?;
        scratch.try_resize(size, 0).map_err(|_| missing(no_mem))?;
        #[cfg(unix)]
        {
            let mut filled = 0usize;
            while filled < size {
                let tail = scratch.as_mut_slice().get_mut(filled..).ok_or_else(|| missing(invalid))?;
                match blaze_sys::posix::io::read(fd.fd(), tail) {
                    Ok(0) => return Err(missing(i32::from(blaze_sys::Errno::Io.raw()))),
                    Ok(n) => filled += n,
                    Err(blaze_sys::Errno::Intr) => continue,
                    Err(err) => return Err(missing(i32::from(err.raw()))),
                }
            }
        }
        #[cfg(target_os = "windows")]
        {
            use std::io::Read as _;
            file.read_exact(scratch.as_mut_slice()).map_err(io_error)?;
        }
        let got = blaze_blake3::hash(scratch.as_slice());
        if got != id.0 {
            return Err(RunModeError::Hash { record: id, got });
        }
        Ok(scratch.as_slice())
    }
}

/// The run's one mapping, by offset from its base: the slot words, the address words (each a
/// slot's thunk address), the C names' words, the stubs' head and stubs, the entry thunks, the
/// code area. One reservation within [`crate::drive::REACH`], so every site reaches every word.
struct Layout {
    words: usize,
    address_words: usize,
    outside: usize,
    /// One word a static, holding its address ([`MOST_STATICS`]).
    statics: usize,
    stubs: usize,
    thunks: usize,
    area: usize,
    /// The hot region: `hot..whole`, the top [`HOT_BYTES`] of the reservation.
    hot: usize,
    whole: usize,
}

/// The hot region holds promoted code and per-run veneers outside any boot image.
const HOT_BYTES: usize = 256 << 20;

/// Darwin's argument accessors take no context. Bind them to this mapping so even
/// nested guests and guest-created threads see the same private, writable cells.
#[cfg(target_os = "macos")]
struct DarwinArgs<B> {
    inner: B,
    getters: Option<u64>,
}

#[cfg(target_os = "macos")]
impl<B: Bind> Bind for DarwinArgs<B> {
    fn intercept(&mut self, name: &str) -> Option<u64> {
        match name {
            "_NSGetArgc" => self.getters,
            "_NSGetArgv" => self.getters?.checked_add(16),
            _ => self.inner.intercept(name),
        }
    }

    fn address(&mut self, name: &str, cname: &core::ffi::CStr) -> Result<u64, BindError> {
        if matches!(name, "_NSGetArgc" | "_NSGetArgv") {
            return self.intercept(name).ok_or(BindError::NotFound);
        }
        self.inner.address(name, cname)
    }
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
const ARG_GETTER_BYTES: usize = 32;

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
impl<B> DarwinArgs<B> {
    fn install(&mut self, mapping: &mut BatchedCode<'_>, offset: usize, cells: [usize; 2]) -> Result<(), RunModeError> {
        let mut code = [0u8; ARG_GETTER_BYTES];
        for (getter, cell) in code.chunks_exact_mut(16).zip(cells) {
            let (instructions, literal) = getter.split_at_mut(8);
            // ldr x0, .+8; ret
            instructions.copy_from_slice(&0xd65f_03c0_5800_0040u64.to_le_bytes());
            literal.copy_from_slice(&cell.to_le_bytes());
        }
        // intercept() can return this address immediately, even inside a
        // surrounding placement batch. Finish this executable write here.
        let mut batch = mapping.begin_patch_batch();
        batch.write_exec(offset, &code).map_err(RunModeError::Sys)?;
        let _ = batch.finish().map_err(RunModeError::Sys)?;
        self.getters = Some(wide(mapping.code.base() + offset));
        Ok(())
    }
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
impl<B: Bind> NativeMemory<'_, DarwinArgs<B>> {
    fn install_arg_getters(
        &mut self,
        argc: i32,
        argv: *const *const core::ffi::c_char,
    ) -> Result<(), RunModeError> {
        let cells = self.shared.install_guest_args(argc, argv);
        let base = self.reserve_hot(ARG_GETTER_BYTES, 8)?;
        let offset = self.offset(base)?;
        self.bind.install(&mut self.code, offset, cells)
    }
}

impl Layout {
    fn of(page: usize) -> Result<Layout, RunModeError> {
        let slots = index_of(MOST_SLOTS);
        let words = 0;
        let address_words = words + slots * 8;
        let outside = address_words + slots * 8;
        let statics = outside + index_of(MOST_OUTSIDE) * 8;
        let stubs = (statics + index_of(MOST_STATICS) * 8).next_multiple_of(16);
        let thunks = (stubs + crate::arch::STUB_HEAD + slots * crate::arch::STUB).next_multiple_of(16);
        if page == 0 {
            return Err(RunModeError::NotBuilt { what: "zero slot table page size" });
        }
        let area = (thunks + slots * crate::arch::THUNK).div_ceil(page).checked_mul(page)
            .ok_or(RunModeError::NotBuilt { what: "invalid or overflowing slot table alignment" })?;
        let whole = usize::try_from(crate::drive::REACH).map_err(|_| RunModeError::NotBuilt { what: "code reservation exceeds address space" })?;
        let hot = whole - HOT_BYTES;
        if area >= hot {
            return Err(RunModeError::NotBuilt { what: "a slot table larger than the run's reservation" });
        }
        Ok(Layout { words, address_words, outside, statics, stubs, thunks, area, hot, whole })
    }
}

/// Cache each binding with its word address so a lookup never has to dereference
/// an address in the guest mapping.
struct OutsideSymbolTable<'a> {
    by_symbol: HashIndexMap<'a, Outside>,
}

impl<'a> OutsideSymbolTable<'a> {
    fn new_in(alloc: Alloc<'a>) -> Self {
        Self { by_symbol: HashIndexMap::new_in(alloc) }
    }

    fn get(&self, symbol: CodeSymbol) -> Option<Outside> {
        self.by_symbol.get(&symbol.0).copied()
    }

    fn contains(&self, symbol: CodeSymbol) -> bool {
        self.by_symbol.contains_key(&symbol.0)
    }

    fn next_index(&self) -> Result<u32, RunModeError> {
        let count = u32::try_from(self.by_symbol.len()).map_err(|_| RunModeError::OutsideFull)?;
        if count >= MOST_OUTSIDE {
            return Err(RunModeError::OutsideFull);
        }
        Ok(count)
    }

    fn insert(&mut self, symbol: CodeSymbol, bound: Outside) {
        self.by_symbol.insert(symbol.0, bound);
    }
}

/// Encapsulates [`crate::sys::Code`] so `NativeMemory` can ONLY perform executable writes through
/// [`crate::sys::CodePatchBatch`], eliminating per-helper `sys_icache_invalidate` calls by
/// construction (Rule 16, Rule 54).
///
/// While `batch_depth > 0`, executable writes stage into `pending_exec` and slot-word stores
/// stage into `pending_words` so no thread can ever observe an unflushed stub, thunk, or body;
/// `flush_staged()` flushes all coalesced spans in ONE `CodePatchBatch::finish()` and then
/// publishes all staged words atomically.
struct BatchedCode<'a> {
    code: crate::sys::Code,
    pending_exec: [(usize, usize); crate::sys::PATCH_BATCH_CAP],
    pending_exec_len: usize,
    pending_words: Guarded<'a, cap::Vec<(usize, u64)>>,
    batch_depth: u32,
}

impl<'a> BatchedCode<'a> {
    fn new(code: crate::sys::Code, alloc: Alloc<'a>) -> Self {
        Self {
            code,
            pending_exec: [(0, 0); crate::sys::PATCH_BATCH_CAP],
            pending_exec_len: 0,
            pending_words: guard(cap::Vec::new(), alloc),
            batch_depth: 0,
        }
    }

    fn begin_batch(&mut self) {
        self.batch_depth = self.batch_depth.saturating_add(1);
    }

    fn end_batch(&mut self) -> Result<usize, crate::sys::SysError> {
        self.batch_depth = self.batch_depth.saturating_sub(1);
        if self.batch_depth == 0 {
            self.flush_staged()
        } else {
            Ok(0)
        }
    }

    fn begin_patch_batch(&mut self) -> crate::sys::CodePatchBatch<'_> {
        self.code.begin_patch_batch()
    }

    fn stage_exec(&mut self, at: usize, bytes: &[u8]) -> Result<(), crate::sys::SysError> {
        if bytes.is_empty() {
            return Ok(());
        }
        self.code.copy_raw(at, bytes)?;
        let end = at + bytes.len();
        if let Some((ev_lo, ev_hi)) =
            crate::sys::coalesce_exec_span(&mut self.pending_exec, &mut self.pending_exec_len, at, end)
        {
            let mut batch = self.code.begin_patch_batch();
            batch.record_exec_range(ev_lo, ev_hi - ev_lo)?;
            let _ = batch.finish()?;
        }
        if self.batch_depth == 0 {
            let _ = self.flush_staged()?;
        }
        Ok(())
    }

    fn copy_data(&mut self, at: usize, bytes: &[u8]) -> Result<(), crate::sys::SysError> {
        self.code.copy_raw(at, bytes)
    }

    fn stage_word(&mut self, at: usize, word: u64) -> Result<(), crate::sys::SysError> {
        if self.batch_depth > 0 && self.pending_exec_len > 0 {
            let (words, alloc) = self.pending_words.get_mut();
            with alloc = *alloc { words.push((at, word)); }
            Ok(())
        } else {
            self.code.store(at, word)
        }
    }

    fn store_word(&mut self, at: usize, word: u64) -> Result<(), crate::sys::SysError> {
        self.code.store(at, word)
    }

    fn flush_staged(&mut self) -> Result<usize, crate::sys::SysError> {
        let mut flushes = 0usize;
        if self.pending_exec_len > 0 {
            let mut batch = self.code.begin_patch_batch();
            for &(lo, hi) in self.pending_exec.iter().take(self.pending_exec_len) {
                batch.record_exec_range(lo, hi - lo)?;
            }
            flushes = batch.finish()?;
            self.pending_exec_len = 0;
        }
        let words_len = self.pending_words.get().0.len();
        for &(at, word) in self.pending_words.get().0.iter() {
            self.code.store(at, word)?;
        }
        if words_len > 0 {
            self.pending_words.get_mut().0.clear();
        }
        Ok(flushes)
    }
}

struct CountStub {
    slot: SlotId,
    stub_at: u64,
    counter_at: usize,
    acked: bool,
}

/// At most one stub per non-counter kind per slot. Chain only siblings so
/// publishing N observed bodies never scans N unrelated stubs per body.
struct ObserveStubs<'a> {
    heads: Guarded<'a, cap::Vec<u32>>,
    rows: Guarded<'a, cap::Vec<(ObserveKind, u64, u32)>>,
}

impl<'a> ObserveStubs<'a> {
    fn new(alloc: Alloc<'a>) -> Self {
        Self { heads: guard(cap::Vec::new(), alloc), rows: guard(cap::Vec::new(), alloc) }
    }

    #[cfg(unix)]
    fn insert(&mut self, slot: SlotId, kind: ObserveKind, at: u64) -> Result<(), RunModeError> {
        let (heads, alloc) = self.heads.get_mut();
        if heads.len() <= slot.index() {
            with alloc = *alloc { heads.resize(slot.index() + 1, NONE); }
        }
        let head = heads.get_mut_at(slot.index()).ok_or(RunModeError::Undeclared { slot: Slot(slot.0) })?;
        let (rows, alloc) = self.rows.get_mut();
        let index = u32::try_from(rows.len()).map_err(|_| RunModeError::NotBuilt { what: "observe stub index overflow" })?;
        with alloc = *alloc { rows.push((kind, at, *head)); }
        *head = index;
        Ok(())
    }

    fn for_slot(&self, slot: SlotId) -> impl Iterator<Item = (ObserveKind, u64)> + '_ {
        let mut next = self.heads.get().0.get(slot.index()).copied().unwrap_or(NONE);
        core::iter::from_fn(move || {
            let &(kind, at, previous) = self.rows.get().0.get(index_of(next))?;
            next = previous;
            Some((kind, at))
        })
    }
}

/// The process's run memory: one `sys::Code` mapping laid out as [`Layout`] says, its C names
/// bound by strategy `B` (run_mode/bind.rs).
pub struct NativeMemory<'a, B: Bind> {
    /// Drop the run's writer before its code, including on partial publication or panic.
    /// In-process guests also retain the registry through the entry thread's TLS teardown.
    unwind: crate::unwind_reg::Writer<'static>,
    /// (immutable guest personality thunk, resident dispatcher thunk).
    #[cfg(all(windows, target_arch = "aarch64"))]
    arm64_handler: Option<(u64, u64)>,
    /// One registered body per SDK inline function, even across symbol aliases.
    #[cfg(all(windows, target_arch = "aarch64"))]
    arm64_ucrt: [u64; blaze_export::pe::ucrt::Shim::COUNT],
    /// How a C name the program does not define is bound: [`Dlsym`] or [`Table`].
    bind: B,
    code: BatchedCode<'a>,
    /// One bit per emitted thunk. Flush its pending batch before use.
    emitted_thunks: Guarded<'a, cap::Vec<u64>>,
    pending_gates: Guarded<'a, cap::Vec<u64>>,
    tls_writes: Option<thread_locals::TlsWrites>,
    #[cfg(target_os = "linux")]
    sealed_slots: usize,
    layout: Layout,
    base: u64,
    /// The next free byte of the area, from the mapping's base.
    next: usize,
    /// The next free byte of the hot region, from the mapping's base.
    hot_next: usize,
    /// O(1) open-addressed table of bound C names: each with its word's index.
    outside: OutsideSymbolTable<'a>,
    shared: std::sync::Arc<crate::table::Shared>,
    /// The writable data area ([`Memory::reserve_data`]): [`DATA_BYTES`] at `data_base`.
    data_base: u64,
    /// The next free byte of the data area, from its base.
    data_next: usize,
    /// Committed byte prefix of `data_base..data_base + DATA_BYTES` on Windows (reserved upfront
    /// with `MEM_RESERVE`, committed on demand via `VirtualAlloc(MEM_COMMIT, PAGE_READWRITE)`).
    #[cfg(windows)]
    data_committed: usize,
    /// Host page granularity for on-demand `VirtualAlloc(MEM_COMMIT)` in `data_base`.
    #[cfg(windows)]
    page_size: usize,
    /// The program's native library once loaded (`Act::Native`): from then on every C name not
    /// claimed by [`Bind::intercept`] is bound through its handle (`native_lib::bind`).
    natives: Option<crate::native_lib::DlNatives>,
    /// True under [`NativeStart::Lazy`] before `Act::Native` loads the guest `.so`: refuses
    /// pre-load binding of DSO-handle-dependent symbols (`__dso_handle`, `pthread_atfork`,
    /// `atexit`, `at_quick_exit`) so pre-load JIT code and post-load `.so` stubs can never
    /// observe two different `__dso_handle` values.
    lazy_native_pending: bool,
    /// Observe stubs branch to shared veneers within ±128 MiB on AArch64 and jump
    /// through absolute entry addresses on x86-64.
    #[cfg(unix)]
    hook_target: u64,
    #[cfg(unix)]
    span_target: u64,
    #[cfg(unix)]
    alloc_target: u64,
    /// Emitted non-Count observe stubs per `(slot, kind)` with their run-view address (each emitted
    /// once; its trailing `.quad body` is updated atomically by `store_body_word`).
    observe_stubs: ObserveStubs<'a>,
    /// Dense row for each slot, or NONE. Rows remain stable through exit.
    count_index: Guarded<'a, cap::Vec<u32>>,
    count_stubs: Guarded<'a, cap::Vec<CountStub>>,
    /// Call threshold used when allocating new `ObserveKind::Count` stubs.
    tier_up_threshold: u32,
}

/// The writable data area's length: address space only, each page backed by the kernel on its
/// first touch (an anonymous private mapping), so its size costs nothing until used.
const DATA_BYTES: usize = 1 << 30;

/// Maps the writable data area: read-write, zero, never executable, never unmapped (a static
/// lives as long as the process).
fn map_data() -> Result<u64, RunModeError> {
    #[cfg(unix)]
    {
        use blaze_sys::posix::io;
        // SAFETY: a fresh anonymous private mapping at an address the kernel picks: nothing else
        // is there, and no Rust object is aliased by it.
        unsafe {
            io::mmap(None, DATA_BYTES, io::Prot::READ | io::Prot::WRITE, io::MapFlags::PRIVATE | io::MapFlags::ANONYMOUS, None, 0)
        }
        .map(|at| wide(at.as_ptr().expose_provenance()))
        .map_err(|err| RunModeError::DataMap { errno: i32::from(err.raw()) })
    }
    #[cfg(target_os = "windows")]
    {
        use blaze_sys::windows::memory::{Allocation, Protect, virtual_alloc};
        // SAFETY: reserves fresh private address space chosen by Windows without committing
        // physical pages upfront; `NativeMemory::ensure_data_committed` commits pages on demand.
        unsafe {
            virtual_alloc(core::ptr::null_mut(), DATA_BYTES, Allocation::RESERVE, Protect::NoAccess)
        }
        .map(|at| wide(at.as_ptr().expose_provenance()))
        .map_err(|err| RunModeError::DataMap { errno: err.code().cast_signed() })
    }
}

impl<'a, B: Bind> NativeMemory<'a, B> {
    /// `queue` is the allocator of the control thread's queue (`table::Shared`), which crosses
    /// threads and lives for the process; `alloc` holds this thread's own tables.
    pub fn new(
        bind: B,
        alloc: Alloc<'a>,
        queue: blaze_own::SharedAlloc<'static>,
        unwind: crate::unwind_reg::Writer<'static>,
    ) -> Result<NativeMemory<'a, B>, RunModeError> {
        Self::new_with_image_mode(bind, alloc, queue, unwind, ImageLoadMode::ParentDriven)
    }

    fn new_with_image_mode(
        bind: B,
        alloc: Alloc<'a>,
        queue: blaze_own::SharedAlloc<'static>,
        unwind: crate::unwind_reg::Writer<'static>,
        image_mode: ImageLoadMode,
    ) -> Result<NativeMemory<'a, B>, RunModeError> {
        let page = crate::sys::page().map_err(RunModeError::Sys)?;
        let layout = Layout::of(page)?;
        // Reserve one dedicated data tail page inside the same virtual reservation for
        // `blaze_poll_page` so PC-relative `adrp` (±4 GiB) / `pc32` (±2 GiB) from every placed
        // instruction reaches it by construction regardless of ASLR or huge in-process arenas.
        #[cfg(not(all(windows, target_arch = "aarch64")))]
        let mut mapping = crate::drive::DeferredCode::unpublished(layout.whole, if cfg!(unix) { page } else { 0 })
            .map_err(RunModeError::Sys)?;
        // Shared::target may read any slot, including undeclared zero words.
        #[cfg(all(windows, target_arch = "aarch64"))]
        let mut mapping = crate::drive::DeferredCode::unpublished_run(layout.whole, layout.address_words)
            .map_err(RunModeError::Sys)?;
        let code = mapping.code();
        let base = code.base();
        let shared = crate::table::Shared::new(
            MOST_SLOTS,
            base + layout.words,
            base + layout.stubs,
            base + layout.thunks,
            base + layout.area..base + layout.whole,
            crate::stub_wait::Waiters::reserve(crate::stub_wait::MOST_WAITERS).map_err(RunModeError::Sys)?,
            queue,
        );
        #[cfg(unix)]
        let shared = match image_mode {
            ImageLoadMode::ParentDriven | ImageLoadMode::BundleAll => shared,
            ImageLoadMode::BundleHot => shared.for_bundle(queue),
        };
        let shared = std::sync::Arc::new(shared);
        let next = layout.area;
        let mut init_batch = code.begin_patch_batch();
        if image_mode == ImageLoadMode::ParentDriven {
            let context = wide(std::sync::Arc::as_ptr(&shared).expose_provenance());
            // SAFETY: the explicit signature coerces the resolver to a thin function pointer.
            let entry = unsafe { crate::fn_address::<unsafe extern "C" fn()>(crate::arch::resolver) };
            init_batch.write_exec(layout.stubs, &crate::arch::stub_head(context, entry)).map_err(RunModeError::Sys)?;
        }
        #[cfg(unix)]
        // SAFETY: each explicit signature coerces the hook to a thin function pointer.
        let (hook_target, span_target, alloc_target) = unsafe {
            (
                crate::fn_address::<unsafe extern "C" fn()>(crate::observe::hook_entry),
                crate::fn_address::<unsafe extern "C" fn()>(crate::observe::span_entry),
                crate::fn_address::<unsafe extern "C" fn()>(crate::observe::alloc_entry),
            )
        };
        #[cfg(all(unix, target_arch = "aarch64"))]
        let (hook_target, span_target, alloc_target, next) = {
            let hv_off = next;
            let sv_off = hv_off + crate::observe::VENEER;
            let av_off = sv_off + crate::observe::VENEER;
            init_batch.write_exec(hv_off, &crate::observe::veneer(hook_target)).map_err(RunModeError::Sys)?;
            init_batch.write_exec(sv_off, &crate::observe::veneer(span_target)).map_err(RunModeError::Sys)?;
            init_batch.write_exec(av_off, &crate::observe::veneer(alloc_target)).map_err(RunModeError::Sys)?;
            (wide(base + hv_off), wide(base + sv_off), wide(base + av_off), av_off + crate::observe::VENEER)
        };
        let _ = init_batch.finish().map_err(RunModeError::Sys)?;
        let hot_next = layout.hot;
        let at = |offset: usize| wide(base + offset);
        let regions = fault_report::Regions {
            edges: [
                at(layout.words),
                at(layout.address_words),
                at(layout.outside),
                at(layout.statics),
                at(layout.stubs),
                at(layout.thunks),
                at(layout.area),
                at(layout.hot),
                at(layout.whole),
            ],
        };
        // SAFETY: each control thread supplies its live mapping before the run's
        // entry stub is written. On Unix install serializes control threads and
        // keeps the original process-lifetime handler chain across runs.
        unsafe { fault_report::install(regions) }?;
        let data_base = map_data()?;
        // Guest code can outlive the control thread. Retain its stub context
        // only after the last fallible step, alongside the published mapping.
        if image_mode == ImageLoadMode::ParentDriven {
            let _stub_context = std::sync::Arc::into_raw(std::sync::Arc::clone(&shared));
        }
        let batched_code = BatchedCode::new(mapping.publish(), alloc);
        Ok(NativeMemory {
            bind,
            code: batched_code,
            emitted_thunks: guard(cap::Vec::new(), alloc),
            pending_gates: guard(cap::Vec::new(), alloc),
            tls_writes: None,
            #[cfg(target_os = "linux")]
            sealed_slots: 0,
            layout,
            base: wide(base),
            next,
            hot_next,
            outside: OutsideSymbolTable::new_in(alloc),
            shared,
            unwind,
            #[cfg(all(windows, target_arch = "aarch64"))]
            arm64_handler: None,
            #[cfg(all(windows, target_arch = "aarch64"))]
            arm64_ucrt: [0; blaze_export::pe::ucrt::Shim::COUNT],
            data_base,
            data_next: 0,
            #[cfg(windows)]
            data_committed: 0,
            #[cfg(windows)]
            page_size: page,
            natives: None,
            lazy_native_pending: false,
            #[cfg(unix)]
            hook_target,
            #[cfg(unix)]
            span_target,
            #[cfg(unix)]
            alloc_target,
            observe_stubs: ObserveStubs::new(alloc),
            count_index: guard(cap::Vec::new(), alloc),
            count_stubs: guard(cap::Vec::new(), alloc),
            tier_up_threshold: TIER_UP_CALL_THRESHOLD,
        })
    }

    /// Ensures `data_base..data_base + end` is backed by committed read-write pages.
    fn ensure_data_committed(&mut self, end: usize) -> Result<(), RunModeError> {
        #[cfg(not(windows))]
        {
            let _ = end;
            Ok(())
        }
        #[cfg(windows)]
        {
            if end <= self.data_committed {
                return Ok(());
            }
            if end > DATA_BYTES {
                return Err(RunModeError::DataFull {
                    want: wide(end - self.data_next),
                    left: wide(DATA_BYTES.saturating_sub(self.data_next)),
                });
            }
            // sys::page validated the page size before reserving this mapping.
            let commit_end = end.div_ceil(self.page_size).checked_mul(self.page_size)
                .ok_or(RunModeError::DataFull { want: wide(end), left: wide(DATA_BYTES.saturating_sub(self.data_next)) })?
                .min(DATA_BYTES);
            let delta = commit_end - self.data_committed;
            let address = usize::try_from(self.data_base + wide(self.data_committed))
                .map_err(|_| RunModeError::DataPast { at: self.data_base, len: wide(commit_end) })?;
            let ptr = core::ptr::with_exposed_provenance_mut::<core::ffi::c_void>(address);
            // SAFETY: `ptr..ptr + delta` lies inside this `NativeMemory`'s reserved `DATA_BYTES`
            // region (`map_data`), has never been committed before, and no guest thread can read
            // or write it before `reserve_data` / `load_image` publishes it.
            unsafe {
                blaze_sys::windows::memory::virtual_alloc(
                    ptr,
                    delta,
                    blaze_sys::windows::memory::Allocation::COMMIT,
                    blaze_sys::windows::memory::Protect::ReadWrite,
                )
            }
            .map_err(|err| RunModeError::DataMap { errno: err.code().cast_signed() })?;
            self.data_committed = commit_end;
            Ok(())
        }
    }

    /// The outside word is visible immediately, even in a batch of cold records.
    /// Finish this leaf's executable writes before publishing its address.
    #[cfg(all(windows, target_arch = "aarch64"))]
    fn arm64_builtin(&mut self, name: &str) -> Result<Option<u64>, RunModeError> {
        let alloc = self.code.pending_words.get().1;
        let mut bytes = guard(cap::Vec::new(), alloc);
        let emitted = with alloc = alloc { blaze_export::pe::arm64_builtin(name, &mut bytes) };
        if !emitted {
            return Ok(None);
        }
        let at = self.reserve(bytes.len(), 4)?;
        let offset = self.offset(at);
        let mut batch = self.code.begin_patch_batch();
        batch.write_exec(offset, &bytes).map_err(RunModeError::Sys)?;
        let _ = batch.finish().map_err(RunModeError::Sys)?;
        Ok(Some(at))
    }

    /// The SDK's inline functions have no UCRT exports of their own. Keep
    /// each dependency qualified and subject to the same binder as the guest.
    #[cfg(all(windows, target_arch = "aarch64"))]
    fn arm64_crt_call(&mut self, target: &str) -> Result<u64, BindError> {
        use core::fmt::Write as _;
        let mut name = blaze_own::fixed::FixedString::<64>::new();
        write!(name, "ucrtbase.dll!{target}\0").map_err(|_| BindError::UnsupportedDllImport)?;
        let name = name.as_str();
        let cname = core::ffi::CStr::from_bytes_with_nul(name.as_bytes()).map_err(|_| BindError::UnsupportedDllImport)?;
        self.bind.address(&name[..name.len() - 1], cname)
    }

    #[cfg(all(windows, target_arch = "aarch64"))]
    fn arm64_crt(
        &mut self,
        record: RecordId,
        symbol: CodeSymbol,
        name: &str,
        shim: blaze_export::pe::ucrt::Shim,
        weak: bool,
    ) -> Result<u64, RunModeError> {
        use blaze_code::a64::{BLR_X16, Reg, mov_u64_fixed};
        use blaze_export::pe::{PeEmitError, ucrt::Inst};

        let index = shim as usize;
        if self.arm64_ucrt[index] != 0 {
            return Ok(self.arm64_ucrt[index]);
        }
        let alloc = self.code.pending_words.get().1;
        let mut code = guard(cap::Vec::new(), alloc);
        let mut failure = None;
        with alloc = alloc {
            shim.emit(&mut |inst| match inst {
                Inst::Word(word) => code.extend_from_slice(&word.to_le_bytes()),
                // printf has two dependencies. A later miss must never
                // turn a binder's refusal into a weak null result.
                Inst::Call(_) if failure.is_some() => {}
                Inst::Call(target) => match self.arm64_crt_call(target) {
                    Ok(address) if address != 0 => {
                        for word in mov_u64_fixed(Reg::new(16), address) {
                            code.extend_from_slice(&word.to_le_bytes());
                        }
                        code.extend_from_slice(&BLR_X16.to_le_bytes());
                    }
                    Ok(_) => failure = Some(BindError::NotFound),
                    Err(why) => failure = Some(why),
                },
            });
        }
        if let Some(why) = failure {
            if weak && why == BindError::NotFound {
                return Ok(0);
            }
            return Err(RunModeError::Outside { record, symbol, name: CName::new(name), why: why.reason() });
        }
        let error = |why| RunModeError::Arm64Unwind { record, why };
        let rva = |offset| u32::try_from(offset).map_err(|_| error(PeEmitError::UnwindOutOfBounds));
        let at = self.reserve(code.len(), 4)?;
        let table_at = self.reserve(0, 8)?;
        let offset = self.offset(at);
        let table_offset = self.offset(table_at);
        let mut bytes = guard(cap::Vec::new(), alloc);
        let code_rva = rva(offset)?;
        let table_rva = rva(table_offset)?;
        let count = with alloc = alloc {
            shim.jit_unwind(symbol, &code, code_rva, table_rva, &mut bytes)
        }.map_err(error)?;
        if count == 0 || self.reserve(bytes.len(), 8)? != table_at {
            return Err(error(PeEmitError::UnwindOutOfBounds));
        }
        // Flush only this wrapper. Publishing pending words from the enclosing
        // batch here could expose bodies before their own Register step.
        self.code.copy_data(table_offset, &bytes).map_err(RunModeError::Sys)?;
        let mut batch = self.code.begin_patch_batch();
        batch.write_exec(offset, &code).map_err(RunModeError::Sys)?;
        let _ = batch.finish().map_err(RunModeError::Sys)?;
        let table = Arm64Table { at: table_at, count, bytes: &bytes };
        self.register_arm64(at, code.len(), table, u64::from(MOST_SLOTS) + index as u64)?;
        self.arm64_ucrt[index] = at;
        Ok(at)
    }

    #[cfg(all(windows, target_arch = "aarch64"))]
    fn register_arm64(&mut self, at: u64, len: usize, table: Arm64Table<'_>, id: u64) -> Result<(), RunModeError> {
        let span = crate::unwind_reg::Span {
            code_lo: at,
            code_hi: at + len as u64,
            eh_at: table.at,
            eh_len: table.bytes.len() as u64,
            id,
        };
        // SAFETY: prepare_placing and arm64_crt encode RVAs against this run
        // view, copy and flush before registration. The append-only mapping
        // pins each table and body even after the control thread returns.
        unsafe { self.unwind.add_arm64(span, table.count, self.base as usize) }.map_err(RunModeError::Unwinder)
    }

    fn at(&self, offset: usize) -> u64 {
        self.base + wide(offset)
    }

    fn slot_index(slot: SlotId) -> Result<usize, RunModeError> {
        if slot.0 >= MOST_SLOTS {
            return Err(RunModeError::SlotPast { slot: Slot(slot.0), most: MOST_SLOTS });
        }
        Ok(slot.index())
    }

    /// The mapping also holds slot tables and unallocated space. Check the
    /// cursor of the particular region before converting a run address.
    fn reserved_offset(&self, at: u64, len: usize, region: Region) -> Result<usize, RunModeError> {
        let (start, end) = match region {
            Region::Area => (self.layout.area, self.next),
            Region::Hot => (self.layout.hot, self.hot_next),
        };
        if at < self.at(start) || !at.checked_add(wide(len)).is_some_and(|hi| hi <= self.at(end)) {
            return Err(RunModeError::DataPast { at, len: wide(len) });
        }
        self.offset(at)
    }

    fn note_thunk(&mut self, index: usize) -> Result<(), RunModeError> {
        let (bits, alloc) = self.emitted_thunks.get_mut();
        let word = index / 64;
        if bits.len() <= word {
            with alloc = *alloc { bits.resize(word + 1, 0); }
        }
        *bits.get_mut_at(word).ok_or(RunModeError::NotBuilt { what: "missing thunk bitmap word" })? |= 1u64 << (index % 64);
        Ok(())
    }

    fn count_stub_at(&self, slot: SlotId) -> Option<u64> {
        let &index = self.count_index.get().0.get(slot.index())?;
        self.count_stubs.get().0.get(index_of(index)).map(|row| row.stub_at)
    }

    fn register_count_stub(&mut self, slot: SlotId, stub_at: u64, counter_at: u64) -> Result<(), RunModeError> {
        let counter_at = usize::try_from(counter_at).map_err(|_| RunModeError::DataPast { at: counter_at, len: 16 })?;
        let (indices, alloc) = self.count_index.get_mut();
        if indices.len() <= slot.index() {
            with alloc = *alloc { indices.resize(slot.index() + 1, NONE); }
        }
        let (rows, alloc) = self.count_stubs.get_mut();
        let index = indices.get_mut_at(slot.index()).ok_or(RunModeError::Undeclared { slot: Slot(slot.0) })?;
        *index = u32::try_from(rows.len()).map_err(|_| RunModeError::NotBuilt { what: "counter stub index overflow" })?;
        with alloc = *alloc { rows.push(CountStub { slot, stub_at, counter_at, acked: false }); }
        Ok(())
    }

    /// The offset of a run-view address in the mapping.
    fn offset(&self, at: u64) -> Result<usize, RunModeError> {
        let invalid = RunModeError::DataPast { at, len: 0 };
        let offset = at.checked_sub(self.base).ok_or(invalid)?;
        usize::try_from(offset).map_err(|_| invalid)
    }
}

/// Align the actual mapped address, including when alignment exceeds page size.
/// Only a complete in-bounds reservation can advance a region cursor.
fn reservation(base: u64, next: usize, limit: usize, len: usize, align: usize) -> Option<(u64, usize)> {
    if align == 0 {
        return None;
    }
    let align = wide(align);
    let at = base.checked_add(wide(next))?.div_ceil(align).checked_mul(align)?;
    let end = at.checked_add(wide(len))?.checked_sub(base)?;
    let Ok(end) = usize::try_from(end) else { return None };
    (end <= limit).then_some((at, end))
}

impl<B: Bind> Memory for NativeMemory<'_, B> {
    fn execution_arch(&self) -> Option<blaze_tier::Arch> {
        Some(native_arch())
    }

    #[cfg(all(windows, target_arch = "aarch64"))]
    fn arm64_table_location(&self) -> Option<(u64, u64)> {
        Some((self.base, self.at(self.next.next_multiple_of(8))))
    }

    #[cfg(all(windows, target_arch = "aarch64"))]
    fn arm64_dispatcher(&mut self, cookie: u64) -> Result<u64, RunModeError> {
        if let Some((bound, at)) = self.arm64_handler {
            return if bound == cookie { Ok(at) } else {
                Err(RunModeError::NotBuilt { what: "changing a live guest SEH cookie" })
            };
        }
        let thunk = arm64_seh::thunk(cookie)?;
        let at = self.reserve(thunk.len(), 8)?;
        let offset = self.offset(at);
        // The same append-only mapping pins code, tables, and this thunk.
        // Step::Flush covers the staged thunk before Step::Register.
        self.code.stage_exec(offset, &thunk).map_err(RunModeError::Sys)?;
        self.arm64_handler = Some((cookie, at));
        Ok(at)
    }

    fn begin_code_batch(&mut self) {
        self.code.begin_batch();
    }

    fn finish_code_batch(&mut self) -> Result<(), RunModeError> {
        let _ = self.code.end_batch().map_err(RunModeError::Sys)?;
        Ok(())
    }

    fn stub(&mut self, slot: SlotId) -> Result<(), RunModeError> {
        #[cfg(target_os = "linux")]
        if slot.index() < self.sealed_slots {
            return Err(RunModeError::BootImage { why: "attempted to rewrite a sealed BZEX01 slot" });
        }
        let index = Self::slot_index(slot)?;
        let stub_off = self.layout.stubs + crate::arch::STUB_HEAD + index * crate::arch::STUB;
        let thunk_off = self.layout.thunks + index * crate::arch::THUNK;
        let stub_addr = self.at(stub_off);
        let thunk_addr = self.at(thunk_off);
        let addr_word_off = self.layout.address_words + index * 8;
        let call_word_off = self.layout.words + index * 8;
        let stub = crate::arch::stub(slot.0).map_err(RunModeError::Reach)?;
        let thunk = crate::arch::thunk(thunk_addr, self.word(slot)).map_err(RunModeError::Reach)?;
        let standalone = self.code.batch_depth == 0;
        if standalone {
            self.code.begin_batch();
        }
        let write_res = (|| -> Result<(), RunModeError> {
            self.code.stage_exec(stub_off, &stub).map_err(RunModeError::Sys)?;
            self.code.stage_exec(thunk_off, &thunk).map_err(RunModeError::Sys)?;
            // Publish the thunk's target before exposing its address. Both
            // words wait for the stub and thunk to finish cache maintenance.
            self.code.stage_word(call_word_off, stub_addr).map_err(RunModeError::Sys)?;
            self.code.stage_word(addr_word_off, thunk_addr).map_err(RunModeError::Sys)?;
            self.note_thunk(index)
        })();
        if standalone {
            let flush_res = self.code.end_batch().map_err(RunModeError::Sys);
            write_res?;
            let _ = flush_res?;
            Ok(())
        } else {
            write_res
        }
    }

    fn word(&self, slot: SlotId) -> u64 {
        self.at(self.layout.words + slot.index() * 8)
    }

    fn address_word(&self, slot: SlotId) -> u64 {
        self.at(self.layout.address_words + slot.index() * 8)
    }

    fn thunk(&self, slot: SlotId) -> u64 {
        self.at(self.layout.thunks + slot.index() * crate::arch::THUNK)
    }

    fn outside(&mut self, record: RecordId, symbol: CodeSymbol, name: &str, weak: bool) -> Result<Outside, RunModeError> {
        let bound = match self.outside.get(symbol) {
            Some(bound) => bound,
            None => {
                let count = self.outside.next_index()?;
                let refused = |why| RunModeError::Outside { record, symbol, name: CName::new(name), why };
                let mut cname = [0u8; 512];
                if name.len() >= cname.len() || name.as_bytes().contains(&0) {
                    return Err(refused("its name is longer than 511 bytes or holds a NUL"));
                }
                cname.get_mut(..name.len()).ok_or_else(|| refused("name exceeds C buffer"))?
                    .copy_from_slice(name.as_bytes());
                let Ok(cname) = core::ffi::CStr::from_bytes_until_nul(&cname) else {
                    return Err(refused("its name is longer than 511 bytes or holds a NUL"));
                };
                // Under `NativeStart::Lazy`, never bind DSO-handle-dependent symbols to
                // `GUEST_DSO_HANDLE` before `Act::Native` loads the guest `.so`; otherwise
                // registrations made before load and after load would carry different handles.
                if self.lazy_native_pending && self.natives.is_none() && is_dso_bound_symbol(name) {
                    return Err(RunModeError::NoNativeLibrary { symbol });
                }
                // 1. Runtime-owned interception (`LauncherOwn`, `ObservedBind`) always runs
                //    first, even when a native library is loaded, so `pthread_create`,
                //    `_Unwind_RaiseException`, and telemetry wrappers are never bypassed.
                //    For `__dso_handle`, when a guest native library is loaded, return the guest
                //    image's load base (matching `Synthetic::DsoHandle` and the image's synthesized
                //    `atexit`/`pthread_atfork` stubs); otherwise use `LauncherOwn`'s synthetic handle.
                // 2. Otherwise, a run with its native library binds through the library handle;
                //    without one, through the run's strategy (`Dlsym` or `Table`).
                //    For `Space::WeakOutside` (`weak == true`), a missing symbol resolves to 0.
                #[cfg(unix)]
                let reserved_poll = if name == "blaze_poll_page" {
                    let page = crate::sys::page().map_err(RunModeError::Sys)?;
                    match crate::poll::use_reserved_poll_page(self.code.code.data_base(), page) {
                        Ok(addr) => Some(addr),
                        Err(err) if err.errno == i32::from(blaze_sys::Errno::Busy.raw()) => {
                            Some(crate::poll::poll_page_addr())
                        }
                        Err(err) => return Err(RunModeError::Sys(err)),
                    }
                } else {
                    None
                };
                #[cfg(not(unix))]
                let reserved_poll: Option<u64> = None;
                let intercepted = reserved_poll.or_else(|| self.bind.intercept(name));
                #[cfg(all(windows, target_arch = "aarch64"))]
                let intercepted = if intercepted.is_none() && self.natives.is_none() && self.bind.arm64_runtime() {
                    if !self.lazy_native_pending && let Some(shim) = blaze_export::pe::ucrt::Shim::named(name) {
                        Some(self.arm64_crt(record, symbol, name, shim, weak)?)
                    } else {
                        self.arm64_builtin(name)?
                    }
                } else {
                    intercepted
                };
                let address = match intercepted {
                    Some(addr) => match (name, self.natives.as_ref().and_then(crate::native_lib::DlNatives::base)) {
                        ("__dso_handle", Some(native_base)) => native_base,
                        (_, None) | (_, Some(_)) => addr,
                    },
                    None => match self.natives.as_mut() {
                        Some(natives) => crate::native_lib::bind(Some(natives), record, symbol, name, weak)?,
                        None => match self.bind.address(name, cname) {
                            Ok(addr) => addr,
                            Err(bind::BindError::NotFound) if weak => 0,
                            Err(err) => return Err(refused(err.reason())),
                        },
                    },
                };
                let offset = self.layout.outside + index_of(count) * 8;
                self.code.store_word(offset, address).map_err(RunModeError::Sys)?;
                let bound = Outside { word: self.at(offset), value: address };
                self.outside.insert(symbol, bound);
                bound
            }
        };
        if !weak && bound.value == 0 {
            return Err(RunModeError::Outside {
                record,
                symbol,
                name: CName::new(name),
                why: bind::BindError::NotFound.reason(),
            });
        }
        Ok(bound)
    }

    fn reserve_hot(&mut self, len: usize, align: usize) -> Result<u64, RunModeError> {
        let (at, end) = reservation(self.base, self.hot_next, self.layout.whole, len, align)
            .ok_or(RunModeError::AreaFull { want: wide(len), left: wide(self.layout.whole.saturating_sub(self.hot_next)) })?;
        self.hot_next = end;
        Ok(at)
    }

    fn reserve(&mut self, len: usize, align: usize) -> Result<u64, RunModeError> {
        let (at, end) = reservation(self.base, self.next, self.layout.hot, len, align)
            .ok_or(RunModeError::AreaFull { want: wide(len), left: wide(self.layout.hot.saturating_sub(self.next)) })?;
        self.next = end;
        Ok(at)
    }

    fn carry(&mut self, step: Step, placing: &Placing<'_>) -> Result<(), RunModeError> {
        Self::slot_index(placing.slot)?;
        let region = if placing.code_at >= self.at(self.layout.hot) { Region::Hot } else { Region::Area };
        let code_off = self.reserved_offset(placing.code_at, placing.code.len(), region)?;
        let relro_off = self.reserved_offset(placing.relro_at, placing.relro.len(), Region::Area)?;
        let entry = match placing.entry {
            Some((at, bytes, _)) => Some((self.reserved_offset(at, bytes.len(), Region::Area)?, bytes)),
            None => None,
        };
        #[cfg(all(windows, target_arch = "aarch64"))]
        let arm64 = match placing.arm64 {
            Some(table) => Some((self.reserved_offset(table.at, table.bytes.len(), Region::Area)?, table)),
            None => None,
        };
        match step {
            Step::Copy => {
                // Stage executable code into `BatchedCode` (0 per-helper flush; coalesced with
                // any adjacent observe stub and flushed together in `Step::Flush`).
                self.code.stage_exec(code_off, placing.code).map_err(RunModeError::Sys)?;
                // `relro` and `.eh_frame` are read-only data (never executed), so they need no
                // per-write instruction-cache invalidation (`copy_data`).
                self.code.copy_data(relro_off, placing.relro).map_err(RunModeError::Sys)?;
                if let Some((entry_off, bytes)) = entry {
                    self.code.copy_data(entry_off, bytes).map_err(RunModeError::Sys)?;
                }
                #[cfg(all(windows, target_arch = "aarch64"))]
                if let Some((offset, table)) = arm64 {
                    self.code.copy_data(offset, table.bytes).map_err(RunModeError::Sys)?;
                }
            }
            Step::Flush => {
                let _ = self.code.flush_staged().map_err(RunModeError::Sys)?;
            }
            Step::Register => {
                #[cfg(all(windows, target_arch = "aarch64"))]
                if let Some((_, table)) = arm64 {
                    self.register_arm64(placing.code_at, placing.code.len(), table, u64::from(placing.slot.0))?;
                }
                if let Some(span) = personality::span_of(placing) {
                    // SAFETY: only the run's placement paths build Placing, with eh.rs
                    // bytes for this code and entry address. Copy and Flush precede
                    // Register. Both checked ranges stay in this run's Code mapping
                    // unchanged through registry teardown.
                    unsafe { self.unwind.add(span) }.map_err(RunModeError::Unwinder)?;
                }
            }
            Step::Store => {
                self.store_slot_word(placing.slot, placing.code_at)?;
            }
        }
        Ok(())
    }

    fn static_word(&self, index: u32) -> u64 {
        self.at(self.layout.statics + index_of(index) * 8)
    }

    fn reserve_data(&mut self, len: usize, align: usize) -> Result<u64, RunModeError> {
        let (at, end) = reservation(self.data_base, self.data_next, DATA_BYTES, len, align)
            .ok_or(RunModeError::DataFull { want: wide(len), left: wide(DATA_BYTES.saturating_sub(self.data_next)) })?;
        self.ensure_data_committed(end)?;
        self.data_next = end;
        Ok(at)
    }

    fn publish_static(&mut self, index: u32, at: u64, bytes: &[u8], room: Room) -> Result<(), RunModeError> {
        if index >= MOST_STATICS {
            return Err(RunModeError::StaticsFull);
        }
        match room {
            // Through the write view (read-only data in the run view, never executed: no icache flush).
            Room::Code => {
                let off = self.reserved_offset(at, bytes.len(), Region::Area)?;
                self.code.copy_data(off, bytes).map_err(RunModeError::Sys)?;
            }
            Room::Data => {
                let inside = at.checked_sub(self.data_base).and_then(|off| off.checked_add(wide(bytes.len()))).is_some_and(|end| end <= wide(self.data_next));
                if !inside {
                    return Err(RunModeError::DataPast { at, len: wide(bytes.len()) });
                }
                let address = usize::try_from(at).map_err(|_| RunModeError::DataPast { at, len: wide(bytes.len()) })?;
                // SAFETY: `at..at + bytes.len()` lies in room `reserve_data` gave (checked
                // above) of the data mapping, read-write and never unmapped; no program code
                // can name it yet (its word is stored below), so nothing reads it meanwhile.
                unsafe { core::ptr::copy_nonoverlapping(bytes.as_ptr(), core::ptr::with_exposed_provenance_mut(address), bytes.len()) };
            }
        }
        // Then the word: a load of the address finds the bytes.
        self.code.store_word(self.layout.statics + index_of(index) * 8, at).map_err(RunModeError::Sys)?;
        Ok(())
    }

    fn thread_key(&mut self, ender: u64) -> Result<ThreadKey, RunModeError> {
        self.pending_thread_key(ender).map(PendingThreadKey::release)
    }

    fn pending_thread_key(&mut self, ender: u64) -> Result<PendingThreadKey, RunModeError> {
        let stride = wide(crate::arch::THUNK);
        let offset = ender.checked_sub(self.at(self.layout.thunks))
            .filter(|off| *off < u64::from(MOST_SLOTS) * stride && *off % stride == 0)
            .ok_or(RunModeError::NotBuilt { what: "a thread-local ender outside the run's thunk table" })?;
        self.code.flush_staged().map_err(RunModeError::Sys)?;
        let index = usize::try_from(offset / stride).map_err(|_| RunModeError::NotBuilt { what: "thunk index exceeds address space" })?;
        let word = self.emitted_thunks.get().0.get(index / 64);
        if !word.is_some_and(|bits| *bits & (1u64 << (index % 64)) != 0) {
            return Err(RunModeError::NotBuilt { what: "an unpublished thread-local ender thunk" });
        }
        thread_locals::native_thread_key(ender)
    }

    fn reserve_tls_descriptor(&mut self) -> Result<u64, RunModeError> {
        let at = self.reserve(thread_locals::DESCRIPTOR_LEN, 16)?;
        self.tls_writes = Some(thread_locals::TlsWrites::new(at));
        Ok(at)
    }

    fn reserve_tls_index(&mut self) -> Result<u64, RunModeError> {
        let word = self.reserve(8, 8)?;
        self.tls_writes.as_mut().ok_or(RunModeError::NotBuilt {
            what: "a TLS index without a descriptor",
        })?.begin(word)?;
        Ok(word)
    }

    fn write(&mut self, at: u64, bytes: &[u8]) -> Result<(), RunModeError> {
        let off = self.reserved_offset(at, bytes.len(), Region::Area)?;
        let writes = self.tls_writes.as_mut().ok_or(RunModeError::DataPast { at, len: wide(bytes.len()) })?;
        let next = writes.validate(at, bytes)?;
        // A descriptor row is private until its count advances. Publish the
        // count and index as aligned atomic words, including on a live run.
        if let Ok(word) = <[u8; 8]>::try_from(bytes) {
            self.code.store_word(off, u64::from_ne_bytes(word)).map_err(RunModeError::Sys)?;
        } else {
            self.code.copy_data(off, bytes).map_err(RunModeError::Sys)?;
        }
        *writes = next;
        Ok(())
    }

    fn note(&mut self, row: fault_report::Row) {
        let hot = self.at(self.layout.hot)..self.at(self.layout.whole);
        fault_report::note_in_reservation(row, hot.contains(&row.at));
    }

    fn ensure_observe_stub(&mut self, slot: SlotId, kind: ObserveKind) -> Result<u64, RunModeError> {
        Self::slot_index(slot)?;
        if kind == ObserveKind::Count {
            if let Some(addr) = self.count_stub_at(slot) {
                return Ok(addr);
            }
        } else if let Some((_, addr)) = self.observe_stubs.for_slot(slot).find(|&(k, _)| k == kind) {
            return Ok(addr);
        }
        #[cfg(any(target_arch = "aarch64", target_arch = "x86_64"))]
        {
            match kind {
                ObserveKind::Count => {
                    let counter_at = self.reserve_data(core::mem::size_of::<crate::observe::Counter>(), 16)?;
                    let initial = crate::observe::Counter::new(self.tier_up_threshold);
                    let counter_ptr = core::ptr::with_exposed_provenance_mut::<crate::observe::Counter>(
                        usize::try_from(counter_at).map_err(|_| RunModeError::DataPast { at: counter_at, len: 16 })?,
                    );
                    // SAFETY: `counter_at` is 16-byte aligned inside `data_base..data_base + DATA_BYTES`
                    // allocated via `reserve_data`, unaliased until the count stub is published below.
                    unsafe { core::ptr::write(counter_ptr, initial) };
                    let at = self.reserve(crate::observe::COUNT_STUB, 8)?;
                    let stub_bytes = crate::observe::count(at, counter_at, 0).map_err(RunModeError::Reach)?;
                    let off = self.offset(at)?;
                    self.code.stage_exec(off, &stub_bytes).map_err(RunModeError::Sys)?;
                    self.register_count_stub(slot, at, counter_at)?;
                    Ok(at)
                }
                #[cfg(not(unix))]
                ObserveKind::Hook | ObserveKind::Span | ObserveKind::Alloc(_) | ObserveKind::Mark => {
                    Err(RunModeError::NotBuilt { what: "hook, span, alloc and mark observe stubs on this platform" })
                }
                #[cfg(unix)]
                ObserveKind::Hook => {
                    let at = self.reserve(crate::observe::HOOK_STUB, 8)?;
                    let bytes = crate::observe::hook_stub_slot(at, self.hook_target, slot.0, 0)
                        .map_err(RunModeError::Reach)?;
                    let off = self.offset(at)?;
                    self.code.stage_exec(off, &bytes).map_err(RunModeError::Sys)?;
                    self.observe_stubs.insert(slot, kind, at)?;
                    Ok(at)
                }
                #[cfg(unix)]
                ObserveKind::Span => {
                    let at = self.reserve(crate::observe::SPAN_STUB, 8)?;
                    let bytes = crate::observe::span_stub(at, self.span_target, slot.0, 0)
                        .map_err(RunModeError::Reach)?;
                    let off = self.offset(at)?;
                    self.code.stage_exec(off, &bytes).map_err(RunModeError::Sys)?;
                    self.observe_stubs.insert(slot, kind, at)?;
                    Ok(at)
                }
                #[cfg(unix)]
                ObserveKind::Alloc(ak) => {
                    let at = self.reserve(crate::observe::ALLOC_STUB, 8)?;
                    let bytes = crate::observe::alloc_stub(at, self.alloc_target, ak, 0)
                        .map_err(RunModeError::Reach)?;
                    let off = self.offset(at)?;
                    self.code.stage_exec(off, &bytes).map_err(RunModeError::Sys)?;
                    self.observe_stubs.insert(slot, kind, at)?;
                    Ok(at)
                }
                #[cfg(unix)]
                ObserveKind::Mark => Err(RunModeError::NotBuilt {
                    what: "mark observe stubs in run_mode (use Count, Hook, Span, or Alloc)",
                }),
            }
        }
        #[cfg(not(any(target_arch = "aarch64", target_arch = "x86_64")))]
        {
            let _ = (slot, kind);
            Err(RunModeError::NotBuilt { what: "observe stubs on non-AArch64" })
        }
    }

    fn prearm_count_stubs(
        &mut self,
        slots: &[(SlotId, u64)],
        out_addrs: &mut cap::Vec<u64>,
    ) -> Result<(), RunModeError> using alloc: Alloc<'_> {
        #[cfg(any(target_arch = "aarch64", target_arch = "x86_64"))]
        {
            if slots.is_empty() {
                return Ok(());
            }
            let mut need_new = 0usize;
            for &(slot, _) in slots {
                Self::slot_index(slot)?;
                if self.count_stub_at(slot).is_none() {
                    need_new += 1;
                }
            }
            if need_new == 0 {
                for &(slot, _) in slots {
                    let addr = self.count_stub_at(slot)
                        .ok_or(RunModeError::NotBuilt { what: "missing registered count stub" })?;
                    out_addrs.push(addr);
                }
                return Ok(());
            }
            let counter_size = core::mem::size_of::<crate::observe::Counter>();
            let counter_bytes = need_new.checked_mul(counter_size)
                .ok_or(RunModeError::DataFull { want: u64::MAX, left: wide(DATA_BYTES.saturating_sub(self.data_next)) })?;
            let stub_bytes_len = need_new.checked_mul(crate::observe::COUNT_STUB)
                .ok_or(RunModeError::AreaFull { want: u64::MAX, left: wide(self.layout.hot.saturating_sub(self.next)) })?;
            let counters_base = self.reserve_data(counter_bytes, 16)?;
            let stubs_base = self.reserve(stub_bytes_len, 8)?;
            let stubs_off = self.offset(stubs_base)?;
            let initial = crate::observe::Counter::new(self.tier_up_threshold);
            let mut alloc_i = 0usize;
            for &(slot, body) in slots {
                if self.count_stub_at(slot).is_some() {
                    continue;
                }
                let counter_at = counters_base + wide(alloc_i * counter_size);
                let counter_ptr = core::ptr::with_exposed_provenance_mut::<crate::observe::Counter>(
                    usize::try_from(counter_at).map_err(|_| RunModeError::DataPast { at: counter_at, len: wide(counter_size) })?,
                );
                // SAFETY: alloc_i advances once per new slot, hence is below
                // need_new. The checked slab holds that many 16-byte counters
                // at 16-byte alignment. Each is private until stub publication.
                unsafe { core::ptr::write(counter_ptr, initial) };
                let at = stubs_base + wide(alloc_i * crate::observe::COUNT_STUB);
                let stub_bytes = crate::observe::count(at, counter_at, body).map_err(RunModeError::Reach)?;
                let off = stubs_off + alloc_i * crate::observe::COUNT_STUB;
                self.code.copy_data(off, &stub_bytes).map_err(RunModeError::Sys)?;
                alloc_i += 1;
            }
            // ONE batched `CodePatchBatch` flush for the entire pre-armed count-stub slab.
            let mut batch = self.code.begin_patch_batch();
            batch
                .record_exec_range(stubs_off, stub_bytes_len)
                .map_err(RunModeError::Sys)?;
            let _ = batch.finish().map_err(RunModeError::Sys)?;
            // Replay the same allocation order only after the whole slab is
            // executable. A repeated new slot consumed a slab entry each time
            // but always returns the first registered stub.
            let previous = self.count_stubs.get().0.len();
            let mut next = 0usize;
            for &(slot, _) in slots {
                let row = self.count_index.get().0.get(slot.index()).copied().unwrap_or(NONE);
                if row != NONE {
                    let stub = self.count_stubs.get().0.get(index_of(row))
                        .ok_or(RunModeError::NotBuilt { what: "invalid registered count stub index" })?;
                    out_addrs.push(stub.stub_at);
                    if index_of(row) >= previous {
                        next += 1;
                    }
                } else {
                    let at = stubs_base + wide(next * crate::observe::COUNT_STUB);
                    let counter_at = counters_base + wide(next * counter_size);
                    self.register_count_stub(slot, at, counter_at)?;
                    out_addrs.push(at);
                    next += 1;
                }
            }
            Ok(())
        }
        #[cfg(not(any(target_arch = "aarch64", target_arch = "x86_64")))]
        {
            let _ = (slots, out_addrs);
            Err(RunModeError::NotBuilt { what: "observe stubs on non-AArch64" })
        }
    }

    fn store_body_word(&mut self, slot: SlotId, body: u64) -> Result<(), RunModeError> {
        Self::slot_index(slot)?;
        self.code.flush_staged().map_err(RunModeError::Sys)?;
        #[cfg(any(target_arch = "aarch64", target_arch = "x86_64"))]
        {
            if let Some(at) = self.count_stub_at(slot) {
                let body_off = self.offset(at)? + crate::observe::body_offset(crate::observe::Kind::Count);
                self.code.store_word(body_off, body).map_err(RunModeError::Sys)?;
            }
            for (k, at) in self.observe_stubs.for_slot(slot) {
                let rt_kind = match k {
                    ObserveKind::Count => crate::observe::Kind::Count,
                    ObserveKind::Mark => crate::observe::Kind::Mark,
                    ObserveKind::Hook => crate::observe::Kind::Hook,
                    ObserveKind::Span => crate::observe::Kind::Span,
                    ObserveKind::Alloc(_) => crate::observe::Kind::Alloc,
                };
                let body_off = self.offset(at)? + crate::observe::body_offset(rt_kind);
                self.code.store_word(body_off, body).map_err(RunModeError::Sys)?;
            }
        }
        #[cfg(not(any(target_arch = "aarch64", target_arch = "x86_64")))]
        let _ = (slot, body);
        Ok(())
    }

    fn store_slot_word(&mut self, slot: SlotId, target: u64) -> Result<(), RunModeError> {
        let index = Self::slot_index(slot)?;
        self.code.flush_staged().map_err(RunModeError::Sys)?;
        self.code.store_word(self.layout.words + index * 8, target).map_err(RunModeError::Sys)
    }

    fn set_count_threshold(&mut self, threshold: u32) {
        self.tier_up_threshold = threshold.max(1);
    }

    fn peek_hot_counters(&self, hot: &mut cap::Vec<SlotId>) using alloc: Alloc<'_> {
        for &CountStub { slot, counter_at, acked, .. } in self.count_stubs.get().0.iter() {
            if acked {
                continue;
            }
            let ptr = core::ptr::with_exposed_provenance::<crate::observe::Counter>(counter_at);
            // SAFETY: reserve_data allocated this initialized, aligned counter for the run.
            if unsafe { crate::observe::Counter::is_queued(ptr) } {
                hot.push(slot);
            }
        }
    }

    fn ack_hot_counter(&mut self, slot: SlotId) {
        // A slot without a count stub has no pending heat to acknowledge.
        if let Some(&index) = self.count_index.get().0.get(slot.index()) {
            if let Some(stub) = self.count_stubs.get_mut().0.get_mut_at(index_of(index)) {
                stub.acked = true;
            }
        }
    }

    fn drain_call_counts(&mut self, out: &mut cap::Vec<(SlotId, u32)>) using alloc: Alloc<'_> {
        for &CountStub { slot, counter_at, .. } in self.count_stubs.get().0.iter() {
            let ptr = core::ptr::with_exposed_provenance_mut::<crate::observe::Counter>(counter_at);
            // SAFETY: every address in `self.count_stubs` came from `reserve_data(..., 16)` in
            // this `NativeMemory` (writable, 16-byte aligned, never unmapped for process lifetime).
            let calls = unsafe { crate::observe::Counter::observed_calls(ptr) };
            if calls > 0 {
                out.push((slot, calls));
            }
        }
    }

    fn install_gate(
        &mut self,
        pairs: &[(u64, u64)],
        out_entries: &mut cap::Vec<u64>,
    ) -> Result<u64, RunModeError> using alloc: Alloc<'_> {
        let head = usize::try_from(crate::arch::GATE_HEAD).map_err(|_| RunModeError::NotBuilt { what: "gate layout exceeds address space" })?;
        let entry_size = usize::try_from(crate::arch::GATE_ENTRY).map_err(|_| RunModeError::NotBuilt { what: "gate layout exceeds address space" })?;
        let align = usize::try_from(crate::arch::GATE_ALIGN).map_err(|_| RunModeError::NotBuilt { what: "gate layout exceeds address space" })?;
        let total = head
            .checked_add(pairs.len().saturating_mul(entry_size))
            .ok_or(RunModeError::AreaFull { want: u64::MAX, left: 0 })?;
        let gate_at = self.reserve(total, align)?;
        let gate_off = self.offset(gate_at)?;
        let mut batch = self.code.begin_patch_batch();
        // Flag = 0: every call routed through the gate executes `old_body` until `commit_gate`.
        batch.write_data(gate_off, &[0u8; 8]).map_err(RunModeError::Sys)?;
        for (idx, &(old_body, new_body)) in pairs.iter().enumerate() {
            let entry_at = gate_at + wide(head + idx * entry_size);
            let bytes = crate::arch::gate_entry(entry_at, gate_at, old_body, new_body)
                .map_err(RunModeError::Reach)?;
            batch
                .write_exec(gate_off + head + idx * entry_size, &bytes)
                .map_err(RunModeError::Sys)?;
            out_entries.push(entry_at);
        }
        let _ = batch.finish().map_err(RunModeError::Sys)?;
        let (gates, storage) = self.pending_gates.get_mut();
        with alloc = *storage { gates.push(gate_at); }
        Ok(gate_at)
    }

    fn commit_gate(&mut self, gate_at: u64) -> Result<(), RunModeError> {
        let gate_off = self.reserved_offset(gate_at, 8, Region::Area)?;
        if gate_at % crate::arch::GATE_ALIGN != 0 {
            return Err(RunModeError::NotBuilt { what: "an unaligned hot-patch gate flag" });
        }
        let (gates, _) = self.pending_gates.get_mut();
        let index = gates.iter().position(|&flag| flag == gate_at)
            .ok_or(RunModeError::DataPast { at: gate_at, len: 8 })?;
        self.code.store_word(gate_off, 1).map_err(RunModeError::Sys)?;
        gates.remove_swap(index);
        Ok(())
    }

    fn publish_hot_blob(&mut self, asset_id: u64, bytes: &[u8]) -> Result<u64, RunModeError> {
        crate::hot_blob::LIVE_BLOBS.publish(asset_id, bytes).map_err(|err| match err {
            crate::hot_blob::BlobError::TableFull { .. }
            | crate::hot_blob::BlobError::RetiredFull { .. } => {
                RunModeError::DataFull { want: wide(bytes.len()), left: 0 }
            }
            crate::hot_blob::BlobError::TooLarge { .. } => {
                RunModeError::Wire(WireError::Range {
                    at: 0,
                    what: "UpdateBlob payload exceeds MAX_HOT_BLOB_BYTES",
                })
            }
        })
    }
}

/// The driver's clock: monotonic nanoseconds, read at its edge.
fn now() -> Nanos {
    #[cfg(unix)]
    {
        match blaze_sys::posix::io::clock_gettime(blaze_sys::posix::io::ClockId::Monotonic) {
            Ok(at) => Nanos(at.sec.cast_unsigned() * 1_000_000_000 + at.nsec.cast_unsigned()),
            Err(_) => Nanos(0),
        }
    }
    #[cfg(target_os = "windows")]
    {
        Nanos(blaze_sys::windows::system::monotonic_nanos().unwrap_or(0))
    }
}

/// Writes `line` to standard error and ends the process with [`STOPPED`], without running the
/// program's `atexit` functions (they are its code, and no code can come any more).
#[cfg(unix)]
fn stop_process(line: &[u8]) -> ! {
    // A broken stderr cannot report its own failure or prevent the terminal exit.
    let _ = blaze_sys::posix::io::write(blaze_sys::Fd::STDERR, line);
    blaze_sys::posix::signal::exit_now(STOPPED)
}

/// A line in a fixed buffer: the stop's words, made without allocating.
#[cfg(unix)]
struct Line {
    bytes: [u8; 1024],
    len: usize,
}

#[cfg(unix)]
impl fmt::Write for Line {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        let tail = self.bytes.get_mut(self.len..).ok_or(fmt::Error)?;
        let take = text.len().min(tail.len());
        tail.get_mut(..take).ok_or(fmt::Error)?
            .copy_from_slice(text.as_bytes().get(..take).ok_or(fmt::Error)?);
        self.len += take;
        Ok(())
    }
}

#[cfg(unix)]
fn stop_with(args: fmt::Arguments<'_>) -> ! {
    let mut line = Line { bytes: [0; 1024], len: 0 };
    if fmt::Write::write_fmt(&mut line, args).is_err() {
        stop_process(b"could not format stop message\n");
    }
    let end = line.len.min(line.bytes.len() - 1);
    let Some(prefix) = line.bytes.get_mut(..=end) else {
        stop_process(b"invalid stop message length\n");
    };
    if let Some(last) = prefix.last_mut() {
        *last = b'\n';
    }
    stop_process(prefix)
}

/// Writes all of `bytes` to the parent's socket, each part after a bounded wait for room.
#[cfg(unix)]
fn send(fd: i32, mut bytes: &[u8]) -> Result<(), RunModeError> {
    use blaze_sys::posix::io;
    use blaze_sys::posix::net::{self, MsgFlags};
    use blaze_sys::{Errno, Fd, Timespec};

    // The socket held for the whole write, so a crash report's frame never lands inside it.
    let _held = fault_report::hold_channel()?;
    let fd = Fd::new(fd);
    let started = std::time::Instant::now();
    let bound = core::time::Duration::from_nanos(ASK_BOUND.0);
    while !bytes.is_empty() {
        let mut poll = [io::PollFd::new(fd, io::PollEvents::OUT)];
        // The wait "run mode: room on the parent's socket", bounded by the ask's own bound.
        let remaining = bound.saturating_sub(started.elapsed());
        if remaining.is_zero() {
            return Err(RunModeError::Socket {
                call: "poll (run mode: room on the parent's socket; deadline passed)",
                errno: i32::from(Errno::TimedOut.raw()),
            });
        }
        match io::poll(&mut poll, Some(Timespec::from_duration(remaining))) {
            Ok(0) | Err(Errno::Intr) => continue,
            Err(err) => {
                return Err(RunModeError::Socket {
                    call: "poll (run mode: room on the parent's socket)",
                    errno: i32::from(err.raw()),
                });
            }
            Ok(_) => {}
        }
        // Writable need only mean room for part of the frame. Never block
        // past the deadline holding the crash reporter's channel.
        match net::send(fd, bytes, MsgFlags::DONT_WAIT | MsgFlags::NO_SIGNAL) {
            Ok(n) if n > 0 => {
                bytes = bytes.get(n..).ok_or(RunModeError::Socket {
                    call: "send returned more bytes than supplied",
                    errno: i32::from(Errno::Io.raw()),
                })?;
            }
            Err(Errno::Intr | Errno::Again) => {}
            Err(err) => {
                return Err(RunModeError::Socket {
                    call: "write (run mode: a frame to the parent)",
                    errno: i32::from(err.raw()),
                });
            }
            Ok(_) => {
                return Err(RunModeError::Socket {
                    call: "write (run mode: a frame to the parent)",
                    errno: 0,
                });
            }
        }
    }
    Ok(())
}

/// The socket's reader: each read's bytes, and a tick each time [`TICK_MS`] passes with none,
/// onto the control thread's queue. A tick is an empty `Event::Frame` (a read never gives one:
/// zero bytes is the end, sent as `Event::Closed`).
#[cfg(unix)]
fn read_socket(fd: i32, shared: std::sync::Arc<crate::table::Shared>) {
    use blaze_sys::posix::io;
    use blaze_sys::posix::net::{self, MsgFlags};
    use blaze_sys::{Errno, Fd, Timespec};

    use crate::table::Event as Queued;

    let fd = Fd::new(fd);
    let timeout = Timespec::from_duration(core::time::Duration::from_millis(u64::from(TICK_MS.cast_unsigned())));
    let mut buffer = [0u8; 1 << 16];
    loop {
        if shared.is_stopping() {
            return;
        }
        let mut poll = [io::PollFd::new(fd, io::PollEvents::IN)];
        // The wait "run mode: the parent's next bytes", bounded by the tick.
        match io::poll(&mut poll, Some(timeout)) {
            Ok(0) => {
                if shared.is_stopping() {
                    return;
                }
                shared.send(Queued::Frame(Box::default()));
                continue;
            }
            Err(Errno::Intr) => continue,
            Err(err) => {
                if !shared.is_stopping() {
                    shared.send(Queued::Closed(format_errno("poll", i32::from(err.raw()))));
                }
                return;
            }
            Ok(_) => {}
        }
        if shared.is_stopping() {
            return;
        }
        // On Darwin shutdown joins this reader without a shutdown(2) wake.
        // Stale readiness must return to the bounded poll and stop check.
        match net::recv(fd, &mut buffer, MsgFlags::DONT_WAIT) {
            Ok(0) => {
                if !shared.is_stopping() {
                    shared.send(Queued::Closed(format_errno("read (the parent closed the socket)", 0)));
                }
                return;
            }
            Ok(n) => {
                if shared.is_stopping() {
                    return;
                }
                let Some(frame) = buffer.get(..n) else {
                    shared.send(Queued::Closed(format_errno("recv exceeded buffer", i32::from(Errno::Io.raw()))));
                    return;
                };
                shared.send(Queued::Frame(Box::from(frame)));
            }
            Err(Errno::Intr | Errno::Again) => {}
            Err(err) => {
                if !shared.is_stopping() {
                    shared.send(Queued::Closed(format_errno("read", i32::from(err.raw()))));
                }
                return;
            }
        }
    }
}

/// The text `Event::Closed` carries (table.rs's form is a `String`).
#[cfg(unix)]
fn format_errno(call: &str, errno: i32) -> String {
    format!("{call} on the parent's socket ended (errno {errno})")
}

/// Runs the program under its parent, the socket at `fd`: maps the run's memory, starts the
/// control thread and the socket's reader, numbers the entry `entry`, and calls it on this
/// thread (the process's first) with what `handed` holds, its C names bound by `bind`
/// (run_mode/bind.rs). How it ends is `end` (G5): [`End::Exit`] ends the process through
/// `exit` with the program's status and never returns `Ok`; [`End::Return`] stops the control
/// thread and returns `Ok(status)` to the caller, which owns the process. `Err` when the program
/// could not be started. A stop mid-run (code that could not come, a fault) still ends the
/// process with [`STOPPED`] under either end.
///
/// `alloc` crosses to the control thread and backs the process-lifetime shared queue.
///
/// How the program's native library is loaded (`BLAZE_LAUNCH_NATIVE`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NativeStart {
    /// Eager: the parent writes `Down::Native` first; the control thread loads it and the first
    /// thread runs its initializers before calling the entry (`blaze run`, or images with inits).
    Eager(RecordId),
    /// Lazy: the entry runs immediately without loading the library; if the parent later sends
    /// `Down::Native` for this exact record before publishing foreign code, the control thread
    /// loads it on demand and publishes any C initializers to run once on the waking mutator
    /// thread before entering the newly bound function.
    Lazy(RecordId),
}

/// Parses `BLAZE_LAUNCH_NATIVE`: `<64 hex>` for eager loading, or `lazy:<64 hex>` for lazy loading.
pub fn parse_native_start(raw: &[u8]) -> Result<NativeStart, EntryRefused> {
    if let Some(hex) = raw.strip_prefix(b"lazy:") {
        Ok(NativeStart::Lazy(parse_record(hex)?))
    } else {
        Ok(NativeStart::Eager(parse_record(raw)?))
    }
}

/// `boot_image` pairs the launcher's open store image with its expected digest.
/// The launcher consumes the private startup environment before handing either to the runtime.
///
/// `native` is the program's native library start mode when its start names one
/// (`BLAZE_LAUNCH_NATIVE`, [`parse_native_start`]; the parent's rule is wire/run.rs `Down::Native`'s):
/// under [`NativeStart::Eager`], the control thread reads frames until its `Native`, at most
/// [`NATIVE_WAIT_MS`], loads the library from `source`'s folder (`dlopen`, its words and
/// pointer cells filled) BEFORE the entry's thunk is handed here, and this thread runs the
/// library's initializers ([`crate::native_lib::run_inits`]) before the entry is called; under
/// [`NativeStart::Lazy`], the entry starts immediately and the library loads on demand if the
/// parent sends `Down::Native` for that exact record mid-run. `None`: nothing waits and nothing
/// is opened.
#[cfg(unix)]
#[expect(clippy::too_many_arguments, reason = "the run's edge: each argument one handle or fact of it")]
pub fn run<S: RecordSource + RecordFiles + Sync, B: Bind + Send>(
    fd: std::os::fd::OwnedFd,
    source: &S,
    entry: CodeSymbol,
    native: Option<NativeStart>,
    boot_image: Option<(std::fs::File, &[u8])>,
    handed: Handed,
    bind: B,
    end: End,
    alloc: blaze_own::SharedAlloc<'static>,
) -> Result<i32, RunModeError> {
    use std::os::fd::AsRawFd;

    if cfg!(not(any(target_arch = "aarch64", all(target_arch = "x86_64", target_os = "linux")))) {
        return Err(RunModeError::NotBuilt { what: "run mode off arm64 and x86-64 Linux" });
    }
    let raw = fd.as_raw_fd();
    // Capture process `argc`/`argv` once before guest execution starts so eager initializers,
    // lazy initializers (allocation-free in `table::resolve`), and `Handed::CMain` all share the
    // exact same argument array.
    let (argc, argv) = match handed {
        Handed::Comptime(args) => (args.argc, args.argv),
        Handed::CMain => process_args(),
        Handed::Unit | Handed::Hosted(_) => {
            if cfg!(target_os = "linux") {
                process_args()
            } else {
                (0, core::ptr::null())
            }
        }
    };
    // Raise Linux `RLIMIT_STACK` up to 64 MiB (safe, never lowers) and check stack headroom
    // while still single-threaded before spawning `blaze-run-control`.
    let _raised = ensure_jit_rlimit_stack();
    let use_large_entry_thread = should_use_large_entry_thread(
        &handed,
        current_thread_stack_bytes(),
        jit_main_thread_forced(),
    );
    // Register the Linux `atexit` teardown barrier BEFORE any guest `dlopen`, initializers, or
    // `main` run so glibc's LIFO `__exit_funcs` stack executes all guest `atexit` handlers first
    // (with `blaze-run-control` still alive to resolve lazy stubs) and quiesces `blaze-run-control`
    // strictly BEFORE `_dl_fini()` destroys `libgcc_s`'s unwind btrees (`release_registered_frames`).
    crate::table::register_exit_quiesce();
    let eager_native = matches!(native, Some(NativeStart::Eager(_)));
    let open_ask: crate::sys::Handoff<Option<RecordId>> = crate::sys::Handoff::new();
    let open_ans: crate::sys::Handoff<Result<crate::native_lib::DlNatives, RunModeError>> = crate::sys::Handoff::new();
    let ready: crate::sys::Handoff<Ready> = crate::sys::Handoff::new();
    let open_bridge = eager_native.then_some((&open_ask, &open_ans));
    // A control panic must not retire entries while the guest still has live frames.
    let registry = personality::run_registry(alloc)?;
    thread::scope(|scope| {
        let control = std::thread::Builder::new()
            .name("blaze-run-control".to_owned())
            .spawn_scoped(scope, || control(&registry, raw, source, entry, native, boot_image, bind, alloc, open_bridge, &ready));
        let Ok(control) = control else {
            return Err(RunModeError::Thread { what: "control" });
        };
        if eager_native {
            if let Some(record) = open_ask.take() {
                // Run `dlopen` on the initial thread so any `DT_NEEDED` dependency constructors
                // execute on the initial thread before `main`.
                open_ans.put(crate::native_lib::DlNatives::open_record(source.folder(), record));
            }
        }
        // The wait "run mode: the entry's stub written": the control thread answers at once,
        // with the thunk or with why it has none (and then returns, so the scope's join ends).
        let (thunk, shared, loaded) = ready.take()?;

        struct SendEntry {
            handed: Handed,
            argv: *const *const core::ffi::c_char,
        }
        // SAFETY: The scoped thread joins before the host can drop its table. HostTableAt
        // permits callbacks there. Only the guest accesses the leaked process arguments
        // after transfer, with initializers before main. Unit may carry a null argv.
        // ComptimeArgs permits shared reads and its entry stays on the installing thread.
        unsafe impl Send for SendEntry {}

        let shared_ref = &shared;
        let entry_registry = std::sync::Arc::clone(&registry);
        let run_entry = move |entry_args: SendEntry| -> Result<EntryExit, RunModeError> {
            let adopted = match crate::threads::adopt_scoped(shared_ref) {
                Ok(adopted) => adopted,
                Err(_) => stop_with(format_args!("blaze: the program could not start: pthread_key_create failed")),
            };
            let adopted = adopted.with_run(entry_registry);
            let _exit_quiesce = shared_ref.arm_exit_quiesce();
            // A dedicated thread runs guest TLS destructors after this closure
            // returns, including after initializer failure or guest unwind.
            // Keep its mutator and registry live until pthread teardown.
            let adopted = if use_large_entry_thread {
                adopted.defer_until_thread_exit();
                None
            } else {
                Some(adopted)
            };
            // The native library's initializers, on this entry thread, after the entry is numbered
            // and before it is called (native_lib.rs step 5): an executable's order. They may call
            // Rust words: each is a slot's thunk, served by the control thread, already in its loop.
            if let Some(loaded) = loaded {
                if let Err(why) = crate::native_lib::run_inits_with(loaded, argc, entry_args.argv) {
                    drop(adopted);
                    return Err(why);
                }
            }
            let exit = call_entry_with(thunk, entry_args.handed, argc, entry_args.argv)?;
            match (exit, end) {
                (EntryExit::Returned(status), End::Exit | End::ExitOrReturnUnwound) => {
                    // Flush hot tier-up counters and real per-slot call-count heat to the parent
                    // socket before `exit(status)` tears down the process, so short CLIs (< 50 ms)
                    // emit `TierUpUp::Request` and `TierUpUp::Heat` reliably (Rule 18 bounded).
                    shared_ref.flush_and_wait(core::time::Duration::from_millis(50));
                    // The entry thread stays a mutator to the end: `exit` runs the program's
                    // `atexit` functions and TLS destructors, which are its code and may trigger
                    // demand-compilation through the live control thread.
                    exit_guest(status)
                }
                (EntryExit::Unwound, End::Exit) => {
                    // An uncaught guest panic unwound out of the entry (for instance a failing
                    // `#[test]` entered via `Handed::Unit`): guest destructors and the guest panic
                    // hook have already run. End the process cleanly with `SIGABRT` rather than
                    // letting the guest exception cross into `thread::scope`'s host
                    // `catch_unwind` (whose `panic_unwind` has a different `CANARY` and aborts with
                    // `"Rust cannot catch foreign exceptions"`).
                    crate::observe::abort_process()
                }
                (EntryExit::Returned(status), End::Return) => {
                    // Flush hot counters & real call counts before stopping the control thread.
                    shared_ref.flush_and_wait(core::time::Duration::from_millis(50));
                    // Leave the sampler and drop the mutator before signalling `control` to stop.
                    drop(adopted);
                    Ok(EntryExit::Returned(status))
                }
                (EntryExit::Unwound, End::Return | End::ExitOrReturnUnwound) => {
                    drop(adopted);
                    Ok(EntryExit::Unwound)
                }
            }
        };

        let entry_args = SendEntry { handed, argv };
        let outcome = if use_large_entry_thread {
            // macOS defaults the OS main thread to 8 MiB (non-growable post-exec), which large
            // lazy-JIT frames or deep recursive passes (`blaze-scripts ratchets`) can overflow
            // with `si_addr == sp`. Execute guest `main()` on a dedicated 64 MiB stack thread.
            thread::scope(|entry_scope| {
                let entry_thread = thread::Builder::new()
                    .name("blaze-jit-main".to_owned())
                    .stack_size(JIT_ENTRY_STACK_BYTES)
                    .spawn_scoped(entry_scope, move || run_entry(entry_args));
                match entry_thread {
                    Ok(handle) => match handle.join() {
                        Ok(res) => res,
                        Err(_) => Err(RunModeError::Thread { what: "jit entry (panicked)" }),
                    },
                    Err(_) => Err(RunModeError::Thread { what: "jit entry (64 MiB stack)" }),
                }
            })
        } else {
            run_entry(entry_args)
        };

        shared.stop();
        if control.join().is_err() {
            return Err(RunModeError::Thread { what: "control (it panicked while stopping)" });
        }
        match outcome? {
            EntryExit::Returned(status) => Ok(status),
            EntryExit::Unwound => Err(RunModeError::Unwound),
        }
    })
}

/// The process's own `argc` and `argv`, built in `blaze_launch::KEPT` for the process's life
/// and shared by `Handed::CMain` and Linux native-library initializers (`native_lib::run_inits`).
#[cfg(unix)]
pub(crate) fn process_args() -> (core::ffi::c_int, *const *const core::ffi::c_char) {
    use core::ffi::{c_char, c_int};
    use std::os::unix::ffi::OsStringExt;

    // The program's `argv`, leaked for its life (it is the process's).
    let alloc = PROCESS_ALLOC.handle();
    let mut args = guard(cap::Vec::<*const c_char>::new(), alloc);
    for arg in std::env::args_os() {
        match std::ffi::CString::new(arg.into_vec()) {
            Ok(it) => with alloc = alloc { args.get_mut().0.push(it.into_raw().cast_const()); },
            Err(_) => stop_with(format_args!("blaze: an argument of this process has a NUL in it")),
        }
    }
    let argc = c_int::try_from(args.as_slice().len())
        .unwrap_or_else(|_| stop_with(format_args!("blaze: {} arguments exceed C argc", args.as_slice().len())));
    with alloc = alloc { args.get_mut().0.push(core::ptr::null()); }
    // C main may modify the array. Preserve write access through the const ABI view.
    let (args, _) = args.dismiss();
    let (argv, _, _) = args.into_raw_parts();
    (argc, argv.as_ptr().cast_const())
}

/// How the program's entry ended when called from the launcher's run thread.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum EntryExit {
    /// Returned normally with the `i32` process exit status.
    Returned(i32),
    /// Unwound out of the entry via an uncaught guest exception.
    Unwound,
}

/// Calls the entry's thunk on this thread with what `handed` holds: [`EntryExit::Returned`]
/// with the `i32` the process exits with, or [`EntryExit::Unwound`] when an uncaught guest
/// exception unwound out of the entry. Every form's status is the same rule (the in-process
/// runner's, blaze-ladder place.rs `Placed::call`): `fn()` gives 0, and an `i32`-returning
/// entry's value is handed to `exit` whole, whose status the parent sees as its low 8 bits. A
/// hosted program that calls its table's `exit` never returns here: the host's `exit` (bstd
/// hosting.rs) writes what its streams hold and ends the process with that status, the same low
/// 8 bits.
///
/// The guest runs its own `std` and `panic_unwind` (with its own `CANARY` static). Wrapping the
/// call in `core::intrinsics::catch_unwind` installs a raw catch-all landing pad at the
/// host/guest boundary so phase 2 runs all guest destructors cleanly and stops the unwind here
/// without invoking host `panic_unwind::__rust_panic_cleanup` (which would reject the guest's
/// `CANARY` with `"fatal runtime error: Rust cannot catch foreign exceptions, aborting"`) or
/// `_Unwind_DeleteException` (which would invoke guest `__rust_drop_panic`).
#[cfg(all(test, unix))]
fn call_entry(thunk: u64, handed: Handed) -> EntryExit {
    let (argc, argv) = match handed {
        Handed::CMain => process_args(),
        Handed::Unit | Handed::Hosted(_) | Handed::Comptime(_) => (0, core::ptr::null()),
    };
    call_entry_with(thunk, handed, argc, argv).expect("valid test entry")
}

fn call_entry_with(thunk: u64, handed: Handed, argc: core::ffi::c_int, argv: *const *const core::ffi::c_char) -> Result<EntryExit, RunModeError> {
    use core::ffi::{c_char, c_int, c_void};

    enum Call {
        Hosted { entry: extern "C-unwind" fn(*const c_void) -> c_int, table: *const c_void },
        Unit { entry: extern "C-unwind" fn() },
        Main { entry: extern "C-unwind" fn(c_int, *const *const c_char) -> c_int, argc: c_int, argv: *const *const c_char },
    }

    struct State {
        call: Call,
        status: i32,
    }

    // SAFETY: The intrinsic must pass the original, exclusively borrowed State pointer.
    unsafe fn do_call(data: *mut State) {
        // SAFETY: call_entry_with passes its aligned, initialized local to this single
        // synchronous callback and does not access it until catch_unwind returns.
        let state = unsafe { &mut *data };
        state.status = match state.call {
            Call::Hosted { entry, table } => entry(table),
            Call::Unit { entry } => {
                entry();
                0
            }
            Call::Main { entry, argc, argv } => entry(argc, argv),
        };
    }

    // SAFETY: This empty callback cannot unwind or dereference either pointer.
    // Leaving the exception untouched avoids host `__rust_panic_cleanup` (foreign
    // `CANARY`) and `_Unwind_DeleteException` (guest `__rust_drop_panic`).
    unsafe fn do_catch(_data: *mut State, _exception: *mut u8) {}

    let entry_addr = core::num::NonZeroU64::new(thunk)
        .ok_or(RunModeError::NotBuilt { what: "null guest entry thunk" })?;
    let call = match handed {
        Handed::Hosted(table) => {
            // SAFETY: `thunk` is the entry slot's thunk, in a mapping never unmapped (or, in a
            // test, a function of this form); the function there is bstd's hosted entry,
            // `extern "C-unwind" fn(*const HostTable) -> i32` (the form the parent named,
            // `hosted:`), compiled when this first call fires its stub. `table` lives across
            // the call and every later reach of the program (`HostTableAt::new`'s contract).
            let entry: extern "C-unwind" fn(*const c_void) -> c_int = unsafe { core::mem::transmute(entry_addr) };
            Call::Hosted { entry, table: table.0.as_ptr().cast_const() }
        }
        Handed::Unit => {
            // SAFETY: `thunk` is the entry slot's thunk, in a mapping never unmapped; the
            // function there is a guest `fn()` (which may unwind on panic), compiled when this
            // first call fires its stub.
            let entry: extern "C-unwind" fn() = unsafe { core::mem::transmute(entry_addr) };
            Call::Unit { entry }
        }
        Handed::CMain => {
            // SAFETY: The live entry thunk targets C main with this signature.
            // process_args supplies argc writable strings and a trailing null pointer.
            let entry: extern "C-unwind" fn(c_int, *const *const c_char) -> c_int =
                unsafe { core::mem::transmute(entry_addr) };
            Call::Main { entry, argc, argv }
        }
        Handed::Comptime(args) => {
            // SAFETY: as for `CMain` (the form the parent named, `comptime:`); `args` holds the
            // host's arguments, live for the process (`ComptimeArgs::new`'s contract).
            let entry: extern "C-unwind" fn(c_int, *const *const c_char) -> c_int =
                unsafe { core::mem::transmute(entry_addr) };
            Call::Main { entry, argc: args.argc, argv: args.argv }
        }
    };

    let mut state = State { call, status: 0 };
    // SAFETY: `state` is a live, aligned local; `do_call` accesses it only during this call;
    // `do_catch` never unwinds.
    let unwound = unsafe { core::intrinsics::catch_unwind(do_call, &raw mut state, do_catch) };
    Ok(if unwound { EntryExit::Unwound } else { EntryExit::Returned(state.status) })
}

/// Counts the thread events the run mode does not act on (births, ends, reports: it retires
/// nothing before tiers, piece 14), so a hang's report can say how many there were.
static THREAD_EVENTS: AtomicU64 = AtomicU64::new(0);

#[cfg(unix)]
pub use crate::bundle_mmap::{BundleStamp, BundleVerifyOutcome};

/// The launcher passes the mapping and proof separately. Share ownership of
/// the immutable snapshot so the proof pins the exact bytes it authenticated.
#[cfg(unix)]
pub struct MmapBundleSlice(std::rc::Rc<crate::bundle_mmap::MmapBundleSlice>);

#[cfg(unix)]
impl MmapBundleSlice {
    pub fn map_fd(fd: blaze_sys::Fd, offset: u64, len: usize, page: usize) -> Result<Self, blaze_sys::Errno> {
        let mapping = crate::bundle_mmap::MmapBundleSlice::map_fd(fd, offset, len, page)?;
        Ok(Self(std::rc::Rc::new(mapping)))
    }
}

#[cfg(unix)]
pub struct VerifiedBundleProof(std::rc::Rc<crate::bundle_mmap::MmapBundleSlice>);

#[cfg(unix)]
impl VerifiedBundleProof {
    /// The outcome describes only the boot marker. Even on a marker hit we
    /// authenticate the exact snapshot consumed by entry and native loading.
    pub fn verify_or_reuse_boot_marker(
        slice: &MmapBundleSlice,
        trailer: &blaze_export::bundle::Trailer,
        stamp: Option<BundleStamp>,
        cache_dir: Option<&[u8]>,
        force_verify: bool,
    ) -> Result<(Self, BundleVerifyOutcome), blaze_export::bundle::BundleError> {
        let (_, outcome) = crate::bundle_mmap::VerifiedBundleProof::verify_or_reuse_boot_marker(
            &slice.0, trailer, stamp, cache_dir, force_verify,
        )?;
        // Both hashed outcomes already checked this immutable mapping.
        if outcome == BundleVerifyOutcome::ReusedBootMarker {
            trailer.verify(slice.0.as_bytes())?;
        }
        Ok((Self(std::rc::Rc::clone(&slice.0)), outcome))
    }

    fn archive(&self, bundle: &MmapBundleSlice) -> Result<blaze_launch::bundle_archive::BundleArchiveView<'_>, RunModeError> {
        if !std::rc::Rc::ptr_eq(&self.0, &bundle.0) {
            return Err(RunModeError::BootImage { why: "bundle mapping differs from verified snapshot" });
        }
        blaze_launch::bundle_archive::BundleArchiveView::decode(self.0.as_bytes())
            .map_err(RunModeError::BundleArchive)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ImageLoadMode {
    ParentDriven,
    #[cfg(unix)]
    BundleAll,
    #[cfg(unix)]
    BundleHot,
}

impl ImageLoadMode {
    fn is_hot_bundle(self) -> bool {
        match self {
            Self::ParentDriven => false,
            #[cfg(unix)]
            Self::BundleAll => false,
            #[cfg(unix)]
            Self::BundleHot => true,
        }
    }

    fn requires_placed_slot(self, mandatory: bool) -> bool {
        match (self, mandatory) {
            (Self::ParentDriven, _) => false,
            #[cfg(unix)]
            (Self::BundleAll, _) => true,
            #[cfg(unix)]
            (Self::BundleHot, mandatory) => mandatory,
        }
    }
}

/// Reads the entry symbol and calling convention of a verified `BZBA01` bundle archive payload.
///
/// The launcher retains the mapping until handoff. Only the snapshot is trusted.
#[cfg(unix)]
pub fn bundle_start(bundle: &MmapBundleSlice, proof: &VerifiedBundleProof) -> Result<Start, RunModeError> {
    bundle_entry(proof.archive(bundle)?.boot_image())
}

#[cfg(unix)]
fn bundle_entry(boot: &[u8]) -> Result<Start, RunModeError> {
    let (flags, entry) = boot_image_rt::image_header(boot)?;
    let form = match flags & (blaze_launch::BUNDLE_C_MAIN_IMAGE_FLAG | blaze_launch::BUNDLE_HOSTED_IMAGE_FLAG) {
        0 => EntryForm::Unit,
        blaze_launch::BUNDLE_C_MAIN_IMAGE_FLAG => EntryForm::CMain,
        blaze_launch::BUNDLE_HOSTED_IMAGE_FLAG => EntryForm::Hosted,
        _ => return Err(RunModeError::BootImage { why: "BZEX01 names two bundled entry calling conventions" }),
    };
    Ok(Start { entry, form })
}

/// Installs a complete `BZBA01` bundle archive (embedded native libraries + `BZEX01` boot image)
/// and runs its entry on the initial thread.
///
/// Consumes the same authenticated snapshot used to choose the entry convention.
/// Embedded native libraries are verified by full 32-byte BLAKE3
/// digest, materialized into a user-private cache slot (or sealed Linux memfd), and opened before
/// `BZEX01` rebasing so symbol resolution order matches `blaze run`.
#[cfg(unix)]
pub fn run_bundle(
    bundle: MmapBundleSlice,
    proof: VerifiedBundleProof,
    start: Start,
    handed: Handed,
    queue: blaze_own::SharedAlloc<'static>,
) -> Result<core::convert::Infallible, RunModeError> {
    let (entry_argc, entry_argv, init_argc, init_argv) = match (start.form, handed) {
        (EntryForm::CMain, Handed::CMain) => {
            let (argc, argv) = process_args();
            (argc, argv, argc, argv)
        }
        (EntryForm::Unit, Handed::Unit) | (EntryForm::Hosted, Handed::Hosted(_)) => {
            if cfg!(target_os = "linux") {
                let (argc, argv) = process_args();
                (0, core::ptr::null(), argc, argv)
            } else {
                (0, core::ptr::null(), 0, core::ptr::null())
            }
        }
        (EntryForm::Unit, Handed::Hosted(_) | Handed::CMain | Handed::Comptime(_))
        | (EntryForm::CMain, Handed::Hosted(_) | Handed::Unit | Handed::Comptime(_))
        | (EntryForm::Hosted, Handed::Unit | Handed::CMain | Handed::Comptime(_))
        | (EntryForm::Comptime, Handed::Unit | Handed::CMain | Handed::Hosted(_) | Handed::Comptime(_)) => {
            return Err(RunModeError::BootImage { why: "BZEX01 entry calling convention disagrees with arguments" });
        }
    };
    let archive = proof.archive(&bundle)?;
    drop(bundle);
    let boot = archive.boot_image();
    let view = crate::bzex::BzexView::verify(boot).map_err(boot_image_rt::map_bzex_err)?;
    if bundle_entry(boot)? != start {
        return Err(RunModeError::BootImage { why: "BZEX01 entry changed after bundle verification" });
    }
    let image_mode = if view.header.flags & blaze_launch::BUNDLE_HOT_IMAGE_FLAG != 0 {
        ImageLoadMode::BundleHot
    } else {
        ImageLoadMode::BundleAll
    };
    let unwind = personality::run_registry(queue)?.writer().map_err(RunModeError::Unwinder)?;
    let alloc = queue.local();
    let mut memory = NativeMemory::new_with_image_mode(LauncherOwn::for_bundle(Dlsym), alloc, queue, unwind, image_mode)?;
    let mut mode = RunMode::new(alloc);
    let mut acts = guard(cap::Vec::new(), alloc);
    let slot = mode.start(start.entry, &mut acts)?;

    let opened_natives = crate::bundle_native::load_bundle_natives(
        &archive,
        blaze_launch::bundle_archive::host_target_triple(),
        crate::bundle_native::DigestCheck::Verify,
    )?;
    let primary_native = if let Some(opened) = opened_natives {
        memory.natives = Some(opened.natives);
        opened.primary_index.zip(opened.primary_record)
    } else {
        None
    };

    boot_image_rt::load_image(crate::embed::BootImage::Bytes(view), start.entry, &mut mode, &mut memory, image_mode, |_| Ok(()))?;

    let loaded_inits = if let Some((primary_idx, primary_record)) = primary_native {
        let entry = archive
            .native(primary_idx)
            .ok_or(RunModeError::BootImage { why: "BZBA01 primary native entry out of range" })?;
        // BundleArchiveView::decode bounds the whole archive by MOST_NATIVE_WORDS.
        let mut word_slots = guard(with alloc = alloc { cap::Vec::with_capacity(entry.word_count()) }, alloc);
        for wi in 0..entry.word_count() {
            let sym = entry
                .word(wi)
                .ok_or(RunModeError::BootImage { why: "BZBA01 native word out of range" })?;
            let &word_slot = mode
                .slots
                .declared
                .get(&sym)
                .ok_or(RunModeError::BootImage { why: "BZBA01 native word symbol missing from BZEX01" })?;
            if memory.shared.bundle_cold_symbol(Slot(word_slot.0)).is_some() {
                return Err(RunModeError::BootImage { why: "BZBA01 native word points to an unplaced BZEX01 slot" });
            }
            with alloc = alloc { word_slots.get_mut().0.push(crate::native_lib::NativeWordSlot { slot: word_slot, is_new: false }); }
        }
        let mut natives = memory
            .natives
            .take()
            .ok_or(RunModeError::BootImage { why: "BZBA01 native library handle missing before word binding" })?;
        let loaded = match crate::native_lib::NativeLoad::start(
            primary_record,
            word_slots.as_slice(),
            &mut natives,
            &mut memory,
        ) {
            Ok(loaded) => loaded,
            Err(RunModeError::Native(NativeError::Open { record })) => {
                return Err(RunModeError::Native(crate::native_lib::open_refused(record, natives.said())));
            }
            Err(why) => return Err(why),
        };
        memory.natives = Some(natives);
        Some(loaded)
    } else {
        None
    };

    drop(proof);
    drop(mode);
    drop(acts);

    if let Some(loaded) = loaded_inits {
        crate::native_lib::run_inits_with(loaded, init_argc, init_argv)?;
    }

    match call_entry_with(memory.thunk(slot), handed, entry_argc, entry_argv)? {
        EntryExit::Returned(status) => exit_guest(status),
        EntryExit::Unwound => crate::observe::abort_process(),
    }
}

#[cfg(unix)]
fn exit_guest(status: i32) -> ! {
    // Keep every code mapping live while C exit runs the guest's atexit handlers.
    #[cfg(target_os = "macos")]
    blaze_sys::posix::signal::exit(status);
    #[cfg(target_os = "linux")]
    // SAFETY: C exit accepts any int. The entry thread retains guest code and runtime
    // state for atexit handlers until exit terminates the process without returning.
    unsafe { blaze_sys::posix::signal::exit(status) }
}

/// What the control thread hands the first thread: the entry's thunk, the words' owner and the
/// native library loaded (its initializers are the first thread's to run), or why the program
/// cannot start.
type Ready = Result<(u64, std::sync::Arc<crate::table::Shared>, Option<crate::native_lib::Loaded>), RunModeError>;

struct ReadyGuard<'a> {
    ready: Option<&'a crate::sys::Handoff<Ready>>,
}

impl<'a> ReadyGuard<'a> {
    fn new(ready: &'a crate::sys::Handoff<Ready>) -> Self {
        Self { ready: Some(ready) }
    }

    fn send(&mut self, value: Ready) {
        if let Some(slot) = self.ready.take() {
            slot.put(value);
        }
    }
}

impl Drop for ReadyGuard<'_> {
    fn drop(&mut self) {
        if let Some(slot) = self.ready.take() {
            slot.put(Err(RunModeError::Thread {
                what: "control (exited before ready)",
            }));
        }
    }
}

/// How long the control thread waits for the parent's `Native` when the start names a library
/// (rule 18): matches the 60 s cold-start wait bound so large JIT hosts (e.g. `blaze` itself
/// opening a multi-GB store + native C library image) never fail spuriously at 10 s; past this
/// the start is refused ([`NativeError::NotSent`]).
pub const NATIVE_WAIT_MS: u64 = 60_000;

/// A record's id from its 64 lowercase or uppercase hex digits (BLAZE_LAUNCH_NATIVE's value).
pub fn parse_record(hex: &[u8]) -> Result<RecordId, EntryRefused> {
    if hex.len() != 64 {
        return Err(EntryRefused { why: "the record is not 64 hex digits" });
    }
    let Ok(id) = blaze_hex::decode_array::<32>(hex) else {
        return Err(EntryRefused { why: "the record holds a character that is no hex digit" });
    };
    Ok(RecordId(id))
}

/// Whether the control thread expects a `Down::Native` from the parent, and when.
enum NativeExpect {
    None,
    Eager { record: RecordId, since: Nanos },
    Lazy { record: RecordId },
}

impl NativeExpect {
    fn check_ready(&self, now: Nanos, closed: bool) -> Result<(), RunModeError> {
        // EOF is the reader's last event. Waiting for a subsequent timer tick
        // would strand both the eager opener and the entry handoff forever.
        if let Self::Eager { since, .. } = self {
            if closed || now.0.saturating_sub(since.0) >= NATIVE_WAIT_MS * 1_000_000 {
                return Err(RunModeError::Native(NativeError::NotSent { bound_ms: NATIVE_WAIT_MS }));
            }
        }
        Ok(())
    }
}

/// Match a wake to its stub row without searching and shifting all remaining
/// waiters. Unregistered threads share id zero, so preserve FIFO within a key.
#[derive(Default)]
struct WaitRows {
    rows: std::collections::BTreeMap<(u32, u64), (u32, std::collections::VecDeque<u32>)>,
}

impl WaitRows {
    fn push(&mut self, slot: SlotId, thread: Thread, row: u32) {
        self.rows.entry((slot.0, thread.0))
            .and_modify(|(_, more)| more.push_back(row))
            .or_insert_with(|| (row, std::collections::VecDeque::new()));
    }

    // FirstCall coalesces repeated fires into one wake per (slot, thread).
    // Each anonymous caller and each nested signal still owns a separate stub row.
    fn wake(&mut self, slot: SlotId, thread: Thread, mut answer: impl FnMut(u32)) -> bool {
        let Some((first, more)) = self.rows.remove(&(slot.0, thread.0)) else {
            return false;
        };
        answer(first);
        for row in more {
            answer(row);
        }
        true
    }

    fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    fn lose_all(&mut self, shared: &crate::table::Shared) {
        for (first, more) in core::mem::take(&mut self.rows).into_values() {
            for row in core::iter::once(first).chain(more) {
                shared.waiters.answer(row, crate::stub_wait::Answer::Lost);
            }
        }
    }
}

/// Ensures the initial thread waiting on `open_ask` for an eager native library is always woken
/// with `None` if `control` returns early before reaching `Act::Native`.
struct EagerOpenGate<'a> {
    bridge: Option<(&'a crate::sys::Handoff<Option<RecordId>>, &'a crate::sys::Handoff<Result<crate::native_lib::DlNatives, RunModeError>>)>,
}

impl<'a> EagerOpenGate<'a> {
    fn open(&mut self, record: RecordId) -> Option<Result<crate::native_lib::DlNatives, RunModeError>> {
        let (ask, ans) = self.bridge.take()?;
        ask.put(Some(record));
        Some(ans.take())
    }
}

impl Drop for EagerOpenGate<'_> {
    fn drop(&mut self) {
        if let Some((ask, _)) = self.bridge.take() {
            ask.put(None);
        }
    }
}

/// The control thread: maps the run's memory (its tables are in the run's allocator, which
/// stays on this thread), starts the socket's reader, writes the entry's stub, then is the one
/// writer of code and words for the life of the process.
#[cfg(unix)]
struct ReaderGuard<'a, F: FnOnce()> {
    fd: i32,
    shared: &'a crate::table::Shared,
    join: Option<F>,
}

#[cfg(unix)]
impl<F: FnOnce()> Drop for ReaderGuard<'_, F> {
    fn drop(&mut self) {
        self.shared.stop();
        #[cfg(target_os = "linux")]
        match blaze_sys::linux::shutdown(
            blaze_sys::Fd::new(self.fd),
            blaze_sys::linux::Shutdown::Read,
        ) {
            Ok(()) | Err(blaze_sys::Errno::NotConn | blaze_sys::Errno::BadF | blaze_sys::Errno::Inval) => {}
            Err(err) => drop(err),
        }
        #[cfg(not(target_os = "linux"))]
        let _ = self.fd;
        if let Some(join) = self.join.take() {
            join();
        }
    }
}

#[cfg(unix)]
use crate::stub_wait::Answer;
#[cfg(unix)]
use crate::table::Event as Queued;

#[cfg(unix)]
#[expect(clippy::too_many_arguments, reason = "receives the run's handoffs, optional boot image path, and eager native open bridge")]
fn control<S: RecordSource + RecordFiles, B: Bind>(
    registry: &std::sync::Arc<crate::unwind_reg::RunRegistry>,
    fd: i32,
    source: &S,
    entry: CodeSymbol,
    native: Option<NativeStart>,
    boot_image: Option<(std::fs::File, &[u8])>,
    bind: B,
    alloc: blaze_own::SharedAlloc<'static>,
    open_bridge: Option<(&crate::sys::Handoff<Option<RecordId>>, &crate::sys::Handoff<Result<crate::native_lib::DlNatives, RunModeError>>)>,
    ready: &crate::sys::Handoff<Ready>,
) {
    // Declared FIRST so it drops LAST, after `ReaderGuard`, `waiting`, `acts`, `mode`, and
    // `memory` have finished tearing down — guaranteeing no `__register_frame` or heap write
    // from `blaze-run-control` / `blaze-run-read` can overlap `_dl_fini()` -> `btree_destroy()`.
    let mut _exit_guard: Option<crate::table::ControlExitGuard> = None;
    let mut open_gate = EagerOpenGate { bridge: open_bridge };

    let mut ready = ReadyGuard::new(ready);
    let unwind = match registry.writer() {
        Ok(unwind) => unwind,
        Err(why) => return ready.send(Err(RunModeError::Unwinder(why))),
    };
    let queue = alloc;
    let alloc = alloc.local();
    let mut memory = match NativeMemory::new(bind, alloc, queue, unwind) {
        Ok(memory) => memory,
        Err(why) => return ready.send(Err(why)),
    };
    // The crash report tells the parent where the program struck on this socket (its frame
    // and `send`'s never interleave: `fault_report::hold_channel`).
    let _channel = match fault_report::scoped_channel(fd) {
        Ok(guard) => guard,
        Err(why) => return ready.send(Err(why)),
    };
    let shared = std::sync::Arc::clone(&memory.shared);
    _exit_guard = Some(shared.enter_control_thread());
    let reader_shared = std::sync::Arc::clone(&shared);
    let Ok(reader) = std::thread::Builder::new().name("blaze-run-read".to_owned()).spawn(move || read_socket(fd, reader_shared)) else {
        return ready.send(Err(RunModeError::Thread { what: "socket reader" }));
    };
    let _reader_guard = ReaderGuard {
        fd,
        shared: &shared,
        join: Some(move || match reader.join() {
            Ok(()) => {}
            Err(panic_payload) => drop(panic_payload),
        }),
    };
    let mut mode = RunMode::new(alloc);
    let mut acts = guard(cap::Vec::new(), alloc);
    let entry_symbol = entry;
    let entry = match mode.start(entry_symbol, &mut acts) {
        Ok(entry) => entry,
        Err(why) => return ready.send(Err(why)),
    };
    if let Some((file, image_digest)) = boot_image {
        acts.get_mut().0.clear();
        if let Err(why) = boot_image_rt::load_boot_image(
            file, Some(image_digest), entry_symbol, &mut mode, &mut memory, |memory| {
                if let Some(start) = native {
                    open_native_for_boot_image(start, source, &mut open_gate, memory)?;
                }
                Ok(())
            },
        ) {
            return ready.send(Err(why));
        }
    } else {
        memory.begin_code_batch();
        for &act in acts.as_slice().iter() {
            let Act::Stub { slot } = act else { continue };
            if let Err(why) = memory.stub(slot) {
                // Close the batch even after a failed stub. Ready carries the first error.
                let _ = memory.finish_code_batch();
                return ready.send(Err(why));
            }
        }
        if let Err(why) = memory.finish_code_batch() {
            return ready.send(Err(why));
        }
        acts.get_mut().0.clear();
    }
    // The entry's thunk goes to the first thread now (for `None` or `NativeStart::Lazy`), or,
    // under `NativeStart::Eager`, once that library is loaded (`Act::Native` below; bounded by
    // `NATIVE_WAIT_MS`, rule 18).
    let mut expect = match native {
        Some(NativeStart::Eager(_)) if cfg!(not(any(target_os = "macos", target_os = "linux"))) => {
            return ready.send(Err(RunModeError::NotBuilt { what: "a program's native library on this platform (NATIVE.md W5)" }));
        }
        Some(NativeStart::Eager(record)) => NativeExpect::Eager { record, since: now() },
        None => NativeExpect::None,
        Some(NativeStart::Lazy(record)) => {
            memory.lazy_native_pending = true;
            NativeExpect::Lazy { record }
        }
    };
    if !matches!(expect, NativeExpect::Eager { .. }) {
        ready.send(Ok((memory.thunk(entry), std::sync::Arc::clone(&shared), None)));
    }
    // Threads waiting in a stub: the slot, the thread, and the stub waiters' row its answer
    // goes to (`Waiters::answer`).
    let mut waiting = WaitRows::default();
    loop {
        // The wait "run mode: the next event" (a stub, the parent's bytes, a tick): bounded by
        // the reader's tick, [`TICK_MS`].
        let event = shared.wait();
        if shared.is_stopping() {
            return;
        }
        let now = now();
        let told = match event {
            Queued::Need { slot, thread, row } => {
                waiting.push(SlotId(slot.0), thread, row);
                mode.on(Event::Tick(now), &mut acts).and_then(|()| mode.on(Event::Fired { thread, slot: SlotId(slot.0) }, &mut acts))
            }
            Queued::Frame(bytes) if bytes.is_empty() => mode.on(Event::Tick(now), &mut acts),
            Queued::Frame(bytes) => mode.on(Event::Frame(&bytes), &mut acts),
            Queued::Closed(_) => mode.on(Event::Closed, &mut acts),
            Queued::Thread(_) => {
                THREAD_EVENTS.fetch_add(1, Ordering::Relaxed);
                Ok(())
            }
            Queued::Flush => {
                // Exit heat is best effort. Send any complete frames even after a
                // packing error, and release the exiting thread even if the parent
                // has already closed its socket. Never retry a partial frame.
                let _ = mode.flush_exit_counters(&mut memory);
                if !mode.outbox().is_empty() {
                    let _ = send(fd, mode.outbox());
                    mode.sent();
                }
                shared.mark_flushed();
                continue;
            }
            Queued::Stop => return,
        };
        if let Err(why) = told {
            stop_with(format_args!("blaze: the program stopped: its code could not come: {why}"));
        }
        // A work list: a placement adds the wakes it makes.
        let mut next = 0;
        while let Some(&act) = acts.get().0.get(next) {
            // If process exit teardown started while draining a speculative publish batch, stop
            // immediately between completed `Act`s so `_dl_fini` is never delayed or raced.
            if shared.is_stopping() {
                return;
            }
            next += 1;
            let carried = match act {
                Act::Stub { slot } => memory.stub(slot),
                Act::Place { slot, record } => mode.place(slot, record, source, &mut memory, Plant::None, &mut acts),
                Act::Promote { slot, record } => mode.promote(slot, record, source, &mut memory, Plant::None),
                Act::InstallOsr { slot, header, record } => mode.install_osr(slot, header, record, source, &mut memory),
                Act::Statics => mode.place_statics(source, &mut memory),
                Act::ThreadLocals => mode.make_thread_locals(&mut memory),
                Act::Hook { slot, kind } => mode.hook(slot, kind, &mut memory),
                Act::HotPatch => mode.apply_hot_patch(source, &mut memory, Plant::None),
                Act::UpdateBlob => mode.apply_update_blob(&mut memory),
                Act::Wake { thread, slot } => {
                    if !waiting.wake(slot, thread, |row| shared.waiters.answer(row, Answer::Bound)) {
                        stop_with(format_args!(
                            "blaze: the run mode woke thread {} in slot {}, which waits there no more: the control thread is out of step",
                            thread.0, slot.0
                        ));
                    }
                    Ok(())
                }
                Act::Stop(Stop::Failed { slot, symbol, why }) => match why {
                    Why::NotBuilt { .. } => stop_with(format_args!(
                        "blaze: the program called function {symbol} (slot {}), which blaze cannot build yet: {}",
                        slot.0,
                        mode.parent_said()
                    )),
                    Why::Refused(_) | Why::Panicked | Why::Overran { .. } | Why::Unresolved { .. } => stop_with(format_args!(
                        "blaze: the program called function {symbol} (slot {}), which has no code: {}",
                        slot.0,
                        WhyText(why)
                    )),
                },
                Act::Stop(Stop::ParentGone { waiting }) => stop_with(format_args!(
                    "blaze: the program's parent (`blaze run`) is gone while {waiting} threads wait for code"
                )),
                // The library the start named (BLAZE_LAUNCH_NATIVE): under Eager, loaded before
                // the entry's thunk is handed over; under Lazy, loaded on demand before placing
                // the first foreign record/datum (any C initializers run lazily on the waking
                // mutator thread before entering the newly bound function). A `Native` the start
                // did not name, or another record than it named, is the parent out of step:
                // stopped by name.
                Act::Native { record } => match core::mem::replace(&mut expect, NativeExpect::None) {
                    NativeExpect::Eager { record: named, .. } if named == record => {
                        match load_eager_native(record, &mut mode, &mut open_gate, &mut memory) {
                            Ok(loaded) => {
                                ready.send(Ok((memory.thunk(entry), std::sync::Arc::clone(&shared), Some(loaded))));
                                Ok(())
                            }
                            Err(why) => return ready.send(Err(why)),
                        }
                    }
                    NativeExpect::Lazy { record: named } if named == record => {
                        load_lazy_native(&mut mode, source, &mut memory)
                            .and_then(|loaded| shared.publish_lazy_inits(loaded).map_err(RunModeError::Native))
                    }
                    NativeExpect::None | NativeExpect::Eager { .. } | NativeExpect::Lazy { .. } => stop_with(format_args!(
                        "blaze: the parent sent native library {record:?}, which this program's start did not name (BLAZE_LAUNCH_NATIVE; NATIVE.md 3.7)"
                    )),
                },
            };
            if let Err(why) = carried {
                stop_with(format_args!("blaze: the program stopped: its code could not come: {why}"));
            }
        }
        // The start's wait for an eager parent `Native`, bounded (rule 18): the reader's tick
        // brings an event at least every TICK_MS, so this is checked while nothing comes.
        if let Err(why) = expect.check_ready(now, mode.closed) {
            return ready.send(Err(why));
        }
        acts.get_mut().0.clear();
        if shared.is_stopping() {
            return;
        }
        if let Err(why) = mode.poll_hot_counters(&mut memory) {
            stop_with(format_args!("blaze: the program stopped: tier-up counter poll failed: {why}"));
        }
        if !mode.outbox().is_empty() {
            if let Err(why) = send(fd, mode.outbox()) {
                stop_with(format_args!("blaze: the program stopped: {why}"));
            }
            mode.sent();
        }
    }
}

/// A failure's words.
struct WhyText(Why);

impl fmt::Display for WhyText {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.0 {
            Why::Refused(findings) => write!(f, "its compile was refused; findings {}", Short(&findings.0)),
            Why::Panicked => f.write_str("its compile panicked (rule 20: this function alone fails)"),
            Why::NotBuilt { what } => write!(f, "not built yet: {what}"),
            Why::Overran { bound } => write!(f, "no answer within {} ms (rule 18)", bound.0 / 1_000_000),
            Why::Unresolved { symbol } => {
                write!(f, "it names function {}, which the program's manifest does not resolve", Short(&symbol.0))
            }
        }
    }
}

#[cfg(unix)]
pub mod bin_remap;
pub mod bind;
pub mod fault_report;
pub mod in_process;
mod native;
#[cfg(all(windows, target_arch = "aarch64"))]
mod arm64_seh;
mod personality;
mod received;
mod thread_locals;
#[cfg(all(test, unix, target_arch = "aarch64"))]
mod hot_patch_tests;

pub use in_process::{
    InProcessBridge, InProcessExit, InProcessHanded, InProcessRecv, run_in_process,
};

/// Carries `Act::Native`: the library `mode` was told opened from `source`'s folder and its words
/// and pointer cells filled ([`RunMode::load_native`] through [`crate::native_lib::DlNatives`]),
/// then kept in `memory` so every C name after it binds through the library's handle. A `dlopen`
/// refusal is typed from its `dlerror` text ([`crate::native_lib::open_refused`]): the first
/// name dyld could not bind, or its words.
///
/// What the load rests on (the review rule's "unsafe resting on an assumption", stated here for
/// the whole load; the calls' own SAFETY comments are in native_lib.rs `DlNatives::open`):
/// - the file is `<the command's home>/.blaze/run/records/<64 hex>` (BLAZE_LAUNCH_STORE, set by
///   the parent from the command's own `HOME`, a folder only its user writes), named by the
///   image record's key, which covers every input of its bytes (rule 21); the parent filed the
///   payload of the store's record there once, the store having checked the record's bytes when
///   it was put (blaze-cli engine_native.rs `send_of`: written once, never rewritten in place);
/// - `dlopen` runs the initializers of the libraries the image loads (libSystem's, already
///   run in this process) and none of the image's own (`__blaze_inits`, run by the first thread
///   before the entry: `run`); all of it runs in THIS process, inside whatever sandbox the
///   parent started it under (for `blaze test`, the test's sandbox), never in the parent;
/// - each word and pointer cell gets the entry thunk of the slot the parent paired with it: a
///   Rust function C calls is assumed to have the ABI the Rust side declared (`extern "C"`
///   with the C prototype's types). Nothing here can check that: neither the image nor the
///   code record carries a type, so a mismatch is the program's own undefined behaviour, as
///   it is under a native link.
fn load_library<S: RecordFiles, B: Bind>(mode: &mut RunMode<'_>, source: &S, memory: &mut NativeMemory<'_, B>) -> Result<crate::native_lib::Loaded, RunModeError> {
    let natives = crate::native_lib::DlNatives::new(source.folder())?;
    load_library_opened(mode, natives, memory)
}

/// Symbols whose runtime semantics depend on a single consistent `__dso_handle` across the run.
const DSO_BOUND_NAMES: [&str; 5] = ["__dso_handle", "pthread_atfork", "__pthread_atfork", "atexit", "at_quick_exit"];

fn is_dso_bound_symbol(name: &str) -> bool {
    DSO_BOUND_NAMES.contains(&name)
}

/// Whether the guest native library handle passed to `load_library_opened_with` is newly opened
/// (must refuse any pre-load DSO-bound symbol binding) or already pre-opened in `memory.natives`
/// before image relocation (in which case every DSO-bound symbol in
/// `memory.outside` was already bound against this exact native library handle).
#[derive(Clone, Copy, PartialEq, Eq)]
enum NativeOpenState {
    Fresh,
    PreopenedForBootImage,
}

fn refuse_prebound_dso_symbols<B: Bind>(memory: &NativeMemory<'_, B>) -> Result<(), RunModeError> {
    // Refuse to install a guest `.so` whose `__dso_handle` would disagree with an already-bound
    // DSO-handle-dependent symbol from before the native library was opened.
    for name in DSO_BOUND_NAMES {
        let sym = CodeSymbol::of_name(name);
        if memory.outside.contains(sym) {
            return Err(RunModeError::NoNativeLibrary { symbol: sym });
        }
    }
    Ok(())
}

fn load_library_opened<B: Bind>(
    mode: &mut RunMode<'_>,
    natives: crate::native_lib::DlNatives,
    memory: &mut NativeMemory<'_, B>,
) -> Result<crate::native_lib::Loaded, RunModeError> {
    load_library_opened_with(mode, natives, memory, NativeOpenState::Fresh)
}

fn load_library_opened_with<B: Bind>(
    mode: &mut RunMode<'_>,
    mut natives: crate::native_lib::DlNatives,
    memory: &mut NativeMemory<'_, B>,
    state: NativeOpenState,
) -> Result<crate::native_lib::Loaded, RunModeError> {
    if state == NativeOpenState::Fresh {
        refuse_prebound_dso_symbols(memory)?;
    }
    let loaded = match mode.load_native(&mut natives, memory) {
        Ok(loaded) => loaded,
        Err(RunModeError::Native(NativeError::Open { record })) => return Err(RunModeError::Native(crate::native_lib::open_refused(record, natives.said()))),
        Err(why) => return Err(why),
    };
    memory.natives = Some(natives);
    memory.lazy_native_pending = false;
    Ok(loaded)
}

/// Pre-opens the native library before image relocation and installs its handle in
/// `memory.natives` so `memory.outside(...)` resolves all native-dylib and framework symbols while
/// rebasing the `BZEX01` slab. The installed [`crate::native_lib::DlNatives`] retains its
/// pre-opened `(record, base)` tag so the later `Act::Native` reuses it without a duplicate
/// `dlopen`.
fn open_native_for_boot_image<S: RecordFiles, B: Bind>(
    start: NativeStart,
    source: &S,
    open_gate: &mut EagerOpenGate<'_>,
    memory: &mut NativeMemory<'_, B>,
) -> Result<(), RunModeError> {
    if cfg!(not(any(target_os = "macos", target_os = "linux", target_os = "windows"))) {
        return Err(RunModeError::NotBuilt {
            what: "a program's native library on this platform (NATIVE.md W5)",
        });
    }
    let natives = match start {
        NativeStart::Eager(record) => match open_gate.open(record) {
            Some(Ok(natives)) => natives,
            Some(Err(why)) => return Err(why),
            None => {
                return Err(RunModeError::NotBuilt {
                    what: "eager native library open bridge missing (cannot open on control thread)",
                });
            }
        },
        NativeStart::Lazy(record) => crate::native_lib::DlNatives::open_record(source.folder(), record)?,
    };
    refuse_prebound_dso_symbols(memory)?;
    memory.natives = Some(natives);
    Ok(())
}

/// Carries `Act::Native` under [`NativeStart::Eager`]: reuses `memory.natives` when already opened
/// before image relocation (skipping duplicate `dlopen`), else opens on the
/// initial thread via `open_gate`, binds `words` thunks + pointer rows, and returns the init list.
fn load_eager_native<B: Bind>(
    record: RecordId,
    mode: &mut RunMode<'_>,
    open_gate: &mut EagerOpenGate<'_>,
    memory: &mut NativeMemory<'_, B>,
) -> Result<crate::native_lib::Loaded, RunModeError> {
    if let Some(natives) = memory.natives.take() {
        return load_library_opened_with(mode, natives, memory, NativeOpenState::PreopenedForBootImage);
    }
    match open_gate.open(record) {
        Some(Ok(natives)) => load_library_opened(mode, natives, memory),
        Some(Err(why)) => Err(why),
        None => Err(RunModeError::NotBuilt {
            what: "eager native library open bridge missing (cannot open on control thread)",
        }),
    }
}

/// Carries `Act::Native` under [`NativeStart::Lazy`]: reuses `memory.natives` when already opened
/// before image relocation (skipping duplicate `dlopen`), else opens from `source`,
/// binds `words` thunks + pointer rows, and checks platform lazy-init constraints.
fn load_lazy_native<S: RecordFiles, B: Bind>(
    mode: &mut RunMode<'_>,
    source: &S,
    memory: &mut NativeMemory<'_, B>,
) -> Result<crate::native_lib::Loaded, RunModeError> {
    if cfg!(not(any(target_os = "macos", target_os = "linux", target_os = "windows"))) {
        return Err(RunModeError::NotBuilt {
            what: "a program's native library on this platform (NATIVE.md W5)",
        });
    }
    let opened = if let Some(natives) = memory.natives.take() {
        load_library_opened_with(mode, natives, memory, NativeOpenState::PreopenedForBootImage)
    } else {
        load_library(mode, source, memory)
    };
    match opened {
        Ok(loaded) if cfg!(target_os = "linux") && loaded.inits > 0 => Err(RunModeError::NotBuilt {
            what: "lazy native library initializers on Linux (images with C initializers must load eagerly)",
        }),
        Ok(loaded) => Ok(loaded),
        Err(why) => Err(why),
    }
}

#[cfg(unix)]
pub use bind::ObservedBind;
pub use bind::{Bind, BindError, Dlsym, LauncherOwn, Table, TableError};
pub use received::SentRefused;
pub use thread_locals::{PendingThreadKey, ThreadKey, x86_64_hosted_root_offset_from_pt_tls};
#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
pub use thread_locals::linux_aarch64_hosted_tls_root;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub use thread_locals::linux_x86_64_hosted_tls_root;

#[cfg(all(test, unix))]
mod bind_tests;
#[cfg(all(test, unix))]
mod entry_tests;
#[cfg(all(test, unix))]
mod fault_code_window_tests;
#[cfg(all(test, unix))]
mod fault_walk_tests;
#[cfg(all(test, unix))]
mod fault_wire_tests;
#[cfg(all(test, unix))]
mod personality_tests;
#[cfg(all(test, unix))]
mod statics_tests;
#[cfg(all(test, unix))]
mod tests;

#[cfg(test)]
mod osr_pin_tests {
    use core::alloc::{AllocError, Allocator, Layout};
    use core::cell::Cell;
    use core::ptr::NonNull;
    use std::rc::Rc;

    use super::pin_osr_fast_record;
    use crate::poll::{MAX_OSR_RECORDS, OsrRegistry};

    #[derive(Clone)]
    struct Counting {
        registry: Rc<OsrRegistry>,
        allocations: Rc<Cell<usize>>,
        live_bytes: Rc<Cell<usize>>,
    }

    // SAFETY: both operations forward the original layout and allocation to the global heap.
    unsafe impl Allocator for Counting {
        fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
            let block = blaze_launch::KEPT.allocate(layout)?;
            self.allocations.set(self.allocations.get() + 1);
            self.live_bytes.set(self.live_bytes.get() + layout.size());
            // Another publisher takes the final slot between the capacity check and registration.
            assert!(self.registry.register_fast_record(1, 1, b"winner"));
            Ok(block)
        }

        // SAFETY: callers must return a live Counting allocation with a fitting layout.
        unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
            self.live_bytes.set(self.live_bytes.get() - layout.size());
            // SAFETY: the caller returns a live block allocated above with this layout.
            unsafe { blaze_launch::KEPT.deallocate(ptr, layout) };
        }
    }

    #[test]
    fn losing_last_record_frees_storage_and_full_registry_skips_allocation() {
        let registry = Rc::new(OsrRegistry::new());
        for i in 0..MAX_OSR_RECORDS - 1 {
            assert!(registry.register_fast_record(10 + crate::wide(i), 1, b"existing"));
        }
        let alloc = Counting {
            registry: registry.clone(),
            allocations: Rc::new(Cell::new(0)),
            live_bytes: Rc::new(Cell::new(0)),
        };
        assert!(!pin_osr_fast_record(&registry, 2, 1, b"loser", alloc.clone()));
        assert_eq!(alloc.allocations.get(), 1);
        assert_eq!(alloc.live_bytes.get(), 0);
        assert_eq!(registry.record_count(), MAX_OSR_RECORDS);
        assert!(!pin_osr_fast_record(&registry, 3, 1, b"full", alloc.clone()));
        assert_eq!(alloc.allocations.get(), 1);
        assert_eq!(alloc.live_bytes.get(), 0);
    }
}

#[cfg(test)]
mod position_tests {
    use super::*;

    #[cfg(target_os = "linux")]
    #[test]
    fn rejected_record_releases_its_mapping() {
        let dir = std::env::temp_dir().join(std::format!("blaze-rejected-{}", std::process::id()));
        std::fs::create_dir(&dir).expect("create record directory");
        let path = dir.join("0".repeat(64));
        std::fs::write(&path, b"bad record").expect("write record");
        let source = Folder::new(dir.as_os_str().as_encoded_bytes());
        let result = source.bytes(RecordId([0; 32]));
        let maps = std::fs::read("/proc/self/maps").expect("read mappings");
        std::fs::remove_file(&path).expect("remove record");
        std::fs::remove_dir(&dir).expect("remove record directory");
        assert!(matches!(result, Err(RunModeError::Hash { .. })));
        let name = path.as_os_str().as_encoded_bytes();
        assert!(!maps.windows(name.len()).any(|window| window == name));
    }

    use blaze_code::record::{PositionField, PositionPart, PositionRow};
    use blaze_launch::wire::List;
    use blaze_tier::record::{BasicDeclares, Emitted, declare, encoded, seal};

    #[test]
    fn wake_matches_slot_and_thread_and_keeps_anonymous_rows_in_order() {
        let mut rows = WaitRows::default();
        rows.push(SlotId(0), Thread(0), 5);
        rows.push(SlotId(1), Thread(0), 7);
        rows.push(SlotId(0), Thread(1), 11);
        rows.push(SlotId(0), Thread(0), 13);
        rows.push(SlotId(0), Thread(1), 17);
        let mut answered = guard(cap::Vec::new(), blaze_own::testing::heap().alloc());
        assert!(!rows.wake(SlotId(1), Thread(1), |row| answered.extend([row])));
        assert!(rows.wake(SlotId(0), Thread(1), |row| answered.extend([row])));
        assert_eq!(answered.as_slice(), &[11, 17]);
        assert!(rows.wake(SlotId(0), Thread(0), |row| answered.extend([row])));
        assert_eq!(answered.as_slice(), &[11, 17, 5, 13]);
        assert!(!rows.wake(SlotId(0), Thread(0), |row| answered.extend([row])));
        assert!(rows.wake(SlotId(1), Thread(0), |row| answered.extend([row])));
        assert_eq!(answered.as_slice(), &[11, 17, 5, 13, 7]);
        assert!(rows.is_empty());
    }

    #[test]
    fn eager_open_fails_on_last_reader_event_without_another_tick() {
        let record = RecordId([7; 32]);
        let eager = NativeExpect::Eager { record, since: Nanos(1) };
        let missing = Err(RunModeError::Native(NativeError::NotSent { bound_ms: NATIVE_WAIT_MS }));
        assert_eq!(eager.check_ready(Nanos(2), false), Ok(()));
        assert_eq!(eager.check_ready(Nanos(2), true), missing);
        assert_eq!(eager.check_ready(Nanos(1 + NATIVE_WAIT_MS * 1_000_000), false), missing);
        assert_eq!(NativeExpect::None.check_ready(Nanos(2), true), Ok(()));
        assert_eq!(NativeExpect::Lazy { record }.check_ready(Nanos(2), true), Ok(()));
    }

    struct Source<'a> {
        record: RecordId,
        bytes: &'a [u8],
    }

    impl RecordSource for Source<'_> {
        fn bytes(&self, id: RecordId) -> Result<&[u8], RunModeError> {
            assert_eq!(id, self.record, "both slots name the same content-addressed record");
            Ok(self.bytes)
        }
    }

    /// A reader observes the resolved relro word when the slot is stored.
    struct MemorySeen {
        next: u64,
        stored: Guarded<'static, cap::Vec<(SlotId, u32)>>,
    }

    impl Default for MemorySeen {
        fn default() -> Self {
            Self { next: 0, stored: guard(cap::Vec::new(), blaze_own::testing::heap().alloc()) }
        }
    }

    impl Memory for MemorySeen {
        fn stub(&mut self, _: SlotId) -> Result<(), RunModeError> { Ok(()) }
        fn word(&self, _: SlotId) -> u64 { unreachable!("no calls") }
        fn address_word(&self, _: SlotId) -> u64 { unreachable!("no function address loads") }
        fn thunk(&self, _: SlotId) -> u64 { unreachable!("no function addresses") }
        fn outside(&mut self, _: RecordId, _: CodeSymbol, _: &str, _: bool) -> Result<Outside, RunModeError> { unreachable!("no C names") }
        fn reserve(&mut self, len: usize, align: usize) -> Result<u64, RunModeError> {
            let at = self.next.next_multiple_of(crate::wide(align));
            self.next = at + crate::wide(len);
            Ok(at)
        }
        fn reserve_hot(&mut self, len: usize, align: usize) -> Result<u64, RunModeError> { self.reserve(len, align) }
        fn carry(&mut self, step: Step, placing: &Placing<'_>) -> Result<(), RunModeError> {
            if step == Step::Store {
                let word = placing.relro.try_into().expect("one source line in relro");
                let (stored, alloc) = self.stored.get_mut();
                with alloc = *alloc { stored.push((placing.slot, u32::from_le_bytes(word))); }
            }
            Ok(())
        }
        fn reserve_data(&mut self, _: usize, _: usize) -> Result<u64, RunModeError> { unreachable!("no writable data") }
        fn static_word(&self, _: u32) -> u64 { unreachable!("no static") }
        fn publish_static(&mut self, _: u32, _: u64, _: &[u8], _: Room) -> Result<(), RunModeError> { unreachable!("no static") }
        fn thread_key(&mut self, _: u64) -> Result<ThreadKey, RunModeError> { unreachable!("no thread local") }
        fn write(&mut self, _: u64, _: &[u8]) -> Result<(), RunModeError> { unreachable!("no thread local") }
    }

    #[test]
    fn outside_rejects_a_mismatched_name_even_for_a_declared_slot() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let symbol = CodeSymbol::of_name("foo");
        let mut code = Emitted::new_in(alloc);
        with alloc = alloc {
            code.code.extend_from_slice(&0xd65f03c0u32.to_le_bytes());
            code.outside("foo");
            code.text[0] = b'b';
        }
        let bytes = encoded(&seal(code).unwrap(), alloc);
        let view = blaze_tier::record::read(bytes.as_slice()).unwrap();
        let record = RecordId([7; 32]);
        let mut mode = RunMode::new(alloc);
        let mut memory = MemorySeen::default();
        let mut binder = Binder {
            record,
            names: Names::Code(view),
            slots: &mut mode.slots,
            statics: &mode.statics,
            thread_locals: &mut mode.thread_locals,
            memory: &mut memory,
            refused: None,
        };
        let refused = Err(RunModeError::Outside {
            record,
            symbol,
            name: CName::new("boo"),
            why: "the outside symbol does not match its C name",
        });
        assert_eq!(binder.outside(symbol, false), refused);
        let (slot, _) = binder.slots.number(symbol).unwrap();
        binder.slots.declared.insert(symbol.0, slot);
        assert_eq!(binder.outside(symbol, true), refused);
        assert!(!binder.slots.bound_outside.contains_key(&symbol.0));
    }

    #[test]
    fn coalesced_positioned_publications_follow_their_placements() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut code = Emitted::new_in(alloc);
        with alloc = alloc {
            code.code.extend_from_slice(&0xd65f03c0u32.to_le_bytes());
            code.relro.extend_from_slice(&[0; 4]);
            code.position_slots.push(PositionRow { part: PositionPart::Relro, at: 0, item: 91, site: 17, field: PositionField::Line });
        }
        declare(&mut code, &BasicDeclares).unwrap();
        let encoded = encoded(&seal(code).unwrap(), alloc);
        let record = RecordId(blaze_blake3::hash(encoded.as_slice()));
        let source = Source { record, bytes: encoded.as_slice() };

        let mut mode = RunMode::new(alloc);
        let mut acts = guard(cap::Vec::new(), alloc);
        let mut memory = MemorySeen::default();
        let pairs = [
            Declared { symbol: WireSymbol([1; 32]), slot: Slot(7) },
            Declared { symbol: WireSymbol([2; 32]), slot: Slot(5) },
        ];
        let mut down = guard(cap::Vec::new(), alloc);
        Down::Declare { pairs: List::of(&pairs) }.encode(1, &mut (&mut down.get_mut().0, alloc)).unwrap();
        mode.on(Event::Frame(down.as_slice()), &mut acts).unwrap();
        for &act in acts.as_slice() {
            let Act::Stub { slot } = act else { panic!("unexpected declaration action {act:?}") };
            memory.stub(slot).unwrap();
        }
        acts.get_mut().0.clear();

        let (a, b) = (SlotId(0), SlotId(1));
        for (slot, thread) in [(a, Thread(1)), (b, Thread(2)), (a, Thread(3))] {
            mode.on(Event::Fired { slot, thread }, &mut acts).unwrap();
        }
        let mut up = mode.outbox();
        for (slot, who) in [(Slot(7), Thread(1)), (Slot(5), Thread(2))] {
            let (frame, took) = split(up).unwrap().unwrap();
            assert!(matches!(Up::decode(frame).unwrap().1, Up::Need { need: Needed::Slot(sent), thread } if sent == slot && thread == who));
            up = &up[took..];
        }
        assert!(up.is_empty(), "a repeat firing shares the outstanding need");
        mode.sent();

        down.get_mut().0.clear();
        // A prepublication and the reply to the need it crossed both arrive for slot 7.
        // Slot 5's publication is in the same read, before either placement is carried.
        for (id, slot, line) in [(2, Slot(7), 13u32), (3, Slot(7), 13), (4, Slot(5), 29)] {
            Down::Positioned { slot, tier: Tier::Zero, record, values: &line.to_le_bytes() }.encode(id, &mut (&mut down.get_mut().0, alloc)).unwrap();
        }
        mode.on(Event::Frame(down.as_slice()), &mut acts).unwrap();
        let first = Act::Place { slot: a, record };
        let second = Act::Place { slot: b, record };
        assert_eq!(acts.as_slice(), &[first, second]);

        // Plant the one-off pairing, the second action against the first answer. Even with an
        // identical record id it is refused before either word is published or input consumed.
        assert_eq!(mode.place(b, record, &source, &mut memory, Plant::None, &mut acts),
            Err(RunModeError::PositionOrder { placement: second, queued: Some(first) }));
        assert!(memory.stored.get().0.is_empty());
        for index in 0..2 {
            let Act::Place { slot, record } = acts.as_slice()[index] else { unreachable!() };
            mode.place(slot, record, &source, &mut memory, Plant::None, &mut acts).unwrap();
        }
        assert_eq!(memory.stored.get().0.as_slice(), &[(a, 13), (b, 29)]);
        assert_eq!(&acts.as_slice()[2..], &[
            Act::Wake { thread: Thread(1), slot: a },
            Act::Wake { thread: Thread(3), slot: a },
            Act::Wake { thread: Thread(2), slot: b },
        ]);
        assert!(mode.position_inputs.get().0.is_empty());

        acts.get_mut().0.clear();
        down.get_mut().0.clear();
        Down::Positioned { slot: Slot(7), tier: Tier::Zero, record, values: &13u32.to_le_bytes() }.encode(5, &mut (&mut down.get_mut().0, alloc)).unwrap();
        mode.on(Event::Frame(down.as_slice()), &mut acts).unwrap();
        assert!(acts.as_slice().is_empty(), "a bound slot needs no second placement");
        assert!(mode.position_inputs.get().0.is_empty(), "the repeated answer leaves no input");
        println!("run_mode: slots received lines 13 and 29 once; PositionOrder caught the one-off pairing");
    }
}

/// Deterministic simulation proof of the two-`Handoff` eager-open protocol (`EagerOpenGate` +
/// `ready` + `NullInit` control stop) between the initial thread and the control thread.
#[cfg(test)]
mod eager_open_dst {
    use blaze_sim::{Broke, Config, Tape, check, control};

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    enum Plant {
        None,
        /// Planted bug: omit `EagerOpenGate::drop`'s `open_ask.put(None)` on early control return.
        SkipDropWake,
        /// Planted bug: omit `shared.stop()` when `run_inits_with` returns `NullInit`.
        SkipInitErrStop,
    }

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum InitStep {
        WaitOpenAsk,
        DoOpen,
        WaitReady,
        RunInits,
        JoinControl,
        Done,
    }

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum CtrlStep {
        Setup,
        WaitOpenAns,
        LoadNative,
        EventLoop,
        Done,
    }

    fn run_case(tape: &Tape, plant: Plant) -> Result<(), Broke> {
        let early_fail = tape.below(3, "early_fail") == 0;
        let open_fails = tape.below(3, "open_fails") == 0;
        let load_fails = tape.below(3, "load_fails") == 0;
        let init_fails = tape.below(3, "init_fails") == 0;

        let mut open_ask: Option<Option<u32>> = None;
        let mut open_ans: Option<bool> = None;
        let mut ready: Option<bool> = None;
        let mut stop_sent = false;
        let mut gate_armed = true;

        let mut init_step = InitStep::WaitOpenAsk;
        let mut ctrl_step = CtrlStep::Setup;

        let mut opened_on_init = 0u32;
        let mut loaded_after_open = false;
        let mut inits_after_load = false;

        for _ in 0..64 {
            if init_step == InitStep::Done && ctrl_step == CtrlStep::Done {
                if !early_fail && opened_on_init != 1 {
                    return Err(Broke::Oracle("dlopen must run once on initial thread when control reaches Act::Native".into()));
                }
                if !early_fail && !open_fails && !loaded_after_open {
                    return Err(Broke::Oracle("load_native must follow initial-thread dlopen".into()));
                }
                if !early_fail && !open_fails && !load_fails && !inits_after_load {
                    return Err(Broke::Oracle("run_inits must follow load_native".into()));
                }
                return Ok(());
            }

            let init_ready = match init_step {
                InitStep::WaitOpenAsk => open_ask.is_some(),
                InitStep::DoOpen | InitStep::RunInits => true,
                InitStep::WaitReady => ready.is_some(),
                InitStep::JoinControl => ctrl_step == CtrlStep::Done,
                InitStep::Done => false,
            };
            let ctrl_ready = match ctrl_step {
                CtrlStep::Setup | CtrlStep::LoadNative => true,
                CtrlStep::WaitOpenAns => open_ans.is_some(),
                CtrlStep::EventLoop => stop_sent,
                CtrlStep::Done => false,
            };

            if !init_ready && !ctrl_ready {
                return Err(Broke::Oracle("deadlock between initial thread and control thread".into()));
            }

            let pick_init = match (init_ready, ctrl_ready) {
                (true, false) => true,
                (false, true) => false,
                (true, true) => tape.below(2, "turn") == 0,
                (false, false) => unreachable!(),
            };

            if pick_init {
                match init_step {
                    InitStep::WaitOpenAsk => {
                        let asked = open_ask.take();
                        init_step = match asked {
                            Some(Some(_)) => InitStep::DoOpen,
                            Some(None) => InitStep::WaitReady,
                            None => return Err(Broke::Oracle("missing open_ask".into())),
                        };
                    }
                    InitStep::DoOpen => {
                        opened_on_init += 1;
                        open_ans = Some(!open_fails);
                        init_step = InitStep::WaitReady;
                    }
                    InitStep::WaitReady => match ready.take() {
                        Some(true) => init_step = InitStep::RunInits,
                        Some(false) => init_step = InitStep::JoinControl,
                        None => return Err(Broke::Oracle("missing ready".into())),
                    },
                    InitStep::RunInits => {
                        inits_after_load = loaded_after_open;
                        if init_fails {
                            if plant != Plant::SkipInitErrStop {
                                stop_sent = true;
                            }
                            init_step = InitStep::JoinControl;
                        } else {
                            stop_sent = true;
                            init_step = InitStep::JoinControl;
                        }
                    }
                    InitStep::JoinControl => {
                        init_step = InitStep::Done;
                    }
                    InitStep::Done => {}
                }
            } else {
                match ctrl_step {
                    CtrlStep::Setup => {
                        if early_fail {
                            // Control exits early before Act::Native: EagerOpenGate::drop wakes initial thread.
                            if gate_armed && plant != Plant::SkipDropWake {
                                gate_armed = false;
                                open_ask = Some(None);
                            }
                            ready = Some(false);
                            ctrl_step = CtrlStep::Done;
                        } else {
                            gate_armed = false;
                            open_ask = Some(Some(1));
                            ctrl_step = CtrlStep::WaitOpenAns;
                        }
                    }
                    CtrlStep::WaitOpenAns => match open_ans.take() {
                        Some(true) => ctrl_step = CtrlStep::LoadNative,
                        Some(false) => {
                            ready = Some(false);
                            ctrl_step = CtrlStep::Done;
                        }
                        None => return Err(Broke::Oracle("missing open_ans".into())),
                    },
                    CtrlStep::LoadNative => {
                        loaded_after_open = opened_on_init == 1;
                        if load_fails {
                            ready = Some(false);
                            ctrl_step = CtrlStep::Done;
                        } else {
                            ready = Some(true);
                            ctrl_step = CtrlStep::EventLoop;
                        }
                    }
                    CtrlStep::EventLoop => {
                        ctrl_step = CtrlStep::Done;
                    }
                    CtrlStep::Done => {}
                }
            }
        }
        Err(Broke::Oracle("protocol did not finish within step bound".into()))
    }

    #[test]
    fn eager_open_handoff_is_deadlock_free_and_ordered() {
        check(Config::cases(4_000), |tape| run_case(tape, Plant::None));
    }

    #[test]
    fn control_missing_drop_wake_and_missing_init_err_stop_are_caught() {
        control(Config::cases(1_000), Plant::None, Plant::SkipDropWake, "deadlock between initial thread and control thread", run_case);
        control(Config::cases(1_000), Plant::None, Plant::SkipInitErrStop, "deadlock between initial thread and control thread", run_case);
    }
}

#[cfg(test)]
mod weak_outside_tests {
    use core::ffi::CStr;

    use blaze_code::place::Words;
    use blaze_code::record::{Space, Symbol as CodeSymbol, Target};
    use blaze_launch::wire::RecordId;
    use blaze_tier::record::{Emitted, encoded, read as read_record, seal};

    use super::bind::{Bind, BindError};
    use super::{Binder, Memory, Names, NativeMemory, RunMode, RunModeError};

    const PRESENT_ADDR: u64 = 0x0000_0000_1234_5678;

    struct FakeBind;

    impl Bind for FakeBind {
        fn address(&mut self, name: &str, _cname: &CStr) -> Result<u64, BindError> {
            match name {
                "present_sym" => Ok(PRESENT_ADDR),
                _ => Err(BindError::NotFound),
            }
        }
    }

    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    #[test]
    fn darwin_getters_return_their_own_guest_cells() {
        let heap = blaze_own::testing::heap();
        let page = crate::sys::page().expect("page size");
        let mut code = super::BatchedCode::new(crate::sys::Code::map(page).expect("map code"), heap.alloc());
        let mut getters = [[0u64; 2]; 2];
        let guests = [
            super::in_process::build_guest_args(&["first"]).expect("one argument"),
            super::in_process::build_guest_args(&[]).expect("empty argv"),
        ];
        let shared = guests.map(|_| {
            let waiters = crate::stub_wait::Waiters::reserve(core::num::NonZeroU32::MIN).expect("waiters");
            crate::table::Shared::new(0, 0, 0, 0, 0..0, waiters, heap.shared())
        });
        for (i, (pair, (argc, argv))) in getters.iter_mut().zip(guests).enumerate() {
            let cells = shared[i].install_guest_args(argc, argv);
            let mut bind = super::DarwinArgs { inner: FakeBind, getters: None };
            code.begin_batch();
            bind.install(&mut code, i * super::ARG_GETTER_BYTES, cells).expect("argument getters");
            assert_eq!(code.pending_exec_len, 0, "no unflushed getter at interception");
            for (addr, name) in pair.iter_mut().zip(["_NSGetArgc", "_NSGetArgv"]) {
                *addr = bind.intercept(name).expect("intercepted accessor");
            }
            assert_eq!(code.end_batch().expect("finish outer batch"), 0);
        }
        for ([count, vector], (argc, argv)) in getters.into_iter().zip(guests) {
            // SAFETY: both getters are executable C leaf functions returning cell pointers.
            let get_count: extern "C" fn() -> *mut i32 = unsafe { core::mem::transmute(count) };
            // SAFETY: the flushed _NSGetArgv leaf returns the address of the guest argv cell.
            let get_vector: extern "C" fn() -> *mut *const *const core::ffi::c_char =
                unsafe { core::mem::transmute(vector) };
            // SAFETY: both Shared values remain in place above, and only this thread accesses them.
            unsafe {
                assert_eq!(*get_count(), argc);
                assert_eq!(*get_vector(), argv);
            }
        }
    }

    #[test]
    fn lazy_thunk_target_is_staged_before_its_address() {
        let heap = blaze_own::testing::heap();
        let reg = crate::unwind_reg::RunRegistry::install(16, heap.shared()).expect("registry");
        let mut memory = NativeMemory::new(FakeBind, heap.alloc(), heap.shared(), reg.writer().expect("writer"))
            .expect("reservation");
        let slot = blaze_run::SlotId(0);
        memory.begin_code_batch();
        memory.stub(slot).expect("stage stub and thunk");
        assert_ne!(memory.code.pending_exec_len, 0);
        assert_eq!(memory.code.pending_words.as_slice().len(), 2);
        assert_eq!(memory.code.pending_words.as_slice()[0].0, memory.layout.words);
        assert_eq!(memory.code.pending_words.as_slice()[1], (memory.layout.address_words, memory.thunk(slot)));
        memory.finish_code_batch().expect("flush before publishing both words");
        assert!(memory.code.pending_words.as_slice().is_empty());
    }

    #[cfg(all(windows, target_arch = "aarch64"))]
    #[test]
    fn windows_arm64_builtins_respect_the_comptime_table() {
        let heap = blaze_own::testing::heap();
        let registry = crate::unwind_reg::RunRegistry::install(4, heap.shared()).expect("registry");
        let writer = registry.writer().expect("single writer");
        let table = super::Table::no_data(blaze_comptime_sys::Os::Linux);
        let mut memory = NativeMemory::new(table, heap.alloc(), heap.shared(), writer).expect("native memory");
        for name in ["__umodti3", "snprintf", "ldexpf"] {
            let symbol = CodeSymbol::of_name(name);
            for weak in [false, true] {
                let result = memory.outside(RecordId([0x12; 32]), symbol, name, weak);
                assert!(matches!(result, Err(RunModeError::Outside { why, .. }) if why == BindError::NotInTable.reason()));
            }
        }
    }

    #[cfg(all(windows, target_arch = "aarch64"))]
    #[test]
    fn windows_arm64_cold_and_hot_frames_walk_until_explicit_retirement() {
        use blaze_code::a64::{self, Reg};
        use blaze_code::place::At;
        use blaze_code::unwind::Frame;
        use blaze_sys::windows::diagnostics::{
            CONTEXT, RtlLookupFunctionEntry, RtlVirtualUnwind, UNW_FLAG_NHANDLER,
        };
        use super::{SlotId, Step, cap, guard, prepare_placing};

        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let registry = crate::unwind_reg::RunRegistry::install(8, heap.shared()).expect("registry");
        let writer = registry.writer().expect("single writer");
        let mut memory = NativeMemory::new(FakeBind, alloc, heap.shared(), writer).expect("native memory");
        let mut rec = Emitted::new_in(alloc);
        for op in [a64::STP_FP_LR, a64::MOV_FP_SP, a64::NOP,
            a64::mov_sp(Reg::SP, Reg::FP), a64::LDP_FP_LR, a64::RET]
        {
            with alloc = alloc { rec.code.extend_from_slice(&op.to_le_bytes()); }
        }
        rec.unwind_frame = Some(Frame::PLAIN);
        let Ok(sealed) = seal(rec) else { panic!("seal ARM64 frame") };
        let bytes = encoded(&sealed, alloc);
        let Ok(view) = read_record(bytes.as_slice()) else { panic!("read ARM64 frame") };
        let unwind = view.unwind().expect("frame");
        let slot = SlotId(0);
        let name = CodeSymbol::of_name("arm64_stack_walk");
        let record = RecordId([0x41; 32]);
        let lookup = |pc: usize| {
            let mut base = 0;
            // SAFETY: base is writable and no history cache is retained.
            let entry = unsafe { RtlLookupFunctionEntry(pc, &mut base, core::ptr::null_mut()) };
            (entry, base)
        };
        let mut bodies = [0; 2];
        let mut tables = [0; 2];
        for (i, body) in bodies.iter_mut().enumerate() {
            *body = if i == 0 { memory.reserve(24, 16) } else { memory.reserve_hot(24, 16) }.expect("body");
            let at = At { code: *body, relro: memory.reserve(0, 8).expect("relro") };
            let mut entry = guard(cap::Vec::new(), alloc);
            let placing = prepare_placing(&mut memory, slot, record, name, view, &unwind, at,
                view.code(), &[], None, &mut entry).expect("prepare table");
            tables[i] = placing.arm64.expect("native table").at;
            memory.carry(Step::Copy, &placing).expect("copy");
            memory.carry(Step::Flush, &placing).expect("flush");
            assert!(lookup(*body as usize + 8).0.is_null());
            memory.carry(Step::Register, &placing).expect("register");
            assert!(matches!(memory.carry(Step::Register, &placing),
                Err(RunModeError::Unwinder(crate::unwind_reg::RegError::Overlaps { .. }))));
            memory.carry(Step::Store, &placing).expect("publish");
        }
        // Promotion must not invalidate the earlier generation. The hot body
        // also has its table below its code address in the cold area.
        for (i, &body) in bodies.iter().enumerate() {
            let pc = body as usize + 8;
            let (entry, base) = lookup(pc);
            assert!(!entry.is_null());
            assert_eq!(base, memory.base as usize);
            assert_eq!(entry as u64, tables[i]);
            #[repr(C, align(16))]
            struct Saved([u64; 2]);
            let frame = Saved([0, body + 20]);
            let sp = frame.0.as_ptr() as u64;
            // SAFETY: CONTEXT consists solely of integer fields, arrays and unions thereof.
            let mut ctx: CONTEXT = unsafe { core::mem::zeroed() };
            ctx.Sp = sp;
            ctx.Pc = pc as u64;
            let mut data = core::ptr::null_mut();
            let mut establisher = 0;
            // SAFETY: the live table describes a plain frame at the NOP. The
            // aligned stack record above supplies exactly the saved FP and LR.
            unsafe {
                ctx.Anonymous.X[29] = sp;
                let handler = RtlVirtualUnwind(UNW_FLAG_NHANDLER, base, pc, entry, &mut ctx,
                    &mut data, &mut establisher, core::ptr::null_mut());
                assert!(handler.is_none());
            }
            assert_eq!(ctx.Sp, sp + 16);
            assert_eq!(ctx.Pc, body + 20);
        }
        // SAFETY: this test never executes the published slot. Both stack
        // walks have finished and no live frame references the retired body.
        let retired = unsafe { memory.unwind.remove_arm64(bodies[0]) }.expect("retire");
        assert_eq!(retired.eh_at, tables[0]);
        assert!(lookup(bodies[0] as usize + 8).0.is_null());

        // Simulate early control exit. The guest still owns the run until
        // its thread and the guest's TLS destructors have joined.
        drop(memory);
        let hot_pc = bodies[1] as usize + 8;
        assert!(!lookup(hot_pc).0.is_null());
        drop(registry);
        assert!(lookup(hot_pc).0.is_null());
    }

    /// Rule 23 test for `NativeMemory::outside` + `Binder` on `Space::WeakOutside` vs `Space::Outside`:
    /// - weak missing symbol binds its import word and value to 0 (null)
    /// - weak present symbol binds to its real address
    /// - strong missing symbol is refused with `RunModeError::Outside`
    /// - strong reference to a symbol previously cached as 0 via weak MUST still be refused!
    #[test]
    fn native_memory_and_binder_handle_weak_and_strong_outside() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let Ok(reg) = crate::unwind_reg::RunRegistry::install(16, heap.shared()) else {
            panic!("unwind registry allocates");
        };
        let Ok(unwind) = reg.writer() else {
            panic!("unwind registry writer");
        };
        let Ok(mut memory) = NativeMemory::new(FakeBind, alloc, heap.shared(), unwind) else {
            panic!("NativeMemory::new must allocate code reservation");
        };
        let record = RecordId([0xAB; 32]);
        let missing_sym = CodeSymbol::of_name("missing_weak_sym");
        let present_sym = CodeSymbol::of_name("present_sym");
        let strong_missing_sym = CodeSymbol::of_name("missing_strong_sym");

        // 1. Weak missing symbol -> binds to 0 (not an error!).
        let Ok(weak_missing) = memory.outside(record, missing_sym, "missing_weak_sym", true) else {
            panic!("weak missing symbol must bind to 0");
        };
        assert_eq!(weak_missing.value, 0);
        // SAFETY: outside initialized this aligned eight-byte slot in the live mapping.
        let word_val = unsafe { core::ptr::with_exposed_provenance::<u64>(usize::try_from(weak_missing.word).expect("word address")).read() };
        assert_eq!(word_val, 0);

        // 2. Strong reference to the SAME symbol that was previously cached as 0 via weak -> MUST FAIL!
        let strong_after_weak = memory.outside(record, missing_sym, "missing_weak_sym", false);
        assert!(
            matches!(strong_after_weak, Err(RunModeError::Outside { symbol, .. }) if symbol == missing_sym),
            "strong reference after weak-missing cache must still be refused: {strong_after_weak:?}"
        );

        // 3. Weak present symbol -> binds to PRESENT_ADDR.
        let Ok(weak_present) = memory.outside(record, present_sym, "present_sym", true) else {
            panic!("weak present symbol must bind to its real address");
        };
        assert_eq!(weak_present.value, PRESENT_ADDR);
        // SAFETY: outside initialized this aligned eight-byte slot in the live mapping.
        let present_word_val = unsafe { core::ptr::with_exposed_provenance::<u64>(usize::try_from(weak_present.word).expect("word address")).read() };
        assert_eq!(present_word_val, PRESENT_ADDR);

        // 4. Strong missing symbol -> refused with `RunModeError::Outside`.
        let strong_missing = memory.outside(record, strong_missing_sym, "missing_strong_sym", false);
        assert!(
            matches!(strong_missing, Err(RunModeError::Outside { symbol, .. }) if symbol == strong_missing_sym),
            "strong missing symbol must be refused: {strong_missing:?}"
        );

        // 5. Through `Binder` (Words::word and Words::value) over a sealed `RecordView`.
        let mut rec = Emitted::new_in(alloc);
        with alloc = alloc {
            rec.code.extend_from_slice(&0xD65F_03C0u32.to_le_bytes());
            rec.weak_outside("missing_weak_sym");
            rec.weak_outside("present_sym");
            rec.outside("missing_strong_sym");
        }
        let Ok(sealed) = seal(rec) else { panic!("record seals") };
        let bytes = encoded(&sealed, alloc);
        let Ok(view) = read_record(bytes.as_slice()) else { panic!("view reads") };
        let mut mode = RunMode::new(alloc);
        let mut binder = Binder {
            record,
            names: Names::Code(view),
            slots: &mut mode.slots,
            statics: &mode.statics,
            thread_locals: &mut mode.thread_locals,
            memory: &mut memory,
            refused: None,
        };
        assert_eq!(binder.value(Target { space: Space::WeakOutside, symbol: missing_sym }), Ok(0));
        assert_eq!(binder.value(Target { space: Space::WeakOutside, symbol: present_sym }), Ok(PRESENT_ADDR));
        assert!(binder.word(Target { space: Space::WeakOutside, symbol: missing_sym }, false).is_ok());
        assert!(binder.value(Target { space: Space::Outside, symbol: strong_missing_sym }).is_err());
        assert!(matches!(binder.refused, Some(RunModeError::Outside { symbol, .. }) if symbol == strong_missing_sym));
    }

    /// Verifies that in a native-`.so` run, `NativeMemory::outside` resolves `__dso_handle` to
    /// the loaded guest `.so`'s base address (matching the guest `.so`'s synthesized `atexit`
    /// stub) so `__cxa_finalize(__dso_handle)` finalizes handlers registered through `atexit`,
    /// while without a guest `.so` it resolves `__dso_handle` to `GUEST_DSO_HANDLE`.
    #[cfg(all(target_os = "linux", target_env = "gnu", target_arch = "aarch64"))]
    #[test]
    fn native_memory_dso_handle_matches_loaded_guest_so_atexit() {
        use core::ffi::c_void;
        use core::sync::atomic::{AtomicUsize, Ordering};
        use blaze_native::Platform;
        use blaze_native::layout::{Layout as NativeLayout, lay};
        use blaze_native::libraries::{Library, LibraryKind, Source, source};
        use blaze_native::resolve::{Plan, Resolution};
        use blaze_native::synthetic::NonsharedStub;
        use super::{Dlsym, Event, LauncherOwn, cap, guard};
        use blaze_launch::wire::run::Down;

        // SAFETY: glibc exports __cxa_finalize with one opaque DSO pointer and no return value.
        unsafe extern "C" {
            fn __cxa_finalize(dso_handle: *mut c_void);
        }

        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let Ok(reg) = crate::unwind_reg::RunRegistry::install(16, heap.shared()) else {
            panic!("unwind registry allocates");
        };

        // 1. Without a native library: `__dso_handle` resolves to `GUEST_DSO_HANDLE`, matching `Dlsym`'s `atexit`.
        let Ok(unwind_jit) = reg.writer() else { panic!("unwind writer") };
        let Ok(mut jit_mem) = NativeMemory::new(LauncherOwn::new(Dlsym), alloc, heap.shared(), unwind_jit) else {
            panic!("NativeMemory::new for pure JIT");
        };
        let rec_id = RecordId([0x71; 32]);
        let dso_sym = CodeSymbol::of_name("__dso_handle");
        let atexit_sym = CodeSymbol::of_name("atexit");
        let jit_dso = jit_mem.outside(rec_id, dso_sym, "__dso_handle", false).expect("JIT __dso_handle");
        assert_eq!(jit_dso.value, crate::wide((&raw const crate::native_lib::GUEST_DSO_HANDLE).addr()));
        drop(jit_mem);

        // 2. With a real guest `.so` loaded: `__dso_handle` resolves to the guest `.so`'s base
        //    address, matching the guest `.so`'s `atexit` stub.
        const GUEST_LIB: RecordId = RecordId([0x72; 32]);
        const GUEST_IDENT: &str = "7272727272727272727272727272727272727272727272727272727272727272";
        let Ok(Source::Linked(libc_so)) = source(Platform::LinuxArm64, Library { kind: LibraryKind::Dylib, name: "c" }) else {
            panic!("c resolves on Linux");
        };
        let plan = with alloc = alloc {
            guard(Plan {
                objects: cap::Vec::new(),
                names: cap::Vec::from_slice(&[
                    (b"__cxa_atexit".as_slice(), Resolution::Import { index: 0, weak: false }),
                    (b"atexit".as_slice(), Resolution::Nonshared { stub: NonsharedStub::Atexit }),
                ]),
                words: cap::Vec::new(),
                imports: cap::Vec::from_slice(&[b"__cxa_atexit".as_slice()]),
                dropped: cap::Vec::new(),
                libraries: cap::Vec::from_slice(&[libc_so]),
            }, alloc)
        };
        let laid = guard(lay(&plan.get().0, &[], NativeLayout::LINUX_ARM64, alloc).expect("lay guest .so"), alloc);
        let mut so_bytes = guard(cap::Vec::new(), alloc);
        with alloc = alloc {
            blaze_export::native_so::write(&laid.get().0, GUEST_IDENT, &mut so_bytes.get_mut().0).expect("write guest .so");
        }

        let folder = std::env::temp_dir().join(format!("blaze-run-mode-dso-{}", std::process::id()));
        std::fs::create_dir_all(&folder).expect("create folder");
        let mut path = [0u8; crate::native_lib::PATH_MOST];
        let len = crate::native_lib::record_path(folder.as_os_str().as_encoded_bytes(), GUEST_LIB, &mut path).expect("record path");
        let file_path = std::path::PathBuf::from(std::str::from_utf8(&path[..len]).expect("UTF-8"));
        std::fs::write(&file_path, so_bytes.as_slice()).expect("write .so");

        // 2. Under `NativeStart::Lazy` (pending lazy native load), pure symbols bind before load,
        //    while DSO-bound symbols (`__dso_handle`, `atexit`, `pthread_atfork`) are refused
        //    until `load_library_opened` installs the guest `.so` — keeping ONE unified handle!
        let Ok(unwind_so) = reg.writer() else { panic!("unwind writer") };
        let Ok(mut so_mem) = NativeMemory::new(LauncherOwn::new(Dlsym), alloc, heap.shared(), unwind_so) else {
            panic!("NativeMemory::new with native .so");
        };
        so_mem.lazy_native_pending = true;
        let memcpy_sym = CodeSymbol::of_name("memcpy");
        assert!(so_mem.outside(rec_id, memcpy_sym, "memcpy", false).is_ok(), "pure symbol binds before lazy load");
        assert_eq!(
            so_mem.outside(rec_id, dso_sym, "__dso_handle", false),
            Err(RunModeError::NoNativeLibrary { symbol: dso_sym }),
            "pending lazy native must refuse pre-load `__dso_handle` binding"
        );
        assert_eq!(
            so_mem.outside(rec_id, atexit_sym, "atexit", false),
            Err(RunModeError::NoNativeLibrary { symbol: atexit_sym }),
            "pending lazy native must refuse pre-load `atexit` binding"
        );

        let mut mode = RunMode::new(alloc);
        let mut acts = guard(cap::Vec::new(), alloc);
        mode.start(CodeSymbol([0xe1; 32]), &mut acts).expect("start");
        let mut frame = guard(cap::Vec::new(), alloc);
        Down::Native { library: GUEST_LIB, words: blaze_launch::wire::List::of(&[]) }
            .encode(1, &mut (&mut frame.get_mut().0, alloc))
            .expect("encode Native");
        acts.get_mut().0.clear();
        mode.on(Event::Frame(frame.as_slice()), &mut acts).expect("read Native");

        let natives = crate::native_lib::DlNatives::open_record(folder.as_os_str().as_encoded_bytes(), GUEST_LIB)
            .expect("open guest .so");
        let guest_base = natives.base().expect("guest .so base recorded");
        let loaded = super::load_library_opened(&mut mode, natives, &mut so_mem).expect("lazy load_library_opened");
        assert_eq!(loaded.base, guest_base);
        assert!(!so_mem.lazy_native_pending);

        let so_dso = so_mem.outside(rec_id, dso_sym, "__dso_handle", false).expect("guest __dso_handle");
        assert_eq!(so_dso.value, guest_base, "`__dso_handle` must equal the loaded guest `.so` base");
        assert_ne!(so_dso.value, jit_dso.value);

        static FINALIZED: AtomicUsize = AtomicUsize::new(0);
        extern "C" fn on_exit(_arg: *mut c_void) {
            FINALIZED.fetch_add(1, Ordering::SeqCst);
        }
        let so_atexit = so_mem.outside(rec_id, atexit_sym, "atexit", false).expect("guest atexit");
        // SAFETY: the live guest stub forwards the callback unchanged to __cxa_atexit,
        // which invokes it with a null context pointer during finalization.
        let atexit_fn: unsafe extern "C" fn(Option<unsafe extern "C" fn(*mut c_void)>) -> core::ffi::c_int =
            unsafe { core::mem::transmute(usize::try_from(so_atexit.value).expect("entry address")) };
        // SAFETY: on_exit accepts a null context and only touches a process-lifetime atomic.
        assert_eq!(unsafe { atexit_fn(Some(on_exit)) }, 0);
        assert_eq!(FINALIZED.load(Ordering::SeqCst), 0);
        // SAFETY: `so_dso.value` is the guest `.so`'s `__dso_handle`, matching what `so_atexit` passed.
        unsafe { __cxa_finalize(core::ptr::with_exposed_provenance_mut::<c_void>(usize::try_from(so_dso.value).expect("guest DSO address"))) };
        assert_eq!(FINALIZED.load(Ordering::SeqCst), 1, "`__cxa_finalize(__dso_handle)` must finalize guest `atexit` handler");

        // 3. Control: `load_library_opened` refuses if `__dso_handle` was already cached pre-load.
        drop(so_mem);
        let Ok(unwind_ctl) = reg.writer() else { panic!("unwind writer ctl") };
        let Ok(mut ctl_mem) = NativeMemory::new(LauncherOwn::new(Dlsym), alloc, heap.shared(), unwind_ctl) else {
            panic!("NativeMemory::new ctl");
        };
        assert!(ctl_mem.outside(rec_id, dso_sym, "__dso_handle", false).is_ok());
        let mut ctl_mode = RunMode::new(alloc);
        acts.get_mut().0.clear();
        ctl_mode.start(CodeSymbol([0xe2; 32]), &mut acts).expect("start ctl");
        acts.get_mut().0.clear();
        ctl_mode.on(Event::Frame(frame.as_slice()), &mut acts).expect("read Native ctl");
        let ctl_natives = crate::native_lib::DlNatives::open_record(folder.as_os_str().as_encoded_bytes(), GUEST_LIB)
            .expect("open guest .so ctl");
        assert_eq!(
            super::load_library_opened(&mut ctl_mode, ctl_natives, &mut ctl_mem),
            Err(RunModeError::NoNativeLibrary { symbol: dso_sym }),
            "load_library_opened must refuse if a DSO-bound symbol was already cached before load"
        );
        let _ = std::fs::remove_dir_all(&folder);
    }
}

/// Runtime loader for content-addressed `BZEX01` `WarmBootImage`s (`BLAZE_LAUNCH_IMAGE`).
///
/// Format invariants match `crates/blaze-cli/src/boot_image.rs` byte-for-byte.
mod boot_image_rt {
    use super::*;
    use crate::bzex::{
        self, BzexError, BzexView, FLAG_HAS_TLS, HEADER_LEN, NONE_U32,
        OBSERVE_VENEERS_BYTES, OUTSIDE_ROW_LEN, SLOT_FLAG_NO_TIERUP, SLOT_FLAG_OPT,
        SLOT_FLAGS_KNOWN, SLOT_ROW_LEN, STATIC_ROW_LEN, TLS_VAR_ROW_LEN, UNWIND_ROW_LEN,
    };

    use crate::embed::BootImage;
    #[cfg(windows)]
    use core::ptr::NonNull;

    pub(super) fn map_bzex_err(why: BzexError) -> RunModeError {
        let msg = match why {
            BzexError::Oversized { .. } | BzexError::Short { .. } => "BZEX01 image length out of bounds",
            BzexError::Manifest(blaze_ids::extent::ManifestError::RootMismatch) => "BZEX01 boot manifest root mismatch",
            BzexError::Manifest(_) => "malformed BZEX01 boot manifest",
            BzexError::BadFlags { .. } => "unknown BZEX01 header flags",
            BzexError::DigestMismatch => "BZEX01 content digest mismatch",
            BzexError::InvalidGeometry { what }
            | BzexError::Overflow { what }
            | BzexError::LimitExceeded { what, .. }
            | BzexError::BadSection { what } => what,
        };
        RunModeError::BootImage { why: msg }
    }

    fn err(why: &'static str) -> RunModeError {
        RunModeError::BootImage { why }
    }

    fn read_u32(bytes: &[u8], at: usize) -> Result<u32, RunModeError> {
        let end = at.checked_add(4).ok_or_else(|| err("u32 offset overflow"))?;
        let raw = bytes.get(at..end).and_then(|slice| slice.first_chunk::<4>())
            .ok_or_else(|| err("truncated u32 field"))?;
        Ok(u32::from_le_bytes(*raw))
    }

    /// Keep the view alive through validation and installation, including early errors.
    struct MappedExtent {
        #[cfg(unix)]
        snapshot: crate::bundle_mmap::MmapBundleSlice,
        #[cfg(windows)]
        base: NonNull<u8>,
        #[cfg(windows)]
        len: usize,
        // Keep write sharing denied until after UnmapViewOfFile.
        #[cfg(windows)]
        _file: std::fs::File,
    }

    impl MappedExtent {
        fn bytes(&self) -> &[u8] {
            #[cfg(unix)]
            {
                self.snapshot.as_bytes()
            }
            #[cfg(windows)]
            // SAFETY: map_image denies write sharing for the lifetime of this
            // non-null readable view. Its checked length fits isize and the
            // borrow ends before the view is unmapped.
            unsafe { core::slice::from_raw_parts(self.base.as_ptr(), self.len) }
        }
    }

    #[cfg(windows)]
    impl Drop for MappedExtent {
        fn drop(&mut self) {
            // SAFETY: this is the original view base and no borrows remain.
            if let Err(why) = unsafe { blaze_sys::windows::memory::unmap_view(self.base.cast()) } {
                use std::io::Write as _;
                // Drop cannot propagate a second error if stderr is also unavailable.
                let _ = writeln!(std::io::stderr().lock(), "unmap cached program extent failed: {why:?}");
            }
        }
    }

    fn image_io(call: &'static str, cause: std::io::Error) -> RunModeError {
        match cause.raw_os_error() {
            Some(errno) => RunModeError::Sys(crate::sys::SysError { call, errno, at: 0, len: 0 }),
            None => err(call),
        }
    }

    /// In-process callers open their own paths under the ordinary filesystem policy.
    fn map_image(path: &[u8]) -> Result<MappedExtent, RunModeError> {
        if path.is_empty() || path.len() >= PATH_MOST || path.contains(&0) {
            return Err(err("image path invalid or too long"));
        }
        let mut options = std::fs::OpenOptions::new();
        options.read(true);
        #[cfg(unix)]
        let name = {
            use blaze_sys::posix::io::OpenFlags;
            use std::os::unix::{ffi::OsStrExt as _, fs::OpenOptionsExt as _};
            let flags = OpenFlags::NO_FOLLOW | OpenFlags::NONBLOCK;
            options.custom_flags(i32::try_from(flags.bits()).map_err(|_| err("open flags exceed C int"))?);
            std::ffi::OsStr::from_bytes(path)
        };
        #[cfg(windows)]
        let name = {
            use blaze_sys::windows::fs::{FILE_SHARE_DELETE, FILE_SHARE_READ};
            use std::os::windows::fs::OpenOptionsExt as _;
            options.share_mode(FILE_SHARE_READ | FILE_SHARE_DELETE);
            core::str::from_utf8(path).map_err(|_| err("image path is not UTF-8"))?
        };
        map_extent(options.open(name).map_err(|cause| image_io("open cached program", cause))?)
    }

    /// Validate the opened inode and keep the verified bytes stable through installation.
    fn map_extent(file: std::fs::File) -> Result<MappedExtent, RunModeError> {
        let meta = file.metadata().map_err(|cause| image_io("read cached program metadata", cause))?;
        let size = usize::try_from(meta.len()).map_err(|_| err("image size overflow"))?;
        if !meta.is_file() || !(HEADER_LEN..=MOST_BOOT_IMAGE_BYTES).contains(&size) {
            return Err(err("image file size invalid or past cap"));
        }
        if !meta.permissions().readonly() {
            return Err(err("cached program extent is writable"));
        }
        #[cfg(unix)]
        {
            use std::os::fd::AsRawFd as _;
            use std::os::unix::fs::MetadataExt as _;
            if meta.mode() & 0o7777 != 0o444 {
                return Err(err("cached program extent must have mode 0444"));
            }
            // chmod does not revoke existing writers. Snapshot before digest
            // verification without moving the caller's shared file offset.
            let page = crate::sys::page().map_err(RunModeError::Sys)?;
            let snapshot = crate::bundle_mmap::MmapBundleSlice::map_fd(
                blaze_sys::Fd::new(file.as_raw_fd()), 0, size, page,
            ).map_err(|cause| RunModeError::Sys(crate::sys::SysError {
                call: "map cached program snapshot", errno: i32::from(cause.raw()), at: 0, len: size,
            }))?;
            Ok(MappedExtent { snapshot })
        }
        #[cfg(windows)]
        {
            use blaze_sys::windows::{Handle, OwnedHandle, memory};
            use std::os::windows::io::AsRawHandle as _;
            let handle = Handle::from_raw(file.as_raw_handle());
            let raw = memory::create_file_mapping_read_only(handle)
                .map_err(|cause| RunModeError::Sys(crate::sys::SysError {
                    call: "CreateFileMappingW (cached program)", errno: cause.code().cast_signed(), at: 0, len: size,
                }))?;
            // SAFETY: the new section handle is owned solely by this guard.
            let section = unsafe { OwnedHandle::from_raw(raw) };
            let base = memory::map_view_read_only(section.handle(), 0, size)
                .map_err(|cause| RunModeError::Sys(crate::sys::SysError {
                    call: "MapViewOfFile (cached program)", errno: cause.code().cast_signed(), at: 0, len: size,
                }))?.cast::<u8>();
            Ok(MappedExtent { base, len: size, _file: file })
        }
    }

    #[cfg(all(test, unix))]
    #[test]
    fn extent_checks_the_open_inode_and_survives_atomic_replacement() {
        use std::os::unix::fs::PermissionsExt as _;

        let dir = std::env::temp_dir().join(format!("blaze-bzex-map-{}", std::process::id()));
        std::fs::create_dir(&dir).expect("create mapping test directory");
        let path = dir.join("image");
        let staged = dir.join("staged");
        let open = || map_image(path.as_os_str().as_encoded_bytes());
        assert!(matches!(
            map_image(dir.as_os_str().as_encoded_bytes()),
            Err(RunModeError::BootImage { why: "image file size invalid or past cap" })
        ));
        std::fs::write(&path, [1u8; HEADER_LEN]).expect("write original extent");
        std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o555)).expect("make executable");
        assert!(matches!(
            open(),
            Err(RunModeError::BootImage { why: "cached program extent must have mode 0444" })
        ));
        let protect = |p: &std::path::Path| {
            std::fs::set_permissions(p, std::fs::Permissions::from_mode(0o444)).expect("protect extent");
        };
        protect(&path);
        let original = open().expect("map original");
        std::fs::write(&staged, [2u8; HEADER_LEN]).expect("stage replacement");
        protect(&staged);
        std::fs::rename(&staged, &path).expect("publish replacement");
        let replacement = open().expect("map replacement");
        std::fs::remove_file(&path).expect("unlink replacement");
        std::fs::remove_dir(&dir).expect("remove mapping test directory");
        assert_eq!(original.bytes(), &[1u8; HEADER_LEN]);
        assert_eq!(replacement.bytes(), &[2u8; HEADER_LEN]);
    }

    pub(super) struct ParsedImage<'b> {
        pub(super) flags: u32,
        pub(super) opt_slot_count: u32,
        pub(super) area_start: usize,
        pub(super) personality_slot: u32,
        pub(super) tls_ender_slot: u32,
        pub(super) tls_desc_static_index: u32,
        pub(super) tls_desc_area_off: usize,
        pub(super) code_exec_len: usize,
        pub(super) area_reserved_len: usize,
        pub(super) data_reserved_len: usize,
        pub(super) area_bytes: &'b [u8],
        pub(super) slots: &'b [u8],
        pub(super) statics: &'b [u8],
        pub(super) outside: &'b [u8],
        pub(super) outside_text: &'b [u8],
        pub(super) tls_vars: &'b [u8],
        pub(super) unwind_spans: &'b [u8],
    }

    pub(super) fn image_header(bytes: &[u8]) -> Result<(u32, CodeSymbol), RunModeError> {
        let (flags, entry) = bzex::image_header(bytes).map_err(map_bzex_err)?;
        Ok((flags, CodeSymbol(entry)))
    }

    pub(super) fn parse_image<'b>(
        view: BzexView<'b>,
        expected_entry: CodeSymbol,
        page_size: usize,
        layout: &Layout,
    ) -> Result<ParsedImage<'b>, RunModeError> {
        let h = view.header;
        if h.entry_symbol != expected_entry.0 {
            return Err(err("entry symbol does not match BLAZE_LAUNCH_ENTRY"));
        }
        let img_page = index_of(h.geometry.page_size);
        let area_start = index_of(h.geometry.area_start);
        let words = index_of(h.geometry.words);
        let address_words = index_of(h.geometry.address_words);
        let outside = index_of(h.geometry.outside);
        let statics = index_of(h.geometry.statics);
        let stubs = index_of(h.geometry.stubs);
        let thunks = index_of(h.geometry.thunks);

        let expected_area_start = layout.area.checked_add(OBSERVE_VENEERS_BYTES)
            .and_then(|end| end.div_ceil(4096).checked_mul(4096))
            .ok_or_else(|| err("image area alignment overflow"))?;
        if img_page != page_size
            || words != layout.words
            || address_words != layout.address_words
            || outside != layout.outside
            || statics != layout.statics
            || stubs != layout.stubs
            || thunks != layout.thunks
            || area_start != expected_area_start
        {
            return Err(err("image geometry does not match launcher reservation layout"));
        }

        let area_reserved_len = index_of(h.area_reserved_len);
        let data_reserved_len = index_of(h.data_reserved_len);
        if area_start.checked_add(area_reserved_len).is_none_or(|end| end > layout.hot) {
            return Err(err("image area exceeds code reservation"));
        }
        if data_reserved_len > DATA_BYTES {
            return Err(err("image data exceeds data reservation"));
        }

        Ok(ParsedImage {
            flags: h.flags,
            opt_slot_count: h.opt_slot_count,
            area_start,
            personality_slot: h.personality_slot,
            tls_ender_slot: h.tls_ender_slot,
            tls_desc_static_index: h.tls_desc_static_index,
            tls_desc_area_off: index_of(h.tls_desc_area_off),
            code_exec_len: index_of(h.code_exec_len),
            area_reserved_len,
            data_reserved_len,
            area_bytes: view.area_bytes(),
            slots: view.slots_bytes(),
            statics: view.statics_bytes(),
            outside: view.outside_bytes(),
            outside_text: view.outside_text_bytes(),
            tls_vars: view.tls_vars_bytes(),
            unwind_spans: view.unwind_spans_bytes(),
        })
    }

    fn parent_digest(expected_digest_hex: Option<&[u8]>) -> Result<[u8; 32], RunModeError> {
        let digest_hex = expected_digest_hex.ok_or_else(|| {
            err("missing checksum. Reinstall Blaze to update the launcher.")
        })?;
        blaze_hex::decode_array::<32>(digest_hex)
            .map_err(|_| err("invalid checksum. Expected 64 hexadecimal digits."))
    }

    fn parent_image_error(why: BzexError) -> RunModeError {
        match why {
            BzexError::DigestMismatch => err("checksum mismatch. The cached program was not run."),
            BzexError::Oversized { .. } | BzexError::Short { .. } | BzexError::Manifest(_)
            | BzexError::BadFlags { .. } | BzexError::InvalidGeometry { .. } | BzexError::Overflow { .. }
            | BzexError::LimitExceeded { .. } | BzexError::BadSection { .. } => map_bzex_err(why),
        }
    }

    /// In-process runs can outlive the file naming the image. Reuse only by
    /// the authenticated record id, never by a pathname or mutable file stamp.
    pub(super) fn load_repeated_boot_image<'a, B: Bind>(
        source: &impl RecordSource,
        path: &[u8],
        digest_hex: Option<&[u8]>,
        entry: CodeSymbol,
        mode: &mut RunMode<'_>,
        memory: &mut NativeMemory<'a, B>,
        prepare_native: impl FnOnce(&mut NativeMemory<'a, B>) -> Result<(), RunModeError>,
    ) -> Result<(), RunModeError> {
        let digest = parent_digest(digest_hex)?;
        #[cfg(target_os = "linux")]
        if let Some(image) = source.sealed_image() {
            if image.digest() != digest {
                return Err(parent_image_error(BzexError::DigestMismatch));
            }
            let view = image.view().map_err(parent_image_error)?;
            return load_image(BootImage::Sealed(image, view), entry, mode, memory, ImageLoadMode::ParentDriven, prepare_native);
        }
        let image = crate::embed::IMAGE_CACHE.get_or_prepare(
            digest,
            || crate::embed::CachedImage::new(map_image(path)?.bytes(), digest).map_err(parent_image_error),
            || parent_image_error(BzexError::DigestMismatch),
        )?;
        #[cfg(target_os = "linux")]
        {
            let view = image.view().map_err(parent_image_error)?;
            load_image(BootImage::Sealed(&image, view), entry, mode, memory, ImageLoadMode::ParentDriven, prepare_native)
        }
        #[cfg(not(target_os = "linux"))]
        {
            let _ = source;
            let view = image.view().map_err(parent_image_error)?;
            load_image(BootImage::Bytes(view), entry, mode, memory, ImageLoadMode::ParentDriven, prepare_native)
        }
    }

    /// Verify before opening native libraries (which may run constructors), then
    /// install their symbols before rebasing any image references.
    #[cfg(unix)]
    pub(super) fn load_boot_image<'a, B: Bind>(
        file: std::fs::File,
        expected_digest_hex: Option<&[u8]>,
        expected_entry: CodeSymbol,
        mode: &mut RunMode<'_>,
        memory: &mut NativeMemory<'a, B>,
        prepare_native: impl FnOnce(&mut NativeMemory<'a, B>) -> Result<(), RunModeError>,
    ) -> Result<(), RunModeError> {
        let expected_digest = parent_digest(expected_digest_hex)?;
        let raw = map_extent(file)?;
        let verified = bzex::VerifiedImage::verify(raw.bytes(), Some(expected_digest)).map_err(parent_image_error)?;
        load_image(BootImage::Bytes(verified.view()), expected_entry, mode, memory, ImageLoadMode::ParentDriven, prepare_native)
    }

    pub(super) fn load_image<'a, B: Bind>(
        image: BootImage<'_>,
        expected_entry: CodeSymbol,
        mode: &mut RunMode<'_>,
        memory: &mut NativeMemory<'a, B>,
        image_mode: ImageLoadMode,
        prepare_native: impl FnOnce(&mut NativeMemory<'a, B>) -> Result<(), RunModeError>,
    ) -> Result<(), RunModeError> {
        let page = crate::sys::page().map_err(RunModeError::Sys)?;
        let img = parse_image(image.view(), expected_entry, page, &memory.layout)?;
        if (img.flags & blaze_launch::BUNDLE_HOT_IMAGE_FLAG != 0) != image_mode.is_hot_bundle() {
            return Err(err("BZEX01 hot-bundle flag disagrees with image load mode"));
        }
        if img.area_start < memory.next {
            return Err(err("area_start overlaps observe veneers"));
        }

        prepare_native(memory)?;
        memory.ensure_data_committed(img.data_reserved_len)?;
        let data = usize::try_from(memory.data_base).map_err(|_| err("image data address overflow"))?;
        // SAFETY: parse_image checked both reservations and the data prefix
        // is committed. The source is disjoint and no guest has started.
        // install excludes area fixup pages from replacement. TLS and later
        // allocations start past the immutable area.
        let dirty = unsafe { image.install(&mut memory.code.code, data, mode.alloc) }
            .map_err(RunModeError::Sys)?;
        memory.data_next = img.data_reserved_len;

        // 3. Bind every deduplicated external C symbol once and capture its runtime address.
        let outside_count = img.outside.len() / OUTSIDE_ROW_LEN;
        let mut outside_addrs = crate::guarded::guard(with alloc = mode.alloc { cap::Vec::with_capacity(outside_count) }, mode.alloc);
        for (i, row) in img.outside.chunks_exact(OUTSIDE_ROW_LEN).enumerate() {
            let sym = *row.first_chunk::<32>().ok_or_else(|| err("short BZEX01 symbol"))?;
            let name_off = index_of(read_u32(row, 32)?);
            let name_len = index_of(read_u32(row, 36)?);
            let weak = match *row.get(40).ok_or_else(|| err("missing outside weak byte"))? {
                0 => false,
                1 => true,
                _ => return Err(err("invalid outside weak byte")),
            };
            let name_end = name_off.checked_add(name_len).ok_or_else(|| err("outside name overflow"))?;
            let name_bytes = img.outside_text.get(name_off..name_end).ok_or_else(|| err("outside name out of range"))?;
            let name = core::str::from_utf8(name_bytes).map_err(|_| err("outside name not UTF-8"))?;
            let bound = memory.outside(RecordId([0; 32]), CodeSymbol(sym), name, weak)?;
            if bound.word != memory.at(memory.layout.outside + i * 8) {
                return Err(err("outside word index mismatch"));
            }
            mode.slots.bound_outside.insert(sym, ());
            with alloc = mode.alloc { outside_addrs.get_mut().0.push(bound.value); }
        }

        image.rebase(&mut memory.code.code, data, outside_addrs.get().0.as_slice(), |off, delta| {
            // A sealed image can place the last complete page and the copied
            // tail in separate mappings. A fixup may straddle that boundary.
            if off % page > page - 8 {
                let mut bytes = [0u8; 8];
                for (i, byte) in bytes.iter_mut().enumerate() {
                    // SAFETY: BzexView checked all eight initialized bytes.
                    // Derive each address separately within its own mapping.
                    *byte = unsafe { core::ptr::with_exposed_provenance::<u8>(data + off + i).read() };
                }
                let updated = u64::from_le_bytes(bytes).wrapping_add(delta).to_le_bytes();
                for (i, byte) in updated.into_iter().enumerate() {
                    // SAFETY: the same bytes are exclusively writable until
                    // publication, including both sides of the page boundary.
                    unsafe { core::ptr::with_exposed_provenance_mut::<u8>(data + off + i).write(byte) };
                }
                return Ok(());
            }
            let ptr = core::ptr::with_exposed_provenance_mut::<u64>(data + off);
            // SAFETY: the page-aligned reservation and offset check keep the
            // validated word in one page, exclusively writable until publication.
            unsafe {
                let old = u64::from_le(ptr.read_unaligned());
                ptr.write_unaligned(old.wrapping_add(delta).to_le());
            }
            Ok(())
        }).map_err(RunModeError::Sys)?;

        // The v2 ABI uses absolute process-local call and address words. Its
        // PC-relative stubs and thunks can stay entirely cold until first use.
        let slot_count = img.slots.len() / SLOT_ROW_LEN;
        let [stub_pages, thunk_pages] = match image {
            BootImage::Bytes(_) => [0..0, 0..0],
            #[cfg(target_os = "linux")]
            BootImage::Sealed(sealed, _) => {
                memory.sealed_slots = slot_count;
                let extents = sealed.slot_extents();
                for extent in &extents {
                    let start = extent.target_offset;
                    // SAFETY: these are complete pages of position-independent
                    // slot code, disjoint from words, stub head and future slots.
                    unsafe {
                        crate::embed::map_pages(
                            sealed, extent, memory.code.code.base(), memory.code.code.len(),
                            start..start + extent.len,
                        )
                    }.map_err(RunModeError::Sys)?;
                }
                extents.map(|e| e.target_offset..e.target_offset + e.len)
            }
        };
        with alloc = mode.alloc { mode.slots.to_local.get_mut().0.resize(slot_count, NONE); }
        let mut any_stubbed = false;
        let mut counted_opt_slots = 0u32;
        let mut dos = guard(cap::Vec::<Do>::new(), mode.alloc);
        let mut obs_writes = guard(cap::Vec::new(), mode.alloc);
        for (i, row) in img.slots.chunks_exact(SLOT_ROW_LEN).enumerate() {
            let sym = *row.first_chunk::<32>().ok_or_else(|| err("short BZEX01 symbol"))?;
            let rec_id = *row.get(32..).and_then(|bytes| bytes.first_chunk::<32>())
                .ok_or_else(|| err("short BZEX01 record id"))?;
            let code_off = read_u32(row, 64)?;
            let code_len = read_u32(row, 68)?;
            let relro_off = read_u32(row, 72)?;
            let relro_len = read_u32(row, 76)?;
            let slot_flags = read_u32(row, 80)?;
            if read_u32(row, 84)? != 0 {
                return Err(err("non-zero BZEX01 slot row padding"));
            }
            if slot_flags & !SLOT_FLAGS_KNOWN != 0 {
                return Err(err("unknown BZEX01 slot row flags"));
            }

            let slot_u32 = u32::try_from(i).map_err(|_| err("slot index overflow"))?;
            let local = if i == 0 {
                if mode.slots.symbol(SlotId(0))?.0 != sym {
                    return Err(err("slot 0 symbol mismatch"));
                }
                SlotId(0)
            } else {
                let (numbered, new) = mode.slots.number(CodeSymbol(sym))?;
                if !new || numbered.0 != slot_u32 {
                    return Err(err("duplicate or misordered slot symbol in BZEX01"));
                }
                numbered
            };
            *mode.slots.to_local.get_mut().0.get_mut(i).ok_or_else(|| err("slot to_local out of bounds"))? = slot_u32;
            *mode.slots.to_wire.get_mut().0.get_mut(i).ok_or_else(|| err("slot to_wire out of bounds"))? = slot_u32;
            mode.slots.declared.insert(sym, local);

            // Emit the thunk now. No callable words until the flush succeeds.
            let thunk_off = memory.layout.thunks + i * crate::arch::THUNK;
            let thunk_addr = memory.at(thunk_off);
            if !thunk_pages.contains(&thunk_off) {
                let thunk_bytes = crate::arch::thunk(thunk_addr, memory.word(local)).map_err(RunModeError::Reach)?;
                memory.code.copy_data(thunk_off, &thunk_bytes).map_err(RunModeError::Sys)?;
            }

            if code_off != NONE_U32 {
                let code_off_usize = index_of(code_off);
                let code_len_usize = index_of(code_len);
                if code_len_usize == 0 {
                    return Err(err("empty placed slot"));
                }
                #[cfg(target_arch = "aarch64")]
                // Only the entry must be instruction aligned. A CodeRecord may end in inline data.
                if !code_off_usize.is_multiple_of(4) || code_len_usize < 4 {
                    return Err(err("invalid AArch64 slot entry"));
                }
                if code_off_usize.checked_add(code_len_usize).is_none_or(|end| end > img.code_exec_len) {
                    return Err(err("slot code range past code_exec_len"));
                }
                let code_at = memory.at(img.area_start + code_off_usize);

                dos.get_mut().0.clear();
                mode.slots.first.know(first_call::Symbol(sym), CodeRef(rec_id), true, &mut dos)?;
                dos.get_mut().0.clear();
                mode.slots.first.published(local, &mut dos)?;

                obs_writes.get_mut().0.clear();
                mode.observe.publish(Slot(local.0), code_at, &mut obs_writes);
                if (slot_flags & (SLOT_FLAG_OPT | SLOT_FLAG_NO_TIERUP)) != 0 {
                    let _ = mode.tier_up.mark_opt(local);
                }
                if (slot_flags & SLOT_FLAG_OPT) != 0 {
                    counted_opt_slots = counted_opt_slots.saturating_add(1);
                }

                memory.note(fault_report::Row::new(
                    fault_report::Kind::Code,
                    code_at,
                    u64::from(code_len),
                    CodeSymbol(sym),
                    RecordId(rec_id),
                ));
                if relro_len > 0 {
                    let relro_off_usize = index_of(relro_off);
                    let relro_len_usize = index_of(relro_len);
                    if relro_off_usize.checked_add(relro_len_usize).is_none_or(|end| end > img.area_bytes.len()) {
                        return Err(err("slot relro range past area_bytes"));
                    }
                    let relro_at = memory.at(img.area_start + relro_off_usize);
                    memory.note(fault_report::Row::new(
                        fault_report::Kind::Relro,
                        relro_at,
                        u64::from(relro_len),
                        CodeSymbol(sym),
                        RecordId(rec_id),
                    ));
                }
            } else {
                let mandatory = i == 0 || slot_u32 == img.personality_slot || slot_u32 == img.tls_ender_slot;
                if image_mode.requires_placed_slot(mandatory) {
                    return Err(err("bundled BZEX01 contains an unplaced required function slot"));
                }
                if (slot_flags & SLOT_FLAGS_KNOWN) != 0 {
                    return Err(err("slot tier-up flag set on stubbed BZEX01 slot"));
                }
                #[cfg(unix)]
                if image_mode == ImageLoadMode::BundleHot {
                    let shared = std::sync::Arc::get_mut(&mut memory.shared)
                        .ok_or_else(|| err("bundle resolver context was already shared"))?;
                    shared.add_bundle_cold(Slot(slot_u32), sym)?;
                }
                any_stubbed = true;
                let stub_off = memory.layout.stubs + crate::arch::STUB_HEAD + i * crate::arch::STUB;
                if !stub_pages.contains(&stub_off) {
                    let stub_bytes = crate::arch::stub(local.0).map_err(RunModeError::Reach)?;
                    memory.code.copy_data(stub_off, &stub_bytes).map_err(RunModeError::Sys)?;
                }
            }
        }
        if counted_opt_slots != img.opt_slot_count {
            return Err(err("BZEX01 opt_slot_count disagrees with slot rows"));
        }

        // 6. Personality routine slot (if present).
        if img.personality_slot != NONE_U32 {
            mode.personality = Some(SlotId(img.personality_slot));
        }

        // 7. Register all non-TLS-descriptor statics and store their static words.
        let has_tls = (img.flags & FLAG_HAS_TLS) != 0;
        let static_count = img.statics.len() / STATIC_ROW_LEN;
        let non_tls_statics = if has_tls {
            static_count.checked_sub(1).ok_or_else(|| err("missing TLS descriptor static row"))?
        } else {
            static_count
        };
        for (i, row) in img.statics.chunks_exact(STATIC_ROW_LEN).take(non_tls_statics).enumerate() {
            let sym = *row.first_chunk::<32>().ok_or_else(|| err("short BZEX01 symbol"))?;
            let off = index_of(read_u32(row, 32)?);
            let len = read_u32(row, 36)?;
            let align = read_u32(row, 40)?;
            let room = *row.get(44).ok_or_else(|| err("missing static room byte"))?;
            let (at, kind) = match room {
                0 => {
                    let end = off.checked_add(index_of(len))
                        .ok_or_else(|| err("ro static overflow"))?;
                    if end > img.area_reserved_len {
                        return Err(err("ro static past area_reserved_len"));
                    }
                    (memory.at(img.area_start + off), fault_report::Kind::ReadOnlyDatum)
                }
                1 => {
                    let end = off.checked_add(index_of(len))
                        .ok_or_else(|| err("rw static overflow"))?;
                    if end > img.data_reserved_len {
                        return Err(err("rw static past data_reserved_len"));
                    }
                    (memory.data_base + wide(off), fault_report::Kind::WritableDatum)
                }
                _ => return Err(err("invalid static room byte")),
            };
            // A power-of-two offset alignment alone is insufficient for objects
            // whose declared alignment exceeds the mapping's page alignment.
            if !at.is_multiple_of(u64::from(align)) {
                return Err(err("BZEX01 static address violates declared alignment"));
            }
            memory.code.store_word(memory.layout.statics + i * 8, at).map_err(RunModeError::Sys)?;
            let idx_u32 = u32::try_from(i).map_err(|_| err("static index overflow"))?;
            if !mode.statics.insert(sym, StaticAt { index: idx_u32, at, len: u64::from(len), align: u64::from(align) }) {
                return Err(err("duplicate static in BZEX01"));
            }
            memory.note(fault_report::Row::new(kind, at, u64::from(len), CodeSymbol(sym), RecordId([0; 32])));
        }

        // Flush copied code and only the partial pages around mapped slot blocks.
        let edges = |start: usize, len: usize, mapped: core::ops::Range<usize>| {
            let end = start + len;
            if mapped.is_empty() {
                [start..end, end..end]
            } else {
                [start..mapped.start, mapped.end..end]
            }
        };
        let mut batch = memory.code.begin_patch_batch();
        for span in dirty.as_slice().iter().cloned().chain(edges(memory.layout.thunks, slot_count * crate::arch::THUNK, thunk_pages)) {
            batch.record_exec_range(span.start, span.len()).map_err(RunModeError::Sys)?;
        }
        if any_stubbed {
            #[cfg(unix)]
            if image_mode == ImageLoadMode::BundleHot {
                // The table is complete. NativeMemory keeps the Arc alive through guest exit.
                let context = wide(std::sync::Arc::as_ptr(&memory.shared).expose_provenance());
                // SAFETY: the explicit signature coerces the resolver to a thin function pointer.
                let entry = unsafe { crate::fn_address::<unsafe extern "C" fn()>(crate::arch::resolver) };
                batch.write_exec(memory.layout.stubs, &crate::arch::stub_head(context, entry))
                    .map_err(RunModeError::Sys)?;
            }
            for span in edges(memory.layout.stubs + crate::arch::STUB_HEAD, slot_count * crate::arch::STUB, stub_pages) {
                batch.record_exec_range(span.start, span.len()).map_err(RunModeError::Sys)?;
            }
        }
        let _ = batch.finish().map_err(RunModeError::Sys)?;

        // Bulk-register pre-sorted unwind spans (O(1) monotonic append in `unwind_reg::Writer::add`).
        let mut prev_hi = 0usize;
        for (i, row) in img.unwind_spans.chunks_exact(UNWIND_ROW_LEN).enumerate() {
            let code_lo_off = index_of(read_u32(row, 0)?);
            let code_hi_off = index_of(read_u32(row, 4)?);
            let eh_at_off = index_of(read_u32(row, 8)?);
            let eh_len = read_u32(row, 12)?;
            let slot = read_u32(row, 16)?;
            let eh_size = index_of(eh_len);
            if code_lo_off >= code_hi_off
                || code_hi_off > img.code_exec_len
                || (i > 0 && code_lo_off < prev_hi)
                || eh_len == 0
                || eh_at_off.checked_add(eh_size).is_none_or(|end| end > img.area_bytes.len())
            {
                return Err(err("invalid or unsorted unwind span in BZEX01"));
            }
            prev_hi = code_hi_off;
            let span = crate::unwind_reg::Span {
                code_lo: memory.at(img.area_start + code_lo_off),
                code_hi: memory.at(img.area_start + code_hi_off),
                eh_at: memory.at(img.area_start + eh_at_off),
                eh_len: u64::from(eh_len),
                id: u64::from(slot),
            };
            let code_len = u32::try_from(code_hi_off - code_lo_off).map_err(|_| err("unwind code length overflow"))?;
            let eh_base = usize::try_from(span.eh_at).map_err(|_| err("unwind address overflow"))?;
            bzex::validate_eh_run(eh_size, span.code_lo, code_len, |at| {
                if !at.is_multiple_of(4) || at.checked_add(4)? > eh_size {
                    return None;
                }
                let ptr = core::ptr::with_exposed_provenance::<u32>(eh_base.checked_add(at)?);
                // SAFETY: BzexView requires an eight-byte-aligned EH offset
                // from the aligned area. The checked four-byte word stays in
                // one readable page. Rebase is complete and no guest is running.
                Some(u32::from_le(unsafe { ptr.read() }))
            }).map_err(map_bzex_err)?;
            // SAFETY: the installed code and rebased EH entries were validated
            // above and remain immutable. NativeMemory drops the unwind writer
            // before the mapping, after guest execution and stack walks end.
            unsafe { memory.unwind.add(span) }.map_err(RunModeError::Unwinder)?;
        }

        // The slots are still private. Publish the target before the address
        // of its thunk, only after all executable spans and unwind entries are
        // ready, and before handing the ender thunk to pthread_key_create.
        for (i, row) in img.slots.chunks_exact(SLOT_ROW_LEN).enumerate() {
            let offset = match read_u32(row, 64)? {
                NONE_U32 => memory.layout.stubs + crate::arch::STUB_HEAD + i * crate::arch::STUB,
                off => img.area_start + index_of(off),
            };
            let target = memory.at(offset);
            let thunk = memory.at(memory.layout.thunks + i * crate::arch::THUNK);
            memory.code.store_word(memory.layout.words + i * 8, target).map_err(RunModeError::Sys)?;
            memory.code.store_word(memory.layout.address_words + i * 8, thunk).map_err(RunModeError::Sys)?;
            memory.note_thunk(i)?;
        }

        // Thread-locals (if present): initialize descriptor and index words through the
        //    existing `thread_locals` API at exact precomputed offsets in the virtual tail.
        if has_tls {
            let desc_row = img
                .statics
                .get(non_tls_statics * STATIC_ROW_LEN..(non_tls_statics + 1) * STATIC_ROW_LEN)
                .ok_or_else(|| err("missing TLS descriptor static row"))?;
            let desc_sym = *desc_row.first_chunk::<32>().ok_or_else(|| err("short BZEX01 symbol"))?;
            let ender_idx = index_of(img.tls_ender_slot);
            let ender_row = img
                .slots
                .get(ender_idx * SLOT_ROW_LEN..(ender_idx + 1) * SLOT_ROW_LEN)
                .ok_or_else(|| err("missing TLS ender slot row"))?;
            let ender_sym = *ender_row.first_chunk::<32>().ok_or_else(|| err("short BZEX01 symbol"))?;

            memory.next = img.area_start + img.tls_desc_area_off;
            let mut dummy_acts = guard(cap::Vec::new(), mode.alloc);
            mode.tell_thread_locals(WireSymbol(desc_sym), WireSymbol(ender_sym), &mut dummy_acts)?;
            mode.make_thread_locals(memory)?;
            let expected_desc_at = memory.at(img.area_start + img.tls_desc_area_off);
            let desc_matches = mode
                .statics
                .get(&desc_sym)
                .is_some_and(|st| st.index == img.tls_desc_static_index && st.at == expected_desc_at);
            if !desc_matches {
                return Err(err("TLS descriptor placement mismatch"));
            }

            for (i, row) in img.tls_vars.chunks_exact(TLS_VAR_ROW_LEN).enumerate() {
                let tv_sym = *row.first_chunk::<32>().ok_or_else(|| err("short BZEX01 symbol"))?;
                let tpl_idx = index_of(read_u32(row, 32)?);
                let word_off = index_of(read_u32(row, 36)?);
                let var_index = read_u32(row, 40)?;
                if index_of(var_index) != i || tpl_idx >= non_tls_statics {
                    return Err(err("invalid TLS variable row"));
                }
                let tpl_row = img
                    .statics
                    .get(tpl_idx * STATIC_ROW_LEN..(tpl_idx + 1) * STATIC_ROW_LEN)
                    .ok_or_else(|| err("missing TLS template static row"))?;
                let tpl_sym = *tpl_row.first_chunk::<32>().ok_or_else(|| err("short BZEX01 symbol"))?;
                let tpl = *mode.statics.get(&tpl_sym).ok_or_else(|| err("missing TLS template static"))?;
                let made = thread_locals::made(&mut mode.thread_locals, RecordId([0; 32]), CodeSymbol(tv_sym))?;
                let word_at = made.index_word(CodeSymbol(tv_sym), Ok(tpl), memory)?;
                if word_at != memory.at(img.area_start + word_off) {
                    return Err(err("TLS index word offset mismatch"));
                }
            }
        }
        memory.next = img.area_start + img.area_reserved_len;
        Ok(())
    }
}

#[cfg(test)]
mod boot_image_rt_tests {
    use super::*;

    #[cfg(unix)]
    #[test]
    fn snapshot_rejects_reencoded_native_and_pins_the_original() {
        use std::os::fd::AsRawFd as _;
        use std::os::unix::fs::FileExt as _;
        use blaze_export::bundle::{BundleError, Trailer};
        use blaze_launch::bundle_archive::{NativeArtifactInput, NativeArtifactKind, encode_into};

        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let mut bytes = guard(cap::Vec::new(), alloc);
        let boot = b"BZEX01\0\0boot";
        let native = NativeArtifactInput {
            record_id: [0x11; 32],
            kind: NativeArtifactKind::Bnl2Dylib,
            eager: true,
            name: "libnative.dylib",
            target: "aarch64-apple-darwin",
            words: &[[0x22; 32]],
            payload: b"original",
        };
        encode_into(boot, &[native], &mut (&mut bytes.get_mut().0, alloc)).expect("original archive");
        let trailer = Trailer {
            payload_offset: 1,
            payload_len: crate::wide(bytes.as_slice().len()),
            digest_prefix: blaze_blake3::hash(bytes.as_slice()).as_chunks::<8>().0[0],
        };
        let path = std::env::temp_dir().join(format!("blaze-bundle-proof-{}", std::process::id()));
        let file = std::fs::OpenOptions::new().read(true).write(true).create_new(true)
            .open(&path).expect("create bundle");
        std::fs::remove_file(&path).expect("unlink test bundle");
        let map = |payload: &[u8]| {
            file.write_all_at(payload, trailer.payload_offset).expect("rewrite bundle");
            MmapBundleSlice::map_fd(
                blaze_sys::Fd::new(file.as_raw_fd()), trailer.payload_offset, payload.len(),
                crate::sys::page().expect("page size"),
            ).expect("snapshot bundle")
        };
        let original = map(bytes.as_slice());
        let (proof, _) = VerifiedBundleProof::verify_or_reuse_boot_marker(&original, &trailer, None, None, false)
            .expect("verified archive");
        assert_eq!(proof.0.as_bytes().as_ptr(), original.0.as_bytes().as_ptr());
        bytes.get_mut().0.clear();
        let changed = NativeArtifactInput { payload: b"replaced", ..native };
        encode_into(boot, &[changed], &mut (&mut bytes.get_mut().0, alloc)).expect("internally consistent replacement");
        let replaced = map(bytes.as_slice());
        assert!(matches!(
            VerifiedBundleProof::verify_or_reuse_boot_marker(&replaced, &trailer, None, None, false),
            Err(BundleError::Digest)
        ));
        assert!(proof.archive(&replaced).is_err());
        let archive = proof.archive(&original).expect("pinned archive");
        drop(original);
        assert_eq!(archive.boot_image(), boot);
        assert_eq!(archive.native(0).expect("pinned native").payload(), native.payload);
    }

    #[test]
    fn parse_image_refuses_bad_magic_and_geometry_mismatch() {
        let layout = Layout::of(16_384).expect("layout");
        let entry = CodeSymbol([0x11u8; 32]);
        let bad = [0u8; crate::bzex::HEADER_LEN];
        assert!(matches!(
            crate::bzex::BzexView::read(&bad).map_err(boot_image_rt::map_bzex_err)
                .and_then(|view| boot_image_rt::parse_image(view, entry, 16_384, &layout)),
            Err(RunModeError::BootImage { .. })
        ));
    }

    #[cfg(target_arch = "aarch64")]
    #[test]
    fn code_copy_raw_and_batched_flush_range_executes() {
        let page = crate::sys::page().expect("page");
        let mut code = crate::sys::Code::map(page).expect("map");
        // mov x0, #42; ret
        let insts: [u32; 2] = [0xd280_0540, 0xd65f_03c0];
        let mut bytes = [0u8; 8];
        bytes[0..4].copy_from_slice(&insts[0].to_le_bytes());
        bytes[4..8].copy_from_slice(&insts[1].to_le_bytes());
        code.copy_raw(0, &bytes).expect("copy_raw");
        code.flush_range(0, bytes.len()).expect("flush_range");
        // SAFETY: `code.base()` holds two valid AArch64 instructions (`mov x0, #42; ret`)
        // copied and flushed through `flush_range`.
        let func: extern "C" fn() -> u64 = unsafe { core::mem::transmute(code.base()) };
        assert_eq!(func(), 42);
    }
}

/// Deterministic simulation proof of `BZEX01` boot-image loading combined with `NativeStart::Eager`
/// and `NativeStart::Lazy` (both `words = []` and `words != []`): single `dlopen` before
/// `load_boot_image`, handle reuse on `Act::Native` without duplicate `dlopen`, eager `ready`
/// ordering after `Act::Native`, and deadlock freedom across every failure path (Rule 43).
#[cfg(test)]
mod boot_image_native_dst {
    use blaze_sim::{Broke, Config, Tape, check, control};

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    enum Plant {
        None,
        /// Planted bug: call `dlopen` a second time on `Act::Native` instead of reusing the
        /// pre-opened handle installed before `load_boot_image`.
        DuplicateDlopen,
        /// Planted bug: load `BZEX01` before opening the native library (breaks `outside` lookup).
        LoadImageBeforeOpen,
        /// Planted bug: release `ready` before `Act::Native` binds `words` under `Eager`.
        ReleaseReadyBeforeActNative,
        /// Planted bug: omit `EagerOpenGate::drop`'s `open_ask.put(None)` on early control failure.
        SkipDropWake,
    }

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum InitStep {
        WaitOpenAsk,
        DoOpen,
        WaitReady,
        RunInits,
        RunEntryLazy,
        JoinControl,
        Done,
    }

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum CtrlStep {
        Setup,
        WaitOpenAns,
        LoadBootImage,
        ActNative,
        EventLoop,
        Done,
    }

    fn run_case(tape: &Tape, plant: Plant) -> Result<(), Broke> {
        let is_eager = tape.below(2, "is_eager") == 0;
        let has_words = tape.below(2, "has_words") == 0;
        let early_fail = tape.below(5, "early_fail") == 0;
        let open_fails = tape.below(4, "open_fails") == 0;
        let load_image_fails = tape.below(4, "load_image_fails") == 0;
        let load_native_fails = tape.below(4, "load_native_fails") == 0;

        let mut open_ask: Option<Option<u32>> = None;
        let mut open_ans: Option<bool> = None;
        let mut ready: Option<bool> = None;
        let mut stop_sent = false;
        let mut gate_armed = is_eager;

        let mut init_step = if is_eager { InitStep::WaitOpenAsk } else { InitStep::WaitReady };
        let mut ctrl_step = CtrlStep::Setup;

        let mut dlopen_count = 0u32;
        let mut dlopen_on_init = false;
        let mut preopened = false;
        let mut boot_image_loaded = false;
        let mut words_bound = false;
        let mut bound_words_count = 0usize;
        let mut ready_sent_before_words = false;
        let mut inits_ran_after_words = false;
        let mut lazy_inits_published = false;
        let mut lazy_act_native_done = false;

        for _ in 0..96 {
            if init_step == InitStep::Done && ctrl_step == CtrlStep::Done {
                if !early_fail && !open_fails && dlopen_count != 1 {
                    return Err(Broke::Oracle("dlopen must run exactly once (no duplicate dlopen on Act::Native)".into()));
                }
                if !early_fail && is_eager && !dlopen_on_init {
                    return Err(Broke::Oracle("eager dlopen must run on initial thread".into()));
                }
                if !early_fail && !open_fails && !load_image_fails && !boot_image_loaded {
                    return Err(Broke::Oracle("boot image must be loaded after pre-open".into()));
                }
                if is_eager && ready_sent_before_words {
                    return Err(Broke::Oracle("eager ready must wait for Act::Native to bind words before running inits".into()));
                }
                if !early_fail && !open_fails && !load_image_fails && !load_native_fails {
                    let expected_words = if has_words { 2 } else { 0 };
                    if !words_bound || bound_words_count != expected_words {
                        return Err(Broke::Oracle("Act::Native must bind all declared words".into()));
                    }
                    if is_eager && !inits_ran_after_words {
                        return Err(Broke::Oracle("eager ready must wait for Act::Native to bind words before running inits".into()));
                    }
                    if !is_eager && !lazy_inits_published {
                        return Err(Broke::Oracle("lazy Act::Native must publish lazy initializers".into()));
                    }
                }
                return Ok(());
            }

            let init_ready = match init_step {
                InitStep::WaitOpenAsk => open_ask.is_some(),
                InitStep::DoOpen | InitStep::RunInits => true,
                InitStep::WaitReady => ready.is_some(),
                InitStep::RunEntryLazy => lazy_act_native_done,
                InitStep::JoinControl => ctrl_step == CtrlStep::Done,
                InitStep::Done => false,
            };
            let ctrl_ready = match ctrl_step {
                CtrlStep::Setup | CtrlStep::LoadBootImage | CtrlStep::ActNative => true,
                CtrlStep::WaitOpenAns => open_ans.is_some(),
                CtrlStep::EventLoop => stop_sent,
                CtrlStep::Done => false,
            };

            if !init_ready && !ctrl_ready {
                return Err(Broke::Oracle("deadlock between initial thread and control thread".into()));
            }

            let pick_init = match (init_ready, ctrl_ready) {
                (true, false) => true,
                (false, true) => false,
                (true, true) => tape.below(2, "turn") == 0,
                (false, false) => unreachable!(),
            };

            if pick_init {
                match init_step {
                    InitStep::WaitOpenAsk => match open_ask.take() {
                        Some(Some(_)) => init_step = InitStep::DoOpen,
                        Some(None) => init_step = InitStep::WaitReady,
                        None => return Err(Broke::Oracle("missing open_ask".into())),
                    },
                    InitStep::DoOpen => {
                        dlopen_count += 1;
                        dlopen_on_init = true;
                        open_ans = Some(!open_fails);
                        init_step = InitStep::WaitReady;
                    }
                    InitStep::WaitReady => match ready.take() {
                        Some(true) => {
                            init_step = if is_eager { InitStep::RunInits } else { InitStep::RunEntryLazy };
                        }
                        Some(false) => init_step = InitStep::JoinControl,
                        None => return Err(Broke::Oracle("missing ready".into())),
                    },
                    InitStep::RunInits => {
                        inits_ran_after_words = words_bound;
                        stop_sent = true;
                        init_step = InitStep::JoinControl;
                    }
                    InitStep::RunEntryLazy => {
                        stop_sent = true;
                        init_step = InitStep::JoinControl;
                    }
                    InitStep::JoinControl => {
                        init_step = InitStep::Done;
                    }
                    InitStep::Done => {}
                }
            } else {
                match ctrl_step {
                    CtrlStep::Setup => {
                        if early_fail {
                            if gate_armed && plant != Plant::SkipDropWake {
                                gate_armed = false;
                                open_ask = Some(None);
                            }
                            ready = Some(false);
                            ctrl_step = CtrlStep::Done;
                        } else if plant == Plant::LoadImageBeforeOpen {
                            ctrl_step = CtrlStep::LoadBootImage;
                        } else if is_eager {
                            gate_armed = false;
                            open_ask = Some(Some(1));
                            ctrl_step = CtrlStep::WaitOpenAns;
                        } else {
                            dlopen_count += 1;
                            if open_fails {
                                ready = Some(false);
                                ctrl_step = CtrlStep::Done;
                            } else {
                                preopened = true;
                                ctrl_step = CtrlStep::LoadBootImage;
                            }
                        }
                    }
                    CtrlStep::WaitOpenAns => match open_ans.take() {
                        Some(true) => {
                            preopened = true;
                            ctrl_step = CtrlStep::LoadBootImage;
                        }
                        Some(false) => {
                            ready = Some(false);
                            ctrl_step = CtrlStep::Done;
                        }
                        None => return Err(Broke::Oracle("missing open_ans".into())),
                    },
                    CtrlStep::LoadBootImage => {
                        if !preopened {
                            return Err(Broke::Oracle("boot image loaded before native library was opened".into()));
                        }
                        boot_image_loaded = true;
                        if load_image_fails {
                            ready = Some(false);
                            ctrl_step = CtrlStep::Done;
                        } else if !is_eager {
                            ready = Some(true);
                            ctrl_step = CtrlStep::ActNative;
                        } else {
                            if plant == Plant::ReleaseReadyBeforeActNative {
                                ready_sent_before_words = true;
                                ready = Some(true);
                            }
                            ctrl_step = CtrlStep::ActNative;
                        }
                    }
                    CtrlStep::ActNative => {
                        if plant == Plant::DuplicateDlopen {
                            dlopen_count += 1;
                        }
                        if load_native_fails {
                            if is_eager {
                                if ready.is_none() {
                                    ready = Some(false);
                                }
                                ctrl_step = CtrlStep::Done;
                            } else {
                                lazy_act_native_done = true;
                                ctrl_step = CtrlStep::Done;
                            }
                        } else {
                            words_bound = true;
                            bound_words_count = if has_words { 2 } else { 0 };
                            if is_eager {
                                if ready.is_none() {
                                    ready = Some(true);
                                }
                                ctrl_step = CtrlStep::EventLoop;
                            } else {
                                lazy_inits_published = true;
                                lazy_act_native_done = true;
                                ctrl_step = CtrlStep::EventLoop;
                            }
                        }
                    }
                    CtrlStep::EventLoop => {
                        ctrl_step = CtrlStep::Done;
                    }
                    CtrlStep::Done => {}
                }
            }
        }
        Err(Broke::Oracle("protocol did not finish within step bound".into()))
    }

    #[test]
    fn bzex01_native_handoff_is_single_open_ordered_and_deadlock_free() {
        check(Config::cases(4_000), |tape| run_case(tape, Plant::None));
    }

    #[test]
    fn bzex01_native_handoff_planted_bugs_are_caught() {
        control(
            Config::cases(1_000),
            Plant::None,
            Plant::DuplicateDlopen,
            "dlopen must run exactly once (no duplicate dlopen on Act::Native)",
            run_case,
        );
        control(
            Config::cases(1_000),
            Plant::None,
            Plant::LoadImageBeforeOpen,
            "boot image loaded before native library was opened",
            run_case,
        );
        control(
            Config::cases(1_000),
            Plant::None,
            Plant::ReleaseReadyBeforeActNative,
            "eager ready must wait for Act::Native to bind words before running inits",
            run_case,
        );
        control(
            Config::cases(1_000),
            Plant::None,
            Plant::SkipDropWake,
            "deadlock between initial thread and control thread",
            run_case,
        );
    }
}

/// Real `BZEX01` + real `DlNatives` tests covering `NativeStart::Eager` and `NativeStart::Lazy`,
/// with both `words = []` and `words != []`, plus Rule-23 control without pre-open.
#[cfg(all(test, any(target_os = "macos", target_os = "linux"), target_arch = "aarch64"))]
mod boot_image_native_tests {
    use core::ffi::CStr;

    use blaze_code::record::Symbol as CodeSymbol;
    #[cfg(target_os = "macos")]
    use blaze_export::native_dylib::write as write_native_lib;
    #[cfg(target_os = "linux")]
    use blaze_export::native_so::write as write_native_lib;
    use blaze_launch::Slot;
    use blaze_launch::wire::List;
    use blaze_launch::wire::RecordId;
    use blaze_launch::wire::run::{Declared, Down, Symbol as WireSymbol};
    use blaze_native::Platform;
    use blaze_native::image::{FixTo, Fixup, Image, Import, Placed, Region};
    use blaze_native::libraries::{Library, LibraryKind, Linked, Source, source as native_lib_source};
    use blaze_own::{Alloc, SharedAlloc, cap};
    use crate::guarded::{Guarded, guard};
    use blaze_run::SlotId;

    use super::bind::{Bind, BindError};
    use super::{
        Act, EagerOpenGate, Event, Folder, Layout, Memory, NativeMemory, NativeStart, RunMode, RunModeError,
        boot_image_rt, load_eager_native, load_lazy_native, open_native_for_boot_image,
    };
    use crate::native_lib::{self, DlNatives, PATH_MOST, RecordFiles};

    const ENTRY_SYM: CodeSymbol = CodeSymbol([0x11; 32]);
    const EXTRA_WORD_SYM: WireSymbol = WireSymbol([0x22; 32]);
    const OBSERVE_VENEERS_BYTES: usize = 3 * 16;

    #[cfg(target_os = "macos")]
    const START: u64 = 0x4000;
    #[cfg(target_os = "macos")]
    const GOT_AT: u64 = 0x8000;
    #[cfg(target_os = "macos")]
    const DATA_AT: u64 = 0xC000;
    #[cfg(target_os = "linux")]
    const START: u64 = 0x1_0000;
    #[cfg(target_os = "linux")]
    const GOT_AT: u64 = 0x2_0000;
    #[cfg(target_os = "linux")]
    const DATA_AT: u64 = 0x3_0000;
    const WORDS_AT: u64 = DATA_AT + 0x30;
    const MOV_W0_7: u32 = 0x5280_00E0;
    const RET: u32 = 0xd65f_03c0;

    /// Binder that resolves nothing — proves `c_seven` in `BZEX01` resolves ONLY through the
    /// pre-opened `memory.natives` dylib handle.
    struct EmptyBind;

    impl Bind for EmptyBind {
        fn address(&mut self, _name: &str, _cname: &CStr) -> Result<u64, BindError> {
            Err(BindError::NotFound)
        }
    }

    fn put32(bytes: &mut [u8], at: u64, value: u32) {
        let i = usize::try_from(at - START).expect("offset fits usize");
        bytes[i..i + 4].copy_from_slice(&value.to_le_bytes());
    }

    fn put64(bytes: &mut [u8], at: u64, value: u64) {
        let i = usize::try_from(at - START).expect("offset fits usize");
        bytes[i..i + 8].copy_from_slice(&value.to_le_bytes());
    }

    fn lib_system() -> Linked<'static> {
        #[cfg(target_os = "macos")]
        {
            const STUB: &[u8] = b"--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64e-macos ]\ninstall-name: '/usr/lib/libSystem.B.dylib'\n...\n";
            let Ok(Source::Stub(at)) = native_lib_source(Platform::MacosArm64, Library { kind: LibraryKind::Dylib, name: "c" }) else {
                panic!("`c` is named by its stub");
            };
            at.linked(STUB).unwrap_or_else(|e| panic!("the stub of `c`: {e}"))
        }
        #[cfg(target_os = "linux")]
        {
            match native_lib_source(Platform::LinuxArm64, Library { kind: LibraryKind::Dylib, name: "c" }) {
                Ok(Source::Linked(linked)) => linked,
                other => panic!("`c` is glibc's: {other:?}"),
            }
        }
    }

    fn build_native_image(word_count: u32, inits_count: u32) -> Image<'static> using alloc: Alloc<'_> {
        let words_len = 8 * u64::from(word_count);
        let inits_at = WORDS_AT + words_len;
        let inits_len = 8 * u64::from(inits_count);
        let zero_at = inits_at + inits_len;

        let mut regions: cap::Vec<Placed> = cap::Vec::new();
        let rows: [(Region, u64, u64, u8); 12] = [
            (Region::Text, START, 12, 2),
            (Region::Const, START + 12, 0, 0),
            (Region::EhFrame, START + 12, 0, 3),
            (Region::UnwindInfo, START + 12, 0, 2),
            (Region::Got, GOT_AT, 8, 3),
            (Region::Data, DATA_AT, 48, 3),
            (Region::Words, WORDS_AT, words_len, 3),
            (Region::Inits, inits_at, inits_len, 3),
            (Region::ThreadVars, zero_at, 0, 3),
            (Region::ThreadData, zero_at, 0, 0),
            (Region::ThreadZero, zero_at, 0, 0),
            (Region::Zero, zero_at, 16, 3),
        ];
        for (region, at, len, align_log2) in rows {
            regions.push(Placed { region, at, len, align_log2 });
        }

        let mut bytes: cap::Vec<u8> = cap::Vec::new();
        bytes.resize(usize::try_from(zero_at - START).expect("image size fits usize"), 0);
        put32(&mut bytes, START, MOV_W0_7);
        put32(&mut bytes, START + 4, RET);
        put32(&mut bytes, START + 8, RET);
        put32(&mut bytes, DATA_AT, native_lib::MAGIC);
        put32(&mut bytes, DATA_AT + 4, word_count);
        put32(&mut bytes, DATA_AT + 8, inits_count);
        put32(&mut bytes, DATA_AT + 12, 0);
        put64(&mut bytes, DATA_AT + 16, WORDS_AT);
        put64(&mut bytes, DATA_AT + 24, inits_at);
        put64(&mut bytes, DATA_AT + 32, zero_at);
        put64(&mut bytes, DATA_AT + 40, zero_at);

        let mut fixups: cap::Vec<Fixup> = cap::Vec::new();
        fixups.push(Fixup { at: GOT_AT, to: FixTo::Import { index: 0, addend: 0 } });
        if inits_count > 0 {
            fixups.push(Fixup { at: inits_at, to: FixTo::rebase(START + 8) });
        }

        let mut imports: cap::Vec<Import<'static>> = cap::Vec::new();
        #[cfg(target_os = "macos")]
        imports.push(Import { name: b"_puts", weak: false });
        #[cfg(target_os = "linux")]
        imports.push(Import { name: b"puts", weak: false });

        let mut exports: cap::Vec<(&'static [u8], u64)> = cap::Vec::new();
        #[cfg(target_os = "macos")]
        {
            exports.push((b"___blaze_native_v1", DATA_AT));
            exports.push((b"_c_ret", START + 8));
            exports.push((b"_c_seven", START));
        }
        #[cfg(target_os = "linux")]
        {
            exports.push((b"__blaze_native_v1", DATA_AT));
            exports.push((b"c_ret", START + 8));
            exports.push((b"c_seven", START));
        }

        let mut words: cap::Vec<&'static [u8]> = cap::Vec::new();
        if word_count == 2 {
            #[cfg(target_os = "macos")]
            {
                words.push(b"_rust_entry_word");
                words.push(b"_rust_extra_word");
            }
            #[cfg(target_os = "linux")]
            {
                words.push(b"rust_entry_word");
                words.push(b"rust_extra_word");
            }
        }

        let mut libraries: cap::Vec<Linked<'static>> = cap::Vec::new();
        libraries.push(lib_system());

        Image {
            #[cfg(target_os = "macos")]
            platform: Platform::MacosArm64,
            #[cfg(target_os = "linux")]
            platform: Platform::LinuxArm64,
            regions,
            bytes,
            file_start: START,
            end: zero_at + 16,
            fixups,
            tls: cap::Vec::new(),
            imports,
            exports,
            words,
            inits: inits_count,
            descriptor_at: DATA_AT,
            libraries,
            unwind: cap::Vec::new(),
            frames: cap::Vec::new(),
            eh_pointers: cap::Vec::new(),
        }
    }

    fn write_native_record(folder: &std::path::Path, record: RecordId, word_count: u32, inits_count: u32, alloc: Alloc<'static>) {
        let hex_bytes = blaze_hex::encode_array::<32, 64>(&record.0);
        let ident = core::str::from_utf8(&hex_bytes).expect("hex utf8");
        let img = with alloc = alloc { guard(build_native_image(word_count, inits_count), alloc) };
        let mut bytes = guard(cap::Vec::new(), alloc);
        with alloc = alloc {
            write_native_lib(&img.get().0, ident, &mut bytes.get_mut().0).unwrap_or_else(|e| panic!("native lib write failed: {e:?}"));
        }
        let mut path_buf = [0u8; PATH_MOST];
        let len = native_lib::record_path(folder.as_os_str().as_encoded_bytes(), record, &mut path_buf).expect("record path");
        let path = std::path::PathBuf::from(core::str::from_utf8(&path_buf[..len]).expect("path utf8"));
        std::fs::write(&path, bytes.as_slice()).unwrap_or_else(|e| panic!("write {}: {e}", path.display()));
    }

    fn build_bzex(entry_sym: [u8; 32], page: usize, layout: &Layout) -> cap::Vec<u8> using alloc: Alloc<'_> {
        let area_start = (layout.area + OBSERVE_VENEERS_BYTES).next_multiple_of(4096);
        let c_seven_sym = CodeSymbol::of_name("c_seven").0;
        let outside_name = b"c_seven";
        let to_u32 = |v: usize| u32::try_from(v).expect("u32");

        let mut buf = cap::Vec::with_capacity(512);
        buf.resize(blaze_ids::extent::MANIFEST_HEADER_LEN, 0);
        buf.extend_from_slice(&0u32.to_le_bytes()); // flags
        buf.extend_from_slice(&entry_sym);
        buf.extend_from_slice(&to_u32(page).to_le_bytes());
        buf.extend_from_slice(&to_u32(area_start).to_le_bytes());
        buf.extend_from_slice(&u32::MAX.to_le_bytes()); // personality_slot
        buf.extend_from_slice(&u32::MAX.to_le_bytes()); // tls_ender_slot
        buf.extend_from_slice(&u32::MAX.to_le_bytes()); // tls_desc_static_index
        buf.extend_from_slice(&0u32.to_le_bytes()); // tls_desc_area_off
        buf.extend_from_slice(&8u32.to_le_bytes()); // code_exec_len
        buf.extend_from_slice(&16u32.to_le_bytes()); // area_bytes_len
        buf.extend_from_slice(&16u32.to_le_bytes()); // area_reserved_len
        buf.extend_from_slice(&0u32.to_le_bytes()); // data_bytes_len
        buf.extend_from_slice(&0u32.to_le_bytes()); // data_reserved_len
        buf.extend_from_slice(&1u32.to_le_bytes()); // slot_count
        buf.extend_from_slice(&0u32.to_le_bytes()); // static_count
        buf.extend_from_slice(&1u32.to_le_bytes()); // outside_count
        buf.extend_from_slice(&to_u32(outside_name.len()).to_le_bytes()); // outside_text_len
        buf.extend_from_slice(&0u32.to_le_bytes()); // tls_var_count
        buf.extend_from_slice(&1u32.to_le_bytes()); // fix_count
        buf.extend_from_slice(&0u32.to_le_bytes()); // unwind_count
        buf.extend_from_slice(&to_u32(layout.words).to_le_bytes());
        buf.extend_from_slice(&to_u32(layout.address_words).to_le_bytes());
        buf.extend_from_slice(&to_u32(layout.outside).to_le_bytes());
        buf.extend_from_slice(&to_u32(layout.statics).to_le_bytes());
        buf.extend_from_slice(&to_u32(layout.stubs).to_le_bytes());
        buf.extend_from_slice(&to_u32(layout.thunks).to_le_bytes());
        buf.extend_from_slice(&0u32.to_le_bytes()); // opt_slot_count
        buf.extend_from_slice(&0u32.to_le_bytes()); // reserved
        buf.extend_from_slice(&[0u8; 32]); // opt_digest
        buf.extend_from_slice(&[0u8; 8]); // reserved2
        assert_eq!(buf.len(), crate::bzex::TABLE_START);
        buf.resize(crate::bzex::HEADER_LEN, 0);

        let pad8 = |out: &mut cap::Vec<u8>, alloc: Alloc<'_>| {
            let padded = out.len().next_multiple_of(8);
            with alloc = alloc { out.resize(padded, 0); }
        };

        // 1. area_bytes (16 bytes): [0..8] = `mov x0, #42; ret`, [8..16] = 0u64 rebased to `c_seven`.
        buf.extend_from_slice(&0xd280_0540u32.to_le_bytes());
        buf.extend_from_slice(&0xd65f_03c0u32.to_le_bytes());
        buf.extend_from_slice(&0u64.to_le_bytes());
        pad8(&mut buf, alloc);

        // 2. data_bytes (0 bytes).
        // 3. slots (1 * 88 bytes): slot 0 = ENTRY_SYM bound at code_off 0..8, relro 8..16, flags 0.
        buf.extend_from_slice(&entry_sym);
        buf.extend_from_slice(&[0x99u8; 32]); // record_id
        buf.extend_from_slice(&0u32.to_le_bytes()); // code_off
        buf.extend_from_slice(&8u32.to_le_bytes()); // code_len
        buf.extend_from_slice(&8u32.to_le_bytes()); // relro_off
        buf.extend_from_slice(&8u32.to_le_bytes()); // relro_len
        buf.extend_from_slice(&0u32.to_le_bytes()); // flags
        buf.extend_from_slice(&0u32.to_le_bytes()); // pad
        pad8(&mut buf, alloc);

        // 4. statics (0 bytes).
        // 5. outside (1 * 44 bytes): `c_seven`, strong.
        buf.extend_from_slice(&c_seven_sym);
        buf.extend_from_slice(&0u32.to_le_bytes()); // name_off
        buf.extend_from_slice(&to_u32(outside_name.len()).to_le_bytes()); // name_len
        buf.push(0); // weak = false
        buf.extend_from_slice(&[0u8; 3]); // pad
        pad8(&mut buf, alloc);

        // 6. outside_text (`c_seven`).
        buf.extend_from_slice(outside_name);
        pad8(&mut buf, alloc);

        // 7. tls_vars (0 bytes).
        // 8. fixes (1 * 12 bytes): Area[8..16] += Outside(0).
        buf.extend_from_slice(&8u32.to_le_bytes()); // offset
        buf.extend_from_slice(&0u32.to_le_bytes()); // index = 0
        buf.push(0); // slab = Area
        buf.push(2); // kind = Outside
        buf.extend_from_slice(&[0u8; 2]); // pad
        pad8(&mut buf, alloc);

        // 9. unwind_spans (0 bytes).
        crate::bzex::seal_image(&mut buf).expect("seal test image");
        buf
    }

    fn make_memory(shared_alloc: SharedAlloc<'static>) -> NativeMemory<'static, EmptyBind> {
        make_memory_for_mode(shared_alloc, super::ImageLoadMode::ParentDriven)
    }

    fn make_memory_for_mode(
        shared_alloc: SharedAlloc<'static>,
        image_mode: super::ImageLoadMode,
    ) -> NativeMemory<'static, EmptyBind> {
        let reg = crate::unwind_reg::RunRegistry::install(16, shared_alloc).expect("unwind registry");
        let unwind = reg.writer().expect("unwind writer");
        NativeMemory::new_with_image_mode(EmptyBind, shared_alloc.local(), shared_alloc, unwind, image_mode)
            .expect("NativeMemory::new_with_image_mode")
    }

    #[test]
    fn bundled_aarch64_entry_alignment_allows_inline_data() {
        use blaze_ids::extent::MANIFEST_HEADER_LEN;
        use crate::bzex::{BzexView, Geometry, HEADER_LEN, NONE_U32, SLOT_ROW_LEN, STATIC_ROW_LEN, seal_image};
        use super::ImageLoadMode::BundleAll;

        let heap = blaze_own::testing::heap();
        let g = Geometry::for_host().expect("host geometry");
        // Each failed load must leave both callable words untouched.
        let mut memory = make_memory_for_mode(heap.shared(), BundleAll);
        let call_word = memory.word(SlotId(0));
        let address_word = memory.address_word(SlotId(0));
        let area_at = memory.at(blaze_own::blaze_int::idx(g.area_start));
        let mut load = |code_off: u32, code_len: u32, align: u32, duplicate: bool| {
            // One 19-byte body in the builder's 16-byte-aligned executable slab.
            let mut bytes = [0u8; HEADER_LEN + 32 + SLOT_ROW_LEN + 2 * STATIC_ROW_LEN];
            let contract = &mut bytes[MANIFEST_HEADER_LEN..HEADER_LEN];
            contract[4..36].copy_from_slice(&ENTRY_SYM.0);
            for (off, word) in [
                (36, g.page_size), (40, g.area_start),
                (44, NONE_U32), (48, NONE_U32), (52, NONE_U32),
                (60, 32), (64, 32), (68, 32), (80, 1), (84, 2),
                (108, g.words), (112, g.address_words), (116, g.outside), (120, g.statics),
                (124, g.stubs), (128, g.thunks),
            ] {
                contract[off..off + 4].copy_from_slice(&word.to_le_bytes());
            }
            let (area, slot) = bytes[HEADER_LEN..].split_at_mut(32);
            area[..4].copy_from_slice(&0xd280_0540u32.to_le_bytes()); // mov x0, #42
            area[4..8].copy_from_slice(&RET.to_le_bytes());
            area[8..19].copy_from_slice(b"src/lib.rs\0");
            slot[..32].copy_from_slice(&ENTRY_SYM.0);
            slot[64..68].copy_from_slice(&code_off.to_le_bytes());
            slot[68..72].copy_from_slice(&code_len.to_le_bytes());
            for (i, row) in slot[SLOT_ROW_LEN..].chunks_exact_mut(STATIC_ROW_LEN).enumerate() {
                row[0] = if duplicate { 0 } else { u8::try_from(i).expect("test symbol byte") };
                row[36..40].copy_from_slice(&8u32.to_le_bytes());
                row[40..44].copy_from_slice(&align.to_le_bytes());
            }
            seal_image(&mut bytes).map_err(boot_image_rt::map_bzex_err)?;
            let view = BzexView::verify(&bytes).expect("verify bundle");
            let mut mode = RunMode::new(heap.alloc());
            let mut acts = guard(cap::Vec::new(), heap.alloc());
            mode.start(ENTRY_SYM, &mut acts).expect("start");
            boot_image_rt::load_image(
                crate::embed::BootImage::Bytes(view), ENTRY_SYM, &mut mode, &mut memory, BundleAll, |_| Ok(()),
            )
        };

        assert!(matches!(load(0, 0, 8, false), Err(RunModeError::BootImage {
            why: "empty placed slot",
        })));
        for (off, len) in [(2, 8), (0, 3)] {
            assert!(matches!(load(off, len, 8, false), Err(RunModeError::BootImage {
                why: "invalid AArch64 slot entry",
            })));
        }
        // An aligned offset of zero can still produce a misaligned pointer,
        // e.g. when the executable starts 4 KiB into a macOS 16 KiB page.
        if !area_at.is_multiple_of(1 << 31) {
            assert!(matches!(load(0, 19, 1 << 31, false), Err(RunModeError::BootImage {
                why: "BZEX01 static address violates declared alignment",
            })));
        }
        assert!(matches!(load(0, 19, 8, true), Err(RunModeError::BootImage {
            why: "duplicate static in BZEX01",
        })));
        for word in [call_word, address_word] {
            // SAFETY: both words are aligned in the live run view, before guest startup.
            assert_eq!(unsafe { core::ptr::with_exposed_provenance::<u64>(usize::try_from(word).expect("word address")).read() }, 0);
        }
        load(0, 19, 8, false).expect("load instructions with trailing inline data");
        let thunk = usize::try_from(memory.thunk(SlotId(0))).expect("thunk address");
        // SAFETY: the live mapping's flushed slot 0 thunk jumps to `mov x0, #42; ret`.
        let entry: extern "C" fn() -> u64 = unsafe { core::mem::transmute(thunk) };
        assert_eq!(entry(), 42);
    }

    fn verify_loaded_image_and_words(
        memory: &NativeMemory<'_, EmptyBind>,
        loaded: native_lib::Loaded,
        area_start: usize,
        with_words: bool,
    ) {
        assert!(memory.natives.is_some(), "DlNatives handle must remain installed after Act::Native");

        // Verify `c_seven` was resolved from the pre-opened native dylib during `load_boot_image`.
        // SAFETY: `area_start + 8..area_start + 16` is the rebased `relro` word in `memory`'s live code mapping.
        let c_seven_addr = unsafe { core::ptr::with_exposed_provenance::<u64>(usize::try_from(memory.at(area_start + 8)).expect("word address")).read() };
        assert_eq!(c_seven_addr, loaded.base + START, "c_seven must resolve to the fixture's first instruction");
        // SAFETY: `c_seven_addr` points to `_c_seven`/`c_seven` (`mov w0, #7; ret`) in a dylib never closed.
        let c_seven: extern "C" fn() -> i32 = unsafe { core::mem::transmute(usize::try_from(c_seven_addr).expect("entry address")) };
        assert_eq!(c_seven(), 7, "rebased native dylib symbol must execute and return 7");

        // Verify slot 0 kept its pre-placed `BZEX01` body (`mov x0, #42; ret`) and was NOT re-stubbed.
        // SAFETY: `memory.word(SlotId(0))` points to the live 8-byte aligned slot 0 word in `memory`.
        let slot0_word = unsafe { core::ptr::with_exposed_provenance::<u64>(usize::try_from(memory.word(SlotId(0))).expect("word address")).read() };
        assert_eq!(slot0_word, memory.at(area_start), "BZEX01 slot 0 must keep its placed body");
        // SAFETY: slot 0 thunk jumps to flushed `mov x0, #42; ret` while `memory` is alive.
        let entry_fn: extern "C" fn() -> u64 = unsafe { core::mem::transmute(usize::try_from(memory.thunk(SlotId(0))).expect("entry address")) };
        assert_eq!(entry_fn(), 42, "BZEX01 entry thunk must execute and return 42");

        if with_words {
            // Word 0 -> slot 0 (already in BZEX01); word 1 -> slot 1 (newly declared & stubbed by Act::Native).
            // SAFETY: `loaded.base + WORDS_AT` is word 0 in the loaded dylib's writable `__blaze_words`.
            let word0 = unsafe { core::ptr::with_exposed_provenance::<u64>(usize::try_from(loaded.base + WORDS_AT).expect("word address")).read() };
            // SAFETY: `loaded.base + WORDS_AT + 8` is word 1 in the loaded dylib's writable `__blaze_words`.
            let word1 = unsafe { core::ptr::with_exposed_provenance::<u64>(usize::try_from(loaded.base + WORDS_AT + 8).expect("word address")).read() };
            assert_eq!(word0, memory.thunk(SlotId(0)), "word 0 must hold slot 0's thunk");
            assert_eq!(word1, memory.thunk(SlotId(1)), "word 1 must hold slot 1's thunk");

            // SAFETY: `memory.word(SlotId(1))` points to the live 8-byte aligned slot 1 word in `memory`.
            let slot1_word = unsafe { core::ptr::with_exposed_provenance::<u64>(usize::try_from(memory.word(SlotId(1))).expect("word address")).read() };
            let expected_stub1 = memory.at(memory.layout.stubs + crate::arch::STUB_HEAD + crate::arch::STUB);
            assert_eq!(slot1_word, expected_stub1, "new native word slot 1 must be stubbed");
        }
    }

    fn send_down_native(mode: &mut RunMode<'_>, lib_id: RecordId, with_words: bool, acts: &mut Guarded<'_, cap::Vec<Act>>) {
        let pairs = [
            Declared { symbol: WireSymbol(ENTRY_SYM.0), slot: Slot(0) },
            Declared { symbol: EXTRA_WORD_SYM, slot: Slot(1) },
        ];
        let words: &[Declared] = if with_words { &pairs } else { &[] };
        let alloc = mode.alloc;
        let mut frame = guard(cap::Vec::new(), alloc);
        Down::Native { library: lib_id, words: List::of(words) }.encode(1, &mut (&mut frame.get_mut().0, alloc)).expect("Down::Native encodes");
        acts.get_mut().0.clear();
        mode.on(Event::Frame(frame.as_slice()), acts).expect("Down::Native accepted");
        assert_eq!(acts.as_slice(), &[Act::Native { record: lib_id }]);
    }

    fn write_extent(path: &std::path::Path, bytes: &[u8]) {
        use std::os::unix::fs::PermissionsExt as _;
        std::fs::write(path, bytes).expect("write test image");
        std::fs::set_permissions(path, std::fs::Permissions::from_mode(0o444)).expect("protect test image");
    }

    #[test]
    fn boot_image_rejects_writable_and_short_extents_before_installation() {
        use std::os::unix::fs::PermissionsExt as _;

        let heap = blaze_own::testing::heap();
        let mut memory = make_memory(heap.shared());
        let mut mode = RunMode::new(heap.alloc());
        let mut acts = guard(cap::Vec::new(), heap.alloc());
        mode.start(ENTRY_SYM, &mut acts).expect("start");
        let page = crate::sys::page().expect("page size");
        let image = guard(with alloc = heap.alloc() { build_bzex(ENTRY_SYM.0, page, &memory.layout) }, heap.alloc());
        let image = image.as_slice();
        let digest: [u8; 64] = blaze_hex::encode_array(&crate::bzex::record_id(image));
        let path = std::env::temp_dir().join(format!("blaze-bzex-mode-{}", std::process::id()));
        let mut load = || boot_image_rt::load_boot_image(
            std::fs::File::open(&path).expect("open test image"),
            Some(&digest), ENTRY_SYM, &mut mode, &mut memory,
            |_| panic!("invalid extent must not run native constructors"),
        );
        std::fs::write(&path, image).expect("write writable image");
        std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o644)).expect("make writable");
        assert!(matches!(load(), Err(RunModeError::BootImage { why: "cached program extent is writable" })));
        write_extent(&path, &image[..crate::bzex::HEADER_LEN - 1]);
        assert!(matches!(load(), Err(RunModeError::BootImage { why: "image file size invalid or past cap" })));
        std::fs::remove_file(path).expect("remove test image");
    }

    #[test]
    fn boot_image_digest_mismatch_precedes_slot_installation() {
        let heap = blaze_own::testing::heap();
        let page = crate::sys::page().expect("page size");
        let layout = Layout::of(page).expect("layout");
        let image = guard(with alloc = heap.alloc() { build_bzex(ENTRY_SYM.0, page, &layout) }, heap.alloc());
        let image = image.as_slice();
        let other = guard(with alloc = heap.alloc() { build_bzex([0x77; 32], page, &layout) }, heap.alloc());
        let other = other.as_slice();
        let expected = crate::bzex::record_id(other);
        let expected_hex: [u8; 64] = blaze_hex::encode_array(&expected);
        let folder = std::env::temp_dir().join(format!("blaze-bzex-mismatch-{}", std::process::id()));
        std::fs::create_dir_all(&folder).expect("create test directory");
        let path = folder.join(format!("{}", blaze_hex::Hex(&expected)));
        write_extent(&path, image);
        let mut memory = make_memory(heap.shared());
        let next = memory.next;
        let data_next = memory.data_next;
        let mut mode = RunMode::new(heap.alloc());
        let mut acts = guard(cap::Vec::new(), heap.alloc());
        mode.start(ENTRY_SYM, &mut acts).expect("start");
        let result = boot_image_rt::load_boot_image(
            std::fs::File::open(&path).expect("open mismatched image"),
            Some(&expected_hex),
            ENTRY_SYM,
            &mut mode,
            &mut memory,
            |_| panic!("a mismatched image must not run native constructors"),
        );
        std::fs::remove_file(&path).expect("remove test image");
        std::fs::remove_dir(&folder).expect("remove test directory");
        assert!(matches!(
            result,
            Err(RunModeError::BootImage { why: "checksum mismatch. The cached program was not run." })
        ), "{result:?}");
        assert_eq!(memory.next, next);
        assert_eq!(memory.data_next, data_next);
        assert!(mode.slots.to_local.get().0.is_empty());
        assert!(mode.slots.declared(ENTRY_SYM).is_none());
    }

    #[test]
    fn boot_image_requires_explicit_digest_and_ignores_filename() {
        let heap = blaze_own::testing::heap();
        let page = crate::sys::page().expect("page size");
        let layout = Layout::of(page).expect("layout");
        let image = guard(with alloc = heap.alloc() { build_bzex(ENTRY_SYM.0, page, &layout) }, heap.alloc());
        let image = image.as_slice();
        let digest = crate::bzex::record_id(image);
        let digest_hex: [u8; 64] = blaze_hex::encode_array(&digest);
        let folder = std::env::temp_dir().join(format!("blaze-bzex-explicit-digest-{}", std::process::id()));
        std::fs::create_dir_all(&folder).expect("create test directory");
        let path = folder.join("arbitrary-non-digest-name");
        write_extent(&path, image);
        let open = || std::fs::File::open(&path).expect("open test image");

        // Missing BLAZE_LAUNCH_IMAGE_DIGEST -> clear version-mismatch error.
        {
            let mut memory = make_memory(heap.shared());
            let mut mode = RunMode::new(heap.alloc());
            let mut acts = guard(cap::Vec::new(), heap.alloc());
            mode.start(ENTRY_SYM, &mut acts).expect("start");
            let err = boot_image_rt::load_boot_image(open(), None, ENTRY_SYM, &mut mode, &mut memory, |_| Ok(()));
            assert!(
                matches!(err, Err(RunModeError::BootImage { why }) if why.contains("missing checksum")),
                "missing digest must report clear version mismatch: {err:?}"
            );
        }

        // Malformed BLAZE_LAUNCH_IMAGE_DIGEST -> rejected before mapping.
        {
            let mut memory = make_memory(heap.shared());
            let mut mode = RunMode::new(heap.alloc());
            let mut acts = guard(cap::Vec::new(), heap.alloc());
            mode.start(ENTRY_SYM, &mut acts).expect("start");
            let err = boot_image_rt::load_boot_image(open(), Some(b"not-hex"), ENTRY_SYM, &mut mode, &mut memory, |_| Ok(()));
            assert!(
                matches!(err, Err(RunModeError::BootImage { why: "invalid checksum. Expected 64 hexadecimal digits." })),
                "malformed digest must be rejected: {err:?}"
            );
        }

        // Valid explicit BLAZE_LAUNCH_IMAGE_DIGEST succeeds even when filename is NOT a digest.
        // (Reaches `Outside(c_seven)` after passing digest verification and full BZEX01 parsing.)
        {
            let mut memory = make_memory(heap.shared());
            let mut mode = RunMode::new(heap.alloc());
            let mut acts = guard(cap::Vec::new(), heap.alloc());
            mode.start(ENTRY_SYM, &mut acts).expect("start");
            let err = boot_image_rt::load_boot_image(open(), Some(&digest_hex), ENTRY_SYM, &mut mode, &mut memory, |_| Ok(()));
            let expected_sym = CodeSymbol::of_name("c_seven");
            assert!(
                matches!(err, Err(RunModeError::Outside { symbol, .. }) if symbol == expected_sym),
                "explicit digest must pass even with non-digest filename: {err:?}"
            );
        }

        drop(std::fs::remove_dir_all(&folder));
    }

    #[test]
    fn bzex01_with_eager_and_lazy_native_empty_and_nonempty_words() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let shared_alloc = heap.shared();
        let page = crate::sys::page().expect("page size");
        let layout = Layout::of(page).expect("layout");
        let area_start = (layout.area + OBSERVE_VENEERS_BYTES).next_multiple_of(4096);

        let folder = std::env::temp_dir().join(format!("blaze-bzex-native-{}", std::process::id()));
        std::fs::create_dir_all(&folder).unwrap_or_else(|e| panic!("mkdir {}: {e}", folder.display()));
        let image = guard(with alloc = heap.alloc() { build_bzex(ENTRY_SYM.0, page, &layout) }, heap.alloc());
        let image = image.as_slice();
        let digest = crate::bzex::record_id(image);
        let digest_hex: [u8; 64] = blaze_hex::encode_array(&digest);
        let bzex_path = folder.join(format!("{}", blaze_hex::Hex(&digest)));
        write_extent(&bzex_path, image);
        let open = || std::fs::File::open(&bzex_path).expect("open test image");
        let source = Folder::new(folder.as_os_str().as_encoded_bytes());

        // Rule 23 control: WITHOUT pre-opening the native library, `load_boot_image` fails to resolve `c_seven`.
        {
            let mut memory = make_memory(shared_alloc);
            let mut mode = RunMode::new(alloc);
            let mut acts = guard(cap::Vec::new(), alloc);
            mode.start(ENTRY_SYM, &mut acts).expect("start");
            let err = boot_image_rt::load_boot_image(open(), Some(&digest_hex), ENTRY_SYM, &mut mode, &mut memory, |_| Ok(()));
            let expected_sym = CodeSymbol::of_name("c_seven");
            assert!(
                matches!(err, Err(RunModeError::Outside { symbol, .. }) if symbol == expected_sym),
                "control without pre-open must fail on c_seven: {err:?}"
            );
        }

        // Cases 1 & 2: `BZEX01` + `NativeStart::Eager`, with `words = []` and `words != []`.
        for (lib_byte, with_words) in [(0x61u8, false), (0x62u8, true)] {
            let lib_id = RecordId([lib_byte; 32]);
            let word_count = if with_words { 2 } else { 0 };
            write_native_record(&folder, lib_id, word_count, 1, alloc);

            let open_ask: crate::sys::Handoff<Option<RecordId>> = crate::sys::Handoff::new();
            let open_ans: crate::sys::Handoff<Result<DlNatives, RunModeError>> = crate::sys::Handoff::new();
            let mut open_count = 0u32;

            let loaded = std::thread::scope(|scope| {
                let handle = scope.spawn(|| {
                    let local_alloc = shared_alloc.local();
                    let mut memory = make_memory(shared_alloc);
                    let mut mode = RunMode::new(local_alloc);
                    let mut acts = guard(cap::Vec::new(), local_alloc);
                    mode.start(ENTRY_SYM, &mut acts).expect("start");
                    let mut open_gate = EagerOpenGate { bridge: Some((&open_ask, &open_ans)) };

                    boot_image_rt::load_boot_image(open(), Some(&digest_hex), ENTRY_SYM, &mut mode, &mut memory, |memory| {
                        open_native_for_boot_image(NativeStart::Eager(lib_id), &source, &mut open_gate, memory)
                    }).expect("BZEX01 loads with pre-opened eager native library");

                    send_down_native(&mut mode, lib_id, with_words, &mut acts);
                    let loaded = load_eager_native(lib_id, &mut mode, &mut open_gate, &mut memory)
                        .expect("Act::Native reuses pre-opened eager handle");
                    verify_loaded_image_and_words(&memory, loaded, area_start, with_words);
                    loaded
                });
                if let Some(rec) = open_ask.take() {
                    open_count += 1;
                    assert_eq!(rec, lib_id);
                    open_ans.put(DlNatives::open_record(source.folder(), rec));
                }
                handle.join().expect("scoped eager test thread")
            });

            assert_eq!(open_count, 1, "eager dlopen must happen exactly once on initial thread");
            assert_eq!(loaded.record, lib_id);
            assert_eq!(loaded.inits, 1);
            native_lib::run_inits(loaded).expect("eager C initializer runs cleanly");
        }

        // Cases 3 & 4: `BZEX01` + `NativeStart::Lazy`, with `words = []` and `words != []`.
        let lazy_inits: u32 = if cfg!(target_os = "linux") { 0 } else { 1 };
        for (lib_byte, with_words) in [(0x63u8, false), (0x64u8, true)] {
            let lib_id = RecordId([lib_byte; 32]);
            let word_count = if with_words { 2 } else { 0 };
            write_native_record(&folder, lib_id, word_count, lazy_inits, alloc);

            let mut memory = make_memory(shared_alloc);
            let mut mode = RunMode::new(alloc);
            let mut acts = guard(cap::Vec::new(), alloc);
            mode.start(ENTRY_SYM, &mut acts).expect("start");
            let mut open_gate = EagerOpenGate { bridge: None };

            boot_image_rt::load_boot_image(open(), Some(&digest_hex), ENTRY_SYM, &mut mode, &mut memory, |memory| {
                open_native_for_boot_image(NativeStart::Lazy(lib_id), &source, &mut open_gate, memory)
            }).expect("BZEX01 loads with pre-opened lazy native library");

            send_down_native(&mut mode, lib_id, with_words, &mut acts);
            let loaded = load_lazy_native(&mut mode, &source, &mut memory)
                .expect("Act::Native reuses pre-opened lazy handle");
            memory.shared.publish_lazy_inits(loaded).expect("first lazy initializer publication");
            assert_eq!(loaded.record, lib_id);
            assert_eq!(loaded.inits, lazy_inits);
            verify_loaded_image_and_words(&memory, loaded, area_start, with_words);
            native_lib::run_inits(loaded).expect("lazy C initializer runs cleanly");
        }

        // Case 5 (regression for BZEX01 + DSO-bound symbol): binding `__dso_handle` while
        // `memory.natives` is already pre-opened for `BZEX01` must bind against the guest handle
        // and NOT be rejected as `NoNativeLibrary` when `Act::Native` subsequently arrives.
        {
            let lib_id = RecordId([0x65u8; 32]);
            write_native_record(&folder, lib_id, 0, lazy_inits, alloc);
            let reg = crate::unwind_reg::RunRegistry::install(16, shared_alloc).expect("unwind registry");
            let unwind = reg.writer().expect("unwind writer");
            let mut memory = NativeMemory::new(super::LauncherOwn::new(EmptyBind), alloc, shared_alloc, unwind)
                .expect("NativeMemory::new with LauncherOwn");
            let mut mode = RunMode::new(alloc);
            let mut acts = guard(cap::Vec::new(), alloc);
            mode.start(ENTRY_SYM, &mut acts).expect("start");
            let mut open_gate = EagerOpenGate { bridge: None };

            open_native_for_boot_image(NativeStart::Lazy(lib_id), &source, &mut open_gate, &mut memory)
                .expect("pre-open native before BZEX01");
            let preopened_base = memory.natives.as_ref().and_then(DlNatives::base).expect("pre-opened base");
            boot_image_rt::load_boot_image(open(), Some(&digest_hex), ENTRY_SYM, &mut mode, &mut memory, |_| Ok(()))
                .expect("BZEX01 loads with pre-opened native");
            let dso_sym = CodeSymbol::of_name("__dso_handle");
            let bound = memory.outside(lib_id, dso_sym, "__dso_handle", false)
                .expect("binding __dso_handle after pre-open succeeds");
            assert_eq!(bound.value, preopened_base, "__dso_handle binds to pre-opened guest base");

            send_down_native(&mut mode, lib_id, false, &mut acts);
            let loaded = load_lazy_native(&mut mode, &source, &mut memory)
                .expect("Act::Native must accept pre-opened handle after BZEX01 bound __dso_handle");
            assert_eq!(loaded.base, preopened_base);
        }

        drop(std::fs::remove_dir_all(&folder));
    }
}

#[cfg(test)]
mod tier_up_tests {
    use super::*;
    use blaze_launch::wire::List;
    use blaze_launch::wire::tier_up::{TierUpDown, TierUpReady, TierUpUp, is_tier_up_frame};
    use blaze_tier::record::{Emitted, encoded, seal};

    #[test]
    fn reservations_align_absolute_addresses_and_reject_wrapped_ends() {
        assert_eq!(reservation(4096, 1, 4104, 8, 8192), Some((8192, 4104)));
        assert_eq!(reservation(4096, 1, 4103, 8, 8192), None);
        assert_eq!(reservation(4096, 1, 4104, usize::MAX, 8), None);
        assert_eq!(reservation(u64::MAX - 1, 0, 8, 1, 8), None);
        assert_eq!(reservation(0, 0, 8, 1, 0), None);
    }

    #[cfg(unix)]
    #[test]
    fn observe_stub_index_links_only_siblings_across_growth() {
        let mut stubs = ObserveStubs::new(blaze_own::testing::heap().alloc());
        stubs.insert(SlotId(1), ObserveKind::Hook, 16);
        for slot in 2..4096 {
            stubs.insert(SlotId(slot), ObserveKind::Span, u64::from(slot) * 32);
        }
        stubs.insert(SlotId(1), ObserveKind::Span, 32);
        assert!(stubs.for_slot(SlotId(1)).eq([(ObserveKind::Span, 32), (ObserveKind::Hook, 16)]));
        assert_eq!(stubs.for_slot(SlotId(0)).next(), None);
        assert_eq!(stubs.for_slot(SlotId(4096)).next(), None);
    }

    #[test]
    fn executable_record_requires_an_entry_instruction() {
        let alloc = blaze_own::testing::heap().alloc();
        for len in [0, 3, 4, 5] {
            let mut rec = Emitted::new_in(alloc);
            with alloc = alloc { rec.code.extend_from_slice(&[0; 5][..len]); }
            let bytes = encoded(&seal(rec).expect("valid container"), alloc);
            assert_eq!(read_executable_record(bytes.as_slice(), None).is_ok(), len >= 4);
        }
    }

    #[test]
    fn executable_leaf_must_match_the_executing_architecture() {
        use blaze_tier::Arch;
        let alloc = blaze_own::testing::heap().alloc();
        for arch in [Arch::Arm64, Arch::X86_64] {
            let mut rec = Emitted::new_in(alloc);
            rec.is_x86_64 = arch == Arch::X86_64;
            with alloc = alloc { rec.code.extend_from_slice(&[0; 4]); }
            let bytes = encoded(&seal(rec).expect("valid leaf"), alloc);
            for target in [Arch::Arm64, Arch::X86_64] {
                let result = read_executable_record(bytes.as_slice(), Some(target));
                if arch == target {
                    assert!(result.is_ok());
                } else {
                    assert!(matches!(result, Err(FormError::Tag { .. })));
                }
            }
        }
    }

    #[test]
    fn counter_is_queued_is_nondestructive_and_preserves_observed_calls() {
        use crate::observe::Counter;

        #[repr(C, align(16))]
        struct Aligned(Counter);

        let threshold = 17;
        let mut counter = Aligned(Counter::new(threshold));
        counter.0.left = 0;
        counter.0.queued = 1;
        let ptr = core::ptr::addr_of_mut!(counter.0);
        // SAFETY: The local counter is live, 16-byte aligned and exclusively held throughout.
        unsafe {
            assert!(Counter::is_queued(ptr));
            assert!(Counter::is_queued(ptr));
            assert_eq!(Counter::observed_calls(ptr), threshold);
        }
        assert_eq!(counter.0.queued, 1);
    }

    struct EmptySource;

    impl RecordSource for EmptySource {
        fn bytes(&self, id: RecordId) -> Result<&[u8], RunModeError> {
            Err(RunModeError::Missing { record: id, errno: 2 })
        }
    }

    struct TierMem {
        area_next: u64,
        hot_next: u64,
        stub_next: u64,
        slot_words: Guarded<'static, cap::Vec<(SlotId, u64)>>,
        body_words: Guarded<'static, cap::Vec<(SlotId, u64)>>,
        hot_queue: Guarded<'static, cap::VecDeque<SlotId>>,
        threshold: u32,
    }

    impl TierMem {
        fn new() -> TierMem {
            TierMem {
                area_next: 0x1000_0000,
                hot_next: 0x5000_0000,
                stub_next: 0x2000_0000,
                slot_words: guard(cap::Vec::new(), blaze_own::testing::heap().alloc()),
                body_words: guard(cap::Vec::new(), blaze_own::testing::heap().alloc()),
                hot_queue: guard(cap::VecDeque::new(), blaze_own::testing::heap().alloc()),
                threshold: TIER_UP_CALL_THRESHOLD,
            }
        }
    }

    impl Memory for TierMem {
        fn stub(&mut self, _: SlotId) -> Result<(), RunModeError> { Ok(()) }
        fn word(&self, s: SlotId) -> u64 { 0x0100_0000 + u64::from(s.0) * 8 }
        fn address_word(&self, s: SlotId) -> u64 { 0x0200_0000 + u64::from(s.0) * 8 }
        fn thunk(&self, s: SlotId) -> u64 { 0x0300_0000 + u64::from(s.0) * 16 }
        fn outside(&mut self, _: RecordId, _: CodeSymbol, _: &str, _: bool) -> Result<Outside, RunModeError> {
            unreachable!("no C names")
        }
        fn reserve(&mut self, len: usize, align: usize) -> Result<u64, RunModeError> {
            let at = self.area_next.next_multiple_of(crate::wide(align));
            self.area_next = at + crate::wide(len);
            Ok(at)
        }
        fn reserve_hot(&mut self, len: usize, align: usize) -> Result<u64, RunModeError> {
            let at = self.hot_next.next_multiple_of(crate::wide(align));
            self.hot_next = at + crate::wide(len);
            Ok(at)
        }
        fn carry(&mut self, step: Step, placing: &Placing<'_>) -> Result<(), RunModeError> {
            if step == Step::Store {
                let (words, alloc) = self.slot_words.get_mut();
                with alloc = *alloc { words.push((placing.slot, placing.code_at)); }
            }
            Ok(())
        }
        fn reserve_data(&mut self, _: usize, _: usize) -> Result<u64, RunModeError> { unreachable!("no data") }
        fn static_word(&self, _: u32) -> u64 { unreachable!("no statics") }
        fn publish_static(&mut self, _: u32, _: u64, _: &[u8], _: Room) -> Result<(), RunModeError> { unreachable!("no statics") }
        fn thread_key(&mut self, _: u64) -> Result<ThreadKey, RunModeError> { unreachable!("no tls") }
        fn write(&mut self, _: u64, _: &[u8]) -> Result<(), RunModeError> { unreachable!("no write") }
        fn ensure_observe_stub(&mut self, _: SlotId, _: ObserveKind) -> Result<u64, RunModeError> {
            let at = self.stub_next;
            self.stub_next += 64;
            Ok(at)
        }
        fn store_body_word(&mut self, slot: SlotId, body: u64) -> Result<(), RunModeError> {
            let (words, alloc) = self.body_words.get_mut();
            with alloc = *alloc { words.push((slot, body)); }
            Ok(())
        }
        fn store_slot_word(&mut self, slot: SlotId, target: u64) -> Result<(), RunModeError> {
            let (words, alloc) = self.slot_words.get_mut();
            with alloc = *alloc { words.push((slot, target)); }
            Ok(())
        }
        fn set_count_threshold(&mut self, threshold: u32) {
            self.threshold = threshold;
        }
        fn peek_hot_counters(&self, hot: &mut cap::Vec<SlotId>) using alloc: Alloc<'_> {
            for &slot in self.hot_queue.get().0.iter() {
                hot.push(slot);
            }
        }
        fn ack_hot_counter(&mut self, slot: SlotId) {
            // Acknowledgements must follow peek order and stop at the first blocked slot.
            assert_eq!(self.hot_queue.get_mut().0.pop_front(), Some(slot));
        }
    }

    fn seed_hot_slots(mode: &mut RunMode<'_>, mem: &mut TierMem, total: u32) {
        mode.tier_up.enable(TIER_UP_CALL_THRESHOLD, 32);
        for index in 0..total {
            let mut symbol = [0u8; 32];
            symbol[..4].copy_from_slice(&(index + 1).to_le_bytes());
            let (slot, new) = mode.declare_pair(WireSymbol(symbol), Slot(index)).expect("declare");
            assert!(new);
            assert_eq!(slot, SlotId(index));
            with alloc = blaze_own::testing::heap().alloc() { mem.hot_queue.get_mut().0.push_back(slot); }
        }
    }

    #[test]
    fn poll_hot_counters_into_ring_stops_immediately_on_ring_full_without_livelock() {
        let mut mode = RunMode::new(blaze_own::testing::heap().alloc());
        let mut mem = TierMem::new();
        seed_hot_slots(&mut mode, &mut mem, 2);
        let ring = crate::ShmPromoteRing::create_anonymous(crate::ShmRingConfig {
            req_capacity: 2,
            done_capacity: 2,
            slot_count: 4,
        }).expect("tiny ring");
        for slot_idx in 2..4 {
            let status = ring.try_enqueue_nonblocking(crate::PromoteReq {
                slot_idx,
                item_key: [0; 16],
                priority_hits: TIER_UP_CALL_THRESHOLD,
                kind: crate::PromoteKind::HotCall,
            });
            assert_eq!(status, crate::EnqueueStatus::Queued);
        }

        let mut attempts = 0;
        let queued = mode.poll_hot_counters_into_ring(&mut mem, &ring, |slot, _| {
            attempts += 1;
            assert_eq!(attempts, 1, "must stop after the first blocked enqueue");
            assert_eq!(slot, Slot(0));
        }).expect("full ring");
        assert_eq!(attempts, 1);
        assert_eq!(queued, 0);
        assert_eq!(mode.inflight_tierup(), 0);
        assert_eq!(mem.hot_queue.get().0.len(), 2);
        for index in 0..2 {
            assert_eq!(mode.tier_state(SlotId(index)), TierState::Cold);
            assert!(!ring.is_slot_pending(index));
        }

        for index in 2..4 {
            assert_eq!(ring.try_pop_request().expect("filler").slot_idx, index);
            ring.clear_pending(index);
        }
        assert_eq!(mode.poll_hot_counters_into_ring(&mut mem, &ring, |_, _| {}).expect("retry"), 2);
        assert_eq!(mode.inflight_tierup(), 2);
        assert!(mem.hot_queue.get().0.is_empty());
        for index in 0..2 {
            assert_eq!(ring.try_pop_request().expect("hot slot").slot_idx, index);
            assert_eq!(mode.tier_state(SlotId(index)), TierState::Queued);
            ring.clear_pending(index);
        }
    }

    #[test]
    fn skipped_then_patched_slot_can_requeue_on_the_promote_ring() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut mode = RunMode::new(alloc);
        let mut mem = TierMem::new();
        let mut acts = guard(cap::Vec::new(), alloc);
        let ring = crate::ShmPromoteRing::create_anonymous(crate::ShmRingConfig {
            req_capacity: 2,
            done_capacity: 2,
            slot_count: 2,
        }).expect("ring");
        let slot = Slot(1);
        let symbol = WireSymbol([7; 32]);
        let (local, _) = mode.declare_pair(symbol, slot).expect("declare");
        assert_ne!(local.0, slot.0);
        let (fast, fast_bytes) = ret_record(alloc, 0xd280_0000);
        let (patch, patch_bytes) = ret_record(alloc, 0xd280_0020);
        for (record, part) in [(fast, fast_bytes.as_slice()), (patch, patch_bytes.as_slice())] {
            mode.down(Down::Bytes { record, at: 0, total: crate::wide(part.len()), part }, &mut acts).expect("bytes");
        }
        mode.down(Down::Publish { slot, tier: Tier::Zero, record: fast }, &mut acts).expect("publish");
        mode.place(local, fast, &EmptySource, &mut mem, Plant::None, &mut acts).expect("place");
        acts.get_mut().0.clear();
        mode.enable_tier_up(TIER_UP_CALL_THRESHOLD, 1);
        with alloc = alloc { mem.hot_queue.get_mut().0.push_back(local); }
        assert_eq!(mode.poll_hot_counters_into_ring(&mut mem, &ring, |_, _| {}).expect("enqueue"), 1);
        assert_eq!(ring.try_pop_request().expect("first request").slot_idx, slot.0);
        assert!(ring.is_slot_pending(slot.0));

        mode.on_tier_up_down(TierUpDown::Skip { slot, symbol }, &mut acts).expect("skip");
        assert_eq!(mode.tier_state(local), TierState::Skipped);
        assert_eq!(mode.cleared_promote_slots.as_slice(), &[slot]);
        let sig_hash = FnSigHash([3; 32]);
        mode.down(Down::SlotSig { pairs: List::of(&[SlotSig { slot, sig_hash }]) }, &mut acts).expect("signature");
        let bind = PatchBind { slot, record: patch, sig_hash };
        mode.down(Down::PatchSlot { txn: Txn(1), binds: List::of(&[bind]), together: false }, &mut acts).expect("patch");
        mode.apply_hot_patch(&EmptySource, &mut mem, Plant::None).expect("apply");
        assert_eq!(mode.tier_state(local), TierState::Cold);
        assert_eq!(mode.cleared_promote_slots.as_slice(), &[slot]);

        with alloc = alloc { mem.hot_queue.get_mut().0.push_back(local); }
        assert_eq!(mode.poll_hot_counters_into_ring(&mut mem, &ring, |_, _| {}).expect("requeue"), 1);
        assert_eq!(ring.try_pop_request().expect("fresh request").slot_idx, slot.0);
        assert!(mode.cleared_promote_slots.as_slice().is_empty());
        assert_eq!(mode.tier_state(local), TierState::Queued);
    }

    #[test]
    fn poll_hot_counters_preserves_slots_past_inflight_and_old_pending_cap() {
        let mut mode = RunMode::new(blaze_own::testing::heap().alloc());
        let mut mem = TierMem::new();
        seed_hot_slots(&mut mode, &mut mem, 350);
        for start in (0usize..350).step_by(32) {
            let end = (start + 32).min(350);
            assert_eq!(mode.poll_hot_counters(&mut mem).expect("wave"), end - start);
            assert_eq!(mode.inflight_tierup(), end - start);
            assert_eq!(mem.hot_queue.get().0.len(), 350 - end);
            let mut frames = mode.outbox();
            for index in start..end {
                let (item, took) = split(frames).expect("frame").expect("request");
                let (_, TierUpUp::Request(req)) = TierUpUp::decode(item).expect("request") else {
                    panic!("expected hot request");
                };
                assert_eq!(req.slot, Slot(u32::try_from(index).expect("slot")));
                frames = &frames[took..];
            }
            assert!(frames.is_empty());
            mode.sent();
            for index in start..end {
                let slot = SlotId(u32::try_from(index).expect("slot"));
                assert_eq!(mode.tier_up.mark_skipped(slot), TierState::Queued);
            }
            assert_eq!(mode.inflight_tierup(), 0);
        }
        assert_eq!(mode.poll_hot_counters(&mut mem).expect("all acknowledged"), 0);
    }

    fn ret_record(alloc: Alloc<'static>, tag_inst: u32) -> (RecordId, blaze_tier::record::RecordBytes<'static>) {
        let mut rec = Emitted::new_in(alloc);
        with alloc = alloc {
            rec.code.extend_from_slice(&tag_inst.to_le_bytes());
            rec.code.extend_from_slice(&0xd65f_03c0u32.to_le_bytes());
        }
        let out = encoded(&seal(rec).expect("seal"), alloc);
        let id = RecordId(blaze_blake3::hash(out.as_slice()));
        (id, out)
    }

    fn assert_patch_refused_before_placement<const N: usize>(
        signatures: &[SlotSig],
        slots: [Slot; N],
        expected: HotPatchUp,
    ) {
        let alloc = blaze_own::testing::heap().alloc();
        let mut mode = RunMode::new(alloc);
        let mut acts = guard(cap::Vec::new(), alloc);
        let mut mem = TierMem::new();
        let pairs = [
            Declared { symbol: WireSymbol([1; 32]), slot: Slot(0) },
            Declared { symbol: WireSymbol([2; 32]), slot: Slot(1) },
        ];
        mode.down(Down::Declare { pairs: List::of(&pairs) }, &mut acts).expect("declare");
        let (fast, fast_bytes) = ret_record(alloc, 0xd280_0000);
        let (patch, patch_bytes) = ret_record(alloc, 0xd280_0020);
        for (record, part) in [(fast, fast_bytes.as_slice()), (patch, patch_bytes.as_slice())] {
            mode.down(Down::Bytes { record, at: 0, total: crate::wide(part.len()), part }, &mut acts).expect("bytes");
        }
        // Only the first slot has a live body.
        mem.stub(SlotId(0)).expect("stub");
        mode.down(Down::Publish { slot: Slot(0), tier: Tier::Zero, record: fast }, &mut acts).expect("publish");
        mode.place(SlotId(0), fast, &EmptySource, &mut mem, Plant::None, &mut acts).expect("place");
        if !signatures.is_empty() {
            mode.down(Down::SlotSig { pairs: List::of(signatures) }, &mut acts).expect("signatures");
        }
        mode.sent();
        acts.get_mut().0.clear();
        let old_body = mode.observe.body(Slot(0)).expect("bound");
        let before = (mem.area_next, mem.hot_next, mem.slot_words.as_slice().len(), mem.body_words.as_slice().len());
        let binds = slots.map(|slot| PatchBind { slot, record: patch, sig_hash: FnSigHash([7; 32]) });
        mode.down(Down::PatchSlot {
            txn: Txn(1), binds: List::of(&binds), together: binds.len() > 1,
        }, &mut acts).expect("patch");
        assert_eq!(acts.as_slice(), &[Act::HotPatch]);
        mode.apply_hot_patch(&EmptySource, &mut mem, Plant::None).expect("refuse");
        let (item, took) = split(mode.outbox()).expect("frame").expect("reply");
        assert_eq!(took, mode.outbox().len());
        assert_eq!(HotPatchUp::decode(item).expect("decode").1, expected);
        assert_eq!(mode.observe.body(Slot(0)), Some(old_body));
        assert!(mode.observe.len() <= 1 || mode.observe.body(Slot(1)).is_none());
        assert_eq!((mem.area_next, mem.hot_next, mem.slot_words.as_slice().len(), mem.body_words.as_slice().len()), before);
    }

    #[test]
    fn repeated_patch_slot_refuses_before_placement() {
        let signatures = [SlotSig { slot: Slot(0), sig_hash: FnSigHash([7; 32]) }];
        assert_patch_refused_before_placement(&signatures, [Slot(0), Slot(0)], HotPatchUp::HotPatchRefused {
            txn: Txn(1),
            slot: Slot(0),
            reason: HotPatchRefuse::DuplicateSlot,
        });
    }

    #[test]
    fn patch_without_slot_signature_refuses_before_placement() {
        assert_patch_refused_before_placement(&[], [Slot(0)], HotPatchUp::HotPatchRefused {
            txn: Txn(1),
            slot: Slot(0),
            reason: HotPatchRefuse::SigMismatch { expected: FnSigHash::ZERO, got: FnSigHash([7; 32]) },
        });
    }

    #[test]
    fn single_and_together_patches_refuse_unbound_slots_before_placement() {
        let slots = [Slot(0), Slot(1)];
        let signatures = slots.map(|slot| SlotSig { slot, sig_hash: FnSigHash([7; 32]) });
        let refusal = HotPatchUp::HotPatchRefused {
            txn: Txn(1),
            slot: Slot(1),
            reason: HotPatchRefuse::InvalidBatch,
        };
        assert_patch_refused_before_placement(&signatures, [Slot(1)], refusal);
        assert_patch_refused_before_placement(&signatures, slots, refusal);
    }

    #[test]
    fn tier_up_ready_retreats_inliners_on_patch_and_rejects_invalid_slots() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut mode = RunMode::new(alloc);
        let mut acts = guard(cap::Vec::new(), alloc);
        let mut mem = TierMem::new();
        // Reverse the wire and local numbers so a raw wire slot would look like self-inlining.
        let callee = Declared { symbol: WireSymbol([1; 32]), slot: Slot(1) };
        let caller = Declared { symbol: WireSymbol([2; 32]), slot: Slot(0) };
        mode.down(Down::Declare { pairs: List::of(&[callee, caller]) }, &mut acts).expect("declare");
        let (fast, fast_bytes) = ret_record(alloc, 0xd280_0000);
        let (opt, opt_bytes) = ret_record(alloc, 0xd280_0020);
        let (patch, patch_bytes) = ret_record(alloc, 0xd280_0040);
        for (record, part) in [(fast, fast_bytes.as_slice()), (patch, patch_bytes.as_slice())] {
            mode.down(Down::Bytes { record, at: 0, total: crate::wide(part.len()), part }, &mut acts).expect("bytes");
        }
        for slot in [callee.slot, caller.slot] {
            let local = mode.slots.local(slot).expect("declared");
            mem.stub(local).expect("stub");
            mode.down(Down::Publish { slot, tier: Tier::Zero, record: fast }, &mut acts).expect("publish");
            mode.place(local, fast, &EmptySource, &mut mem, Plant::None, &mut acts).expect("place");
        }
        acts.get_mut().0.clear();
        let local = mode.slots.local(caller.slot).expect("caller");
        let fast_body = mode.observe.body(Slot(local.0)).expect("fast body");
        let ready = TierUpReady {
            slot: caller.slot,
            symbol: caller.symbol,
            record: opt,
            code_record: opt_bytes.as_slice(),
            values: &[],
            inlined: List::of(&[Slot(1)]),
        };
        let undeclared = TierUpReady { inlined: List::of(&[Slot(1), Slot(2)]), ..ready };
        assert!(matches!(
            mode.on_tier_up_down(TierUpDown::Ready(undeclared), &mut acts),
            Err(RunModeError::Undeclared { slot: Slot(2) })
        ));
        assert!(mode.tier_up_records.get(opt).is_none());
        assert!(matches!(
            mode.on_tier_up_down(TierUpDown::Skip { slot: caller.slot, symbol: callee.symbol }, &mut acts),
            Err(RunModeError::TierUpSlotMismatch { message: "Skip", .. })
        ));
        for msg in [
            Down::Publish { slot: caller.slot, tier: Tier::Optimized, record: opt },
            Down::Positioned { slot: caller.slot, tier: Tier::Optimized, record: opt, values: &[] },
        ] {
            assert!(matches!(mode.down(msg, &mut acts), Err(RunModeError::NotBuilt { .. })));
        }
        assert!(acts.as_slice().is_empty());

        let mut frame = guard(cap::Vec::new(), alloc);
        TierUpDown::Ready(ready).encode_into(1, &mut (&mut frame.get_mut().0, alloc)).expect("encode ready");
        mode.on(Event::Frame(frame.as_slice()), &mut acts).expect("ready");
        assert_eq!(acts.as_slice(), &[Act::Promote { slot: local, record: opt }]);
        mode.promote(local, opt, &EmptySource, &mut mem, Plant::None).expect("promote");
        assert_ne!(mode.observe.body(Slot(local.0)).expect("opt body"), fast_body);
        assert_eq!(mode.tier_state(local), TierState::Opt);
        mode.drain_cleared_promote_slots(|slot| assert_eq!(slot, caller.slot));
        acts.get_mut().0.clear();

        let sig_hash = FnSigHash([7; 32]);
        let sig = SlotSig { slot: callee.slot, sig_hash };
        mode.down(Down::SlotSig { pairs: List::of(&[sig]) }, &mut acts).expect("signature");
        let bind = PatchBind { slot: callee.slot, record: patch, sig_hash };
        mode.down(Down::PatchSlot { txn: Txn(1), binds: List::of(&[bind]), together: false }, &mut acts).expect("patch");
        assert_eq!(acts.as_slice(), &[Act::HotPatch]);
        // A reply already decoded behind the patch must see the committed edit.
        mode.on(Event::Frame(frame.as_slice()), &mut acts).expect("queued ready");
        let first = mem.slot_words.as_slice().len();
        mode.apply_hot_patch(&EmptySource, &mut mem, Plant::None).expect("apply patch");
        assert_eq!(mem.slot_words.as_slice()[first], (local, fast_body), "retreat precedes callee publication");
        assert_eq!(mem.slot_words.as_slice()[first + 1].0, mode.slots.local(callee.slot).expect("callee"));
        assert_eq!(mode.tier_state(local), TierState::Cold);
        assert_eq!(mode.cleared_promote_slots.as_slice(), &[caller.slot, callee.slot]);
        assert_eq!(mode.observe.optimized_body(Slot(local.0)), None);
        assert_eq!(mode.observe.body(Slot(local.0)), Some(fast_body));
        let last = mem.slot_words.as_slice().iter().rev().find(|&&(slot, _)| slot == local);
        assert_eq!(last, Some(&(local, fast_body)));

        mode.drain_cleared_promote_slots(|_| {});
        mode.enable_tier_up(1, 1);
        assert!(mode.tier_up.try_queue(local));
        let edited = mode.slots.local(callee.slot).expect("edited slot");
        let before = (mem.hot_next, mem.slot_words.as_slice().len(), mem.body_words.as_slice().len());
        mode.down(Down::Promote { slot: callee.slot, record: opt, inlined: List::of(&[]), values: &[] }, &mut acts)
            .expect("late promotion");
        assert!(matches!(
            mode.promote(edited, opt, &EmptySource, &mut mem, Plant::None),
            Err(RunModeError::PositionOrder { .. })
        ));
        mode.promote(local, opt, &EmptySource, &mut mem, Plant::None).expect("skip stale inline");
        mode.promote(edited, opt, &EmptySource, &mut mem, Plant::None).expect("skip stale body");
        assert_eq!(mode.tier_up.inflight, 0);
        assert_eq!(mode.tier_state(local), TierState::Skipped);
        assert_eq!(mode.tier_state(edited), TierState::Skipped);
        assert_eq!(mode.cleared_promote_slots.as_slice(), &[caller.slot, callee.slot]);
        assert_eq!((mem.hot_next, mem.slot_words.as_slice().len(), mem.body_words.as_slice().len()), before);
        assert!(mode.position_inputs.get().0.is_empty());

        // A promotion without the edited dependency is still valid.
        mode.down(Down::Promote { slot: caller.slot, record: opt, inlined: List::of(&[]), values: &[] }, &mut acts)
            .expect("independent promotion");
        mode.promote(local, opt, &EmptySource, &mut mem, Plant::None).expect("promote independent body");
        assert_eq!(mode.tier_state(local), TierState::Opt);
    }

    #[test]
    fn tier_up_transitions_cold_queued_opt_and_enforces_max_inflight() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut mode = RunMode::new(alloc);
        let mut acts = guard(cap::Vec::new(), alloc);
        let mut mem = TierMem::new();

        // Enable tier-up with inflight cap = MAX_INFLIGHT_TIERUP (32).
        let max_inflight = u32::try_from(MAX_INFLIGHT_TIERUP).expect("slot fits u32");
        let mut enable_buf = guard(cap::Vec::new(), alloc);
        TierUpDown::Enable { threshold: TIER_UP_CALL_THRESHOLD, max_inflight }
            .encode_into(1, &mut (&mut enable_buf.get_mut().0, alloc))
            .expect("encode enable");
        mode.on(Event::Frame(enable_buf.as_slice()), &mut acts).expect("enable");
        assert!(acts.as_slice().is_empty());

        // Declare and place MAX_INFLIGHT_TIERUP + 4 cold functions inline.
        let total_fns = max_inflight + 4;
        let (cold_id, cold_bytes) = ret_record(alloc, 0xd280_0000); // mov x0, #0
        let (opt_id, opt_bytes) = ret_record(alloc, 0xd280_0020); // mov x0, #1
        assert_ne!(cold_id, opt_id);

        let mut pairs = guard(cap::Vec::new(), alloc);
        for i in 0..total_fns {
            let mut sym = [0u8; 32];
            sym[0] = u8::try_from(i + 1).expect("test symbol byte");
            with alloc = alloc { pairs.get_mut().0.push(Declared { symbol: WireSymbol(sym), slot: Slot(i) }); }
        }
        let pairs = pairs.as_slice();
        let mut down = guard(cap::Vec::new(), alloc);
        Down::Declare { pairs: List::of(pairs) }.encode(2, &mut (&mut down.get_mut().0, alloc)).expect("declare");
        Down::Bytes {
            record: cold_id,
            at: 0,
            total: crate::wide(cold_bytes.as_slice().len()),
            part: cold_bytes.as_slice(),
        }
        .encode(3, &mut (&mut down.get_mut().0, alloc))
        .expect("bytes");
        for i in 0..total_fns {
            Down::Publish { slot: Slot(i), tier: Tier::Zero, record: cold_id }
                .encode(10 + u64::from(i), &mut (&mut down.get_mut().0, alloc))
                .expect("publish");
        }
        mode.on(Event::Frame(down.as_slice()), &mut acts).expect("frame");
        // Slot zero is declared, but its first Place act has not run yet.
        let stub_next = mem.stub_next;
        mode.hook(SlotId(0), HookKind::Span, &mut mem).expect("hook before placement");
        assert_eq!(mem.stub_next, stub_next);
        assert!(mem.body_words.as_slice().is_empty() && mem.slot_words.as_slice().is_empty());
        let mut next = 0;
        while next < acts.as_slice().len() {
            match acts.as_slice()[next] {
                Act::Stub { slot } => mem.stub(slot).expect("stub"),
                Act::Place { slot, record } => mode.place(slot, record, &EmptySource, &mut mem, Plant::None, &mut acts).expect("place"),
                other => panic!("unexpected act {other:?}"),
            }
            next += 1;
        }
        acts.get_mut().0.clear();

        // Mark ALL total_fns hot at once: strictly bounded at MAX_INFLIGHT_TIERUP.
        for i in 0..total_fns {
            assert_eq!(mode.tier_state(SlotId(i)), TierState::Cold);
            with alloc = alloc { mem.hot_queue.get_mut().0.push_back(SlotId(i)); }
        }
        let queued = mode.poll_hot_counters(&mut mem).expect("poll");
        assert_eq!(queued, MAX_INFLIGHT_TIERUP);
        assert_eq!(mode.inflight_tierup(), MAX_INFLIGHT_TIERUP);
        assert_eq!(mem.threshold, TIER_UP_CALL_THRESHOLD);

        // First 32 are Queued, remaining 4 stay Cold (deferred, never dropped).
        for i in 0..max_inflight {
            assert_eq!(mode.tier_state(SlotId(i)), TierState::Queued);
            // Repeated hot notifications on an already-Queued slot are idempotent.
            assert!(!mode.notify_hot(SlotId(i), &mut mem).expect("idempotent"));
        }
        for i in max_inflight..total_fns {
            assert_eq!(mode.tier_state(SlotId(i)), TierState::Cold);
        }

        // Verify outbox carries exactly MAX_INFLIGHT_TIERUP canonical TierUpRequest frames.
        let mut up = mode.outbox();
        let mut req_count = 0u32;
        while let Some((item, took)) = split(up).expect("split up") {
            assert!(is_tier_up_frame(item));
            let (_, TierUpUp::Request(req)) = TierUpUp::decode(item).expect("decode req") else {
                panic!("expected TierUpUp::Request");
            };
            assert_eq!(req.slot, Slot(req_count));
            req_count += 1;
            up = &up[took..];
        }
        assert_eq!(req_count, max_inflight);
        mode.sent();

        // Deliver opt TierUpReady for slot 0: must place in hot region, swap slot word, and
        // transition slot 0 Queued -> Opt while freeing 1 inflight slot for deferred slot 32.
        let mut ready_buf = guard(cap::Vec::new(), alloc);
        TierUpDown::Ready(TierUpReady {
            slot: Slot(0),
            symbol: pairs[0].symbol,
            record: opt_id,
            code_record: opt_bytes.as_slice(),
            values: &[],
            inlined: List::of(&[]),
        })
        .encode_into(100, &mut (&mut ready_buf.get_mut().0, alloc))
        .expect("encode ready");
        mode.on(Event::Frame(ready_buf.as_slice()), &mut acts).expect("ready frame");
        assert_eq!(acts.as_slice(), &[Act::Promote { slot: SlotId(0), record: opt_id }]);
        mode.promote(SlotId(0), opt_id, &EmptySource, &mut mem, Plant::None).expect("promote");
        acts.get_mut().0.clear();

        assert_eq!(mode.tier_state(SlotId(0)), TierState::Opt);
        assert_eq!(mode.inflight_tierup(), MAX_INFLIGHT_TIERUP - 1);
        let last_slot_store = mem.slot_words.get().0.iter().rev().find(|&&(s, _)| s == SlotId(0)).expect("slot 0 stored");
        assert!(last_slot_store.1 >= 0x5000_0000, "opt code must be placed in hot region");

        // Next poll drains 1 deferred hot slot (slot 32) up to MAX_INFLIGHT_TIERUP again.
        let queued_next = mode.poll_hot_counters(&mut mem).expect("poll deferred");
        assert_eq!(queued_next, 1);
        assert_eq!(mode.tier_state(SlotId(max_inflight)), TierState::Queued);
        assert_eq!(mode.inflight_tierup(), MAX_INFLIGHT_TIERUP);
    }

    #[test]
    fn proactive_pgo_promote_disarms_count_stub_and_skip_frees_inflight_slot() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut mode = RunMode::new(alloc);
        let mut acts = guard(cap::Vec::new(), alloc);
        let mut mem = TierMem::new();

        let mut enable_buf = guard(cap::Vec::new(), alloc);
        TierUpDown::Enable { threshold: TIER_UP_CALL_THRESHOLD, max_inflight: 2 }
            .encode_into(1, &mut (&mut enable_buf.get_mut().0, alloc))
            .expect("encode enable");
        mode.on(Event::Frame(enable_buf.as_slice()), &mut acts).expect("enable");

        let (cold_id, cold_bytes) = ret_record(alloc, 0xd280_0000);
        let (opt_id, opt_bytes) = ret_record(alloc, 0xd280_0020);

        let pairs = [
            Declared { symbol: WireSymbol([1; 32]), slot: Slot(0) },
            Declared { symbol: WireSymbol([2; 32]), slot: Slot(1) },
            Declared { symbol: WireSymbol([3; 32]), slot: Slot(2) },
            Declared { symbol: WireSymbol([4; 32]), slot: Slot(3) },
        ];
        let mut down = guard(cap::Vec::new(), alloc);
        Down::Declare { pairs: List::of(&pairs) }.encode(2, &mut (&mut down.get_mut().0, alloc)).expect("declare");
        Down::Bytes { record: cold_id, at: 0, total: crate::wide(cold_bytes.as_slice().len()), part: cold_bytes.as_slice() }
            .encode(3, &mut (&mut down.get_mut().0, alloc))
            .expect("bytes");
        for i in 0..pairs.len() {
            Down::Publish { slot: Slot(u32::try_from(i).expect("slot fits u32")), tier: Tier::Zero, record: cold_id }
                .encode(10 + crate::wide(i), &mut (&mut down.get_mut().0, alloc))
                .expect("publish");
        }
        mode.on(Event::Frame(down.as_slice()), &mut acts).expect("frame");
        let mut next = 0;
        while next < acts.as_slice().len() {
            match acts.as_slice()[next] {
                Act::Stub { slot } => mem.stub(slot).expect("stub"),
                Act::Place { slot, record } => mode.place(slot, record, &EmptySource, &mut mem, Plant::None, &mut acts).expect("place"),
                other => panic!("unexpected act {other:?}"),
            }
            next += 1;
        }
        acts.get_mut().0.clear();

        // Slot 0 is Cold with an active `ObserveKind::Count` stub armed by `place`.
        assert_eq!(mode.tier_state(SlotId(0)), TierState::Cold);
        assert!(matches!(mode.observe.word(Slot(0)), Slotword::Stub { kind: ObserveKind::Count, .. }));

        // Proactive PGO `TierUpDown::Ready` arrives directly on Cold slot 0: promote MUST disarm
        // the `Count` stub (`Slotword::Body(hot_addr)`), transition Cold -> Opt, and keep inflight == 0.
        let mut ready_buf = guard(cap::Vec::new(), alloc);
        TierUpDown::Ready(TierUpReady {
            slot: Slot(0),
            symbol: pairs[0].symbol,
            record: opt_id,
            code_record: opt_bytes.as_slice(),
            values: &[],
            inlined: List::of(&[]),
        })
        .encode_into(50, &mut (&mut ready_buf.get_mut().0, alloc))
        .expect("encode ready");
        mode.on(Event::Frame(ready_buf.as_slice()), &mut acts).expect("ready");
        assert_eq!(acts.as_slice(), &[Act::Promote { slot: SlotId(0), record: opt_id }]);
        mode.promote(SlotId(0), opt_id, &EmptySource, &mut mem, Plant::None).expect("promote");
        acts.get_mut().0.clear();

        assert_eq!(mode.tier_state(SlotId(0)), TierState::Opt);
        assert_eq!(mode.inflight_tierup(), 0);
        assert!(
            matches!(mode.observe.word(Slot(0)), Slotword::Body(addr) if addr >= 0x5000_0000),
            "proactive PGO promote must disarm Count stub and point slot word straight at opt code"
        );

        // Queue slots 1, 2, 3 with max_inflight = 2 -> slots 1 & 2 Queued, slot 3 deferred.
        with alloc = alloc { mem.hot_queue.get_mut().0.extend([SlotId(1), SlotId(2), SlotId(3)]); }
        assert_eq!(mode.poll_hot_counters(&mut mem).expect("poll"), 2);
        assert_eq!(mode.inflight_tierup(), 2);
        assert_eq!(mode.tier_state(SlotId(1)), TierState::Queued);
        assert_eq!(mode.tier_state(SlotId(2)), TierState::Queued);
        assert_eq!(mode.tier_state(SlotId(3)), TierState::Cold);
        mode.sent();

        // Parent sends `TierUpDown::Skip` for slot 1 -> transitions Queued -> Skipped and frees 1 slot!
        let mut skip_buf = guard(cap::Vec::new(), alloc);
        TierUpDown::Skip { slot: Slot(1), symbol: pairs[1].symbol }
            .encode_into(51, &mut (&mut skip_buf.get_mut().0, alloc))
            .expect("encode skip");
        mode.on(Event::Frame(skip_buf.as_slice()), &mut acts).expect("skip");
        assert!(acts.as_slice().is_empty());
        assert_eq!(mode.tier_state(SlotId(1)), TierState::Skipped);
        assert_eq!(mode.inflight_tierup(), 1);

        // Deferred slot 3 now drains into the freed inflight slot!
        assert_eq!(mode.poll_hot_counters(&mut mem).expect("poll deferred"), 1);
        assert_eq!(mode.tier_state(SlotId(3)), TierState::Queued);
        assert_eq!(mode.inflight_tierup(), 2);

        // A late `TierUpDown::Skip` on already-opt slot 0 is a safe no-op.
        skip_buf.get_mut().0.clear();
        TierUpDown::Skip { slot: Slot(0), symbol: pairs[0].symbol }
            .encode_into(52, &mut (&mut skip_buf.get_mut().0, alloc))
            .expect("encode late skip");
        mode.on(Event::Frame(skip_buf.as_slice()), &mut acts).expect("late skip");
        assert_eq!(mode.tier_state(SlotId(0)), TierState::Opt);
        assert_eq!(mode.inflight_tierup(), 2);
    }

    /// Causal proof (Rule 23): staging 4 adjacent executable writes (`stub`, `thunk`, `code`,
    /// `count_stub`) through `CodePatchBatch` coalesces them into **exactly 1**
    /// `sys_icache_invalidate` call instead of 4 separate syscalls, while distant spans stay
    /// separate so untouched virtual pages are never faulted.
    #[test]
    fn code_patch_batch_coalesces_adjacent_writes_to_single_icache_flush() {
        let page = crate::sys::page().expect("page size");
        let mut code = crate::sys::Code::map(page * 16).expect("map code");
        let mut batch = code.begin_patch_batch();
        batch.write_exec(0, &[0x90; 16]).expect("write 1");
        batch.write_exec(32, &[0x90; 16]).expect("write 2");
        batch.write_exec(64, &[0x90; 64]).expect("write 3");
        batch.write_exec(160, &[0x90; 32]).expect("write 4");
        let flushes = batch.finish().expect("finish batch");
        assert_eq!(flushes, 1, "4 adjacent executable writes must coalesce into exactly 1 icache flush");

        // Distant regions (> PATCH_COALESCE_GAP apart) stay separate so untouched zero pages
        // between them are never faulted during `sys_icache_invalidate`.
        let mut batch2 = code.begin_patch_batch();
        batch2.write_exec(0, &[0x90; 16]).expect("low write");
        batch2.write_exec(page * 8, &[0x90; 16]).expect("high write");
        let flushes2 = batch2.finish().expect("finish distant batch");
        assert_eq!(flushes2, 2, "distant regions must flush independently without faulting middle pages");
    }

    /// Table growth preserves both halves of a binding, including a weak miss at zero.
    #[test]
    fn outside_symbol_table_is_o1_and_deduplicates() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut table = OutsideSymbolTable::new_in(alloc);
        let binding = |index: u32| Outside { word: 0x1000 + u64::from(index) * 8, value: u64::from(index) * 16 };
        for i in 0..4096u32 {
            let mut digest = [0u8; 32];
            digest[0..4].copy_from_slice(&i.to_le_bytes());
            digest[4..8].copy_from_slice(&(i.wrapping_mul(0x9E37_79B1)).to_le_bytes());
            let sym = CodeSymbol(digest);
            assert!(!table.contains(sym));
            let idx = table.next_index().expect("below MOST_OUTSIDE");
            assert_eq!(idx, i);
            table.insert(sym, binding(idx));
            assert!(table.contains(sym));
            assert_eq!(table.get(sym), Some(binding(i)));
            table.insert(sym, binding(idx + 1));
            assert_eq!(table.get(sym), Some(binding(i)));
            assert_eq!(table.next_index().expect("duplicate consumes no slot"), i + 1);
        }
        // Re-verify random lookup round-trip across the whole table.
        for i in [0u32, 1, 777, 2048, 4095] {
            let mut digest = [0u8; 32];
            digest[0..4].copy_from_slice(&i.to_le_bytes());
            digest[4..8].copy_from_slice(&(i.wrapping_mul(0x9E37_79B1)).to_le_bytes());
            assert_eq!(table.get(CodeSymbol(digest)), Some(binding(i)));
        }
    }
}
