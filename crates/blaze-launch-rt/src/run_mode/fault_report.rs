//! What a run's crash says (rule 19: a crash in a run says what and where). A program under
//! `blaze run` that faults (SIGSEGV, SIGBUS), runs an undefined instruction (SIGILL) or a trap
//! (SIGTRAP: `brk`, what `core::intrinsics::abort` and a failed check lower to) dies by that
//! signal, as it would linked; before it dies the handler here tells the parent where it
//! struck (below), and the parent's line is the run's one report. Only when the parent cannot
//! be told does the handler write its own line to standard error naming the signal, the pc and
//! the faulting address, each as WHAT IS PLACED THERE:
//!
//! ```text
//! blaze run: the program was killed by SIGBUS: pc 0x7002aa78c0 is +0x40 in the code of
//! function 3f2a.. (record 9c01..); it wrote 0x7002aa6410, which is +0x0 in the read-only
//! datum of static 51d0.. (record 77ab..)
//! ```
//!
//! (one line). The table it reads is the run's placements, appended by the control thread (the
//! one writer of code and words) as each record's code and relro and each static's datum is
//! published ([`note`], from [`super::Memory::note`] of the native memory), and the regions of
//! the run's one reservation (slot words, address words, the C names' words, the statics'
//! words, stubs, thunks, the code area, the hot region).
//!
//! The handler is async-signal-safe: atomic loads, reads of rows published before the count it
//! loaded, kernel copies of guest memory, bounded socket sends, stderr writes and `sigaction`. It then hands the
//! signal on: to the action that was installed before it (the launcher's std handler, which
//! names a stack overflow on a guard page and otherwise puts the default back and returns), or
//! the default, so the fault repeats and the process ends by the signal: `blaze run`'s status
//! stays 128 + the signal and the system's crash report is still made.
//!
//! The names are the symbols' and records' first eight bytes in hex: the child knows no paths.
//! The parent knows each symbol's item and each record's bytes, so the handler ALSO tells it
//! where it struck ([`fault_of`]: blaze-launch wire/fault.rs `Up::Fault`, one frame with id 0)
//! on the parent's socket ([`channel`]), and the parent says the line that names the function
//! by its path and a trap by its reason (blaze-cli run_fault.rs). The frame is encoded on the
//! off-stack scratch (`blaze_own::Inline`) and written with `send(2)`; the socket's one other
//! writer, the control thread's `send`, holds [`hold_channel`] for each of its writes, so the
//! fault's frame never lands inside one of its frames.
//!
//! The frame carries the faulting thread's callers too ([`walk_frames`], run schema 3).
//! Both AArch64 (`x29`) and x86-64 (`rbp`) save the previous frame pointer at `[fp]` and the
//! return address at `[fp + 8]`. Frameless leaves contribute no record. The walk follows at
//! most 32 strictly increasing records within `stack_bounds`.

use core::sync::atomic::{AtomicU64, Ordering};

use blaze_code::record::Symbol as CodeSymbol;
use blaze_launch::wire::RecordId;

use super::RunModeError;

/// What a placement row holds.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Kind {
    /// A function's code.
    Code,
    /// A function's relro part (its words), read-only in the run view.
    Relro,
    /// A static's (or vtable's, or thread-local template's) read-only datum.
    ReadOnlyDatum,
    /// A static's datum in the run's writable data area (`static mut`, interior mutability).
    WritableDatum,
}

/// One placement: `len` bytes at `at` (run view) of `kind`, of `symbol`'s `record`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(C)]
pub struct Row {
    pub at: u64,
    pub len: u64,
    pub kind: Kind,
    pub symbol: [u8; 32],
    pub record: [u8; 32],
}

impl Row {
    pub fn new(kind: Kind, at: u64, len: u64, symbol: CodeSymbol, record: RecordId) -> Row {
        Row { at, len, kind, symbol: symbol.0, record: record.0 }
    }
}

/// The most placements the table keeps (rule 18: a table has a cap). Past it a fault's line
/// says the table was full, and an address placed after it is named by its region alone.
pub const MOST_ROWS: usize = 1 << 18;

/// The regions of the run's reservation, by run-view address: region `i` is
/// `edges[i]..edges[i + 1]`, named [`REGION_NAMES`]`[i]`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Regions {
    pub edges: [u64; REGION_NAMES.len() + 1],
}

pub const REGION_NAMES: [&str; 8] = [
    "the slot words",
    "the address words",
    "the C names' words",
    "the statics' words",
    "the stubs",
    "the entry thunks",
    "the code area, in no placed record",
    "the hot region, in no placed record",
];

/// [`Regions::edges`], stored by [`install`] before any guest code runs.
static EDGES: [AtomicU64; REGION_NAMES.len() + 1] = [const { AtomicU64::new(0) }; REGION_NAMES.len() + 1];

/// Records a placement and registers code with symbolization, perf-map and JIT telemetry.
/// NativeMemory knows its own hot range even if a different run installed later.
pub(crate) fn note_in_reservation(row: Row, is_hot: bool) {
    #[cfg(unix)]
    if !unix_signal::append(row) {
        return;
    }
    if row.kind != Kind::Code {
        return;
    }
    let Ok(pc_start) = usize::try_from(row.at) else {
        return;
    };
    let Some(pc_end_u64) = row.at.checked_add(row.len) else {
        return;
    };
    let Ok(pc_end) = usize::try_from(pc_end_u64) else {
        return;
    };
    let code_tier = if is_hot {
        crate::symbolize::JitCodeTier::Tier2
    } else {
        crate::symbolize::JitCodeTier::Tier1
    };
    let mut item_key = [0u8; 16];
    for (dest, &byte) in item_key.iter_mut().zip(&row.symbol) {
        *dest = byte;
    }
    let sym = crate::symbolize::fallback_symbol_name(&row.symbol);

    let entry = crate::symbolize::JitCodeEntry {
        pc_start,
        pc_end,
        frame_bytes: 0,
        tier: code_tier.to_u8(),
        item_key,
        symbol: sym,
        file: crate::symbolize::InlineText::EMPTY,
        line: 0,
    };
    _ = crate::symbolize::global_register_code(&entry);

    if crate::perf_map::is_enabled() {
        let perf_entry = crate::perf_map::PerfMapEntry {
            pc_start: row.at,
            size: row.len,
            tier: code_tier.to_u8(),
            frame_bytes: 0,
            symbol: sym,
        };
        _ = crate::perf_map::append_global_entry(&perf_entry);
    }

    if crate::jit_telemetry::is_trace_enabled() {
        let (tier, bust_reason) = if is_hot {
            (
                crate::jit_telemetry::JitTier::Tier2,
                crate::jit_telemetry::BustReason::PgoTierUp,
            )
        } else {
            (
                crate::jit_telemetry::JitTier::Tier1,
                crate::jit_telemetry::BustReason::Cold,
            )
        };
        crate::jit_telemetry::record_if_enabled(crate::jit_telemetry::JitFnRecord {
            symbol: sym,
            tier,
            compile_ns: 0,
            exec_ns: 0,
            call_count: 1,
            frame_bytes: 0,
            code_record_hit: false,
            bust_reason,
        });
    }
}

#[cfg(windows)]
static WRITER: blaze_core::lock::Lock<()> = blaze_core::lock::Lock::unrecorded("launch.fault.edges", ());

/// Records `regions` for Windows in-process JIT symbolization and tier attribution.
///
/// # Safety
///
/// Called on the control thread before the reservation's guest code runs.
#[cfg(windows)]
// SAFETY: the control thread supplies the initial region boundaries before guest execution.
pub unsafe fn install(regions: Regions) -> Result<(), RunModeError> {
    let _writer = WRITER.lock();
    for (dest, &edge) in EDGES.iter().zip(&regions.edges) {
        dest.store(edge, Ordering::Relaxed);
    }
    Ok(())
}

/// Records a placement for the most recently installed reservation.
pub fn note(row: Row) {
    #[cfg(unix)]
    let writer = unix_signal::WRITER.lock();
    #[cfg(windows)]
    let writer = WRITER.lock();
    let hot = EDGES[7].load(Ordering::Relaxed)..EDGES[8].load(Ordering::Relaxed);
    drop(writer);
    note_in_reservation(row, hot.contains(&row.at));
}

#[cfg(unix)]
pub use unix_signal::*;

#[cfg(unix)]
mod unix_signal {
use core::ffi::{c_int, c_void};
use core::ptr;
use core::sync::atomic::{AtomicI32, AtomicPtr, AtomicU64, AtomicUsize, Ordering, fence};

use blaze_core::lock::Lock;
use blaze_launch::wire::{RecordId, WireError};
use blaze_launch::wire::fault::{AROUND, Around, Callers, Fault, MOST_CALLERS, NAMED_CALLERS, Placed, Regs, Signal, Spot, WalkEnd};
#[cfg(all(target_arch = "aarch64", any(target_os = "linux", target_os = "macos")))]
use blaze_launch::wire::fault::Arm64;
use blaze_launch::wire::run::{Symbol as WireSymbol, Up};
use blaze_sys::posix::{io, signal as os};
use blaze_sys::posix::net::{MsgFlags, send};
use blaze_sys::{Errno, Fd, Timespec};

use super::{EDGES, Kind, MOST_ROWS, REGION_NAMES, Regions, Row, RunModeError};

type SignalInfo = os::siginfo_t;

/// The rows' mapping (`MOST_ROWS` rows followed by one [`Scratch`] in the same `mmap`, mapped
/// once by [`install`], never unmapped).
static ROWS: AtomicPtr<Row> = AtomicPtr::new(ptr::null_mut());
// Different NativeMemory instances can have different control threads. Serialize only
// those writers. The handler never takes this lock, even when it interrupts a writer.
pub(super) static WRITER: Lock<Option<Result<(), RunModeError>>> = Lock::unrecorded("launch.fault.rows", None);
// ROWS is published once, but each subsequent reservation replaces all nine edges.
// Odd while WRITER updates them. A handler may interrupt that very thread.
static EDGE_SEQ: AtomicU64 = AtomicU64::new(0);
/// Off-stack scratch for the crash signal handler, placed at [`SCRATCH_OFFSET`] inside the
/// [`ROWS`] mapping and serialized by [`CHANNEL_OWNER`]. Keeps the 4 KiB frame buffer and the
/// ~1.5 KiB `Up::Fault` off the alternate signal stack (Linux AArch64's `SIGSTKSZ` is 16 KiB).
struct Scratch {
    room: blaze_own::Inline<FRAME_ROOM>,
    up: Up,
}

const SCRATCH_OFFSET: usize = (MOST_ROWS * core::mem::size_of::<Row>()).next_multiple_of(core::mem::align_of::<Scratch>());
const TABLE_BYTES: usize = SCRATCH_OFFSET + core::mem::size_of::<Scratch>();

/// Typed failure of [`tell_parent_in_scratch`], keeping the handler async-signal-safe.
#[derive(Clone, Copy, Debug)]
enum TellError {
    NoRoom,
    FrameTooLong,
    RoomOverflow,
    WriteStalled,
    WriteRefused,
}

impl TellError {
    fn reason(self) -> &'static str {
        match self {
            TellError::NoRoom => "no room in the handler's scratch",
            TellError::FrameTooLong => "the fault's frame is longer than a frame carries",
            TellError::RoomOverflow => "the fault's frame outgrew its room in the handler's scratch",
            TellError::WriteStalled => "the socket took no more bytes in 64 tries",
            TellError::WriteRefused => "the socket refused the frame",
        }
    }
}
/// Rows published: each row below it is written whole and never written again.
static COUNT: AtomicUsize = AtomicUsize::new(0);
/// Placements not kept because the table was full.
static DROPPED: AtomicUsize = AtomicUsize::new(0);
/// The signals reported, and the action each had before [`install`]: its handler word and
/// flags. A one-shot handler is consumed atomically on the first forwarded delivery.
const SIGNALS: [c_int; 4] = [os::SIGSEGV, os::SIGBUS, os::SIGILL, os::SIGTRAP];
static PREVIOUS: [AtomicUsize; SIGNALS.len()] = [const { AtomicUsize::new(0) }; SIGNALS.len()];
static PREVIOUS_FLAGS: [AtomicI32; SIGNALS.len()] = [const { AtomicI32::new(0) }; SIGNALS.len()];

/// Initializes one off-stack [`Scratch`] in place at `ptr` (caller guarantees `ptr` points to
/// properly aligned, writable, unaliased memory of at least `size_of::<Scratch>()` bytes).
// SAFETY: the caller owns an uninitialized Scratch slot until both field writes complete.
unsafe fn init_scratch(ptr: *mut Scratch) {
    // SAFETY: caller guarantees `ptr` points to writable, aligned memory for `Scratch`.
    unsafe { ptr::addr_of_mut!((*ptr).room).write(blaze_own::Inline::new()) };
    // SAFETY: up is the other disjoint field in the same exclusive slot.
    unsafe {
        ptr::addr_of_mut!((*ptr).up).write(Up::Fault {
            fault: Fault {
                signal: Signal::Trap,
                pc: None,
                at: None,
                code: None,
                regs: None,
                address: 0,
                touched: None,
                write: None,
                callers: None,
            },
        });
    }
}

/// Maps the table (and its trailing off-stack [`Scratch`]), keeps `regions`, and installs the
/// report on [`SIGNALS`], each chained to the action that was there.
///
/// # Safety
///
/// The first control thread calls this before program code runs. Subsequent reservations
/// share the process-lifetime mapping and actions, including the original handler chain.
/// No other installer may race the initial get/set pairs. Any saved handlers must remain
/// callable with their installed ABI for the life of the process.
// SAFETY: callers guarantee exclusive initial disposition setup and live chained handlers.
pub unsafe fn install(regions: Regions) -> Result<(), RunModeError> {
    let mut installed = WRITER.lock();
    let seq = EDGE_SEQ.load(Ordering::Relaxed);
    EDGE_SEQ.store(seq.wrapping_add(1), Ordering::Relaxed);
    fence(Ordering::Release);
    for (dest, &edge) in EDGES.iter().zip(&regions.edges) {
        dest.store(edge, Ordering::Relaxed);
    }
    EDGE_SEQ.store(seq.wrapping_add(2), Ordering::Release);
    // Never chain on_signal to itself or pair an old COUNT with a fresh mapping. Retain
    // any installation error too, since some actions may already have been installed.
    *installed.get_or_insert_with(install_once)
}

fn install_once() -> Result<(), RunModeError> {
    // SAFETY: an anonymous private mapping; the kernel picks the address. Its pages are made
    // as rows are written, so the cap costs address space, not memory.
    let rows = unsafe {
        io::mmap(None, TABLE_BYTES, io::Prot::READ | io::Prot::WRITE, io::MapFlags::PRIVATE | io::MapFlags::ANONYMOUS, None, 0)
    }.map_err(|error| RunModeError::Sys(crate::sys::SysError {
        call: "mmap (the run's placement table for crash reports)", errno: i32::from(error.raw()), at: 0, len: TABLE_BYTES,
    }))?;
    // SAFETY: `TABLE_BYTES >= SCRATCH_OFFSET + size_of::<Scratch>()` and `SCRATCH_OFFSET` is
    // aligned to `align_of::<Scratch>()`; `rows` is newly mapped and unaliased.
    unsafe { init_scratch(rows.as_ptr().add(SCRATCH_OFFSET).cast::<Scratch>()) };
    // Release: a handler that acquires the table's pointer sees the edges and initialized scratch.
    ROWS.store(rows.as_ptr().cast(), Ordering::Release);
    for ((&sig, previous), flags) in SIGNALS.iter().zip(&PREVIOUS).zip(&PREVIOUS_FLAGS) {
        let before = os::get_action(sig).map_err(|error| RunModeError::Sys(crate::sys::SysError {
            call: "sigaction (reading an action before the crash report)", errno: i32::from(error.raw()), at: 0, len: 0,
        }))?;
        flags.store(before.sa_flags, Ordering::Relaxed);
        previous.store(before.sa_sigaction, Ordering::Release);
        let mut ours = os::sigaction::DEFAULT;
        let handler: unsafe extern "C" fn(c_int, *mut SignalInfo, *mut c_void) = on_signal;
        // SAFETY: handler is a thin C function pointer.
        ours.sa_sigaction = unsafe { crate::fn_raw_ptr(handler) }.expose_provenance();
        // SA_ONSTACK: a thread with an alternate stack (the launcher's std gives its threads
        // one) reports a stack overflow too; a thread without one runs the handler on its own.
        // Let the kernel apply the chained handler's mask and restart policy. Reset
        // only the saved handler, since poll faults must leave our action installed.
        ours.sa_mask = before.sa_mask;
        ours.sa_flags = os::SA_SIGINFO | os::SA_ONSTACK
            | (before.sa_flags & (os::SA_NODEFER | os::SA_RESTART));
        // SAFETY: `on_signal` is async-signal-safe and a function of this binary.
        unsafe { os::set_action(sig, &ours) }.map_err(|error| RunModeError::Sys(crate::sys::SysError {
            call: "sigaction (installing the crash report)", errno: i32::from(error.raw()), at: 0, len: 0,
        }))?;
    }
    Ok(())
}

/// Appends `row` and publishes only the fully initialized prefix.
pub(super) fn append(row: Row) -> bool {
    let _writer = WRITER.lock();
    let rows = ROWS.load(Ordering::Acquire);
    if rows.is_null() {
        // No table: a run mode in a test with no reservation; nothing reads one.
        return false;
    }
    let n = COUNT.load(Ordering::Relaxed);
    if n >= MOST_ROWS {
        DROPPED.fetch_add(1, Ordering::Relaxed);
        return false;
    }
    // SAFETY: `rows` maps `MOST_ROWS` rows and `n` is below; row `n` is above the count, so no
    // reader reads it until the store below publishes it, and WRITER excludes other writers.
    unsafe { rows.add(n).write(row) };
    COUNT.store(n + 1, Ordering::Release);
    true
}

/// The handler (the module's doc). Kept lean so its stack frame stays tiny on Linux AArch64's
/// 16 KiB `SIGSTKSZ` alternate signal stack: the 4 KiB frame buffer and `Fault` live in
/// [`Scratch`], and the stderr fallback is `#[inline(never)]`.
// SAFETY: invoked only by SA_SIGINFO with this delivery's live siginfo and context.
unsafe extern "C" fn on_signal(sig: c_int, info: *mut SignalInfo, ctx: *mut c_void) {
    let saved = crate::signals::errno();
    if info.is_null() || !info.is_aligned() || ctx.is_null() {
        // No valid delivery to forward to a previous SA_SIGINFO action.
        os::exit_now(128 + sig);
    }
    // SAFETY: kernel delivery with SA_SIGINFO supplies the live signal information.
    let from_fault = crate::signals::is_fault(unsafe { (*info).si_code });
    if from_fault {
        // SAFETY: this is a kernel fault, not a sender's pid/uid in the siginfo union.
        let address = unsafe { (*info).si_addr() }.addr();
        if matches!(sig, os::SIGSEGV | os::SIGBUS) && crate::poll::is_poll_page_addr(address) {
            // SAFETY: this synchronous poll-page fault delivery owns the live aligned kernel
            // `ucontext_t` and interrupted frame exclusively until signal return.
            unsafe { crate::signals::handle_osr_poll_fault(ctx) };
            crate::signals::set_errno(saved);
            return;
        }
        // SAFETY: ctx is the live kernel context for this delivery. Copy its registers
        // before the chained handler may change them.
        let (state, write) = unsafe { thread_state(ctx) };
        let pc = state.as_ref().map(|regs| match regs {
            Regs::Arm64(a) => a.pc,
            Regs::X86_64(x) => x.rip,
        });
        report_fault(Struck { sig, address: crate::wide(address), pc, write }, state);
    }
    crate::signals::set_errno(saved);
    // SAFETY: both original kernel arguments remain live through the chained call.
    unsafe { hand_on(sig, info, ctx, from_fault) };
    crate::signals::set_errno(saved);
}

fn report_fault(struck: Struck, state: Option<Regs>) {
    let rows = ROWS.load(Ordering::Acquire);
    let count = COUNT.load(Ordering::Acquire);
    let placed: &[Row] = match rows.is_null() {
        true => &[],
        // SAFETY: rows below `count` were written whole before the count was stored (Release,
        // loaded Acquire above) and are never written again; the mapping is never unmapped.
        false => unsafe { core::slice::from_raw_parts(rows, count) },
    };
    // ONE report (rule 30): the parent's, which names paths and reasons (blaze-cli
    // run_fault.rs). The child's own line is written only when the parent could not be told:
    // a signal the frame does not carry, no socket, or a failed write (then with why).
    if let Err(why) = tell_parent_struck(struck, state, placed) {
        write_fallback(struck, state, placed, why);
    }
}

/// Fallback stderr report when the parent could not be told. Marked `#[inline(never)]` so
/// `Line` (648 bytes) never sits in `on_signal`'s hot stack frame on a 16 KiB signal stack.
#[inline(never)]
fn write_fallback(struck: Struck, state: Option<Regs>, placed: &[Row], why: &'static str) {
    let seq = EDGE_SEQ.load(Ordering::Acquire);
    let mut edges = [0u64; REGION_NAMES.len() + 1];
    for (dest, edge) in edges.iter_mut().zip(&EDGES) {
        *dest = edge.load(Ordering::Relaxed);
    }
    // Reading any new edge pairs the fences, forcing the recheck to see at
    // least the odd claim. Never wait for an interrupted writer to resume.
    fence(Ordering::Acquire);
    if seq & 1 != 0 || EDGE_SEQ.load(Ordering::Relaxed) != seq {
        edges.fill(0);
    }
    let mut line = Line::new();
    report_with_regs(&mut line, struck, state, placed, &Regions { edges }, DROPPED.load(Ordering::Relaxed));
    // Best-effort stderr fallback in the signal handler. Never retry or delay chaining.
    let _ = io::write(Fd::STDERR, line.text());
    write_symbolized_fallback(struck, state.as_ref());
    line.at = 0;
    line.put(b"blaze run: (the parent was not told where: ");
    line.put(why.as_bytes());
    line.put(b")\n");
    // Best-effort stderr fallback in the signal handler. Never retry or delay chaining.
    let _ = io::write(Fd::STDERR, line.text());
}

/// Signal-safe symbolized backtrace, fault classification, and stack-overflow root-cause blame
/// written to stderr during fallback crash reporting. Marked `#[inline(never)]` with separate
/// analysis and formatting stack frames so peak altstack usage stays well under Linux AArch64's
/// 16 KiB `SIGSTKSZ`.
#[inline(never)]
fn write_symbolized_fallback(struck: Struck, state: Option<&Regs>) {
    use crate::symbolize::{
        FaultClassifyInput, FrameArch, WalkedFrame, analyze_crash_frames, global_code_table,
        walk_jit_frames,
    };

    const SIGNAL_WALK_CAP: usize = 32;

    let (arch, fp_u64, sp_u64, pc_u64) = match state {
        Some(Regs::Arm64(a)) => (FrameArch::Aarch64, a.x[29], Some(a.sp), Some(a.pc)),
        Some(Regs::X86_64(x)) => (FrameArch::X86_64, x.gpr[5], Some(x.gpr[4]), Some(x.rip)),
        None => (FrameArch::NATIVE, 0, None, struck.pc),
    };

    let fault_pc = pc_u64.or(struck.pc).and_then(|v| usize::try_from(v).ok());
    let fault_sp = sp_u64.and_then(|v| usize::try_from(v).ok());
    let initial_fp = usize::try_from(fp_u64).unwrap_or(0);
    let classify_bounds = exact_thread_stack_bounds();
    let walk_bounds = walk_stack_bounds(sp_u64, fault_sp, classify_bounds);

    let mut frames = [WalkedFrame::EMPTY; SIGNAL_WALK_CAP];
    let walked = walk_jit_frames(
        arch,
        fault_pc,
        initial_fp,
        walk_bounds,
        &mut frames,
        &mut |addr| {
            let addr_u64 = u64::try_from(addr).ok()?;
            let word = read_stack_word(addr_u64)?;
            usize::try_from(word).ok()
        },
    );

    let fault_addr = usize::try_from(struck.address).unwrap_or(0);
    let table = global_code_table();
    let classify = FaultClassifyInput {
        is_trap_or_ill: matches!(struck.sig, os::SIGTRAP | os::SIGILL),
        is_evicted_code: table.is_evicted(fault_addr),
        fault_addr,
        fault_sp,
        stack_bounds: classify_bounds,
    };
    let walked_frames = frames.get(..walked.len).unwrap_or(&frames);
    let analysis = analyze_crash_frames(walked_frames, walked.stop, table, classify);
    emit_symbolized_report(walked_frames, &analysis, table);
}

/// Separate `#[inline(never)]` frame for formatting the 2 KiB stderr buffer so it never overlaps
/// with `analyze_crash_frames`'s aggregation buckets on a 16 KiB alternate signal stack.
#[inline(never)]
fn emit_symbolized_report(
    frames: &[crate::symbolize::WalkedFrame],
    analysis: &crate::symbolize::CrashAnalysis,
    table: &crate::symbolize::GlobalJitCodeTable,
) {
    const SIGNAL_REPORT_BUF: usize = 2048;
    let mut out = [0u8; SIGNAL_REPORT_BUF];
    let n = crate::symbolize::format_crash_report(frames, analysis, table, &mut out);
    if n > 0 {
        _ = io::write(Fd::STDERR, out.get(..n).unwrap_or(&out));
    }
}

/// Returns the faulting thread's true OS stack range `(bottom, top)` when queryable in an
/// async-signal-safe manner (macOS `pthread_get_stackaddr_np`/`pthread_get_stacksize_np`).
/// Returns `None` on Linux so the synthetic 64 MiB walk window is never confused with real
/// stack limits during guard-page classification or stack-usage reporting.
fn exact_thread_stack_bounds() -> Option<(usize, usize)> {
    #[cfg(target_os = "macos")]
    {
        let me = blaze_sys::posix::thread::pthread_self();
        // SAFETY: `me` is the calling thread; `pthread_get_stackaddr_np` reads the thread's
        // stack top without locking or allocating.
        let top = unsafe { blaze_sys::posix::thread::pthread_get_stackaddr_np(me) }.addr();
        // SAFETY: `me` is the calling thread; `pthread_get_stacksize_np` reads the thread's
        // stack size without locking or allocating.
        let size = unsafe { blaze_sys::posix::thread::pthread_get_stacksize_np(me) };
        let bottom = top.checked_sub(size)?;
        Some((bottom, top))
    }
    #[cfg(not(target_os = "macos"))]
    {
        None
    }
}

/// Returns candidate stack bounds for [`crate::symbolize::walk_jit_frames`].
/// Only the kernel copy establishes readability on either platform.
/// - On macOS: `[sp, top)` only when the interrupted stack pointer is inside the
///   pthread stack. Its reserved extent alone cannot establish readable pages.
/// - On Linux: `[sp, sp + LINUX_STACK_REACH)` (every word is read via `process_vm_readv`).
fn walk_stack_bounds(
    sp_u64: Option<u64>,
    fault_sp: Option<usize>,
    exact_bounds: Option<(usize, usize)>,
) -> Option<(usize, usize)> {
    if let Some((lo, hi)) = exact_bounds {
        let sp = fault_sp?;
        return (lo <= sp && sp < hi).then_some((sp, hi));
    }
    #[cfg(target_os = "linux")]
    {
        let (lo, hi) = stack_bounds(sp_u64?)?;
        Some((usize::try_from(lo).ok()?, usize::try_from(hi).ok()?))
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = sp_u64;
        None
    }
}

/// The parent's socket, once [`channel`] named it (-1 before: no frame is sent).
static CHANNEL: AtomicI32 = AtomicI32::new(-1);
/// Zero when free. Acquiring the socket and publishing the writer's pthread identity
/// must be one atomic operation because a signal can interrupt either instruction.
static CHANNEL_OWNER: AtomicUsize = AtomicUsize::new(0);
/// How many 1 ms waits a holder of the socket is waited for (rule 18): 2 s.
const HOLD_WAITS: u32 = 2000;
/// The room a fault's frame is encoded in off the handler's stack (a frame is under 900 bytes
/// without callers: two spots of 32-byte ids, 34 register words of at most 9 bytes each, 32
/// code bytes, short keys; the callers add at most 32 words of 9 bytes and 8 spots of about
/// 110, about 1.2 KiB). 4 KiB, a quarter of the smallest signal stack the launcher's std makes
/// on the hosts run mode serves (Linux AArch64's `SIGSTKSZ`, 16 KiB; macOS's is 128 KiB).
const FRAME_ROOM: usize = 4096;

/// Names the parent's socket for the crash report's frame. Called once, by the control thread,
/// before any program code runs.
pub fn channel(fd: c_int) {
    CHANNEL.store(fd, Ordering::Release);
}

/// The control thread drops this before the parent socket owner can close its descriptor.
pub(crate) struct ScopedChannel(());

pub(crate) fn scoped_channel(fd: c_int) -> Result<ScopedChannel, RunModeError> {
    let _held = hold_channel()?;
    if CHANNEL.load(Ordering::Acquire) >= 0 {
        return Err(RunModeError::Socket {
            call: "a second parent socket for crash reports",
            errno: i32::from(Errno::Busy.raw()),
        });
    }
    channel(fd);
    Ok(ScopedChannel(()))
}

impl Drop for ScopedChannel {
    fn drop(&mut self) {
        // Drain an active report before releasing the descriptor for reuse. Returning
        // without ownership could let a handler send guest registers to an unrelated fd.
        let Ok(_held) = hold_channel() else {
            super::super::stop_process(b"blaze run: crash report held the parent socket past shutdown\n");
        };
        channel(-1);
    }
}

/// Exclusive ownership of the socket and scratch until this guard drops.
pub struct ChannelHeld(core::marker::PhantomData<*mut ()>);

impl Drop for ChannelHeld {
    fn drop(&mut self) {
        CHANNEL_OWNER.store(0, Ordering::Release);
    }
}

/// Takes the socket for one of the control thread's writes, waiting at most [`HOLD_WAITS`] ms
/// for a crash report's frame to be written (the process then ends by its signal).
pub fn hold_channel() -> Result<ChannelHeld, RunModeError> {
    take_channel().map_err(|(call, errno)| RunModeError::Socket { call, errno: i32::from(errno.raw()) })
}

/// An interrupted owner cannot release the socket until its handler returns.
/// Only wait for a different writer, which can still make progress.
fn take_channel() -> Result<ChannelHeld, (&'static str, Errno)> {
    #[cfg(target_os = "macos")]
    let me = blaze_sys::posix::thread::pthread_self().addr();
    #[cfg(target_os = "linux")]
    let me = usize::from_ne_bytes(blaze_sys::posix::thread::pthread_self().to_ne_bytes());
    if me == 0 {
        return Err(("no thread identity for the parent socket", Errno::Busy));
    }
    for attempt in 0..=HOLD_WAITS {
        match CHANNEL_OWNER.compare_exchange(0, me, Ordering::Acquire, Ordering::Relaxed) {
            Ok(_) => return Ok(ChannelHeld(core::marker::PhantomData)),
            Err(owner) if owner == me => return Err(("this thread already holds the parent socket", Errno::Busy)),
            Err(_) if attempt == HOLD_WAITS => break,
            Err(_) => {
                match io::poll(&mut [], Some(Timespec { sec: 0, nsec: 1_000_000 })) {
                    Ok(_) | Err(Errno::Intr) => {}
                    Err(error) => return Err(("poll while waiting for the parent socket", error)),
                }
            }
        }
    }
    Err(("the parent socket remained busy for 2 s", Errno::TimedOut))
}

fn signal_of(sig: c_int) -> Option<Signal> {
    match sig {
        os::SIGSEGV => Some(Signal::Segv),
        os::SIGBUS => Some(Signal::Bus),
        os::SIGILL => Some(Signal::Ill),
        os::SIGTRAP => Some(Signal::Trap),
        _ => None,
    }
}

/// Where the program struck, as the parent is told it: `None` for a signal this handler does
/// not report. Pure, so it is tested without a signal.
pub fn fault_of(struck: Struck, rows: &[Row]) -> Option<Fault> {
    let signal = signal_of(struck.sig)?;
    // The registers and the code bytes are read from the delivery by the handler (`on_signal`):
    // this is pure, and the rows a test gives place nothing at their addresses.
    Some(Fault {
        signal,
        pc: struck.pc,
        at: struck.pc.and_then(|pc| spot(pc, rows)),
        code: None,
        regs: None,
        address: struck.address,
        touched: spot(struck.address, rows),
        write: struck.write,
        // Walked by the handler from the delivery's registers (`on_signal`, `fill_callers_into`).
        callers: None,
    })
}

/// The frame-pointer walk from `fp` (AArch64 and SysV x86-64: `[fp]` the caller's `fp`, `[fp +
/// 8]` the return address into the caller), innermost first, at most [`MOST_CALLERS`]: each
/// record read through `read` only once it is known to lie inside `bounds` (the faulting
/// thread's stack, `lo..hi`), aligned to 16 bytes on AArch64 or 8 on x86-64, and entirely
/// above the record before it. The walk never reads outside the supplied bounds and always
/// ends. With `None` bounds nothing is read. Pure,
/// so it is tested over a planted stack without a signal.
pub fn walk_frames(fp: u64, bounds: Option<(u64, u64)>, read: &mut dyn FnMut(u64) -> Option<u64>) -> (u8, [u64; MOST_CALLERS], WalkEnd) {
    let mut rets = [0u64; MOST_CALLERS];
    let Some((lo, hi)) = bounds else { return (0, rets, WalkEnd::NoBounds) };
    let mut fp = fp;
    let mut next_min = lo;
    let mask = crate::symbolize::FrameArch::NATIVE.fp_align_mask();
    const { assert!(MOST_CALLERS <= blaze_own::blaze_int::Cast::<u8, usize>::widen(u8::MAX)) };
    let mut n = 0u8;
    let end = loop {
        if fp == 0 {
            break WalkEnd::Top;
        }
        let Some(dest) = rets.get_mut(usize::from(n)) else { break WalkEnd::Cap };
        let Ok(addr) = usize::try_from(fp) else { break WalkEnd::OutOfStack };
        if addr & mask != 0 {
            break WalkEnd::Unaligned;
        }
        let Some(record_end) = fp.checked_add(16) else { break WalkEnd::OutOfStack };
        if fp < lo || record_end > hi {
            break WalkEnd::OutOfStack;
        }
        if fp < next_min {
            break WalkEnd::NotAbove;
        }
        let (Some(next), Some(ret)) = (read(fp), read(fp + 8)) else { break WalkEnd::Unread };
        if ret == 0 {
            break WalkEnd::Top;
        }
        *dest = ret;
        n += 1;
        next_min = record_end;
        fp = next;
    };
    (n, rets, end)
}

/// The spot of return address `ret`: the placed code holding its call, the byte before it (a
/// call that is a function's last instruction returns to the next row's first byte), with the
/// return address's own offset.
pub fn return_spot(ret: u64, rows: &[Row]) -> Option<Spot> {
    let row = holding(ret.checked_sub(1)?, rows).filter(|row| row.kind == Kind::Code)?;
    Some(Spot { placed: Placed::Code, symbol: WireSymbol(row.symbol), record: RecordId(row.record), offset: ret - row.at })
}

/// The callers of the walk `walk_frames` gave, the first [`NAMED_CALLERS`] as spots.
pub fn callers_from(walked: (u8, [u64; MOST_CALLERS], WalkEnd), rows: &[Row]) -> Callers {
    let (len, ret, end) = walked;
    let mut callers = Callers { len, ret, at: [None; NAMED_CALLERS], end };
    for (spot, &address) in callers.at.iter_mut().zip(ret.iter()).take(usize::from(len)) {
        *spot = return_spot(address, rows);
    }
    callers
}

/// Walks the interrupted thread's callers into `out` using the native frame alignment.
/// Kept out of line so its stack frame does not overlap with `fault_frame`.
#[inline(never)]
fn fill_callers_into(out: &mut Option<Callers>, regs: &Regs, rows: &[Row]) {
    let fp = match regs {
        Regs::Arm64(a) => a.x[29],
        Regs::X86_64(x) => x.gpr[5],
    };
    let bounds = stack_bounds(regs.sp());
    let (len, ret, end) = walk_frames(fp, bounds, &mut read_stack_word);
    let dst = out.get_or_insert(Callers { len: 0, ret: [0; MOST_CALLERS], at: [None; NAMED_CALLERS], end: WalkEnd::Top });
    dst.len = len;
    dst.ret = ret;
    dst.end = end;
    for (i, slot) in dst.at.iter_mut().enumerate() {
        *slot = if i < usize::from(len) { ret.get(i).copied().and_then(|r| return_spot(r, rows)) } else { None };
    }
}

/// Restrict the candidate range to this thread's stack above the interrupted sp.
/// An overflow into the guard or a switched stack supplies no such range.
#[cfg(target_os = "macos")]
fn stack_bounds(sp: u64) -> Option<(u64, u64)> {
    let (bottom, top) = exact_thread_stack_bounds()?;
    let sp = usize::try_from(sp).ok()?;
    (bottom <= sp && sp < top).then_some((crate::wide(sp), crate::wide(top)))
}

/// Linux: the range a handler may name without reading `/proc/self/maps` (not readable in a
/// handler) or calling `pthread_getattr_np` (it allocates and, for the main thread, reads that
/// file): `sp` up to [`LINUX_STACK_REACH`] above it. That range is not known to be mapped, so
/// every word is read by `process_vm_readv` of this process ([`read_stack_word`]), which
/// answers EFAULT for an unmapped word and never faults.
#[cfg(target_os = "linux")]
fn stack_bounds(sp: u64) -> Option<(u64, u64)> {
    Some((sp, sp.checked_add(LINUX_STACK_REACH)?))
}

#[cfg(not(any(target_os = "macos", target_os = "linux")))]
fn stack_bounds(_sp: u64) -> Option<(u64, u64)> {
    None
}

/// How far above `sp` a Linux walk may read: 64 MiB, matching the launcher's raised JIT stack ceiling.
#[cfg(target_os = "linux")]
const LINUX_STACK_REACH: u64 = 64 << 20;

/// An in-range frame pointer may still name a hole, uninitialized stack
/// storage or a live mutable object. Let the kernel copy a complete word.
#[cfg(any(target_os = "macos", target_os = "linux"))]
fn read_stack_word(at: u64) -> Option<u64> {
    crate::sample::read_word::<8>(at).map(u64::from_ne_bytes)
}

#[cfg(not(any(target_os = "macos", target_os = "linux")))]
fn read_stack_word(_at: u64) -> Option<u64> {
    None
}

/// The page every window of [`code_around`] stays inside: the smallest page of the hosts run
/// mode serves (a 16 KiB macOS page holds whole 4 KiB ones).
const SMALLEST_PAGE: u64 = 4096;

/// Which bytes of code [`code_around`] reads: up to 16 before the pc and 16 from it, clipped to
/// the placed code row holding the pc and to the pc's own 4 KiB page; `None` when the pc is in
/// no placed code, or the fault is the fetch of the pc itself (a SIGSEGV or SIGBUS whose
/// address is on the pc's page: that page may not be mapped). Pure, so it is tested without a
/// signal.
pub fn code_window(struck: Struck, rows: &[Row]) -> Option<(u64, usize)> {
    let pc = struck.pc?;
    let row = holding(pc, rows).filter(|row| row.kind == Kind::Code)?;
    let page = pc & !(SMALLEST_PAGE - 1);
    let fetch = matches!(struck.sig, os::SIGSEGV | os::SIGBUS) && struck.address & !(SMALLEST_PAGE - 1) == page;
    if fetch {
        return None;
    }
    let half = crate::wide(AROUND / 2);
    let start = pc.saturating_sub(half).max(row.at).max(page);
    // Measure the suffix by subtraction. Neither a page nor a row ending at 2^64
    // has a representable exclusive end.
    let suffix = half.min(row.len - (pc - row.at)).min(SMALLEST_PAGE - (pc - page));
    Some((start, usize::try_from(pc - start + suffix).ok()?))
}

/// A published row describes addresses, not a lease on a mapping. A placement can
/// outlive its code, and a fault can race a remap. Ask the kernel for exactly the
/// clipped bytes. A failed read makes the optional code snapshot unavailable.
#[cfg(any(target_os = "linux", target_os = "macos"))]
fn code_around(struck: Struck, rows: &[Row]) -> Option<Around> {
    let (start, len) = code_window(struck, rows)?;
    let mut bytes = [0u8; AROUND];
    if len == AROUND {
        bytes = crate::sample::read_word::<AROUND>(start)?;
    } else {
        for (i, byte) in bytes.get_mut(..len)?.iter_mut().enumerate() {
            let [value] = crate::sample::read_word::<1>(start.checked_add(crate::wide(i))?)?;
            *byte = value;
        }
    }
    Some(Around { start, len: u8::try_from(len).ok()?, bytes })
}

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
fn code_around(_struck: Struck, _rows: &[Row]) -> Option<Around> {
    None
}

/// Copy the interrupted registers and the data-abort write bit when available.
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
// SAFETY: ctx must be a live Darwin SA_SIGINFO context for this thread.
unsafe fn thread_state(ctx: *mut c_void) -> (Option<Regs>, Option<bool>) {
    let uc = ctx.cast::<os::ucontext_t>();
    if uc.is_null() || !uc.is_aligned() {
        return (None, None);
    }
    // SAFETY: Darwin supplies these fields in the signal frame. Do not borrow the
    // entire machine context, which also includes the unused NEON state.
    let (mc, size) = unsafe { ((*uc).uc_mcontext, (*uc).uc_mcsize) };
    if mc.is_null() || !mc.is_aligned() || size < core::mem::offset_of!(os::__darwin_mcontext64, __ns) {
        return (None, None);
    }
    // SAFETY: the kernel's exception and general state fit in the checked aligned
    // prefix. Read only saved fields, leaving __ss.__pad untouched.
    let (state, esr) = unsafe {
        let ss = ptr::addr_of!((*mc).__ss);
        let mut x = [0u64; 31];
        x[..29].copy_from_slice(&(*ss).__x);
        x[29] = (*ss).__fp;
        x[30] = (*ss).__lr;
        let arm = Arm64 { x, sp: (*ss).__sp, pc: (*ss).__pc, pstate: u64::from((*ss).__cpsr) };
        (Regs::Arm64(arm), (*mc).__es.__esr)
    };
    // ESR_EL1.EC 0x24/0x25 denotes a data abort. Bit 6 is WnR.
    let write = matches!(esr >> 26, 0x24 | 0x25).then_some(esr & (1 << 6) != 0);
    (Some(state), write)
}

#[cfg(all(target_arch = "aarch64", target_os = "linux"))]
// SAFETY: ctx must be a live Linux AArch64 SA_SIGINFO context for this thread.
unsafe fn thread_state(ctx: *mut c_void) -> (Option<Regs>, Option<bool>) {
    let uc = ctx.cast::<os::ucontext_t>();
    if uc.is_null() || !uc.is_aligned() {
        return (None, None);
    }
    // SAFETY: the kernel initializes these fields inline. Read only the general
    // registers, leaving the reserved extension records and padding untouched.
    let state = unsafe {
        let mc = ptr::addr_of!((*uc).uc_mcontext);
        Arm64 { x: (*mc).regs, sp: (*mc).sp, pc: (*mc).pc, pstate: (*mc).pstate }
    };
    (Some(Regs::Arm64(state)), None)
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
// SAFETY: ctx must be a live Linux x86-64 SA_SIGINFO context for this thread.
unsafe fn thread_state(ctx: *mut c_void) -> (Option<Regs>, Option<bool>) {
    let uc = ctx.cast::<os::ucontext_t>();
    if uc.is_null() || !uc.is_aligned() {
        return (None, None);
    }
    // SAFETY: the kernel saved the register array inline and it remains live during the handler.
    let gregs = unsafe { &(*uc).uc_mcontext.gregs };
    let greg = |idx: c_int| gregs.get(usize::try_from(idx).ok()?).copied().map(i64::cast_unsigned);
    let mut gpr = [0u64; 16];
    for (word, idx) in gpr.iter_mut().zip(os::GREGS_BY_ENCODING) {
        let Some(value) = greg(idx) else { return (None, None) };
        *word = value;
    }
    let (Some(rip), Some(rflags)) = (greg(os::REG_RIP), greg(os::REG_EFL)) else { return (None, None) };
    (Some(Regs::X86_64(blaze_launch::wire::fault::X86_64 { gpr, rip, rflags })), None)
}

#[cfg(not(any(
    all(target_arch = "aarch64", any(target_os = "linux", target_os = "macos")),
    all(target_arch = "x86_64", target_os = "linux")
)))]
// SAFETY: matches the signal handler interface without dereferencing the unsupported context.
unsafe fn thread_state(_ctx: *mut c_void) -> (Option<Regs>, Option<bool>) {
    (None, None)
}

/// The latest row holding `at` (rows never overlap; the latest is the one placed last).
fn holding(at: u64, rows: &[Row]) -> Option<&Row> {
    rows.iter().rev().find(|row| row.at <= at && at - row.at < row.len)
}

fn spot(at: u64, rows: &[Row]) -> Option<Spot> {
    let row = holding(at, rows)?;
    let placed = match row.kind {
        Kind::Code => Placed::Code,
        Kind::Relro => Placed::Relro,
        Kind::ReadOnlyDatum => Placed::ReadOnlyDatum,
        Kind::WritableDatum => Placed::WritableDatum,
    };
    Some(Spot { placed, symbol: WireSymbol(row.symbol), record: RecordId(row.record), offset: at - row.at })
}

/// `fault`'s frame (id 0) onto `out`, which must hold [`FRAME_ROOM`] bytes already reserved so
/// the encoder never asks the allocator again.
pub fn fault_frame(fault: &Fault, out: &mut impl blaze_launch::sink::Bytes) -> Result<(), WireError> {
    let start = out.as_mut_slice().len();
    Up::Fault { fault: *fault }.encode(0, out)?;
    if out.as_mut_slice().len() > FRAME_ROOM {
        out.truncate(start);
        return Err(WireError::Range { at: start, what: "the fault's frame outgrew its room in the handler's scratch" });
    }
    Ok(())
}

/// Writes the fault frame for `struck` on the parent's socket, async-signal-safely: encoded in
/// the off-stack [`Scratch`] inside [`ROWS`] under [`CHANNEL_OWNER`], each wait bounded. `Err`
/// says why it was not.
#[inline(never)]
fn tell_parent_struck(struck: Struck, state: Option<Regs>, placed: &[Row]) -> Result<(), &'static str> {
    let Some(signal) = signal_of(struck.sig) else {
        return Err("a signal the parent's report does not carry");
    };
    let rows = ROWS.load(Ordering::Acquire);
    if rows.is_null() {
        return Err("no off-stack scratch mapped");
    }
    let _held = take_channel().map_err(|(reason, _)| reason)?;
    let fd = CHANNEL.load(Ordering::Acquire);
    if fd < 0 {
        return Err("no socket named");
    }
    // SAFETY: `rows` points to `TABLE_BYTES` mapped and initialized by `install` (never
    // unmapped), `SCRATCH_OFFSET` is aligned for `Scratch`, and `CHANNEL_OWNER` (acquired by
    // `take_channel` above) serializes exclusive access until the guard drops.
    let scratch = unsafe { &mut *rows.cast::<u8>().add(SCRATCH_OFFSET).cast::<Scratch>() };
    tell_parent_in_scratch(Fd::new(fd), scratch, signal, struck, state, placed).map_err(TellError::reason)
}

/// Fills `scratch.up` in place, encodes it into `scratch.room` (off the signal stack, without
/// copying `Fault` by value onto the stack), and writes the whole frame to `fd`.
#[inline(never)]
fn tell_parent_in_scratch(
    fd: Fd,
    scratch: &mut Scratch,
    signal: Signal,
    struck: Struck,
    state: Option<Regs>,
    placed: &[Row],
) -> Result<(), TellError> {
    if let Up::Fault { fault } = &mut scratch.up {
        fault.signal = signal;
        fault.pc = struck.pc;
        fault.at = struck.pc.and_then(|pc| spot(pc, placed));
        fault.code = code_around(struck, placed);
        fault.regs = state;
        fault.address = struck.address;
        fault.touched = spot(struck.address, placed);
        fault.write = struck.write;
        fault.callers = None;
        if let Some(ref regs) = fault.regs {
            fill_callers_into(&mut fault.callers, regs, placed);
        }
    }
    scratch.room.reset();
    let storage = blaze_own::Erased::new(&scratch.room);
    let alloc = storage.handle();
    let reserved = with alloc = alloc { blaze_own::cap::Vec::<u8>::try_with_capacity(FRAME_ROOM) };
    let mut frame = match reserved {
        Ok(frame) => crate::guarded::guard(frame, alloc),
        Err(_) => return Err(TellError::NoRoom),
    };
    scratch.up.encode(0, &mut (&mut frame.get_mut().0, alloc)).map_err(|_| TellError::FrameTooLong)?;
    if frame.as_slice().len() > FRAME_ROOM {
        return Err(TellError::RoomOverflow);
    }
    let mut bytes = frame.as_slice();
    let mut tries = 0u32;
    loop {
        if bytes.is_empty() {
            return Ok(());
        }
        tries += 1;
        if tries > 64 {
            return Err(TellError::WriteStalled);
        }
        // Keep the whole report within the shutdown wait even on a blocking socket.
        match send(fd, bytes, MsgFlags::DONT_WAIT | MsgFlags::NO_SIGNAL) {
            Ok(n) if n > 0 => bytes = bytes.get(n..).ok_or(TellError::WriteRefused)?,
            Err(Errno::Again) => {
                let mut poll = [io::PollFd::new(fd, io::PollEvents::OUT)];
                match io::poll(&mut poll, Some(Timespec { sec: 0, nsec: 10_000_000 })) {
                    Ok(_) | Err(Errno::Intr) => {}
                    Err(_) => return Err(TellError::WriteRefused),
                }
            }
            Err(Errno::Intr) => continue,
            Ok(_) | Err(_) => return Err(TellError::WriteRefused),
        }
    }
}

/// Hands the signal to the action before ours, or puts the default back: a fault then repeats
/// under it and the process ends by the signal.
// SAFETY: pass the original siginfo and writable context, valid for the entire chained call.
unsafe fn hand_on(sig: c_int, info: *mut os::siginfo_t, ctx: *mut c_void, from_fault: bool) {
    let Some(((_, previous), flags)) = SIGNALS.iter().zip(&PREVIOUS).zip(&PREVIOUS_FLAGS)
        .find(|&((&s, _), _)| s == sig) else { return };
    let handler = previous.load(Ordering::Acquire);
    let flags = flags.load(Ordering::Relaxed);
    if handler == os::SIG_IGN && !from_fault {
        return;
    }
    if handler != os::SIG_DFL && handler != os::SIG_IGN
        && (flags & os::SA_RESETHAND == 0
            || previous.compare_exchange(handler, os::SIG_DFL, Ordering::AcqRel, Ordering::Acquire).is_ok())
    {
        // sigaction returns an exposed function address. Both sentinel values
        // are excluded and the acquire load pairs it with the installed ABI.
        let entry = ptr::with_exposed_provenance::<()>(handler);
        if flags & os::SA_SIGINFO != 0 {
            // SAFETY: the previous action was installed with SA_SIGINFO, so its word is a
            // three-argument handler; it gets this delivery's own `info` and `ctx`.
            unsafe {
                let previous = core::mem::transmute::<*const (), unsafe extern "C" fn(c_int, *mut os::siginfo_t, *mut c_void)>(entry);
                previous(sig, info, ctx);
            }
        } else {
            // SAFETY: installed without SA_SIGINFO, this live handler accepts the signal alone.
            unsafe {
                let previous = core::mem::transmute::<*const (), unsafe extern "C" fn(c_int)>(entry);
                previous(sig);
            }
        }
        return;
    }
    // SAFETY: installs SIG_DFL, with no handler pointer or alternate-stack requirement.
    if unsafe { os::set_action(sig, &os::sigaction::DEFAULT) }.is_err() {
        os::exit_now(128 + sig);
    }
    // A sent signal and a trap such as x86 INT3 (saved pc after the instruction)
    // need not repeat. Queue delivery under SIG_DFL before returning to the guest.
    if (!from_fault || sig == os::SIGTRAP) && os::raise_signal(sig).is_err() {
        os::exit_now(128 + sig);
    }
}


/// One delivery: the signal, the interrupted pc (`None` where it is not read), the faulting
/// address (`si_addr`), and whether the access was a write (`None` where it is not known).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Struck {
    pub sig: c_int,
    pub pc: Option<u64>,
    pub address: u64,
    pub write: Option<bool>,
}

/// The report's one line, into `line`: pure, so it is tested without a signal.
pub fn report(line: &mut Line, struck: Struck, rows: &[Row], regions: &Regions, dropped: usize) {
    report_with_regs(line, struck, None, rows, regions, dropped);
}

/// Like [`report`], also appending `x0`, `lr` (`x30`), `sp`, and `si_addr` when `pc < 0x1000`
/// (e.g. a jump through a null or near-null function pointer).
pub fn report_with_regs(line: &mut Line, struck: Struck, state: Option<Regs>, rows: &[Row], regions: &Regions, dropped: usize) {
    let Struck { sig, pc, address, write } = struck;
    line.put(b"blaze run: the program was killed by ");
    line.put(signal_name(sig));
    line.put(b": pc ");
    match pc {
        Some(pc) => {
            line.hex(pc);
            line.put(b" is ");
            describe(line, pc, rows, regions);
        }
        None => line.put(b"unknown"),
    }
    if pc.is_some_and(|pc| pc < 0x1000) {
        match state {
            Some(Regs::Arm64(a)) => {
                line.put(b" (x0=");
                line.hex(a.x[0]);
                line.put(b" lr=");
                line.hex(a.x[30]);
                line.put(b" sp=");
                line.hex(a.sp);
                line.put(b" si_addr=");
                line.hex(address);
                line.put(b")");
            }
            Some(Regs::X86_64(x)) => {
                line.put(b" (rax=");
                line.hex(x.gpr[0]);
                line.put(b" rsp=");
                line.hex(x.gpr[4]);
                line.put(b" rbp=");
                line.hex(x.gpr[5]);
                line.put(b" si_addr=");
                line.hex(address);
                line.put(b")");
            }
            None => {}
        }
    }
    let access: &[u8] = match write {
        Some(true) => b"; it wrote ",
        Some(false) => b"; it read ",
        None => b"; the address ",
    };
    line.put(access);
    line.hex(address);
    line.put(b", which is ");
    describe(line, address, rows, regions);
    if dropped > 0 {
        line.put(b" (the placement table was full: ");
        line.dec(crate::wide(dropped));
        line.put(b" placements not kept)");
    }
    line.put(b"\n");
}

/// What is at `at`: a placed row's `+offset in <kind> of <symbol> (record <id>)`, else the
/// region of the reservation, else outside it.
pub fn describe(line: &mut Line, at: u64, rows: &[Row], regions: &Regions) {
    if let Some(row) = holding(at, rows) {
        line.put(b"+");
        line.hex(at - row.at);
        let what: &[u8] = match row.kind {
            Kind::Code => b" in the code of function ",
            Kind::Relro => b" in the relro words of function ",
            Kind::ReadOnlyDatum => b" in the read-only datum of static ",
            Kind::WritableDatum => b" in the writable datum of static ",
        };
        line.put(what);
        line.short(&row.symbol);
        line.put(b" (record ");
        line.short(&row.record);
        line.put(b")");
        return;
    }
    for (name, (&lo, &hi)) in REGION_NAMES.iter().zip(regions.edges.iter().zip(regions.edges.iter().skip(1))) {
        if lo <= at && at < hi {
            line.put(b"in ");
            line.put(name.as_bytes());
            line.put(b" (+");
            line.hex(at - lo);
            line.put(b")");
            return;
        }
    }
    if regions.edges == [0; REGION_NAMES.len() + 1] {
        line.put(b"unknown (reservation unavailable)");
    } else {
        line.put(b"outside the run's reservation");
    }
}

fn signal_name(sig: c_int) -> &'static [u8] {
    match sig {
        os::SIGSEGV => b"SIGSEGV".as_slice(),
        os::SIGBUS => b"SIGBUS".as_slice(),
        os::SIGILL => b"SIGILL".as_slice(),
        os::SIGTRAP => b"SIGTRAP".as_slice(),
        _ => b"a signal".as_slice(),
    }
}

/// The line's room: one report, built by byte copies (async-signal-safe).
pub const LINE_MAX: usize = 640;

pub struct Line {
    pub bytes: [u8; LINE_MAX],
    pub at: usize,
}

impl Line {
    pub fn new() -> Line {
        Line { bytes: [0; LINE_MAX], at: 0 }
    }

    pub fn text(&self) -> &[u8] {
        self.bytes.get(..self.at).unwrap_or(&self.bytes)
    }

    fn put(&mut self, text: &[u8]) {
        for &byte in text {
            if let Some(into) = self.bytes.get_mut(self.at) {
                *into = byte;
                self.at += 1;
            }
        }
    }

    fn hex(&mut self, value: u64) {
        self.put(b"0x");
        let mut started = false;
        for shift in (0..u64::BITS).step_by(4).rev() {
            let [low, ..] = (value >> shift).to_le_bytes();
            let digit = low & 0xf;
            if digit != 0 || started || shift == 0 {
                started = true;
                self.put(&[blaze_hex::digit(digit)]);
            }
        }
    }

    fn dec(&mut self, mut value: u64) {
        let mut digits = [0u8; 20];
        let mut n = 0;
        for digit in &mut digits {
            let [remainder, ..] = (value % 10).to_le_bytes();
            *digit = b'0' + remainder;
            n += 1;
            value /= 10;
            if value == 0 {
                break;
            }
        }
        for &digit in digits.iter().take(n).rev() {
            self.put(&[digit]);
        }
    }

    /// The first eight bytes of `id` in hex, then `..`.
    fn short(&mut self, id: &[u8; 32]) {
        for &byte in id.iter().take(8) {
            self.put(&blaze_hex::byte(byte));
        }
        self.put(b"..");
    }
}

impl Default for Line {
    fn default() -> Line {
        Line::new()
    }
}

#[cfg(test)]
mod tests {
    use super::super::note;
    use super::*;

    const BASE: u64 = 0x70_0000_0000;

    fn regions() -> Regions {
        let mut edges = [0u64; REGION_NAMES.len() + 1];
        for (i, edge) in edges.iter_mut().enumerate() {
            *edge = BASE + 0x1000 * crate::wide(i);
        }
        Regions { edges }
    }

    /// Isolate process-wide signal dispositions and the socket from other test threads.
    #[test]
    fn repeated_install_keeps_rows_and_chains_once() {
        use std::os::fd::AsRawFd;
        use std::os::unix::{net::UnixStream, process::ExitStatusExt};

        const CHILD: &str = "BLAZE_FAULT_REINSTALL_CHILD";
        if std::env::var_os(CHILD).is_none() {
            let child = std::process::Command::new(std::env::current_exe().expect("test binary"))
                .args(["run_mode::fault_report::unix_signal::tests::repeated_install_keeps_rows_and_chains_once", "--exact"])
                .env(CHILD, "1")
                .output()
                .expect("start crash-report child");
            assert_eq!(child.status.signal(), Some(os::SIGTRAP), "{child:?}");
            return;
        }
        static SEEN: AtomicI32 = AtomicI32::new(0);
        extern "C" fn returning_handler(_: c_int) {
            SEEN.store(crate::signals::errno(), Ordering::Release);
            crate::signals::set_errno(777);
        }
        let mut action = os::sigaction::DEFAULT;
        let handler: extern "C" fn(c_int) = returning_handler;
        // SAFETY: handler is a thin C function pointer.
        action.sa_sigaction = unsafe { crate::fn_raw_ptr(handler) }.expose_provenance();
        action.sa_flags = os::SA_RESETHAND;
        // SAFETY: the child owns these dispositions, and the handler accesses TLS and atomics only.
        unsafe {
            os::set_action(os::SIGILL, &action).expect("chain");
            os::set_action(os::SIGTRAP, &os::sigaction::DEFAULT).expect("default");
            install(regions()).expect("first install");
        }
        let rows = ROWS.load(Ordering::Acquire);
        let row = Row::new(Kind::Relro, BASE, 8, blaze_code::record::Symbol([1; 32]), RecordId([2; 32]));
        note(row);
        // SAFETY: the same child, before any guest code runs.
        unsafe { install(regions()) }.expect("second install");
        assert_eq!(ROWS.load(Ordering::Acquire), rows);
        std::thread::scope(|scope| {
            for _ in 0..4 {
                scope.spawn(move || {
                    for _ in 0..64 {
                        note(row);
                    }
                });
            }
        });
        assert_eq!(COUNT.load(Ordering::Acquire), 257);
        // SAFETY: COUNT published the immutable prefix, and the mapping lives for the process.
        assert!(unsafe { core::slice::from_raw_parts(rows, 257) }.iter().all(|r| *r == row));
        let (socket, peer) = UnixStream::pair().expect("socket pair");
        let owner = scoped_channel(socket.as_raw_fd()).expect("register");
        assert!(scoped_channel(peer.as_raw_fd()).is_err());
        let struck = Struck { sig: os::SIGILL, pc: None, address: 0, write: None };
        let writer = hold_channel().expect("control thread owns the socket");
        assert_eq!(tell_parent_struck(struck, None, &[]), Err("this thread already holds the parent socket"));
        let ready = std::sync::Barrier::new(2);
        std::thread::scope(|scope| {
            scope.spawn(|| {
                ready.wait();
                tell_parent_struck(struck, None, &[]).expect("report after transient contention");
            });
            ready.wait();
            std::thread::sleep(std::time::Duration::from_millis(10));
            drop(writer);
        });
        drop(peer);
        assert_eq!(tell_parent_struck(struck, None, &[]), Err(TellError::WriteRefused.reason()));
        drop(owner);
        assert_eq!(tell_parent_struck(struck, None, &[]), Err("no socket named"));
        crate::signals::set_errno(123);
        let raised = os::raise_signal(os::SIGILL);
        let restored = crate::signals::errno();
        raised.expect("raise SIGILL");
        assert_eq!(SEEN.load(Ordering::Acquire), 123);
        assert_eq!(restored, 123);
        let ill = SIGNALS.iter().position(|&sig| sig == os::SIGILL).expect("SIGILL slot");
        assert_eq!(PREVIOUS[ill].load(Ordering::Acquire), os::SIG_DFL);
        os::raise_signal(os::SIGTRAP).expect("raise SIGTRAP");
        panic!("the default trap disposition must terminate the child");
    }

    fn said(sig: c_int, pc: Option<u64>, address: u64, write: Option<bool>, rows: &[Row]) -> Line {
        let mut line = Line::new();
        report(&mut line, Struck { sig, pc, address, write }, rows, &regions(), 0);
        line
    }

    /// The coordinator's stop of 11:40 on 2026-11-17, in its shape: a SIGBUS whose pc is inside
    /// one function's code and whose address is inside a static's read-only datum names both,
    /// with their offsets; an address in no row is named by its region; one past the
    /// reservation is outside it. Prints the first line.
    #[test]
    fn a_crash_names_the_function_and_the_static_placed_where_it_struck() {
        let area = BASE + 0x6000;
        let f = Row::new(Kind::Code, area + 0x100, 0x80, blaze_code::record::Symbol([0xf1; 32]), RecordId([0xc1; 32]));
        let s = Row::new(Kind::ReadOnlyDatum, area + 0x40, 0x10, blaze_code::record::Symbol([0x51; 32]), RecordId([0x77; 32]));
        let line = said(os::SIGBUS, Some(area + 0x140), area + 0x48, Some(true), &[s, f]);
        let line = core::str::from_utf8(line.text()).expect("SIGBUS report");
        assert_eq!(
            line,
            "blaze run: the program was killed by SIGBUS: pc 0x7000006140 is +0x40 in the code of function f1f1f1f1f1f1f1f1.. (record c1c1c1c1c1c1c1c1..); it wrote 0x7000006048, which is +0x8 in the read-only datum of static 5151515151515151.. (record 7777777777777777..)\n"
        );
        let stub = said(os::SIGSEGV, Some(area + 0x200), BASE + 0x3008, None, &[s, f]);
        let stub = core::str::from_utf8(stub.text()).expect("SIGSEGV report");
        assert!(stub.contains("pc 0x7000006200 is in the code area, in no placed record (+0x200)"), "{stub}");
        assert!(stub.contains("the address 0x7000003008, which is in the statics' words (+0x8)"), "{stub}");
        let outside = said(os::SIGILL, None, BASE + 0x9000, Some(false), &[]);
        let outside = core::str::from_utf8(outside.text()).expect("SIGILL report");
        assert!(outside.contains("SIGILL: pc unknown; it read 0x7000009000, which is outside the run's reservation"), "{outside}");
        let mut x = [0u64; 31];
        x[0] = 0x11;
        x[30] = 0x70_0000_6120;
        let low_regs = Regs::Arm64(blaze_launch::wire::fault::Arm64 { x, sp: 0x1_6fd0_0000, pc: 0x0, pstate: 0 });
        let mut low_line = Line::new();
        report_with_regs(&mut low_line, Struck { sig: os::SIGSEGV, pc: Some(0x0), address: 0x0, write: None }, Some(low_regs), &[], &regions(), 0);
        let low_text = core::str::from_utf8(low_line.text()).expect("valid utf8");
        assert!(low_text.contains("(x0=0x11 lr=0x7000006120 sp=0x16fd00000 si_addr=0x0)"), "{low_text}");
        std::println!("{}", line.trim_end());
    }

    /// Runs the crash handler's `tell_parent_in_scratch` path on a real kernel-delivered
    /// `SA_ONSTACK` signal frame (`SIGUSR1`), measures the high-water stack usage across a
    /// `0xA5`-poisoned alternate stack, and decodes the `Up::Fault` frame from the parent end
    /// of a real Unix `socketpair`. Linux AArch64's `std` gives threads a 16 KiB `SIGSTKSZ`
    /// alternate stack; keeping `FRAME_ROOM` and `Fault` in `Scratch` keeps total signal-stack
    /// usage well below 16 KiB.
    #[test]
    fn tell_parent_fits_a_16kib_signal_stack() {
        use core::sync::atomic::AtomicBool;
        use blaze_launch::wire::split;
        use std::os::fd::AsRawFd;
        use std::os::unix::net::UnixStream;

        static TEST_FD: AtomicI32 = AtomicI32::new(-1);
        static TEST_SCRATCH: AtomicPtr<Scratch> = AtomicPtr::new(ptr::null_mut());
        static TEST_OK: AtomicBool = AtomicBool::new(false);

        // SAFETY: called by SA_SIGINFO with the live SIGUSR1 delivery context.
        unsafe extern "C" fn on_usr1(_sig: c_int, _info: *mut SignalInfo, ctx: *mut c_void) {
            let saved = crate::signals::errno();
            // SAFETY: the kernel supplies the live ucontext. SIGUSR1 has no fault address.
            let (state, write) = unsafe { thread_state(ctx) };
            let scratch = TEST_SCRATCH.swap(ptr::null_mut(), Ordering::AcqRel);
            let fd = TEST_FD.load(Ordering::Acquire);
            if fd >= 0 && !scratch.is_null() {
                let struck = Struck { sig: os::SIGTRAP, pc: None, address: 0, write };
                // SAFETY: only one delivery can take the initialized slot. The test must
                // acquire TEST_OK before reclaiming either the slot or the socket.
                let res = tell_parent_in_scratch(Fd::new(fd), unsafe { &mut *scratch }, Signal::Trap, struck, state, &[]);
                TEST_OK.store(res.is_ok(), Ordering::Release);
            }
            crate::signals::set_errno(saved);
        }

        let (parent, child) = UnixStream::pair().expect("socketpair");

        let scratch_bytes = core::mem::size_of::<Scratch>();
        // SAFETY: fresh private anonymous mapping for the test's off-stack scratch.
        let mapped_scratch = unsafe {
            io::mmap(None, scratch_bytes, io::Prot::READ | io::Prot::WRITE, io::MapFlags::PRIVATE | io::MapFlags::ANONYMOUS, None, 0)
        };
        assert!(mapped_scratch.is_ok(), "mmap scratch failed: {mapped_scratch:?}");
        let Ok(scratch_raw) = mapped_scratch else { return };
        let scratch = scratch_raw.as_ptr().cast::<Scratch>();
        // SAFETY: `scratch` points to `scratch_bytes` newly mapped writable bytes.
        unsafe { init_scratch(scratch) };

        // Linux x86-64 advertises only 8 KiB. Exercise at least the 16 KiB
        // budget being measured, without shrinking Darwin's alternate stack.
        let alt_size = os::SIGSTKSZ.max(16 * 1024);
        // SAFETY: fresh private anonymous mapping for the test's alternate signal stack.
        let mapped_alt = unsafe {
            io::mmap(None, alt_size, io::Prot::READ | io::Prot::WRITE, io::MapFlags::PRIVATE | io::MapFlags::ANONYMOUS, None, 0)
        };
        assert!(mapped_alt.is_ok(), "mmap altstack failed: {mapped_alt:?}");
        let Ok(alt_raw) = mapped_alt else { return };
        // SAFETY: `alt_raw` maps `alt_size` writable bytes.
        unsafe { ptr::write_bytes(alt_raw.as_ptr(), 0xA5, alt_size) };

        let prev_stack_res = os::alt_stack();
        assert!(prev_stack_res.is_ok(), "alt_stack failed: {prev_stack_res:?}");
        let Ok(prev_stack) = prev_stack_res else { return };

        let mut new_stack = os::stack_t::DISABLED;
        new_stack.ss_sp = alt_raw.as_ptr().cast::<c_void>();
        new_stack.ss_size = alt_size;
        new_stack.ss_flags = 0;
        // SAFETY: `alt_raw` is mapped read+write for `alt_size` bytes and stays mapped until restored.
        let set_stack_ok = unsafe { os::set_alt_stack(&new_stack) }.is_ok();
        assert!(set_stack_ok, "set_alt_stack failed");

        TEST_OK.store(false, Ordering::Release);
        TEST_FD.store(child.as_raw_fd(), Ordering::Release);
        TEST_SCRATCH.store(scratch, Ordering::Release);

        let mut act = os::sigaction::DEFAULT;
        let handler: unsafe extern "C" fn(c_int, *mut SignalInfo, *mut c_void) = on_usr1;
        // SAFETY: handler is a thin C function pointer.
        act.sa_sigaction = unsafe { crate::fn_raw_ptr(handler) }.expose_provenance();
        act.sa_flags = os::SA_SIGINFO | os::SA_ONSTACK;
        // SAFETY: `on_usr1` is async-signal-safe and a function of this binary.
        let installed = unsafe { os::set_action(os::SIGUSR1, &act) };
        let delivery = installed.and_then(|prev_action| {
            let raised = os::raise_signal(os::SIGUSR1);
            // SAFETY: the previous process action and its handler remain live throughout the test.
            unsafe { os::set_action(os::SIGUSR1, &prev_action) }?;
            raised
        });
        // SAFETY: the thread's original stack remains mapped. Require successful
        // restoration before measuring or unmapping the temporary alternate stack.
        unsafe { os::set_alt_stack(&prev_stack) }.expect("restore alternate stack");
        TEST_FD.store(-1, Ordering::Release);
        TEST_SCRATCH.store(ptr::null_mut(), Ordering::Release);
        delivery.expect("install, raise and restore SIGUSR1");
        assert!(TEST_OK.load(Ordering::Acquire), "tell_parent_in_scratch failed inside SIGUSR1 handler");

        // Measure high-water usage of the alternate signal stack (stack grows downward).
        // Spilled values may contain uninitialized padding. Inspect a kernel
        // snapshot instead of treating the used stack as an initialized byte slice.
        assert_eq!(alt_size % 256, 0);
        let mut lowest_touched = alt_size;
        for off in (0..alt_size).step_by(256) {
            let at = crate::wide(alt_raw.as_ptr().wrapping_add(off).addr());
            let bytes = crate::sample::read_word::<256>(at).expect("read alternate stack");
            if let Some(i) = bytes.iter().position(|&b| b != 0xA5) {
                lowest_touched = off + i;
                break;
            }
        }
        let used = alt_size - lowest_touched;
        assert!(used > 0, "signal handler did not execute on the alternate stack");
        assert!(used < 14 * 1024, "signal handler used {used} bytes of altstack (must fit in Linux AArch64's 16 KiB SIGSTKSZ)");

        // A stream read can return only part of the frame. Mark the end of the
        // handler's writes explicitly, even if a concurrent fork inherited the fd.
        child.shutdown(std::net::Shutdown::Write).expect("finish fault frame");
        let mut buf = [0u8; FRAME_ROOM];
        let mut n = 0;
        while n < buf.len() {
            match io::read(Fd::new(parent.as_raw_fd()), &mut buf[n..]) {
                Ok(0) => break,
                Ok(count) => n += count,
                Err(Errno::Intr) => continue,
                Err(err) => panic!("read from parent socket failed: {err:?}"),
            }
        }
        assert!(n > 0, "parent socket received 0 bytes");
        let split_res = split(&buf[..n]);
        assert!(matches!(split_res, Ok(Some(_))), "received bytes did not form a complete frame: {split_res:?}");
        let Ok(Some((item, took))) = split_res else { return };
        assert_eq!(took, n);
        let decoded = Up::decode(item);
        assert!(
            matches!(decoded, Ok((0, Up::Fault { fault })) if fault.signal == Signal::Trap),
            "unexpected decoded frame: {decoded:?}"
        );

        // SAFETY: `alt_raw` is no longer installed as an altstack.
        unsafe { io::munmap(alt_raw, alt_size) }.expect("unmap alternate stack");
        // SAFETY: TEST_OK confirms the sole handler relinquished the original mapping.
        unsafe { io::munmap(scratch_raw, scratch_bytes) }.expect("unmap scratch");
    }
}
} // mod unix_signal
