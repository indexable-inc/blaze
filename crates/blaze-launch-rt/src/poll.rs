//! The poll's fault handler (WAVE-BACKEND.md piece L; backend-next.md D98, D100 points 2 and 3):
//! a running loop tiers up at a back edge.
//!
//! Each back edge of a fast record runs the poll, `adrp x16, poll@PAGE; ldr xzr, [x16,
//! poll@PAGEOFF]` (blaze-tier record/mod.rs [`blaze_tier::Poll`]), a load from the runtime's poll
//! page. When the loop's instance has an optimized LOOP-ENTRY variant placed (blaze-lir
//! loop_entry.rs), the parent protects the page; the load faults, and the signal driver hands
//! the faulting thread's registers here. [`on_poll_fault`] finds the poll by the faulting
//! program counter (the poll's SECOND instruction, the load), the loop's header and its loop
//! map, and says how the thread resumes in the variant:
//!
//! - The variant takes one word per loop-map row, in the record's (key) order (loop_entry.rs
//!   "The convention"): a `Reg` row's word is the register (an `Fpr` home's low 64 bits), a
//!   `Cell` row's the first 8 bytes of its cell at `sp + sp_offset`, a `Slot` row's the
//!   slot's ADDRESS `sp + sp_offset` (the slot stays in the fast frame: D100 point 2). Word `i`
//!   goes to `x<i>` for `i < 8` (every word is an integer, so the handler needs no type), the
//!   rest to the stack at the new `sp` in 8-byte steps, as AAPCS64 and Apple's arm64 ABI both
//!   pass 8-byte integers.
//! - The variant runs in a NEW frame above the fast frame (D100 point 2): `sp` stays where the
//!   fast frame put it, less the stack words (aligned down to 16), so every slot a pointer
//!   reaches stays put. `x29` stays the fast frame's: the variant's prologue keeps it.
//! - The callee-saved registers the fast prologue saved are given back their CALLER's values
//!   from the fast frame's save area (blaze-code unwind.rs [`Frame::pairs`]: the `k`th pair at
//!   `x29 - 16 (k + 1)`), after the rows are read from the registers they may sit in. The
//!   variant keeps them as the convention says, so they are the caller's when it returns.
//! - `x30` is [`loop_exit`]: the variant returns into it, and it pops the fast frame (`mov sp,
//!   x29; ldp x29, x30, [sp], #16; ret`), so the value the variant returns reaches the fast
//!   function's caller in the registers it was returned in.
//!
//! SANS-IO: [`on_poll_fault`] reads only `regs` and the record; what needs memory is a list of
//! [`Move`]s in the [`Resume`] it returns, which [`apply`] performs through a [`StackMemory`]:
//! every source read first, then every destination written (one parallel copy). In signal
//! context both run with no allocation and no lock: the list is a fixed array
//! ([`MAX_WORDS`] rows; more is refused by name, never cut).
//!
//! Owed (named, not built here): [`loop_exit`]'s unwind row (a panic unwinding out of the
//! variant passes it: CFA `x29 + 16`, `x29` and `x30` saved at CFA - 16 and - 8), which the
//! unwind registration (unwind_reg.rs) must give it; the signal driver that checks the faulting
//! address is the poll page before it calls here.

use core::cell::UnsafeCell;
use core::fmt;
use core::ptr;
use core::sync::atomic::{AtomicU32, AtomicU64, AtomicUsize, Ordering};

use blaze_code::unwind::{Frame, reg};
use blaze_tier::record::{RecordView, VerifiedRecordBytes, read as read_record, read_preverified};
use blaze_tier::{Place, RegClass};

/// Words passed in registers: `x0..x7`.
pub const ARG_REGS: usize = 8;

/// The most loop-map rows a header may have for its variant to be entered.
pub const MAX_WORDS: usize = 128;

/// The most moves of one resume: a word a row, and the ten callee-saved `x` and eight `d`
/// registers given back.
pub const MAX_MOVES: usize = MAX_WORDS + 18;

/// The bytes of one instruction.
const INST: u64 = 4;

/// A stopped thread's registers on arm64: `x[29]` is the frame pointer and `x[30]` the link
/// register; `d[n]` is the low 64 bits of `v<n>`.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct ThreadRegs {
    pub x: [u64; 31],
    pub sp: u64,
    pub pc: u64,
    pub d: [u64; 32],
}

/// Where a moved word comes from.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Src {
    /// The word itself (read from a register at the fault, or an address).
    Word(u64),
    /// The 8 bytes at a stack address.
    Stack(u64),
}

/// Where a moved word goes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Dst {
    /// `x<n>`.
    X(u8),
    /// The low 64 bits of `v<n>`.
    D(u8),
    /// The 8 bytes at a stack address.
    Stack(u64),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Move {
    pub from: Src,
    pub to: Dst,
}

/// How the faulting thread resumes: `regs` already holds the new `pc`, `sp` and `x30`; the
/// moves are what [`apply`] does before the thread runs again.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Resume {
    /// The variant's entry.
    pub pc: u64,
    pub sp: u64,
    /// [`loop_exit`]'s address.
    pub lr: u64,
    moves: [Move; MAX_MOVES],
    len: usize,
}

impl Resume {
    pub fn moves(&self) -> Result<&[Move], PollError> {
        self.moves.get(..self.len).ok_or(PollError::TooManyMoves)
    }

    fn push(&mut self, m: Move) -> Result<(), PollError> {
        let slot = self.moves.get_mut(self.len).ok_or(PollError::TooManyMoves)?;
        *slot = m;
        self.len += 1;
        Ok(())
    }
}

/// The placed code a fault is looked up in.
pub trait PlacedRecords {
    /// The placed record whose code holds `pc`, and the address of its first code byte.
    fn holding(&self, pc: u64) -> Option<(u64, RecordView<'_>)>;
    /// The entry of the placed loop-entry variant of the record at `base` for its loop
    /// `header` (an index into its loops), if one is placed.
    fn variant(&self, base: u64, header: u32) -> Option<u64>;
    /// The address [`loop_exit`] is at in this process.
    fn exit_stub(&self) -> u64;
}

/// The stopped thread's stack, as [`apply`] reads and writes it. The driver's implementation
/// refuses (`None`) any address outside the thread's stack bounds; the tests' is a model.
pub trait StackMemory {
    fn read(&self, at: u64) -> Option<u64>;
    fn write(&mut self, at: u64, word: u64) -> Option<()>;
}

/// Why a fault is not a poll this handler resumes, naming the thing.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PollError {
    /// No placed record holds the faulting pc.
    NotPlaced { pc: u64 },
    /// The record holds no poll whose load is at `offset`.
    NotAPoll { offset: u64 },
    /// The record has no frame description: its saved registers cannot be given back.
    NoFrame { offset: u64 },
    /// No variant is placed for the poll's loop (the page was protected for nothing).
    NoVariant { offset: u64, header: u32 },
    /// More loop-map rows than [`MAX_WORDS`].
    TooManyValues { header: u32, count: usize },
    /// More moves than [`MAX_MOVES`].
    TooManyMoves,
    /// A row's register holds the poll page, the frame pointer, the link register or `sp`.
    Register { header: u32, reg: u8 },
    /// The signal context cannot supply live FP words or restore saved FP registers.
    MissingFpContext { header: u32 },
    /// A saved pair names a register outside `x19..x28`, `d8..d15`.
    SavedRegister { dwarf: u16 },
    /// The new stack pointer or a save-area address is below 0.
    StackUnderflow { sp: u64 },
    /// A stack address is outside its frame window or was refused by the stack.
    Stack { at: u64 },
}

impl fmt::Display for PollError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let rule = "(backend-next.md D100 points 2 and 3: the poll's fault handler)";
        match *self {
            PollError::NotPlaced { pc } => write!(f, "a poll fault at {pc:#x}, which no placed record holds {rule}"),
            PollError::NotAPoll { offset } => write!(f, "a fault at code offset {offset}, which is no poll's load {rule}"),
            PollError::NoFrame { offset } => {
                write!(f, "the poll at code offset {offset} is in a record with no frame description {rule}")
            }
            PollError::NoVariant { offset, header } => {
                write!(f, "the poll at code offset {offset} faulted, but loop {header} has no variant placed {rule}")
            }
            PollError::TooManyValues { header, count } => {
                write!(f, "loop {header} has {count} live values, more than the {MAX_WORDS} a variant takes {rule}")
            }
            PollError::TooManyMoves => write!(f, "a resume needs more than {MAX_MOVES} moves {rule}"),
            PollError::Register { header, reg } => {
                write!(f, "loop {header}'s map names register {reg}, which holds no value {rule}")
            }
            PollError::MissingFpContext { header } => {
                write!(f, "loop {header} needs floating-point registers unavailable in the signal context {rule}")
            }
            PollError::SavedRegister { dwarf } => {
                write!(f, "a saved pair names DWARF register {dwarf}, which is not callee-saved {rule}")
            }
            PollError::StackUnderflow { sp } => write!(f, "the variant's stack words do not fit below sp {sp:#x} {rule}"),
            PollError::Stack { at } => write!(f, "the stack refused the word at {at:#x} {rule}"),
        }
    }
}

impl core::error::Error for PollError {}

/// The register a saved pair's DWARF number names.
fn saved_dst(dwarf: u16) -> Result<Dst, PollError> {
    match dwarf {
        19..=28 => u8::try_from(dwarf).map(Dst::X).map_err(|_| PollError::SavedRegister { dwarf }),
        d if (reg::V8..reg::V8 + 8).contains(&d) => {
            u8::try_from(d - 64).map(Dst::D).map_err(|_| PollError::SavedRegister { dwarf })
        }
        _ => Err(PollError::SavedRegister { dwarf }),
    }
}

/// Handles a fault at `pc` on a poll's load: sets `regs`' `pc` (the variant's entry), `sp` and
/// `x30` ([`loop_exit`]) and returns the moves [`apply`] makes (the module's documentation).
/// Uses the same PC and frame checks as [`plan_poll_fault`] with all registers available.
/// Nothing is changed in `regs` when it refuses.
pub fn on_poll_fault(pc: u64, regs: &mut ThreadRegs, records: &dyn PlacedRecords) -> Result<Resume, PollError> {
    plan_poll_fault(pc, regs, records, RegisterSet::Full)
}

/// Registers the signal driver can both read and write back on return.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RegisterSet {
    GeneralOnly,
    Full,
}

/// Plans an OSR poll fault transition using only the registers `available` in the signal context.
/// Refuses with [`PollError::MissingFpContext`] before mutating `regs` if FP state is required.
pub fn plan_poll_fault(
    pc: u64,
    regs: &mut ThreadRegs,
    records: &dyn PlacedRecords,
    available: RegisterSet,
) -> Result<Resume, PollError> {
    let placed = records.holding(pc).ok_or(PollError::NotPlaced { pc })?;
    if pc != regs.pc {
        return Err(PollError::NotPlaced { pc: regs.pc });
    }
    if regs.x[29].checked_sub(regs.sp) != Some(u64::from(placed.1.frame())) {
        return Err(PollError::Stack { at: regs.x[29] });
    }
    plan_moves(pc, regs, records, available, placed)
}

fn plan_moves(
    pc: u64,
    regs: &mut ThreadRegs,
    records: &dyn PlacedRecords,
    available: RegisterSet,
    (base, record): (u64, RecordView<'_>),
) -> Result<Resume, PollError> {
    let offset = pc.checked_sub(base).ok_or(PollError::NotPlaced { pc })?;
    // Only Arm64 has the two-instruction poll and the x/d register context below.
    if record.is_x86_64() || pc % INST != 0 || base % INST != 0 {
        return Err(PollError::NotAPoll { offset });
    }
    // The polls are sorted by `at`; the fault is at the load, one instruction in.
    let load_of = |i: usize| u64::from(record.poll(i).at) + INST;
    let (mut lo, mut hi) = (0usize, record.polls());
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if load_of(mid) < offset {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    if lo == record.polls() || load_of(lo) != offset {
        return Err(PollError::NotAPoll { offset });
    }
    let poll = record.poll(lo);
    // The seal refuses a poll naming no loop (record/form.rs `PollHeader`).
    let header = record.loop_header(blaze_own::blaze_int::idx(poll.header));
    let frame: Frame = record.unwind_frame().ok_or(PollError::NoFrame { offset })?;
    let entry = records.variant(base, poll.header).ok_or(PollError::NoVariant { offset, header: poll.header })?;
    if available == RegisterSet::GeneralOnly && frame.d_pairs != 0 {
        return Err(PollError::MissingFpContext { header: poll.header });
    }
    let rows = record.live_of(header);
    let count = rows.len();
    if count > MAX_WORDS {
        return Err(PollError::TooManyValues { header: poll.header, count });
    }
    let stack_words = crate::wide(count.saturating_sub(ARG_REGS));
    let sp = regs.sp;
    let fp = regs.x[29];
    if sp == 0 || sp % 16 != 0 {
        return Err(PollError::Stack { at: sp });
    }
    if fp % 16 != 0 || fp.checked_add(16).is_none() {
        return Err(PollError::Stack { at: fp });
    }
    let new_sp = sp.checked_sub(8 * stack_words).ok_or(PollError::StackUnderflow { sp })? & !15;
    if new_sp == 0 {
        return Err(PollError::StackUnderflow { sp });
    }
    // Slot pointers bypass StackMemory entirely. Bound both kinds of live
    // stack home by the first saved pair (or the frame record if none).
    let saves = 16 * u64::from(frame.x_pairs.count_ones() + frame.d_pairs.count_ones());
    let locals_end = fp.checked_sub(saves).ok_or(PollError::StackUnderflow { sp: fp })?;
    let locals = locals_end.checked_sub(sp).ok_or(PollError::Stack { at: locals_end })?;
    let lr = records.exit_stub();
    if entry == 0 || entry % INST != 0 || lr == 0 || lr % INST != 0 {
        return Err(PollError::NoVariant { offset, header: poll.header });
    }
    let mut resume = Resume {
        pc: entry,
        sp: new_sp,
        lr,
        moves: [Move { from: Src::Word(0), to: Dst::X(0) }; MAX_MOVES],
        len: 0,
    };
    for (i, row) in rows.enumerate() {
        let live = record.live(row);
        let from = match live.place {
            Place::Reg(r) => match r.class() {
                // The poll's ADRP overwrote x16 before the faulting load.
                RegClass::Gpr if r.hw() < 29 && r.hw() != 16 => Src::Word(*regs.x.get(usize::from(r.hw()))
                    .ok_or(PollError::Register { header: poll.header, reg: r.0 })?),
                RegClass::Gpr => return Err(PollError::Register { header: poll.header, reg: r.0 }),
                RegClass::Fpr => match available {
                    RegisterSet::GeneralOnly => return Err(PollError::MissingFpContext { header: poll.header }),
                    RegisterSet::Full => Src::Word(*regs.d.get(usize::from(r.hw()))
                        .ok_or(PollError::Register { header: poll.header, reg: r.0 })?),
                },
            },
            Place::Cell { sp_offset } => {
                let offset = u64::from(sp_offset);
                let at = sp.checked_add(offset).ok_or(PollError::Stack { at: sp })?;
                if at % 8 != 0 || offset + 8 > locals {
                    return Err(PollError::Stack { at });
                }
                Src::Stack(at)
            }
            Place::Slot { sp_offset } => {
                let offset = u64::from(sp_offset);
                let at = sp.checked_add(offset).ok_or(PollError::Stack { at: sp })?;
                if offset >= locals {
                    return Err(PollError::Stack { at });
                }
                Src::Word(at)
            }
        };
        let to = match i < ARG_REGS {
            true => Dst::X(u8::try_from(i).map_err(|_| PollError::TooManyMoves)?),
            false => Dst::Stack(new_sp + 8 * crate::wide(i - ARG_REGS)),
        };
        resume.push(Move { from, to })?;
    }
    // The caller's callee-saved registers, from the fast frame's save area.
    for (k, (higher_reg, lower_reg)) in frame.pairs().enumerate() {
        // The stopped thread uses the host ABI. Windows ARM64 save_regp_x and
        // save_fregp_x put the lower-numbered register at the lower address.
        let (lo, hi) = if cfg!(windows) { (lower_reg, higher_reg) } else { (higher_reg, lower_reg) };
        let at = fp.checked_sub(16 * (crate::wide(k) + 1)).ok_or(PollError::StackUnderflow { sp: fp })?;
        resume.push(Move { from: Src::Stack(at), to: saved_dst(lo)? })?;
        resume.push(Move { from: Src::Stack(at + 8), to: saved_dst(hi)? })?;
    }
    regs.pc = entry;
    regs.sp = new_sp;
    regs.x[30] = lr;
    Ok(resume)
}

/// Performs `resume`'s moves on the stopped thread: every source read, then every destination
/// written. Stops at the first address `mem` refuses.
pub fn apply<M: StackMemory>(resume: &Resume, regs: &mut ThreadRegs, mem: &mut M) -> Result<(), PollError> {
    let moves = resume.moves()?;
    let mut words = [0u64; MAX_MOVES];
    for (m, word) in moves.iter().zip(&mut words) {
        *word = match m.from {
            Src::Word(word) => word,
            Src::Stack(at) => mem.read(at).ok_or(PollError::Stack { at })?,
        };
    }
    for (m, &word) in moves.iter().zip(&words) {
        match m.to {
            Dst::X(n) => *regs.x.get_mut(usize::from(n))
                .ok_or(PollError::SavedRegister { dwarf: u16::from(n) })? = word,
            Dst::D(n) => *regs.d.get_mut(usize::from(n))
                .ok_or(PollError::SavedRegister { dwarf: 64 + u16::from(n) })? = word,
            Dst::Stack(at) => mem.write(at, word).ok_or(PollError::Stack { at })?,
        }
    }
    Ok(())
}

/// Where a loop-entry variant returns: pops the fast frame below it and returns to the fast
/// function's caller, every return register as the variant left it. `x29` is the fast frame's
/// (the variant kept it), whose frame record is the top 16 bytes of the fast frame (blaze-emit
/// table_gen/arm64_glue.rs ENTER: `stp x29, x30, [sp, #-16]!; mov x29, sp`).
///
/// # Safety
///
/// Reached only as the return address [`on_poll_fault`] gives a variant, never called: on
/// entry `x29` must be the frame pointer of a fast frame whose callee-saved registers were
/// already given back.
#[cfg(target_arch = "aarch64")]
// SAFETY: only the AAPCS64 variant return path enters this naked stub. Its
// preserved x29 addresses the aligned saved FP/LR pair, restoring the caller's
// SP, FP and return address without touching the variant's result registers.
#[unsafe(naked)]
pub unsafe extern "C" fn loop_exit() {
    core::arch::naked_asm!("mov sp, x29", "ldp x29, x30, [sp], #16", "ret")
}

// ---------------------------------------------------------------------------------------------
// Runtime OSR poll page (`blaze_poll_page`) and async-signal-safe `OsrRegistry`
// ---------------------------------------------------------------------------------------------

/// Maximum placed fast-tier records tracked for OSR poll lookup (Rule 18).
pub const MAX_OSR_RECORDS: usize = 2048;

/// Maximum compiled OSR loop-entry variants registered concurrently (Rule 18).
pub const MAX_OSR_VARIANTS: usize = 2048;

const SLOT_EMPTY: usize = 0;
const SLOT_WRITING: usize = 1;
const SLOT_READY: usize = 2;

#[cfg(unix)]
static POLL_PAGE_BASE: AtomicUsize = AtomicUsize::new(0);
#[cfg(unix)]
static POLL_PAGE_LEN: AtomicUsize = AtomicUsize::new(0);

// An unaligned value cannot name a page. Signal handlers never wait for initialization.
#[cfg(unix)]
const POLL_PAGE_INITIALIZING: usize = usize::MAX;

/// Only the first publisher may change protection during setup. Once the base is
/// visible, executable code can embed it and arm/disarm can operate on it forever.
#[cfg(unix)]
fn publish_poll_page<E>(len: usize, initialize: impl FnOnce() -> Result<usize, E>) -> Result<usize, E> {
    loop {
        match POLL_PAGE_BASE.compare_exchange(0, POLL_PAGE_INITIALIZING, Ordering::Acquire, Ordering::Acquire) {
            Ok(_) => break,
            Err(POLL_PAGE_INITIALIZING) => core::hint::spin_loop(),
            Err(base) => return Ok(base),
        }
    }
    match initialize() {
        Ok(base) => {
            POLL_PAGE_LEN.store(len, Ordering::Relaxed);
            POLL_PAGE_BASE.store(base, Ordering::Release);
            Ok(base)
        }
        Err(error) => {
            POLL_PAGE_BASE.store(0, Ordering::Release);
            Err(error)
        }
    }
}

/// Returns the page-aligned address of the process's dedicated OSR poll page (`blaze_poll_page`).
///
/// The page is mapped lazily once with `PROT_READ` (so ordinary back-edge `ldr xzr, [x16, ...]`
/// polls execute at hardware speed with zero faults) and never unmapped. Flipping it to
/// `PROT_NONE` via [`arm_poll_page`] traps running loops into `signals::dispatch` ->
/// [`on_poll_fault`].
#[cfg(unix)]
pub fn poll_page_addr() -> u64 {
    ensure_poll_page_near(0)
}

/// Binds the process's OSR poll page (`blaze_poll_page`) to the dedicated, never-unmapped data
/// tail page reserved inside [`crate::sys::Code::map_with_data`], guaranteeing PC-relative reach
/// (`adrp` ±4 GiB on AArch64, `pc32` ±2 GiB on x86-64) from every placed instruction regardless of
/// Linux ASLR or large in-process arena reservations. A failure leaves the previous binding intact.
#[cfg(unix)]
pub(crate) fn use_reserved_poll_page(addr: usize, len: usize) -> Result<u64, crate::sys::SysError> {
    use blaze_sys::posix::io;
    let page = crate::sys::page()?;
    // Reject ranges that the kernel could round outside the reserved page.
    let Some(ptr) = core::ptr::NonNull::new(core::ptr::with_exposed_provenance_mut::<u8>(addr))
        .filter(|_| addr % page == 0 && len == page && addr.checked_add(len).is_some())
    else {
        return Err(crate::sys::SysError {
            call: "invalid reserved poll page",
            errno: i32::from(blaze_sys::Errno::Inval.raw()),
            at: addr,
            len,
        });
    };
    let base = publish_poll_page(len, || {
        // SAFETY: run_mode dedicates this permanently mapped data page to raw
        // poll loads. No Rust reference uses it, and it is still unpublished.
        unsafe { io::mprotect(ptr, len, io::Prot::READ) }.map(|()| addr).map_err(|errno| crate::sys::SysError {
            call: "mprotect (reserved poll page)",
            errno: i32::from(errno.raw()),
            at: addr,
            len,
        })
    })?;
    if base != addr {
        return Err(crate::sys::SysError {
            call: "poll page already bound to another address",
            errno: i32::from(blaze_sys::Errno::Busy.raw()),
            at: addr,
            len,
        });
    }
    Ok(crate::wide(addr))
}

/// Maps the process's dedicated OSR poll page (`blaze_poll_page`) near `hint` (if not already
/// mapped) so AArch64 `adrp` (`±4 GiB`) from the JIT code reservation always reaches it.
#[cfg(unix)]
pub fn ensure_poll_page_near(hint: usize) -> u64 {
    let existing = POLL_PAGE_BASE.load(Ordering::Acquire);
    if existing != 0 && existing != POLL_PAGE_INITIALIZING {
        return crate::wide(existing);
    }
    use blaze_sys::posix::io;
    let Ok(page) = crate::sys::page() else { return 0 };
    let hint_ptr = if hint != 0 {
        core::ptr::NonNull::new(core::ptr::without_provenance_mut::<u8>(hint & !page.saturating_sub(1)))
    } else {
        None
    };
    let result = publish_poll_page(page, || {
        // SAFETY: anonymous private read-only mapping, non-fixed hint, never unmapped.
        unsafe {
            io::mmap(
                hint_ptr,
                page,
                io::Prot::READ,
                io::MapFlags::PRIVATE | io::MapFlags::ANONYMOUS,
                None,
                0,
            )
        }
        .map(|mapped| mapped.as_ptr().expose_provenance())
    });
    match result {
        Ok(base) => crate::wide(base),
        Err(_) => 0,
    }
}

/// Returns `true` if `address` falls within the process's OSR poll page (`blaze_poll_page`).
/// Async-signal-safe: performs only two `Acquire` loads.
#[cfg(unix)]
#[inline]
pub fn is_poll_page_addr(address: usize) -> bool {
    let base = POLL_PAGE_BASE.load(Ordering::Acquire);
    let len = POLL_PAGE_LEN.load(Ordering::Acquire);
    base != 0 && base != POLL_PAGE_INITIALIZING && address >= base && address < base.saturating_add(len)
}

/// Arms `blaze_poll_page` (`mprotect PROT_NONE`) so the next fast-tier loop back-edge traps
/// into [`on_poll_fault`] and enters its compiled `Opt` loop-entry variant.
#[cfg(unix)]
pub fn arm_poll_page() -> Result<(), crate::sys::SysError> {
    use blaze_sys::posix::io;
    let base = usize::from_ne_bytes(poll_page_addr().to_ne_bytes());
    let len = POLL_PAGE_LEN.load(Ordering::Acquire);
    let Some(ptr) = core::ptr::NonNull::new(core::ptr::with_exposed_provenance_mut::<u8>(base)) else {
        return Err(crate::sys::SysError {
            call: "poll::arm_poll_page (mmap failed)",
            errno: i32::from(blaze_sys::Errno::NoMem.raw()),
            at: 0,
            len: 0,
        });
    };
    // SAFETY: the acquired base names a permanently mapped page reserved
    // solely for raw poll loads. The binding cannot change after publication.
    unsafe { io::mprotect(ptr, len, io::Prot::NONE) }.map_err(|errno| crate::sys::SysError {
        call: "mprotect (arm blaze_poll_page PROT_NONE)",
        errno: i32::from(errno.raw()),
        at: base,
        len,
    })
}

/// Disarms `blaze_poll_page` (`mprotect PROT_READ`) so back-edge polls run without faulting.
/// Linux makes a raw syscall. Darwin uses the mprotect system stub, already
/// resolved when arming. POSIX itself does not guarantee signal safety.
#[cfg(unix)]
pub fn disarm_poll_page() -> Result<(), crate::sys::SysError> {
    use blaze_sys::posix::io;
    let base = POLL_PAGE_BASE.load(Ordering::Acquire);
    if base == POLL_PAGE_INITIALIZING {
        return Ok(());
    }
    let len = POLL_PAGE_LEN.load(Ordering::Acquire);
    let Some(ptr) = core::ptr::NonNull::new(core::ptr::with_exposed_provenance_mut::<u8>(base)) else {
        return Ok(());
    };
    // SAFETY: the acquired base names a permanently mapped page reserved
    // solely for raw poll loads. The binding cannot change after publication.
    unsafe { io::mprotect(ptr, len, io::Prot::READ) }.map_err(|errno| crate::sys::SysError {
        call: "mprotect (disarm blaze_poll_page PROT_READ)",
        errno: i32::from(errno.raw()),
        at: base,
        len,
    })
}

struct FastRecordSlot {
    code_start: AtomicU64,
    code_end: AtomicU64,
    verified: UnsafeCell<Option<VerifiedRecordBytes<'static>>>,
    state: AtomicUsize,
}

// SAFETY: the sole writer claims EMPTY by CAS, writes the immutable proof,
// then publishes READY with Release. Readers acquire READY before copying the
// proof. No slot is ever reused and the underlying bytes are immutable forever.
unsafe impl Sync for FastRecordSlot {}

impl FastRecordSlot {
    const fn empty() -> Self {
        Self {
            code_start: AtomicU64::new(0),
            code_end: AtomicU64::new(0),
            verified: UnsafeCell::new(None),
            state: AtomicUsize::new(SLOT_EMPTY),
        }
    }
}

struct VariantSlot {
    fast_base: AtomicU64,
    header: AtomicU32,
    entry: AtomicU64,
    state: AtomicUsize,
}

impl VariantSlot {
    const fn empty() -> Self {
        Self {
            fast_base: AtomicU64::new(0),
            header: AtomicU32::new(0),
            entry: AtomicU64::new(0),
            state: AtomicUsize::new(SLOT_EMPTY),
        }
    }
}

/// Registry of fast-tier records and compiled `Opt` loop-entry variant addresses.
/// [`PlacedRecords`] lookups are lock-free and signal-safe. Writers may wait for a publisher.
pub struct OsrRegistry {
    records: [FastRecordSlot; MAX_OSR_RECORDS],
    record_count: AtomicUsize,
    variants: [VariantSlot; MAX_OSR_VARIANTS],
    variant_count: AtomicUsize,
    exit_stub_override: AtomicU64,
}

impl OsrRegistry {
    pub const fn new() -> Self {
        Self {
            records: [const { FastRecordSlot::empty() }; MAX_OSR_RECORDS],
            record_count: AtomicUsize::new(0),
            variants: [const { VariantSlot::empty() }; MAX_OSR_VARIANTS],
            variant_count: AtomicUsize::new(0),
            exit_stub_override: AtomicU64::new(0),
        }
    }

    /// Overrides the `loop_exit` return stub address (used by deterministic simulation tests).
    #[cfg(test)]
    pub fn set_exit_stub_for_test(&self, addr: u64) {
        self.exit_stub_override.store(addr, Ordering::Release);
    }

    /// Registers a placed fast-tier code record `[code_base .. code_base + code_len)` with its
    /// pinned `'static` sealed record bytes. Only verified records can match
    /// a lookup. Standalone registries also support opaque range reservations
    /// for placement simulations. The process registry rejects those outright.
    pub fn register_fast_record(
        &self,
        code_base: u64,
        code_len: u64,
        record_bytes: &'static [u8],
    ) -> bool {
        let Some(end) = code_base.checked_add(code_len) else { return false };
        if code_base == 0 || code_len == 0 || record_bytes.is_empty() {
            return false;
        }
        let verified = match read_record(record_bytes) {
            Ok(view) if crate::wide(view.code().len()) == code_len => Some(view.verified_bytes()),
            Ok(_) => return false,
            Err(_) if ptr::eq(self, &GLOBAL_OSR_REGISTRY) => return false,
            Err(_) => None,
        };
        // A losing writer must check every newly published range. Earlier
        // ranges are immutable, so each is checked once even under contention.
        let mut checked = 0;
        let (idx, slot) = loop {
            let idx = self.record_count();
            let Some(slot) = self.records.get(idx) else { return false };
            let Some(new) = self.records.get(checked..idx) else { return false };
            for prior in new {
                if code_base < prior.code_end.load(Ordering::Relaxed) && prior.code_start.load(Ordering::Relaxed) < end {
                    return false;
                }
            }
            if slot.state.compare_exchange(SLOT_EMPTY, SLOT_WRITING, Ordering::Acquire, Ordering::Relaxed).is_ok() {
                break (idx, slot);
            }
            checked = idx;
            core::hint::spin_loop();
        };
        slot.code_start.store(code_base, Ordering::Relaxed);
        slot.code_end.store(end, Ordering::Relaxed);
        // SAFETY: this thread alone claimed the slot, and the release below
        // makes it readable only after this write. The count never wraps.
        unsafe { *slot.verified.get() = verified };
        slot.state.store(SLOT_READY, Ordering::Release);
        self.record_count.store(idx + 1, Ordering::Release);
        true
    }

    /// Registers (or updates) the compiled `Opt` loop-entry variant `variant_entry` for
    /// `(fast_base, header)`. Returns `false` for an invalid address, missing
    /// process loop or exhausted capacity.
    pub fn register_variant(&self, fast_base: u64, header: u32, variant_entry: u64) -> bool {
        if fast_base == 0 || fast_base % INST != 0 || variant_entry == 0 || variant_entry % INST != 0 {
            return false;
        }
        if ptr::eq(self, &GLOBAL_OSR_REGISTRY) {
            let Some((base, view)) = self.holding(fast_base) else { return false };
            if base != fast_base || blaze_own::blaze_int::idx(header) >= view.loops() {
                return false;
            }
        }
        let mut checked = 0;
        let (existing, slot) = loop {
            let existing = self.variant_count();
            // The count publishes immutable keys. If a concurrent writer won
            // with our key, update its entry instead of creating a duplicate.
            let Some(new) = self.variants.get(checked..existing) else { return false };
            for prior in new {
                if prior.fast_base.load(Ordering::Relaxed) == fast_base && prior.header.load(Ordering::Relaxed) == header {
                    prior.entry.store(variant_entry, Ordering::Release);
                    return true;
                }
            }
            let Some(slot) = self.variants.get(existing) else { return false };
            if slot.state.compare_exchange(SLOT_EMPTY, SLOT_WRITING, Ordering::Acquire, Ordering::Relaxed).is_ok() {
                break (existing, slot);
            }
            checked = existing;
            core::hint::spin_loop();
        };
        slot.fast_base.store(fast_base, Ordering::Relaxed);
        slot.header.store(header, Ordering::Relaxed);
        slot.entry.store(variant_entry, Ordering::Relaxed);
        slot.state.store(SLOT_READY, Ordering::Release);
        self.variant_count.store(existing + 1, Ordering::Release);
        true
    }

    /// Number of registered fast records.
    pub fn record_count(&self) -> usize {
        self.record_count.load(Ordering::Acquire).min(MAX_OSR_RECORDS)
    }

    /// Number of registered OSR loop-entry variants.
    pub fn variant_count(&self) -> usize {
        self.variant_count.load(Ordering::Acquire).min(MAX_OSR_VARIANTS)
    }
}

impl PlacedRecords for OsrRegistry {
    fn holding(&self, pc: u64) -> Option<(u64, RecordView<'_>)> {
        let count = self.record_count();
        for slot in self.records.iter().take(count) {
            if slot.state.load(Ordering::Acquire) != SLOT_READY {
                continue;
            }
            let start = slot.code_start.load(Ordering::Relaxed);
            let end = slot.code_end.load(Ordering::Relaxed);
            if pc >= start && pc < end {
                // SAFETY: the acquire of READY above observes the single
                // write to this immutable slot. The proof retains the original
                // slice provenance, and reopening touches only the directory.
                let proof = unsafe { *slot.verified.get() }?;
                let Ok(view) = read_preverified(proof) else { return None };
                return Some((start, view));
            }
        }
        None
    }

    fn variant(&self, base: u64, header: u32) -> Option<u64> {
        let count = self.variant_count();
        for slot in self.variants.iter().take(count) {
            if slot.state.load(Ordering::Acquire) != SLOT_READY {
                continue;
            }
            if slot.fast_base.load(Ordering::Relaxed) == base
                && slot.header.load(Ordering::Relaxed) == header
            {
                return Some(slot.entry.load(Ordering::Acquire));
            }
        }
        None
    }

    fn exit_stub(&self) -> u64 {
        let ov = self.exit_stub_override.load(Ordering::Acquire);
        if ov != 0 {
            return ov;
        }
        #[cfg(target_arch = "aarch64")]
        {
            // SAFETY: the explicit signature coerces loop_exit to a thin C function pointer.
            unsafe { crate::fn_address::<unsafe extern "C" fn()>(loop_exit) }
        }
        #[cfg(not(target_arch = "aarch64"))]
        {
            0
        }
    }
}

static GLOBAL_OSR_REGISTRY: OsrRegistry = OsrRegistry::new();

/// Process-wide async-signal-safe [`OsrRegistry`] read by `signals::dispatch` on `blaze_poll_page`
/// faults. Only the placement driver may populate this registry. Code and
/// variants must remain executable at their registered addresses, with the
/// same loop ABI. At each actual poll, the emitted map must describe initialized
/// eight-byte cells and saved words, and slots valid for their entire live type.
pub(crate) fn global_osr_registry() -> &'static OsrRegistry {
    &GLOBAL_OSR_REGISTRY
}

#[cfg(test)]
mod osr_registry_tests {
    use blaze_code::unwind::Frame;
    use blaze_tier::record::{encoded, seal};
    use blaze_tier::{Emitted, Live, LoopHeader, Place, Poll, Reg};

    use super::*;

    const STACK_LO: u64 = 0x6000_0000;
    const STACK_WORDS: usize = 256;

    struct ModelStack {
        words: [u64; STACK_WORDS],
    }

    impl StackMemory for ModelStack {
        fn read(&self, at: u64) -> Option<u64> {
            let off = at.checked_sub(STACK_LO)?;
            if off % 8 != 0 { return None; }
            self.words.get(usize::try_from(off / 8).ok()?).copied()
        }
        fn write(&mut self, at: u64, word: u64) -> Option<()> {
            let off = at.checked_sub(STACK_LO)?;
            if off % 8 != 0 {
                return None;
            }
            *self.words.get_mut(usize::try_from(off / 8).ok()?)? = word;
            Some(())
        }
    }

    #[test]
    fn poll_refuses_unavailable_homes_before_mutating_the_context() {
        let alloc = blaze_own::testing::heap().alloc();
        let registry = OsrRegistry::new();
        registry.set_exit_stub_for_test(0x3000);
        let sp = STACK_LO + 512;
        let high = u64::MAX - 63;
        // 16 bytes of locals followed by a saved pair and the frame record.
        for (base, start, x64, place, error) in [
            (0x1000, sp, true, Place::Reg(Reg(9)), PollError::NotAPoll { offset: 12 }),
            (0x1100, sp, false, Place::Reg(Reg(16)), PollError::Register { header: 0, reg: 16 }),
            (0x1200, sp, false, Place::Cell { sp_offset: 16 }, PollError::Stack { at: sp + 16 }),
            (0x1300, sp, false, Place::Slot { sp_offset: 16 }, PollError::Stack { at: sp + 16 }),
            (0x1400, sp, false, Place::Slot { sp_offset: 32 }, PollError::Stack { at: sp + 32 }),
            (0x1500, high, false, Place::Slot { sp_offset: 64 }, PollError::Stack { at: high }),
            (0x1600, high, false, Place::Cell { sp_offset: 64 }, PollError::Stack { at: high }),
        ] {
            let mut e = Emitted::new_in(alloc);
            with alloc = alloc {
                e.is_x86_64 = x64;
                e.code.extend_from_slice(&[0u8; 32]);
                e.frame = 32;
                e.unwind_frame = Some(Frame { x_pairs: 1, d_pairs: 0 });
                e.live.push(Live { value: 1, place });
                e.loops.push(LoopHeader { at: 0, first: 0, count: 1 });
                e.polls.push(Poll { at: 8, header: 0 });
            }
            let sealed = seal(e).expect("structurally valid record");
            let bytes = encoded(&sealed, alloc);
            assert!(registry.register_fast_record(base, 32, Box::leak(Box::<[u8]>::from(bytes.as_slice()))));
            assert!(registry.register_variant(base, 0, 0x2000));
            let mut regs = ThreadRegs { sp: start, pc: base + 12, ..ThreadRegs::default() };
            regs.x[29] = start + 32;
            let before = regs;
            assert_eq!(on_poll_fault(regs.pc, &mut regs, &registry), Err(error));
            assert_eq!(regs, before);
        }
    }

    #[test]
    fn general_only_context_refuses_fp_inputs_and_restores_before_mutation() {
        let alloc = blaze_own::testing::heap().alloc();
        let registry = OsrRegistry::new();
        registry.set_exit_stub_for_test(0x3000);
        for (base, live, d_pairs, needs_fp) in [
            (0x1000, Reg(48), 0, true), // live d16
            (0x1100, Reg(9), 1, true),  // saved d8:d9
            (0x1200, Reg(9), 0, false),
        ] {
            let mut e = Emitted::new_in(alloc);
            with alloc = alloc {
                e.code.extend_from_slice(&[0u8; 32]);
                e.frame = 32;
                e.unwind_frame = Some(Frame { x_pairs: 0, d_pairs });
                e.live.push(Live { value: 1, place: Place::Reg(live) });
                e.loops.push(LoopHeader { at: 0, first: 0, count: 1 });
                e.polls.push(Poll { at: 8, header: 0 });
            }
            let sealed = seal(e).expect("seal fast record");
            let bytes = encoded(&sealed, alloc);
            assert!(registry.register_fast_record(base, 32, Box::leak(Box::<[u8]>::from(bytes.as_slice()))));
            assert!(registry.register_variant(base, 0, 0x2000));
            let mut regs = ThreadRegs { sp: STACK_LO + 512, pc: base + 12, ..ThreadRegs::default() };
            regs.x[29] = regs.sp + 32;
            regs.x[9] = 0xCAFE;
            regs.d[16] = 0xABCD;
            let before = regs;
            let plan = plan_poll_fault(regs.pc, &mut regs, &registry, RegisterSet::GeneralOnly);
            if needs_fp {
                assert_eq!(plan, Err(PollError::MissingFpContext { header: 0 }));
                assert_eq!(regs, before);
                on_poll_fault(regs.pc, &mut regs, &registry).expect("full context supports the same transition");
            } else {
                let mut stack = ModelStack { words: [0; STACK_WORDS] };
                apply(&plan.expect("integer-only transition"), &mut regs, &mut stack).expect("apply");
                assert_eq!((regs.pc, regs.x[0]), (0x2000, 0xCAFE));
            }
        }
    }

    #[test]
    fn osr_registry_on_poll_fault_and_apply_transitions_to_opt_variant() {
        const FRAME: u32 = 256;
        let alloc = blaze_own::testing::heap().alloc();
        let mut e = Emitted::new_in(alloc);
        with alloc = alloc {
            e.code.extend_from_slice(&[0u8; 32]);
            e.frame = FRAME;
            e.unwind_frame = Some(Frame { x_pairs: 1, d_pairs: 0 });
            e.live.push(Live { value: 1, place: Place::Reg(Reg(19)) });
            e.live.push(Live { value: 2, place: Place::Cell { sp_offset: 16 } });
            e.live.push(Live { value: 10, place: Place::Slot { sp_offset: 32 } });
            e.loops.push(LoopHeader { at: 0, first: 0, count: 3 });
            e.polls.push(Poll { at: 8, header: 0 });
        }
        let sealed = seal(e).expect("seal fast record");
        let buf = encoded(&sealed, alloc);
        let static_bytes: &'static [u8] = Box::leak(Box::<[u8]>::from(buf.as_slice()));

        let fast_base = 0x1000_0000u64;
        let variant_entry = 0x2000_0000u64;
        let exit_stub = 0x3000_0000u64;

        let reg = OsrRegistry::new();
        reg.set_exit_stub_for_test(exit_stub);
        assert!(reg.register_fast_record(fast_base, 32, static_bytes));

        // Reject mismatched live state before looking for the variant.
        let fp = STACK_LO + 1024;
        let sp = fp - u64::from(FRAME);
        let mut regs = ThreadRegs { sp, pc: fast_base + 12, ..ThreadRegs::default() };
        assert_eq!(on_poll_fault(regs.pc, &mut regs, &reg), Err(PollError::Stack { at: 0 }));
        regs.x[29] = fp;
        assert_eq!(on_poll_fault(fast_base + 8, &mut regs, &reg), Err(PollError::NotPlaced { pc: regs.pc }));
        // The validated fault reports `NoVariant` until registration.
        assert_eq!(
            on_poll_fault(regs.pc, &mut regs, &reg),
            Err(PollError::NoVariant { offset: 12, header: 0 })
        );

        // Register compiled `Opt` variant for `(fast_base, header 0)`.
        assert!(reg.register_variant(fast_base, 0, variant_entry));
        assert_eq!(reg.record_count(), 1);
        assert_eq!(reg.variant_count(), 1);

        // Prepare fast frame stack & registers:
        // - `x19` holds live value 1 (`0xAAAA`)
        // - `[sp + 16]` holds live value 2 (`0xBBBB`)
        // - slot is at `sp + 32`
        // - caller's x19:x20 saved immediately below FP in host order.
        let mut stack = ModelStack { words: [0; STACK_WORDS] };
        stack.write(sp + 16, 0xBBBB).expect("cell write");
        stack.write(fp - 16, if cfg!(windows) { 0x1919 } else { 0x2020 }).expect("first slot");
        stack.write(fp - 8, if cfg!(windows) { 0x2020 } else { 0x1919 }).expect("second slot");

        regs.x[19] = 0xAAAA;
        regs.x[30] = 0xDEAD;

        let resume = on_poll_fault(regs.pc, &mut regs, &reg).expect("on_poll_fault succeeds");
        apply(&resume, &mut regs, &mut stack).expect("apply succeeds");

        assert_eq!(regs.pc, variant_entry, "pc jumps straight into compiled Opt variant");
        assert_eq!(regs.x[30], exit_stub, "lr points to loop_exit stub");
        assert_eq!(regs.x[29], fp, "fp stays anchored to fast frame");
        assert_eq!(regs.x[0], 0xAAAA, "x0 receives Reg live value");
        assert_eq!(regs.x[1], 0xBBBB, "x1 receives Cell live value");
        assert_eq!(regs.x[2], sp + 32, "x2 receives Slot address in fast frame");
        assert_eq!(regs.x[19], 0x1919, "caller's x19 restored from save area");
        assert_eq!(regs.x[20], 0x2020, "caller's x20 restored from save area");

        // Non-poll offset is rejected cleanly.
        let mut bad_regs = ThreadRegs { sp, pc: fast_base + 20, ..ThreadRegs::default() };
        bad_regs.x[29] = fp;
        assert_eq!(
            on_poll_fault(bad_regs.pc, &mut bad_regs, &reg),
            Err(PollError::NotAPoll { offset: 20 })
        );
    }

    #[cfg(unix)]
    #[test]
    fn reserved_poll_page_stays_within_adrp_reach_of_code_reservation() {
        let page = crate::sys::page().expect("page size");
        let code = crate::sys::Code::map_with_data(page, page).expect("code with poll page");
        let poll_addr = use_reserved_poll_page(code.data_base(), page).expect("protect reserved poll page");
        assert_eq!(poll_addr, crate::wide(code.data_base()));
        assert_eq!(poll_page_addr(), poll_addr);
        assert!(is_poll_page_addr(code.data_base()));
        // Never replace a working page with an unaligned range.
        assert!(use_reserved_poll_page(code.data_base() + 1, page).is_err());
        assert!(use_reserved_poll_page(code.data_base(), page - 1).is_err());
        assert!(use_reserved_poll_page(0, page).is_err());
        assert_eq!(poll_page_addr(), poll_addr);
        assert!(is_poll_page_addr(code.data_base() + page - 1));
        assert!(
            blaze_code::a64::adrp_to(0x9000_0010, crate::wide(code.base()), poll_addr).is_ok(),
            "reserved poll page must always be within AArch64 ADRP ±4 GiB reach"
        );
        arm_poll_page().expect("arm reserved poll page");
        let other = crate::sys::Code::map_with_data(page, page).expect("second reservation");
        assert!(use_reserved_poll_page(other.data_base(), page).is_err());
        assert_eq!(use_reserved_poll_page(code.data_base(), page), Ok(poll_addr));
        assert_eq!(poll_page_addr(), poll_addr);
        disarm_poll_page().expect("disarm reserved poll page");
    }
}
