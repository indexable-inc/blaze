//! Scratch registers for direct stubs: AArch64 x16 and x17 (flags untouched), x86-64 r11,
//! flags and (for counting) r10.
//!
//! The observe stubs as machine code, and the per-thread mark bitmap they write.
//!
//! A slot's word can point for a while at a small stub instead of at the body
//! (`blaze_launch::observe`). None is compiled into the body: a body's bytes are the same
//! whatever is observed, so they stay a shareable record. The stub or its dispatcher transfers
//! control through the function's **body word**, a `.quad` at a fixed offset in the stub
//! that the control thread overwrites on a publish (one aligned store a thread reads as data,
//! so no instruction-cache flush), so the stub is written once and never re-emitted when the
//! body changes.
//!
//! Hook and span trampolines preserve the argument registers and stack arguments. A span
//! substitutes an exit trampoline for the return address while its body runs. Allocator
//! dispatch instead calls the body with the specific allocator signature.
//!
//! **A stub never stores a slot word or a body word**: the control thread is the only writer
//! of either (`blaze-run`'s `Slots`). A stub writes only the counter table and the mark
//! bitmap, which are ordinary data a program thread stores to, so they live in the mapping's
//! data region (`sys::Code::data_base`), never in the code area. The stub code is in the code
//! area, written by the control thread like any body.
//!
//! Stub kinds:
//!
//! - [`count`]: counts down a per-function 32-bit counter with aligned atomic loads and stores.
//!   The decrement is approximate under contention. The control thread stores the threshold as the
//!   starting count; a call that finds it at zero sets the **queued** word beside it instead,
//!   so the stub needs no compare register. The control thread drains
//!   the queued words on its clock, raises `Heat::reached(slot)` (idempotent: a function is
//!   queued again on every call until it is made plain), and does `plain(slot)` and the
//!   optimizing compile; the stub itself stores no word.
//! - `mark` (AArch64): sets one byte in a per-thread bitmap indexed by the function id, then jumps on.
//!   The bitmap's base is a pointer at a fixed offset from the thread pointer. On macOS it is
//!   a pthread key's value: `TPIDRRO_EL0` (its low three bits masked off, as libsystem's
//!   `_os_tsd_get_base` does) is the thread's TSD array, and key `k`'s value is at `8 * k`.
//!   On Linux it is an initial-exec TLS word of the launcher at its positive offset from
//!   `TPIDR_EL0` (AArch64 TLS variant 1).
//! - `hook_stub`: a tail branch to `hook_entry`, which calls a runtime routine with the
//!   function id and the return address, then jumps on (for the monitor's count, break and
//!   allocation sampling). AArch64 uses a veneer for distant entries. x86-64 jumps indirectly.
//! - `span_stub`: records entry and exit using the thread's shadow stack.
//! - `alloc_stub`: forwards a Rust allocator call and samples its result.
//!
//! Some byte sequences are adapted from makepad/relax (MIT): the counting and entry-mark
//! stubs of `libs/relax/backend/src/arm64.rs` and `.../x64.rs`.

#[cfg(any(target_arch = "aarch64", target_arch = "x86_64"))]
use crate::arch::OutOfReach;

/// One entry of the counter table, 16 bytes, little-endian and deterministic; the table is in
/// the data region, one entry a counted function. `left` counts down from `threshold`; a call
/// that finds it at zero sets `queued` to 1 (so the function is queued on the call after
/// `threshold` counted ones). The control thread re-arms an entry by storing `threshold` in
/// `left` and 0 in `queued`.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
#[repr(C)]
pub struct Counter {
    pub left: u32,
    pub threshold: u32,
    pub queued: u32,
    _pad: u32,
}

/// Default call count at which a `-O0` JIT'd function queues a non-blocking opt tier-up.
pub const TIER_UP_CALL_THRESHOLD: u32 = blaze_launch::wire::tier_up::TIER_UP_CALL_THRESHOLD;

impl Counter {
    /// A fresh counter that queues after `threshold` calls.
    pub fn new(threshold: u32) -> Counter {
        Counter { left: threshold, threshold, queued: 0, _pad: 0 }
    }

    /// Checks whether the count stub queued this slot without consuming the signal.
    /// The control thread acknowledges dispatch separately so a full ring can retry.
    ///
    /// # Safety
    ///
    /// `counter` must point to a live, 16-byte-aligned [`Counter`] in writable data memory that
    /// remains valid for the duration of the call. Concurrent writes must use aligned atomic u32 stores.
    /// Keep threshold immutable and do not hold references that freeze the counter.
    // SAFETY: The caller grants writable, aligned storage and atomic access to queued.
    pub unsafe fn is_queued(counter: *const Counter) -> bool {
        // SAFETY: The caller supplies a live counter with an aligned u32 at offset 8.
        let queued_ptr = unsafe { core::ptr::addr_of!((*counter).queued) };
        // SAFETY: The storage is writable as required by from_ptr. We only load the word.
        let cell = unsafe { core::sync::atomic::AtomicU32::from_ptr(queued_ptr.cast_mut()) };
        cell.load(core::sync::atomic::Ordering::Acquire) != 0
    }

    /// Reads how many calls have been counted on `counter` (`threshold - left`), returning
    /// `threshold` when `queued != 0` (meaning the threshold was already reached).
    ///
    /// # Safety
    ///
    /// `counter` must point to a live, 16-byte-aligned [`Counter`] in writable data memory that
    /// remains valid for the duration of the call. Concurrent writes must use aligned atomic u32 stores.
    /// Keep threshold immutable and do not hold references that freeze the counter.
    // SAFETY: All sampled words share the caller's alignment and atomic access guarantees.
    pub unsafe fn observed_calls(counter: *mut Counter) -> u32 {
        // SAFETY: the caller aligns the repr(C) storage to 16 bytes. Its left word
        // starts at offset zero and is naturally aligned.
        let left_ptr = unsafe { core::ptr::addr_of_mut!((*counter).left) };
        // SAFETY: The same live counter contains threshold at offset 4.
        let threshold_ptr = unsafe { core::ptr::addr_of_mut!((*counter).threshold) };
        // SAFETY: The writable left word is aligned and concurrently accessed only as atomic u32.
        let left = unsafe { core::sync::atomic::AtomicU32::from_ptr(left_ptr) }
            .load(core::sync::atomic::Ordering::Relaxed);
        // SAFETY: The writable threshold word is aligned and immutable during sampling.
        let threshold = unsafe { core::sync::atomic::AtomicU32::from_ptr(threshold_ptr) }
            .load(core::sync::atomic::Ordering::Relaxed);
        // SAFETY: The caller guarantees the same lifetime and alignment as is_queued.
        if unsafe { Self::is_queued(counter) } {
            threshold
        } else {
            threshold.saturating_sub(left)
        }
    }
}

/// The offset of [`Counter::queued`] in a [`Counter`], which the count stub stores to.
const QUEUED: u8 = 8;

/// Which kind of stub a slot's word names: the control thread stores a body at a kind's body
/// word offset ([`body_offset`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    Count,
    Mark,
    Hook,
    Span,
    Alloc,
}

/// The bytes of a count stub (AArch64), including its trailing body-word `.quad`.
#[cfg(target_arch = "aarch64")]
pub const COUNT_STUB: usize = 64;
// Mark has a single layout. Any host may query it, only AArch64 emits it.
const MARK_BODY: usize = 40;
/// The bytes of a mark stub (AArch64), including its trailing body-word `.quad`.
#[cfg(target_arch = "aarch64")]
pub const MARK_STUB: usize = MARK_BODY + 8;
/// The bytes of a hook stub (AArch64): `adr x16, .; b hook_entry; .quad slot; .quad body`.
#[cfg(target_arch = "aarch64")]
pub const HOOK_STUB: usize = 24;
/// The bytes of a span stub (AArch64): `adr x16, .; b span_entry; .quad slot; .quad body`.
#[cfg(target_arch = "aarch64")]
pub const SPAN_STUB: usize = 24;
/// The bytes of a Rust global-allocator stub (AArch64): `adr x16, .; b alloc_entry; .quad op; .quad body`.
#[cfg(target_arch = "aarch64")]
pub const ALLOC_STUB: usize = 24;
/// The bytes of a veneer (AArch64): `ldr x17, .+8; br x17; .quad target`.
#[cfg(target_arch = "aarch64")]
pub const VENEER: usize = 16;

/// The largest function id a mark stub takes, plus one: two 12-bit immediates into x16.
#[cfg(target_arch = "aarch64")]
pub const MARK_SLOTS: u32 = 1 << 24;

/// The byte offset of the body-word `.quad` in a stub of each kind. The control thread stores
/// the plain body address here on a publish (8-aligned: one atomic store a thread reads via a
/// data load, needing no instruction-cache flush).
#[cfg(target_arch = "aarch64")]
pub const fn body_offset(kind: Kind) -> usize {
    match kind {
        Kind::Count => 56,
        Kind::Mark => MARK_BODY,
        Kind::Hook | Kind::Span | Kind::Alloc => TAGGED_BODY,
    }
}

/// The bytes of a count stub (x86-64), including its trailing body-word `.quad`.
#[cfg(target_arch = "x86_64")]
pub const COUNT_STUB: usize = 48;
/// The bytes of a hook stub (x86-64): `lea r11, [rip - 7]; jmp [rip + 3]; int3 x3; .quad
/// hook_entry; .quad slot; .quad body` (`tagged_stub`).
#[cfg(target_arch = "x86_64")]
pub const HOOK_STUB: usize = 40;
/// The bytes of a span stub (x86-64): a `tagged_stub` to `span_entry`.
#[cfg(target_arch = "x86_64")]
pub const SPAN_STUB: usize = HOOK_STUB;
/// The bytes of a Rust global-allocator stub (x86-64): a `tagged_stub` to `alloc_entry`.
#[cfg(target_arch = "x86_64")]
pub const ALLOC_STUB: usize = HOOK_STUB;

/// The byte offset of the body-word `.quad`. Mark describes the AArch64-only format.
#[cfg(target_arch = "x86_64")]
pub const fn body_offset(kind: Kind) -> usize {
    match kind {
        Kind::Count => 40,
        Kind::Hook | Kind::Span | Kind::Alloc => TAGGED_BODY,
        Kind::Mark => MARK_BODY,
    }
}

/// Where a hook, span or alloc stub keeps its tag (a slot id, or an alloc kind) and its body
/// word: the entries and the Rust routines they call read both from the stub's address.
#[cfg(all(unix, target_arch = "aarch64"))]
const TAGGED_TAG: usize = 8;
#[cfg(target_arch = "aarch64")]
const TAGGED_BODY: usize = 16;
#[cfg(all(unix, target_arch = "x86_64"))]
const TAGGED_TAG: usize = 24;
#[cfg(target_arch = "x86_64")]
const TAGGED_BODY: usize = 32;

/// A hook, span or alloc stub (x86-64): `r11` = the stub's own address, then a jump to
/// `entry` through the word at 16 (absolute: no reach limit, so no veneer), with `tag` at 24
/// and `body` at 32. Writes r11 alone (no flags): r11 is no argument register.
#[cfg(all(unix, target_arch = "x86_64"))]
fn tagged_stub(entry: u64, tag: u32, body: u64) -> [u8; HOOK_STUB] {
    let mut bytes = [0xcc; HOOK_STUB];
    //  0: lea r11, [rip - 7]  ; this instruction's own address, the stub's
    bytes[0..7].copy_from_slice(&[0x4c, 0x8d, 0x1d, 0xf9, 0xff, 0xff, 0xff]);
    //  7: jmp qword ptr [rip + 3]  ; the entry word at 16
    bytes[7..13].copy_from_slice(&[0xff, 0x25, 3, 0, 0, 0]);
    bytes[16..24].copy_from_slice(&entry.to_le_bytes());
    bytes[TAGGED_TAG..TAGGED_TAG + 8].copy_from_slice(&u64::from(tag).to_le_bytes());
    bytes[TAGGED_BODY..TAGGED_BODY + 8].copy_from_slice(&body.to_le_bytes());
    bytes
}

/// A hook stub at `at` (x86-64) carrying its `slot` id: a `tagged_stub` to `entry`
/// ([`hook_entry`]). Although the stub is position-independent, its tag and mutable body
/// must be naturally aligned for the resolver and control thread.
#[cfg(all(unix, target_arch = "x86_64"))]
pub fn hook_stub_slot(at: u64, entry: u64, slot: u32, body: u64) -> Result<[u8; HOOK_STUB], OutOfReach> {
    if at % 8 != 0 || at.checked_add(crate::wide(HOOK_STUB)).is_none() {
        return Err(OutOfReach { what: "an aligned hook stub extent", from: at, to: entry });
    }
    Ok(tagged_stub(entry, slot, body))
}

/// Where a hook stub jumps (x86-64): r11 is the stub's address and `[rsp]` the caller's return
/// address. Saves every register an argument can be in (rdi, rsi, rdx, rcx, r8, r9, rax the
/// vector-register count of a variadic call, r10 the static chain, xmm0 to xmm7) and r11 on a
/// 16-aligned frame, calls `hook_resolve` with the stub and the return address, restores
/// them and jumps to the stub's body word, so the body sees every register but r11 and the
/// flags as its caller left them. blaze's x86-64 code passes no argument in a ymm or zmm
/// register (`check_x64_sig`), so saving the low 128 bits of each is sufficient.
///
/// # Safety
///
/// Reached only by the jump of a `tagged_stub`: r11 is the stub's address and the stack is as
/// the call into the stub left it. It does not follow the C convention on entry or exit.
#[cfg(all(unix, target_arch = "x86_64"))]
// SAFETY: the stub jumps here with r11 live, so no compiler prologue may run first.
#[unsafe(naked)]
// SAFETY: only hook stubs enter with a valid stub pointer and a SysV call frame.
pub unsafe extern "C" fn hook_entry() {
    // SAFETY: reserve the entire save area above aligned rsp, outside the resolver's red zone.
    // The final tail jump restores the caller's stack, including all stack arguments.
    core::arch::naked_asm!(
        "push rbp",
        "mov rbp, rsp",
        "and rsp, -16",
        "sub rsp, 208",
        "movdqu [rsp], xmm0",
        "movdqu [rsp + 16], xmm1",
        "movdqu [rsp + 32], xmm2",
        "movdqu [rsp + 48], xmm3",
        "movdqu [rsp + 64], xmm4",
        "movdqu [rsp + 80], xmm5",
        "movdqu [rsp + 96], xmm6",
        "movdqu [rsp + 112], xmm7",
        "mov [rsp + 128], rdi",
        "mov [rsp + 136], rsi",
        "mov [rsp + 144], rdx",
        "mov [rsp + 152], rcx",
        "mov [rsp + 160], r8",
        "mov [rsp + 168], r9",
        "mov [rsp + 176], rax",
        "mov [rsp + 184], r10",
        "mov [rsp + 192], r11",
        "mov rdi, r11",       // the stub: hook_resolve reads its slot from it
        "mov rsi, [rbp + 8]", // the caller's return address
        "call {resolve}",
        "mov r11, [rsp + 192]",
        "mov r10, [rsp + 184]",
        "mov rax, [rsp + 176]",
        "mov r9, [rsp + 168]",
        "mov r8, [rsp + 160]",
        "mov rcx, [rsp + 152]",
        "mov rdx, [rsp + 144]",
        "mov rsi, [rsp + 136]",
        "mov rdi, [rsp + 128]",
        "movdqu xmm7, [rsp + 112]",
        "movdqu xmm6, [rsp + 96]",
        "movdqu xmm5, [rsp + 80]",
        "movdqu xmm4, [rsp + 64]",
        "movdqu xmm3, [rsp + 48]",
        "movdqu xmm2, [rsp + 32]",
        "movdqu xmm1, [rsp + 16]",
        "movdqu xmm0, [rsp]",
        "mov rsp, rbp",
        "pop rbp",
        "jmp qword ptr [r11 + {body}]",
        resolve = sym hook_resolve,
        body = const TAGGED_BODY,
    )
}

/// Where a span stub jumps (x86-64): as [`hook_entry`], but calls `span_enter` with the
/// stub, the caller's return address and the caller's stack pointer after the body returns
/// (`rsp` + 8 at the stub), and when it answers an exit trampoline ([`span_exit`]) puts that in
/// the return-address slot, so the body returns through it.
///
/// # Safety
///
/// Reached only by the jump of a `tagged_stub` made by [`span_stub`]: r11 is the stub's
/// address and `[rsp]` the caller's return address. CET hardware shadow stacks must be
/// disabled because replacing the normal return slot alone would fault on the body's ret.
#[cfg(all(unix, target_arch = "x86_64"))]
// SAFETY: keep the incoming return slot and r11 accessible before any compiler prologue.
#[unsafe(naked)]
// SAFETY: the span stub supplies its address in r11 and the caller's return address at rsp.
pub unsafe extern "C" fn span_entry() {
    // SAFETY: the 208-byte save area stays above aligned rsp across the call. Only a
    // successful shadow push permits replacing the return slot. Stack arguments stay put.
    core::arch::naked_asm!(
        "push rbp",
        "mov rbp, rsp",
        "and rsp, -16",
        "sub rsp, 208",
        "movdqu [rsp], xmm0",
        "movdqu [rsp + 16], xmm1",
        "movdqu [rsp + 32], xmm2",
        "movdqu [rsp + 48], xmm3",
        "movdqu [rsp + 64], xmm4",
        "movdqu [rsp + 80], xmm5",
        "movdqu [rsp + 96], xmm6",
        "movdqu [rsp + 112], xmm7",
        "mov [rsp + 128], rdi",
        "mov [rsp + 136], rsi",
        "mov [rsp + 144], rdx",
        "mov [rsp + 152], rcx",
        "mov [rsp + 160], r8",
        "mov [rsp + 168], r9",
        "mov [rsp + 176], rax",
        "mov [rsp + 184], r10",
        "mov [rsp + 192], r11",
        "mov rdi, r11",
        "mov rsi, [rbp + 8]",  // the real return address
        "lea rdx, [rbp + 16]", // the caller's rsp once the body has returned
        "call {enter}",
        "test rax, rax",
        "jz 2f",
        "mov [rbp + 8], rax", // the body returns to span_exit
        "2:",
        "mov r11, [rsp + 192]",
        "mov r10, [rsp + 184]",
        "mov rax, [rsp + 176]",
        "mov r9, [rsp + 168]",
        "mov r8, [rsp + 160]",
        "mov rcx, [rsp + 152]",
        "mov rdx, [rsp + 144]",
        "mov rsi, [rsp + 136]",
        "mov rdi, [rsp + 128]",
        "movdqu xmm7, [rsp + 112]",
        "movdqu xmm6, [rsp + 96]",
        "movdqu xmm5, [rsp + 80]",
        "movdqu xmm4, [rsp + 64]",
        "movdqu xmm3, [rsp + 48]",
        "movdqu xmm2, [rsp + 32]",
        "movdqu xmm1, [rsp + 16]",
        "movdqu xmm0, [rsp]",
        "mov rsp, rbp",
        "pop rbp",
        "jmp qword ptr [r11 + {body}]",
        enter = sym span_enter,
        body = const TAGGED_BODY,
    )
}

/// Where a body a [`span_entry`] hooked returns (x86-64): `rsp` is the caller's stack pointer
/// the entry recorded. Keeps every return register (rax, rdx, xmm0, xmm1), asks
/// `span_leave` for the real return address, writes it into the slot the `ret` popped
/// (`rsp` - 8) and returns there, `rsp` as the caller expects it.
///
/// # Safety
///
/// Reached only as the return address [`span_entry`] put in place of a caller's.
#[cfg(all(unix, target_arch = "x86_64"))]
// SAFETY: a ret enters without a return slot, so this entry must build its own frame.
#[unsafe(naked)]
// SAFETY: span_entry saved the authentic return address for this exact post-ret rsp.
pub unsafe extern "C" fn span_exit() {
    // SAFETY: reclaim the popped slot and save all Blaze SysV result registers above
    // aligned rsp before calling span_leave. The final ret restores the original rsp.
    core::arch::naked_asm!(
        "sub rsp, 8", // the return-address slot again: the real one goes here
        "push rbp",
        "mov rbp, rsp",
        "and rsp, -16",
        "sub rsp, 48",
        "mov [rsp], rax",
        "mov [rsp + 8], rdx",
        "movdqu [rsp + 16], xmm0",
        "movdqu [rsp + 32], xmm1",
        "lea rdi, [rbp + 16]", // the caller's rsp, as span_entry recorded it
        "call {leave}",
        "mov [rbp + 8], rax",
        "movdqu xmm1, [rsp + 32]",
        "movdqu xmm0, [rsp + 16]",
        "mov rdx, [rsp + 8]",
        "mov rax, [rsp]",
        "mov rsp, rbp",
        "pop rbp",
        "ret",
        leave = sym span_leave,
    )
}

/// Where an alloc stub jumps (x86-64): keeps a frame record (rbp) so a frame-pointer walk
/// reaches the allocator's caller, passes the allocator's arguments (rdi, rsi, rdx, rcx) and
/// the stub (r11, as the fifth) to `alloc_dispatch` and returns its result in rax.
///
/// # Safety
///
/// Reached only by the jump of a `tagged_stub` made by [`alloc_stub`], from a call to a Rust
/// global-allocator function.
#[cfg(all(unix, target_arch = "x86_64"))]
// SAFETY: the allocator stub supplies a live r11 that a compiler prologue could overwrite.
#[unsafe(naked)]
// SAFETY: the first four SysV argument registers belong to the intercepted allocator call.
pub unsafe extern "C" fn alloc_entry() {
    // SAFETY: r8 is dispatch's fifth argument. Align before calling, restore rbp and
    // the original return slot, and leave the allocator's result in rax.
    core::arch::naked_asm!(
        "push rbp",
        "mov rbp, rsp",
        "and rsp, -16",
        "mov r8, r11",
        "call {dispatch}",
        "mov rsp, rbp",
        "pop rbp",
        "ret",
        dispatch = sym alloc_dispatch,
    )
}

/// A count stub at `at` (x86-64), counting down the 16-byte [`Counter`] at `counter`. `body`
/// is the initial body, also stored at the body word ([`body_offset`]`(Kind::Count)`). Writes
/// volatile r10, r11 and flags. Leaves rsp and the variadic argument count in al intact.
#[cfg(target_arch = "x86_64")]
pub fn count(at: u64, counter: u64, body: u64) -> Result<[u8; COUNT_STUB], OutOfReach> {
    if at % 8 != 0 || at.checked_add(crate::wide(COUNT_STUB)).is_none() {
        return Err(OutOfReach { what: "an aligned count stub extent", from: at, to: body });
    }
    if !counter.is_multiple_of(16) {
        return Err(OutOfReach { what: "a count stub's counter is not 16-aligned", from: at, to: counter });
    }
    let mut bytes = [0xcc; COUNT_STUB];
    //  0: mov r11, counter
    bytes[0..2].copy_from_slice(&[0x49, 0xbb]);
    bytes[2..10].copy_from_slice(&counter.to_le_bytes());
    // Keep the tested snapshot, as on AArch64. A memory dec could reload zero
    // after a competing decrement and wrap the counter to u32::MAX.
    // 10: mov r10d, [r11]; test r10d, r10d; je 26
    bytes[10..18].copy_from_slice(&[0x45, 0x8b, 0x13, 0x45, 0x85, 0xd2, 0x74, 0x08]);
    // 18: dec r10d; mov [r11], r10d; jmp 34
    bytes[18..26].copy_from_slice(&[0x41, 0xff, 0xca, 0x45, 0x89, 0x13, 0xeb, 0x08]);
    // 26: mov dword ptr [r11 + 8], 1  ; queued
    bytes[26..34].copy_from_slice(&[0x41, 0xc7, 0x43, QUEUED, 1, 0, 0, 0]);
    // 34: jmp qword ptr [rip]  ; the body word at 40
    bytes[34..40].copy_from_slice(&[0xff, 0x25, 0, 0, 0, 0]);
    bytes[40..48].copy_from_slice(&body.to_le_bytes());
    Ok(bytes)
}

#[cfg(target_arch = "aarch64")]
mod a64 {
    pub(super) use blaze_code::a64::{Reg, movz_w};
    /// `ldr w<rt>, [x<rn>, #<off>]`: `off` a multiple of 4 below 16384.
    pub(super) const fn ldr_w(rt: u32, rn: u32, off: u32) -> u32 {
        0xB940_0000 | ((off / 4) << 10) | (rn << 5) | rt
    }
    /// `str w<rt>, [x<rn>, #<off>]`: `off` a multiple of 4 below 16384.
    pub(super) const fn str_w(rt: u32, rn: u32, off: u32) -> u32 {
        0xB900_0000 | ((off / 4) << 10) | (rn << 5) | rt
    }
    /// `ldr x<rt>, [x<rn>, #<off>]`: `off` a multiple of 8 below 32768.
    #[cfg(unix)]
    pub(super) const fn ldr_x(rt: u32, rn: u32, off: u32) -> u32 {
        0xF940_0000 | ((off / 8) << 10) | (rn << 5) | rt
    }
    /// `strb w<rt>, [x<rn>]`.
    #[cfg(unix)]
    pub(super) const fn strb(rt: u32, rn: u32) -> u32 {
        0x3900_0000 | (rn << 5) | rt
    }
    /// `add x<rd>, x<rn>, #<imm12>` (`shift12`: `imm12` shifted left 12). Sets no flags.
    #[cfg(unix)]
    pub(super) const fn add_imm(rd: u32, rn: u32, imm12: u32, shift12: bool) -> u32 {
        0x9100_0000 | (if shift12 { 1 << 22 } else { 0 }) | (imm12 << 10) | (rn << 5) | rd
    }
    /// `sub w<rd>, w<rn>, #<imm12>`. Sets no flags (not `subs`).
    pub(super) const fn sub_imm_w(rd: u32, rn: u32, imm12: u32) -> u32 {
        0x5100_0000 | (imm12 << 10) | (rn << 5) | rd
    }
    /// `and x<rd>, x<rn>, #~7` (logical immediate N=1, immr=61, imms=60). Sets no flags.
    #[cfg(unix)]
    pub(super) const fn and_not7(rd: u32, rn: u32) -> u32 {
        0x9240_0000 | (61 << 16) | (60 << 10) | (rn << 5) | rd
    }
    /// `cbz w<rt>, .+delta`: `delta` a multiple of 4 within 1 MiB. Reads no flags.
    pub(super) const fn cbz_w(rt: u32, delta: u32) -> u32 {
        0x3400_0000 | (((delta >> 2) & 0x7_ffff) << 5) | rt
    }
    /// `ldr x<rt>, .+delta` (a literal load).
    #[cfg(unix)]
    pub(super) const fn ldr_lit(rt: u32, delta: u32) -> u32 {
        0x5800_0000 | (((delta >> 2) & 0x7_ffff) << 5) | rt
    }
    pub(super) const fn br(rn: u32) -> u32 {
        0xD61F_0000 | (rn << 5)
    }
    #[cfg(unix)]
    pub(super) const fn adr_here(rd: u32) -> u32 {
        0x1000_0000 | rd
    }
    /// Both direct stubs end with ADR, LDAR, BR immediately before the mutable
    /// body word. It can be republished without changing the slot that names the stub.
    pub(super) const ADR_X16_BODY: u32 = 0x1000_0070; // adr x16, .+12
    /// `mrs x<rt>, <sysreg>`: the platform thread register encoding has Rt = 0.
    #[cfg(unix)]
    pub(super) const fn mrs(rt: u32, sysreg: u32) -> u32 {
        sysreg | rt
    }
    /// `mrs x0, TPIDRRO_EL0` (op0 3, op1 3, CRn 13, CRm 0, op2 3): Rt is or-ed in by [`mrs`].
    #[cfg(target_os = "macos")]
    pub(super) const TPIDRRO_EL0: u32 = 0xd53b_d060;
    /// `mrs x0, TPIDR_EL0` (op2 2): Rt is or-ed in by [`mrs`].
    #[cfg(target_os = "linux")]
    pub(super) const TPIDR_EL0: u32 = 0xd53b_d040;
}

#[cfg(target_arch = "aarch64")]
use crate::arch::emit;

/// A count stub at `at`, counting down the 16-byte [`Counter`] at `counter` (in the data
/// region). `body` is the initial plain body the control thread also stores at the body word
/// ([`body_offset`]`(Kind::Count)`). Writes x16 and x17 only, and no flags.
///
/// adapted from makepad/relax (MIT), libs/relax/backend/src/arm64.rs (`count_stub`).
#[cfg(target_arch = "aarch64")]
pub fn count(at: u64, counter: u64, body: u64) -> Result<[u8; COUNT_STUB], OutOfReach> {
    use a64::*;
    // LDAR requires the body word at +56 to be naturally aligned.
    if at % 8 != 0 || at.checked_add(crate::wide(COUNT_STUB)).is_none() {
        return Err(OutOfReach { what: "an aligned count stub extent", from: at, to: body });
    }
    if counter % 16 != 0 {
        return Err(OutOfReach { what: "a count stub's counter is not 16-aligned", from: at, to: counter });
    }
    // Offsets (body `.quad` at 56):
    //  0 movz/movk x16, counter    (4 words)
    // 16 ldr  w17, [x16]           ; left
    // 20 cbz  w17, .+16            ; at zero: to 36
    // 24 sub  w17, w17, #1
    // 28 str  w17, [x16]
    // 32 b    .+12                 ; to 44
    // 36 movz w17, #1              ; at_zero
    // 40 str  w17, [x16, #8]       ; queued
    // 44 adr  x16, .+12            ; the body word at 56
    // 48 ldar x16, [x16]
    // 52 br   x16
    // 56 .quad body
    let [lo, mid_lo, mid_hi, hi] = blaze_code::a64::mov_u64_fixed(Reg::X16, counter);
    let code: [u32; 14] = [
        lo,
        mid_lo,
        mid_hi,
        hi,
        ldr_w(17, 16, 0),
        cbz_w(17, 16),
        sub_imm_w(17, 17, 1),
        str_w(17, 16, 0),
        blaze_code::a64::b(32, 44)?,
        movz_w(Reg::X17, 1, 0),
        str_w(17, 16, u32::from(QUEUED)),
        ADR_X16_BODY,
        crate::arch::LDAR_X16_X16,
        br(16),
    ];
    let mut bytes = [0u8; COUNT_STUB];
    emit(&code, &mut bytes);
    bytes[56..64].copy_from_slice(&body.to_le_bytes());
    Ok(bytes)
}

/// A mark stub at `at` for the function `slot`: reads this thread's bitmap base from the
/// thread pointer at `tp_off`, sets the byte at `slot`, then loads the body word and jumps.
/// `body` is the initial body the control thread also stores at the body word. Writes x16
/// and x17 only, and no flags; a `slot` of [`MARK_SLOTS`] or more is refused.
///
/// adapted from makepad/relax (MIT), libs/relax/backend/src/arm64.rs (`entry_thunk`).
#[cfg(all(unix, target_arch = "aarch64"))]
pub fn mark(at: u64, tp_off: u32, slot: u32, body: u64) -> Result<[u8; MARK_STUB], OutOfReach> {
    use a64::*;

    // LDAR requires the body word at +40 to be naturally aligned.
    if at % 8 != 0 || at.checked_add(crate::wide(MARK_STUB)).is_none() {
        return Err(OutOfReach { what: "an aligned mark stub extent", from: at, to: body });
    }
    #[cfg(target_os = "macos")]
    let tp = mrs(16, TPIDRRO_EL0);
    #[cfg(target_os = "linux")]
    let tp = mrs(16, TPIDR_EL0);
    if tp_off % 8 != 0 || tp_off >= 1 << 15 {
        return Err(OutOfReach { what: "a mark stub's thread-pointer offset", from: at, to: u64::from(tp_off) });
    }
    if slot >= MARK_SLOTS {
        return Err(OutOfReach { what: "a mark stub's function id is 2^24 or more", from: at, to: u64::from(slot) });
    }
    // Offsets (body `.quad` at 40):
    //  0 mrs  x16, tp
    //  4 and  x16, x16, #~7        ; older macOS kept the CPU number in the low bits; harmless
    //                              ; where it is clean (macOS 27: the TSD base, measured 2026-11-15)
    //  8 ldr  x16, [x16, #tp_off]  ; this thread's bitmap base
    // 12 add  x16, x16, #slot_lo
    // 16 add  x16, x16, #slot_hi, lsl 12
    // 20 movz w17, #1
    // 24 strb w17, [x16]
    // 28 adr  x16, .+12            ; the body word at 40
    // 32 ldar x16, [x16]
    // 36 br   x16
    // 40 .quad body
    let code: [u32; 10] = [
        tp,
        and_not7(16, 16),
        ldr_x(16, 16, tp_off),
        add_imm(16, 16, slot & 0xfff, false),
        add_imm(16, 16, (slot >> 12) & 0xfff, true),
        movz_w(Reg::X17, 1, 0),
        strb(17, 16),
        ADR_X16_BODY,
        crate::arch::LDAR_X16_X16,
        br(16),
    ];
    let mut bytes = [0u8; MARK_STUB];
    emit(&code, &mut bytes);
    bytes[MARK_BODY..].copy_from_slice(&body.to_le_bytes());
    Ok(bytes)
}

/// A hook stub at `at` with slot zero. On AArch64, `entry` must be within ±128 MiB.
#[cfg(all(unix, any(target_arch = "aarch64", target_arch = "x86_64")))]
pub fn hook_stub(at: u64, entry: u64, body: u64) -> Result<[u8; HOOK_STUB], OutOfReach> {
    hook_stub_slot(at, entry, 0, body)
}

/// A hook stub at `at` carrying its `slot` id at offset 8 so [`hook_resolve`] identifies the
/// slot in one load with no table lookup: `adr x16, .; b entry; .quad slot; .quad body`.
#[cfg(all(unix, target_arch = "aarch64"))]
pub fn hook_stub_slot(at: u64, entry: u64, slot: u32, body: u64) -> Result<[u8; HOOK_STUB], OutOfReach> {
    use a64::*;

    if at % 8 != 0 || at.checked_add(crate::wide(HOOK_STUB)).is_none() {
        return Err(OutOfReach { what: "an aligned hook stub extent", from: at, to: entry });
    }
    let branch = blaze_code::a64::b(at + 4, entry)?;
    let code: [u32; 2] = [adr_here(16), branch];
    let mut bytes = [0u8; HOOK_STUB];
    emit(&code, &mut bytes);
    bytes[TAGGED_TAG..TAGGED_BODY].copy_from_slice(&u64::from(slot).to_le_bytes());
    bytes[TAGGED_BODY..].copy_from_slice(&body.to_le_bytes());
    Ok(bytes)
}

/// A span stub carrying its slot id to [`span_entry`], via a veneer on AArch64 if needed.
#[cfg(all(unix, any(target_arch = "aarch64", target_arch = "x86_64")))]
pub fn span_stub(at: u64, entry: u64, slot: u32, body: u64) -> Result<[u8; SPAN_STUB], OutOfReach> {
    hook_stub_slot(at, entry, slot, body)
}

/// A Rust global-allocator stub carrying its [`blaze_launch::telemetry::AllocHookKind`] to
/// [`alloc_entry`]. Wraps `__rust_alloc`, `__rust_dealloc`, `__rust_realloc`, or `__rust_alloc_zeroed`
/// (and their `__rdl_*` defaults) so every Rust allocator — `System`, `jemalloc`, `mimalloc`, or
/// custom `#[global_allocator]` — emits live telemetry with zero code changes.
#[cfg(all(unix, any(target_arch = "aarch64", target_arch = "x86_64")))]
pub fn alloc_stub(
    at: u64,
    entry: u64,
    kind: blaze_launch::telemetry::AllocHookKind,
    body: u64,
) -> Result<[u8; ALLOC_STUB], OutOfReach> {
    use blaze_launch::telemetry::AllocHookKind;
    let tag = match kind {
        AllocHookKind::Alloc => 1,
        AllocHookKind::Dealloc => 2,
        AllocHookKind::Realloc => 3,
        AllocHookKind::AllocZeroed => 4,
    };
    hook_stub_slot(at, entry, tag, body)
}

/// Naked AArch64 entry for [`alloc_stub`]: preserves the allocator's 2..4 scalar arguments in
/// `x0..x3`, establishes a standard frame record `(x29, x30)` so frame-pointer stack walks attribute
/// directly to the caller, passes the stub address (`x16`) in `x4`, and returns `x0` unchanged.
///
/// # Safety
///
/// Reached only by a branch from [`alloc_stub`] (directly or via [`veneer`]) with `x16 = stub`.
#[cfg(all(unix, target_arch = "aarch64"))]
// SAFETY: A prologue could overwrite the incoming stub address in x16.
#[unsafe(naked)]
// SAFETY: The aligned live stub selects a matching allocator ABI and receives its valid arguments.
pub unsafe extern "C" fn alloc_entry() {
    // SAFETY: A 16-byte frame preserves FP/LR while x4 carries the stub and x0 returns the result.
    core::arch::naked_asm!(
        "stp x29, x30, [sp, #-16]!",
        "mov x29, sp",
        "mov x4, x16",
        "bl {dispatch}",
        "ldp x29, x30, [sp], #16",
        "ret",
        dispatch = sym alloc_dispatch,
    );
}

#[cfg(all(unix, any(target_arch = "aarch64", target_arch = "x86_64")))]
// SAFETY: only alloc_entry supplies this live aligned stub, its matching body and
// the arguments required by its tag. Shorter calls leave trailing registers undefined.
unsafe extern "C" fn alloc_dispatch(
    // The first register carries either a size or a live allocation pointer.
    a0: *mut u8,
    a1: usize,
    a2: core::mem::MaybeUninit<usize>,
    a3: core::mem::MaybeUninit<usize>,
    stub: *const u8,
) -> *mut u8 {
    use blaze_launch::telemetry::{AllocHookKind, AllocOp, Event};
    // SAFETY: the live allocator stub contains an immutable, aligned kind word.
    let kind_raw = unsafe { stub.add(TAGGED_TAG).cast::<u64>().read() };
    // SAFETY: the stub's aligned body word is updated atomically by the control thread.
    let body = unsafe { crate::table::load_run_word(stub.expose_provenance() + TAGGED_BODY) };
    let Some(kind) = u8::try_from(kind_raw).ok().and_then(AllocHookKind::from_raw) else {
        abort_process();
    };
    if body == 0 {
        abort_process();
    }

    // Shared re-entrancy guard: if `body` is `std::alloc::System` calling `ObservedBind::malloc`,
    // `traced_malloc` sees `try_enter_alloc_hook() == None` and skips double-counting!
    let guard = crate::telemetry::try_enter_alloc_hook();

    match kind {
        AllocHookKind::Alloc | AllocHookKind::AllocZeroed => {
            // SAFETY: `__rust_alloc(size, align) -> *mut u8` / `__rust_alloc_zeroed(size, align)`.
            let f: unsafe extern "C" fn(usize, usize) -> *mut u8 = unsafe { core::mem::transmute(body) };
            // SAFETY: the trampoline forwarded the caller's original size and alignment.
            let ptr = unsafe { f(a0.addr(), a1) };
            if guard.is_some() && crate::telemetry::should_sample_alloc(a0.addr()) {
                let frames = crate::telemetry::capture_caller_frames(2);
                crate::telemetry::emit_lossy(Event::alloc(
                    crate::telemetry::current_thread_id(),
                    kind.alloc_op(),
                    crate::telemetry::now_ns(),
                    crate::wide(ptr.addr()),
                    crate::wide(a0.addr()),
                    frames,
                ));
            }
            ptr
        }
        AllocHookKind::Dealloc => {
            // SAFETY: `__rust_dealloc(ptr, size, align)`.
            let f: unsafe extern "C" fn(*mut u8, usize, usize) = unsafe { core::mem::transmute(body) };
            // SAFETY: the trampoline forwarded the original allocation and its layout.
            unsafe { f(a0, a1, a2.assume_init()) };
            if guard.is_some() && crate::telemetry::alloc_sample_bytes() == 0 && !a0.is_null() {
                let frames = crate::telemetry::capture_caller_frames(2);
                crate::telemetry::emit_lossy(Event::alloc(
                    crate::telemetry::current_thread_id(),
                    AllocOp::RustDealloc,
                    crate::telemetry::now_ns(),
                    crate::wide(a0.addr()),
                    crate::wide(a1),
                    frames,
                ));
            }
            core::ptr::null_mut()
        }
        AllocHookKind::Realloc => {
            // SAFETY: `__rust_realloc(ptr, old_size, align, new_size) -> *mut u8`.
            let f: unsafe extern "C" fn(*mut u8, usize, usize, usize) -> *mut u8 =
                unsafe { core::mem::transmute(body) };
            // SAFETY: the trampoline forwarded the original allocation, layout and new size.
            let (align, new_size) = unsafe { (a2.assume_init(), a3.assume_init()) };
            // SAFETY: the realloc tag selects this ABI and all four arguments are live.
            let ptr = unsafe { f(a0, a1, align, new_size) };
            if guard.is_some() && crate::telemetry::should_sample_alloc(new_size) {
                let frames = crate::telemetry::capture_caller_frames(2);
                crate::telemetry::emit_lossy(Event::alloc(
                    crate::telemetry::current_thread_id(),
                    AllocOp::RustRealloc,
                    crate::telemetry::now_ns(),
                    crate::wide(ptr.addr()),
                    crate::wide(new_size),
                    frames,
                ));
            }
            ptr
        }
    }
}

/// A veneer: `ldr x17, .+8; br x17; .quad target`, for a branch whose target is beyond
/// ±128 MiB. It writes x17 alone, so x16 (a hook stub's own address) passes through it.
/// The island of veneers per code-area span that the linker places is built on this.
#[cfg(all(unix, target_arch = "aarch64"))]
pub fn veneer(target: u64) -> [u8; VENEER] {
    use a64::*;
    let mut bytes = [0u8; VENEER];
    emit(&[ldr_lit(17, 8), br(17)], &mut bytes);
    bytes[8..16].copy_from_slice(&target.to_le_bytes());
    bytes
}

/// Where a hook stub's branch arrives: x16 is the stub's own address. Saves x0 to x15, x18
/// and v0 to v7 (whole q registers), calls [`hook_resolve`] with the stub address and the
/// caller's return address, restores them, then jumps to the body read from the stub's body
/// word (x16 + 16). The frame is 288 bytes, so sp stays 16-aligned for the call; x29 and x30
/// are saved and restored by the frame record. x9 to x15 are dead at a callee's entry by
/// AAPCS64 and x18 is the platform register: they are kept anyway, so a body sees every
/// register but x16 and x17 as its caller left it.
///
/// # Safety
///
/// Reached only by a branch from a hook stub ([`hook_stub`]), directly or through a
/// [`veneer`]: x16 is the stub's address and x30 the caller's return address. It does not
/// follow the C convention on entry or exit.
#[cfg(all(unix, target_arch = "aarch64"))]
// SAFETY: The stub address must survive in x16 until saved.
#[unsafe(naked)]
// SAFETY: The caller enters via a live aligned hook stub targeting a compatible body.
pub unsafe extern "C" fn hook_entry() {
    // SAFETY: The aligned 288-byte frame holds all saved registers and is removed before the tail branch.
    core::arch::naked_asm!(
        "stp x29, x30, [sp, #-288]!",
        "mov x29, sp",
        "stp x0, x1, [sp, #16]",
        "stp x2, x3, [sp, #32]",
        "stp x4, x5, [sp, #48]",
        "stp x6, x7, [sp, #64]",
        "stp x8, x9, [sp, #80]",
        "stp x10, x11, [sp, #96]",
        "stp x12, x13, [sp, #112]",
        "stp x14, x15, [sp, #128]",
        // x16 (the stub) is not kept across a call, so it goes on the stack beside x18.
        "stp x16, x18, [sp, #144]",
        "stp q0, q1, [sp, #160]",
        "stp q2, q3, [sp, #192]",
        "stp q4, q5, [sp, #224]",
        "stp q6, q7, [sp, #256]",
        "mov x0, x16", // the stub address: hook_resolve derives the slot from it
        "mov x1, x30", // the caller's return address
        "bl {resolve}",
        "ldp q6, q7, [sp, #256]",
        "ldp q4, q5, [sp, #224]",
        "ldp q2, q3, [sp, #192]",
        "ldp q0, q1, [sp, #160]",
        "ldp x16, x18, [sp, #144]",
        "ldp x14, x15, [sp, #128]",
        "ldp x12, x13, [sp, #112]",
        "ldp x10, x11, [sp, #96]",
        "ldp x8, x9, [sp, #80]",
        "ldp x6, x7, [sp, #64]",
        "ldp x4, x5, [sp, #48]",
        "ldp x2, x3, [sp, #32]",
        "ldp x0, x1, [sp, #16]",
        "ldp x29, x30, [sp], #288",
        // Jump to the body read from the stub's body word (offset 16).
        "add x16, x16, #16",
        "ldar x16, [x16]",
        "br x16",
        resolve = sym hook_resolve,
    )
}

/// How many times [`hook_resolve`] ran, for the tests.
#[cfg(all(test, unix, any(target_arch = "aarch64", target_arch = "x86_64")))]
static HOOKED: core::sync::atomic::AtomicU32 = core::sync::atomic::AtomicU32::new(0);

/// What a hook stub calls: `stub` is the stub's address, `retaddr` the caller's return address.
/// Reads the embedded slot id and pushes a [`crate::telemetry::EventKind::HookHit`]
/// into the active shared-memory telemetry ring. Stores no slot word.
#[cfg(all(unix, any(target_arch = "aarch64", target_arch = "x86_64")))]
// SAFETY: only the entry assembly passes a live 8-aligned stub with an immutable tag.
unsafe extern "C" fn hook_resolve(stub: *const u8, retaddr: usize) {
    // SAFETY: the live hook stub contains an immutable, aligned slot id at TAGGED_TAG.
    let slot = u32::from_le(unsafe { stub.add(TAGGED_TAG).cast::<u32>().read() });
    let tid = crate::telemetry::current_thread_id();
    let ts = crate::telemetry::now_ns();
    crate::telemetry::emit_lossy(crate::telemetry::Event::hook_hit(
        tid,
        blaze_launch::Slot(slot),
        ts,
        crate::wide(retaddr),
    ));
    #[cfg(test)]
    HOOKED.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
}

/// Entry trampoline for [`span_stub`]: saves all argument registers (`x0..x18`, `q0..q7`, `x29`,
/// `x30`), calls [`span_enter`] with `(stub, real_lr, caller_sp)`. If [`span_enter`] returns a
/// non-zero exit trampoline address ([`span_exit`]), replaces the saved `x30` slot before
/// restoring `sp` to the exact `caller_sp` (keeping stack-passed arguments untouched) and
/// tail-branching to `[x16 + 16]` (the slot's body word).
///
/// # Safety
///
/// Reached only from a [`span_stub`] (`x16 = stub`, `x30 = caller's return address`).
#[cfg(all(unix, target_arch = "aarch64"))]
// SAFETY: The incoming x16 and x30 must survive until saved.
#[unsafe(naked)]
// SAFETY: A live aligned span stub supplies the body and an authentic caller LR.
pub unsafe extern "C" fn span_entry() {
    // SAFETY: Preserve argument registers in the aligned frame and substitute LR only after a shadow push.
    core::arch::naked_asm!(
        "stp x29, x30, [sp, #-288]!",
        "mov x29, sp",
        "stp x0, x1, [sp, #16]",
        "stp x2, x3, [sp, #32]",
        "stp x4, x5, [sp, #48]",
        "stp x6, x7, [sp, #64]",
        "stp x8, x9, [sp, #80]",
        "stp x10, x11, [sp, #96]",
        "stp x12, x13, [sp, #112]",
        "stp x14, x15, [sp, #128]",
        "stp x16, x18, [sp, #144]",
        "stp q0, q1, [sp, #160]",
        "stp q2, q3, [sp, #192]",
        "stp q4, q5, [sp, #224]",
        "stp q6, q7, [sp, #256]",
        "mov x0, x16",
        "mov x1, x30",
        "add x2, sp, #288",
        "bl {enter}",
        "cbz x0, 2f",
        "str x0, [sp, #8]",
        "2:",
        "ldp q6, q7, [sp, #256]",
        "ldp q4, q5, [sp, #224]",
        "ldp q2, q3, [sp, #192]",
        "ldp q0, q1, [sp, #160]",
        "ldp x16, x18, [sp, #144]",
        "ldp x14, x15, [sp, #128]",
        "ldp x12, x13, [sp, #112]",
        "ldp x10, x11, [sp, #96]",
        "ldp x8, x9, [sp, #80]",
        "ldp x6, x7, [sp, #64]",
        "ldp x4, x5, [sp, #48]",
        "ldp x2, x3, [sp, #32]",
        "ldp x0, x1, [sp, #16]",
        "ldp x29, x30, [sp], #288",
        "add x16, x16, #16",
        "ldar x16, [x16]",
        "br x16",
        enter = sym span_enter,
    )
}

/// Exit trampoline reached when a [`span_stub`]-hooked callee executes `ret`. Preserves every
/// AAPCS64 / Rust return register (`x0..x8`, `q0..q7`, `x18`, `x29`), pops the thread's
/// [`blaze_launch::telemetry::ShadowStack`] via [`span_leave`], emits `SpanExit`, and returns
/// to `real_lr`.
///
/// # Safety
///
/// Reached only via a callee returning after [`span_entry`] installed `x30 = span_exit`.
#[cfg(all(unix, target_arch = "aarch64"))]
// SAFETY: No prologue may clobber the body's return registers.
#[unsafe(naked)]
// SAFETY: Only an installed span return with a live shadow entry can reach this trampoline.
pub unsafe extern "C" fn span_exit() {
    // SAFETY: The aligned 240-byte frame preserves results across leave and restores its returned LR.
    core::arch::naked_asm!(
        "stp x29, x30, [sp, #-240]!",
        "mov x29, sp",
        "stp x0, x1, [sp, #16]",
        "stp x2, x3, [sp, #32]",
        "stp x4, x5, [sp, #48]",
        "stp x6, x7, [sp, #64]",
        "stp x8, x18, [sp, #80]",
        "stp q0, q1, [sp, #96]",
        "stp q2, q3, [sp, #128]",
        "stp q4, q5, [sp, #160]",
        "stp q6, q7, [sp, #192]",
        "add x0, sp, #240",
        "bl {leave}",
        "str x0, [sp, #8]",
        "ldp q6, q7, [sp, #192]",
        "ldp q4, q5, [sp, #160]",
        "ldp q2, q3, [sp, #128]",
        "ldp q0, q1, [sp, #96]",
        "ldp x8, x18, [sp, #80]",
        "ldp x6, x7, [sp, #64]",
        "ldp x4, x5, [sp, #48]",
        "ldp x2, x3, [sp, #32]",
        "ldp x0, x1, [sp, #16]",
        "ldp x29, x30, [sp], #240",
        "ret",
        leave = sym span_leave,
    )
}

#[cfg(unix)]
const SPAN_EXIT: unsafe extern "C" fn() = span_exit;

/// The thread's shadow stack of spans: the language's thread-local (no destructor: a
/// `ShadowStack` is plain words, so it is reachable to the thread's last instruction, as the
/// `std::thread_local!` with a const initializer it replaces was).
#[cfg(all(unix, any(target_arch = "aarch64", target_arch = "x86_64")))]
#[thread_local]
static SHADOW: core::cell::RefCell<blaze_launch::telemetry::ShadowStack> =
    core::cell::RefCell::new(blaze_launch::telemetry::ShadowStack::new());

#[cfg(all(unix, any(target_arch = "aarch64", target_arch = "x86_64")))]
// SAFETY: only the entry assembly passes a live 8-aligned stub with an immutable tag.
unsafe extern "C" fn span_enter(stub: *const u8, real_lr: usize, caller_sp: usize) -> usize {
    // SAFETY: the live span stub contains an immutable, aligned slot id at TAGGED_TAG.
    let slot = blaze_launch::Slot(u32::from_le(unsafe { stub.add(TAGGED_TAG).cast::<u32>().read() }));
    let tid = crate::telemetry::current_thread_id();
    let ts = crate::telemetry::now_ns();
    let outcome = {
        // A reentrant call during shadow maintenance must keep its original return slot.
        let Ok(mut stack) = SHADOW.try_borrow_mut() else {
            return 0;
        };
        stack.enter(slot, crate::wide(real_lr), crate::wide(caller_sp), ts, |unwound| {
            crate::telemetry::record_unwound_span();
            crate::telemetry::emit_lossy(crate::telemetry::Event::span_unwound(
                tid,
                unwound.slot,
                ts,
                unwound.duration_ns,
                unwound.span,
                unwound.parent,
            ));
        })
    };
    match outcome {
        blaze_launch::telemetry::EnterOutcome::Hooked { span, parent } => {
            crate::telemetry::emit_lossy(crate::telemetry::Event::span_enter(
                tid,
                slot,
                ts,
                crate::wide(real_lr),
                span,
                parent,
            ));
            // SAFETY: SPAN_EXIT is a thin C function pointer.
            usize::from_ne_bytes(unsafe { crate::fn_address(SPAN_EXIT) }.to_ne_bytes())
        }
        blaze_launch::telemetry::EnterOutcome::Overflow => {
            crate::telemetry::record_shadow_overflow();
            0
        }
    }
}

#[cfg(all(unix, any(target_arch = "aarch64", target_arch = "x86_64")))]
extern "C" fn span_leave(current_sp: usize) -> usize {
    let tid = crate::telemetry::current_thread_id();
    let ts = crate::telemetry::now_ns();
    let left = {
        let Ok(mut stack) = SHADOW.try_borrow_mut() else { abort_process() };
        stack.leave(crate::wide(current_sp), ts, |unwound| {
            crate::telemetry::record_unwound_span();
            crate::telemetry::emit_lossy(crate::telemetry::Event::span_unwound(
                tid,
                unwound.slot,
                ts,
                unwound.duration_ns,
                unwound.span,
                unwound.parent,
            ));
        })
    };
    match left {
        Ok(span) => {
            crate::telemetry::emit_lossy(crate::telemetry::Event::span_exit(
                tid,
                span.slot,
                ts,
                span.duration_ns,
                span.span,
                span.parent,
            ));
            usize::from_ne_bytes(span.real_lr.to_ne_bytes())
        }
        // Should never happen: `span_exit` is only installed when `span_enter` pushed.
        Err(blaze_launch::telemetry::ShadowError::Empty { .. }) => abort_process(),
    }
}

/// Ends this launcher process with `SIGABRT` / Windows abort from one shared site.
#[cfg_attr(windows, expect(dead_code, reason = "shared abort site used by Unix 2-process run_mode and unwind hooks"))]
pub(crate) fn abort_process() -> ! {
    #[cfg(unix)]
    {
        blaze_sys::posix::signal::abort()
    }
    #[cfg(target_os = "windows")]
    {
        blaze_sys::windows::threading::abort()
    }
}

/// Puts back the real return address of every span the thread is inside (x86-64), emitting
/// [`crate::telemetry::EventKind::SpanUnwound`] for each. On x86-64 the slot [`span_entry`]
/// replaced is exactly the shadow entry's `caller_sp - 8` (the word the body's `ret` pops), so
/// no frame-pointer walk is needed: each slot still naming [`span_exit`] gets its `real_lr`.
/// Called right before `_Unwind_RaiseException` so libunwind walks real return addresses.
#[cfg(all(unix, target_arch = "x86_64"))]
/// # Safety
///
/// Every span must still own its original return slot.
// SAFETY: each active shadow entry must still own its original live return slot.
pub unsafe fn restore_unwind_frames() -> usize {
    let Ok(mut stack) = SHADOW.try_borrow_mut() else {
        abort_process();
    };
    if stack.depth() == 0 {
        return 0;
    }
    // Never hand the unwinder synthetic return addresses if bounds cannot be verified.
    let Ok((low, high)) = crate::sys::stack() else {
        abort_process();
    };
    // SAFETY: SPAN_EXIT is a thin C function pointer.
    let exit_addr = unsafe { crate::fn_address(SPAN_EXIT) };
    let tid = crate::telemetry::current_thread_id();
    let ts = crate::telemetry::now_ns();
    let mut restored = 0usize;
    let mut tail_slot = None;
    stack.unwind_all(ts, |u| {
        crate::telemetry::record_unwound_span();
        crate::telemetry::emit_lossy(crate::telemetry::Event::span_unwound(
            tid,
            u.slot,
            ts,
            u.duration_ns,
            u.span,
            u.parent,
        ));
        // Tail calls share a return slot. Require the chain to end at an authentic
        // address for that same slot before proceeding to a different frame.
        if tail_slot.is_some_and(|sp| sp != u.caller_sp) {
            abort_process();
        }
        if u.real_lr == exit_addr {
            tail_slot = Some(u.caller_sp);
            return;
        }
        tail_slot = None;
        let Ok(sp) = usize::try_from(u.caller_sp) else { abort_process() };
        let Some(at) = sp.checked_sub(8) else { abort_process() };
        if at % 8 != 0 || at < low || sp > high || u.real_lr == 0 {
            abort_process();
        }
        let slot_ptr = core::ptr::with_exposed_provenance_mut::<u64>(at);
        // SAFETY: `at` is an 8-aligned word inside this thread's own live stack: the return
        // slot `span_entry` wrote, below a frame still live as unwinding has not begun.
        if unsafe { slot_ptr.read() } != exit_addr {
            // A non-local exit may have reused this slot. Never overwrite it or
            // continue unwinding with an unverified shadow stack.
            abort_process();
        }
        // SAFETY: this thread owns the checked live return slot, still naming span_exit.
        unsafe { slot_ptr.write(u.real_lr) };
        restored += 1;
    });
    if tail_slot.is_some() {
        abort_process();
    }
    restored
}

/// Restores every `[fp + 8] == span_exit` saved return address on the current thread's AArch64
/// frame-pointer chain back to its authentic `real_lr` from the thread's shadow stack and
/// emits [`crate::telemetry::EventKind::SpanUnwound`] events. Called right before
/// `_Unwind_RaiseException` so libunwind walks authentic return addresses with zero custom
/// unwinder hacks.
#[cfg(all(unix, target_arch = "aarch64"))]
/// # Safety
///
/// All spanned bodies must retain live frame records with unsigned LRs.
// SAFETY: live spans must have an intact AAPCS64 frame chain with unsigned saved
// return addresses and no stack switch or non-local exit since span entry.
pub unsafe fn restore_unwind_frames() -> usize {
    let Ok(mut stack) = SHADOW.try_borrow_mut() else { abort_process() };
    if stack.depth() == 0 {
        return 0;
    }
    let Ok((low, high)) = crate::sys::stack() else { abort_process() };
    // SAFETY: SPAN_EXIT is a thin C function pointer.
    let exit_addr = unsafe { crate::fn_address(SPAN_EXIT) };
    let tid = crate::telemetry::current_thread_id();
    let ts = crate::telemetry::now_ns();
    let mut fp: usize;
    // SAFETY: read this thread's frame pointer without changing registers or memory.
    unsafe { core::arch::asm!("mov {}, x29", out(reg) fp, options(nomem, nostack)) };
    let mut restored = 0usize;
    let mut tail_sp = None;
    stack.unwind_all(ts, |u| {
        crate::telemetry::record_unwound_span();
        crate::telemetry::emit_lossy(crate::telemetry::Event::span_unwound(
            tid,
            u.slot,
            ts,
            u.duration_ns,
            u.span,
            u.parent,
        ));
        // Tail calls share a single physical frame. Only their outermost caller
        // contributes a real return address, at the same original stack pointer.
        if tail_sp.is_some_and(|sp| sp != u.caller_sp) {
            abort_process();
        }
        if u.real_lr == exit_addr {
            tail_sp = Some(u.caller_sp);
            return;
        }
        tail_sp = None;
        let Ok(sp) = usize::try_from(u.caller_sp) else { abort_process() };
        if sp > high || sp % 16 != 0 || u.real_lr == 0 {
            abort_process();
        }
        // Advance strictly through nonoverlapping records, stopping before the
        // caller's stack. Never give libunwind a partially repaired chain.
        loop {
            let Some(end) = fp.checked_add(16) else { abort_process() };
            if fp == 0 || fp % 8 != 0 || fp < low || end > sp {
                abort_process();
            }
            // SAFETY: the caller guarantees a live frame chain. Both aligned words
            // of this record lie in the current stack below the saved caller sp.
            let prev_fp = unsafe { core::ptr::with_exposed_provenance::<usize>(fp).read() };
            let saved_lr_ptr = core::ptr::with_exposed_provenance_mut::<u64>(fp + 8);
            // SAFETY: the second initialized frame word is the saved LR.
            let saved_lr = unsafe { saved_lr_ptr.read() };
            if prev_fp != 0 && prev_fp < end {
                abort_process();
            }
            fp = prev_fp;
            if saved_lr == exit_addr {
                // SAFETY: this thread exclusively owns the matched return slot.
                // The unwinder has not yet started and the shadow LR is authentic.
                unsafe { saved_lr_ptr.write(u.real_lr) };
                restored += 1;
                break;
            }
        }
    });
    if tail_sp.is_some() {
        abort_process();
    }
    restored
}

/// Launcher-owned wrapper for `_Unwind_RaiseException` bound by `run_mode/bind.rs`
/// (`LauncherOwn`). Restores any active `span_exit` frames on this thread before delegating to
/// the real system unwinder, so panics and `catch_unwind` work seamlessly through `span_stub`.
///
/// # Safety
///
/// Called with the standard Itanium ABI `_Unwind_Exception` pointer.
/// Active spans must still own their return slots. AArch64 requires an intact
/// frame-pointer chain through the spanned bodies and unsigned saved LRs.
#[cfg(all(unix, any(target_arch = "aarch64", target_arch = "x86_64")))]
// SAFETY: the binding supplies a live Itanium exception object. Unwinding may cross this frame.
pub unsafe extern "C-unwind" fn unwind_raise_exception(exception: *mut core::ffi::c_void) -> core::ffi::c_int {
    // SAFETY: the binding invokes us before unwinding with all span frames intact.
    let _ = unsafe { restore_unwind_frames() };
    // SAFETY: `RTLD_DEFAULT` searches loaded images for the system's `_Unwind_RaiseException`.
    let raw = unsafe {
        blaze_sys::posix::thread::dlsym(
            blaze_sys::posix::thread::RTLD_DEFAULT,
            c"_Unwind_RaiseException".as_ptr(),
        )
    };
    if raw.is_null() {
        abort_process();
    }
    // SAFETY: `raw` is the system's `_Unwind_RaiseException`.
    let real: unsafe extern "C-unwind" fn(*mut core::ffi::c_void) -> core::ffi::c_int =
        unsafe { core::mem::transmute(raw) };
    // SAFETY: the caller supplied the original exception pointer for this ABI.
    unsafe { real(exception) }
}

/// Sandboxed test OS-call read observer and `extern "C"` interception wrappers
/// (`open`, `openat`, `stat`, `lstat`, `fstatat`, `opendir`, `readdir`, `closedir`,
/// `getenv`, `clock_gettime`).
///
/// Every path is canonicalized against `(cwd, checkout_root, temp_dir)` via
/// [`blaze_run::oscall::resolve_path`] and classified by [`blaze_run::oscall::classify_checkout_op`]
/// so **no host absolute path ever leaks into a [`blaze_run::postings::ReadName`]**.
/// `CLOCK_MONOTONIC` / CPU clocks are `Rule::Own`; `CLOCK_REALTIME` marks `NotKept::Clock`.
#[cfg(unix)]
pub mod test_reads {
    use core::ffi::{CStr, c_char, c_int, c_uint};

    use blaze_core::lock::Lock;
    use blaze_own::cap::{BTreeSet, String, Vec};
    use blaze_own::{Alloc, AllocFailure, DropWith, Erased, Inline, LinearGuard};
    use blaze_run::oscall::{
        Access, Allowed, CheckoutClass, Clock, MAX_READS_PER_TEST, Op, ReadKind, Where,
        classify_checkout_op, first_reason, resolve_path,
    };
    use blaze_run::plan::NotKept;
    use blaze_run::result::Refusal;
    use blaze_sys::posix::{io, proc, signal, types::clockid_t};
    use blaze_sys::{Errno, Timespec};

    use crate::{PROCESS_ALLOC, libc_interpose};

    type KeptGuard<T> = LinearGuard<T, fn(T)>;

    fn keep<T: for<'a> DropWith<Alloc<'a>>>(#[blaze::consumes] value: T) -> KeptGuard<T> {
        fn release<T: for<'a> DropWith<Alloc<'a>>>(#[blaze::consumes] value: T) {
            value.drop_with(PROCESS_ALLOC.handle());
        }
        let cleanup: fn(T) = release::<T>;
        LinearGuard::new(value, cleanup)
    }

    /// One checkout-relative or logical outside read recorded during a test run.
    pub struct RecordedRead {
        pub kind: ReadKind,
        name: KeptGuard<String>,
    }

    impl RecordedRead {
        pub fn name(&self) -> &str {
            self.name.as_str()
        }
    }

    /// Summary drained at the end of a sandboxed test run.
    pub struct TestReadReport {
        reads: KeptGuard<Vec<RecordedRead>>,
        pub keep: Result<(), NotKept>,
        refused: Option<(Refusal, KeptGuard<String>)>,
        pub allocation_failure: Option<AllocFailure>,
    }

    impl TestReadReport {
        pub fn reads(&self) -> &[RecordedRead] {
            self.reads.as_slice()
        }

        pub fn refused(&self) -> Option<(Refusal, &str)> {
            self.refused.as_ref().map(|(kind, path)| (*kind, path.as_str()))
        }
    }

    struct TestRecorder {
        checkout_root: KeptGuard<String>,
        temp_dir: KeptGuard<String>,
        bins: KeptGuard<Vec<(KeptGuard<String>, KeptGuard<String>)>>,
        reads: KeptGuard<Vec<RecordedRead>>,
        keep: Result<(), NotKept>,
        refused: Option<(Refusal, KeptGuard<String>)>,
        allocation_failure: Option<AllocFailure>,
        open_dirs: KeptGuard<BTreeSet<usize>>,
    }

    impl TestRecorder {
        fn mark_not_kept(&mut self, why: NotKept) {
            self.keep = match self.keep {
                Ok(()) => Err(why),
                Err(prev) => Err(first_reason(prev, why)),
            };
        }

        fn unresolved(&mut self, op: Op<'_>, why: NotKept) -> Allowed {
            self.mark_not_kept(why);
            if matches!(op, Op::Open { access: Access::Write, .. }) {
                // A write needs positive evidence that its destination is private.
                return self.record_op(op);
            }
            Allowed::Go
        }

        fn record_op(&mut self, op: Op<'_>) -> Allowed {
            let recorded = with alloc = PROCESS_ALLOC.handle() { self.try_record_op(op) };
            match recorded {
                Ok(allowed) => allowed,
                Err(error) => {
                    self.record_failure(error);
                    Allowed::Stop
                }
            }
        }

        fn record_failure(&mut self, error: AllocFailure) {
            self.mark_not_kept(NotKept::Untraced);
            if self.allocation_failure.is_none() {
                self.allocation_failure = Some(error);
            }
        }

        fn try_record_op(&mut self, op: Op<'_>) -> Result<Allowed, AllocFailure> using alloc: Alloc<'_> {
            // Release the temporary table of borrows before mutating recorder state.
            let class = {
                let mut refs = keep(Vec::new());
                refs.try_extend_from_iter(self.bins.iter().map(|(stub, name)| (stub.as_str(), name.as_str())))?;
                classify_checkout_op(&op, refs.as_slice())
            };
            Ok(match class {
                CheckoutClass::Ask(spec) => {
                    let already = self
                        .reads
                        .iter()
                        .any(|r| r.kind == spec.kind && r.name.as_str() == spec.name);
                    if !already {
                        if self.reads.len() >= MAX_READS_PER_TEST {
                            self.mark_not_kept(NotKept::Untraced);
                        } else {
                            self.reads.try_push(RecordedRead {
                                kind: spec.kind,
                                name: keep(String::try_from_str(spec.name)?),
                            }).map_err(|failure| failure.why)?;
                        }
                    }
                    Allowed::Go
                }
                CheckoutClass::Own => Allowed::Go,
                CheckoutClass::NotKept(why) => {
                    self.mark_not_kept(why);
                    Allowed::Go
                }
                CheckoutClass::Refused { refusal, what } => {
                    if self.refused.is_none() {
                        self.refused = Some((refusal, keep(String::try_from_str(what)?)));
                    }
                    Allowed::Stop
                }
            })
        }
    }

    static RECORDER: Lock<Option<TestRecorder>> = Lock::new("observe::test_reads", None);

    // Suppress only recursive calls from this thread. A full process-wide table
    // used to let unrelated threads skip both dependency tracking and refusals.
    #[thread_local]
    static IN_OBSERVER: core::cell::Cell<bool> = core::cell::Cell::new(false);

    struct ReentryGuard(core::marker::PhantomData<*mut ()>);

    impl ReentryGuard {
        fn try_enter() -> Option<ReentryGuard> {
            if IN_OBSERVER.replace(true) { None } else { Some(ReentryGuard(core::marker::PhantomData)) }
        }
    }

    impl Drop for ReentryGuard {
        fn drop(&mut self) {
            IN_OBSERVER.set(false);
        }
    }

    #[test]
    fn observation_suppresses_only_same_thread_recursion() {
        let outer = ReentryGuard::try_enter().expect("first entry");
        assert!(ReentryGuard::try_enter().is_none());
        std::thread::scope(|scope| {
            scope.spawn(|| assert!(ReentryGuard::try_enter().is_some()));
        });
        drop(outer);
        assert!(ReentryGuard::try_enter().is_some());
    }

    fn set_errno(val: c_int) {
        #[cfg(target_os = "macos")]
        {
            let ptr = signal::errno_ptr();
            // SAFETY: `errno_ptr()` returns a valid thread-local pointer to `errno`.
            unsafe {
                *ptr = val;
            }
        }
        #[cfg(target_os = "linux")]
        // SAFETY: `__errno_location()` returns a valid thread-local pointer to `errno`.
        unsafe {
            *signal::__errno_location() = val;
        }
    }

    /// Installs the per-process sandboxed test read recorder for the current test run.
    pub fn install_test_recorder(checkout_root: &str, temp_dir: &str, bins: &[(&str, &str)]) -> Result<(), AllocFailure> {
        let rec = with alloc = PROCESS_ALLOC.handle() {
            let mut owned_bins = keep(Vec::try_with_capacity(bins.len())?);
            for &(stub, name) in bins {
                let pair = (keep(String::try_from_str(stub)?), keep(String::try_from_str(name)?));
                owned_bins.try_push(pair).map_err(|failure| failure.why)?;
            }
            TestRecorder {
                checkout_root: keep(String::try_from_str(checkout_root)?),
                temp_dir: keep(String::try_from_str(temp_dir)?),
                bins: owned_bins,
                reads: keep(Vec::new()),
                allocation_failure: None,
                keep: Ok(()),
                refused: None,
                open_dirs: keep(BTreeSet::new()),
            }
        };
        *RECORDER.lock() = Some(rec);
        Ok(())
    }

    /// Uninstalls the active test read recorder and returns its sorted, deduplicated report.
    pub fn finish_test_recorder() -> Option<TestReadReport> {
        let mut rec = RECORDER.lock().take()?;
        // record_op rejects duplicates before insertion.
        rec.reads.as_mut_slice().sort_unstable_by(|a, b| {
            (a.kind, a.name()).cmp(&(b.kind, b.name()))
        });
        Some(TestReadReport {
            reads: rec.reads,
            keep: rec.keep,
            refused: rec.refused,
            allocation_failure: rec.allocation_failure,
        })
    }

    fn current_cwd(buf: &mut [u8; 4096]) -> Option<&str> {
        // SAFETY: `buf` is a live writable stack buffer of 4096 bytes for `getcwd`.
        let ptr = unsafe { libc_interpose::getcwd(buf.as_mut_ptr().cast::<c_char>(), buf.len()) };
        if ptr.is_null() {
            return None;
        }
        let Ok(cstr) = CStr::from_bytes_until_nul(buf) else { return None };
        cstr.to_str().ok()
    }

    fn dirfd_path(dirfd: c_int, buf: &mut [u8; 4096]) -> Option<&str> {
        if dirfd == io::CWD.raw() {
            return current_cwd(buf);
        }
        #[cfg(target_os = "macos")]
        {
            let limit = usize::try_from(proc::PATH_MAX).ok()?;
            let path_buf = buf.get_mut(..limit)?.try_into().ok()?;
            let len = io::fcntl_getpath(blaze_sys::Fd::new(dirfd), path_buf).ok()?;
            core::str::from_utf8(buf.get(..len)?).ok()
        }
        #[cfg(target_os = "linux")]
        {
            if dirfd < 0 {
                return None;
            }
            let mut proc_path = [0u8; 64];
            let prefix = b"/proc/self/fd/";
            let mut n_written = prefix.len();
            proc_path.get_mut(..n_written)?.copy_from_slice(prefix);
            let mut digits = [0u8; 16];
            let mut d_len = 0usize;
            let mut v = u32::try_from(dirfd).ok()?;
            if v == 0 {
                *digits.get_mut(0)? = b'0';
                d_len = 1;
            } else {
                while v > 0 {
                    let rem = u8::try_from(v % 10).ok()?;
                    *digits.get_mut(d_len)? = b'0' + rem;
                    d_len += 1;
                    v /= 10;
                }
            }
            for i in (0..d_len).rev() {
                *proc_path.get_mut(n_written)? = *digits.get(i)?;
                n_written += 1;
            }
            *proc_path.get_mut(n_written)? = 0;
            let cstr = CStr::from_bytes_until_nul(&proc_path).ok()?;
            let slice = io::readlink(blaze_sys::Path::new(cstr), buf).ok()?;
            core::str::from_utf8(slice).ok()
        }
    }

    /// # Safety
    /// A non-null path must point to a readable, immutable NUL-terminated string for this call.
    // SAFETY: The interceptor keeps the path readable and unchanged until recording finishes.
    unsafe fn observe_c_path_at(
        dirfd: c_int,
        path: *const c_char,
        make_op: impl FnOnce(Where<'_>) -> Op<'_>,
    ) -> Allowed {
        let Some(_reentry) = ReentryGuard::try_enter() else {
            return Allowed::Go;
        };
        let mut guard = RECORDER.lock();
        let Some(rec) = guard.as_mut() else {
            return Allowed::Go;
        };
        if path.is_null() {
            return rec.unresolved(make_op(Where::Outside("null path")), NotKept::Untraced);
        }
        // SAFETY: `path` is a non-null NUL-terminated C path argument from the intercepted libc call.
        let Ok(raw) = unsafe { CStr::from_ptr(path) }.to_str() else {
            return rec.unresolved(make_op(Where::Outside("non-UTF-8 path")), NotKept::Untraced);
        };
        if raw.len() > 4096 {
            return rec.unresolved(make_op(Where::Outside("oversized path")), NotKept::Untraced);
        }
        let mut base_buf = [0u8; 4096];
        let base = if raw.starts_with('/') {
            ""
        } else {
            match dirfd_path(dirfd, &mut base_buf) {
                Some(dir) => dir,
                None => {
                    return rec.unresolved(make_op(Where::Outside("unknown directory")), NotKept::Descriptor);
                }
            }
        };
        let norm_inline = Inline::<16384>::new();
        let norm_erased = Erased::new(&norm_inline);
        let alloc = norm_erased.handle();
        with alloc = alloc {
            let mut norm = match String::try_with_capacity(8194) {
                Ok(text) => crate::guarded::guard(text, alloc),
                Err(error) => {
                    rec.record_failure(error);
                    return Allowed::Stop;
                }
            };
            let resolved = resolve_path(
                raw,
                base,
                rec.checkout_root.as_str(),
                rec.temp_dir.as_str(),
                &mut norm.get_mut().0,
            );
            let op = make_op(resolved);
            // These wrappers forward to libc. Only a seeded provider can
            // classify entropy as private, and O_RDWR can read it too.
            if matches!(op, Op::Open { at: Where::Random, .. }) {
                rec.mark_not_kept(NotKept::Foreign);
            }
            rec.record_op(op)
        }
    }

    #[test]
    fn raw_entropy_and_unresolved_writes_cannot_be_kept() {
        let _guard = crate::telemetry::TEST_GLOBAL_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        install_test_recorder("/checkout", "/temporary", &[]).expect("install recorder");
        // SAFETY: the literal is a static NUL-terminated string.
        let result = unsafe {
            observe_c_path_at(io::CWD.raw(), c"/dev/urandom".as_ptr(), |at| Op::Open { at, access: Access::Read })
        };
        assert_eq!(result, Allowed::Go);
        let report = finish_test_recorder().expect("entropy report");
        assert_eq!(report.keep, Err(NotKept::Foreign));

        install_test_recorder("/checkout", "/temporary", &[]).expect("install recorder");
        let path = [b'/', 0xff, 0];
        // SAFETY: path is NUL-terminated and live, despite its invalid UTF-8.
        let result = unsafe {
            observe_c_path_at(io::CWD.raw(), path.as_ptr().cast(), |at| Op::Open { at, access: Access::Write })
        };
        assert_eq!(result, Allowed::Stop);
        let report = finish_test_recorder().expect("write report");
        assert_eq!(report.keep, Err(NotKept::Untraced));
        assert_eq!(report.refused().map(|(kind, _)| kind), Some(Refusal::Write));
    }

    fn access_of_oflag(oflag: c_int) -> Access {
        let mode = oflag & io::O_ACCMODE;
        let write_bits = (io::OpenFlags::TRUNCATE | io::OpenFlags::APPEND).bits().cast_signed();
        let writes = mode != io::OpenFlags::READ.bits().cast_signed()
            || needs_open_mode(oflag)
            || (oflag & write_bits) != 0;
        if writes { Access::Write } else { Access::Read }
    }

    /// Classifies a POSIX `clockid_t` into [`blaze_run::oscall::Clock`].
    pub fn classify_clock_id(clk_id: clockid_t) -> Clock {
        #[cfg(target_os = "macos")]
        {
            match clk_id {
                io::CLOCK_MONOTONIC
                | io::CLOCK_MONOTONIC_RAW
                | io::CLOCK_MONOTONIC_RAW_APPROX
                | io::CLOCK_UPTIME_RAW
                | io::CLOCK_UPTIME_RAW_APPROX => Clock::Monotonic,
                io::CLOCK_PROCESS_CPUTIME_ID | io::CLOCK_THREAD_CPUTIME_ID => Clock::Cpu,
                _ => Clock::Wall,
            }
        }
        #[cfg(target_os = "linux")]
        {
            match clk_id {
                io::CLOCK_MONOTONIC
                | io::CLOCK_MONOTONIC_RAW
                | io::CLOCK_MONOTONIC_COARSE
                | io::CLOCK_BOOTTIME => Clock::Monotonic,
                io::CLOCK_PROCESS_CPUTIME_ID | io::CLOCK_THREAD_CPUTIME_ID => Clock::Cpu,
                _ => Clock::Wall,
            }
        }
    }

    /// Linux O_TMPFILE requires a mode too. O_DIRECTORY alone takes no argument.
    pub(super) fn needs_open_mode(flags: c_int) -> bool {
        #[cfg(target_os = "linux")]
        {
            let tmpfile = 0o20000000 | io::OpenFlags::DIRECTORY.bits().cast_signed();
            if flags & tmpfile == tmpfile {
                return true;
            }
        }
        flags & io::OpenFlags::CREATE.bits().cast_signed() != 0
    }

    /// Recording wrapper for `open(2)`.
    ///
    /// # Safety
    ///
    /// Same ABI and pointer preconditions as POSIX `open(const char *path, int oflag, ...)`.
    // SAFETY: The caller supplies a C path and a promoted mode when required by the flags.
    pub unsafe extern "C" fn observe_open(
        path: *const c_char,
        oflag: c_int,
        mut args: ...
    ) -> c_int {
        let access = access_of_oflag(oflag);
        // SAFETY: the caller supplies the POSIX path for this call.
        if unsafe { observe_c_path_at(io::CWD.raw(), path, |at| Op::Open { at, access }) } == Allowed::Stop {
            set_errno(c_int::from(Errno::Perm.raw()));
            return -1;
        }
        if needs_open_mode(oflag) {
            // SAFETY: these flags require a variadic mode argument from the caller.
            let mode: c_uint = unsafe { args.next_arg() };
            // SAFETY: forwards validated arguments to C-library `open`.
            unsafe { libc_interpose::open(path, oflag, mode) }
        } else {
            // SAFETY: forwards validated arguments to C-library `open`.
            unsafe { libc_interpose::open(path, oflag) }
        }
    }

    /// Recording wrapper for `openat(2)`.
    ///
    /// # Safety
    ///
    /// Same ABI and pointer preconditions as POSIX `openat(int dirfd, const char *path, int oflag, ...)`.
    // SAFETY: The caller supplies a C path and a promoted mode when required by the flags.
    pub unsafe extern "C" fn observe_openat(
        dirfd: c_int,
        path: *const c_char,
        oflag: c_int,
        mut args: ...
    ) -> c_int {
        let access = access_of_oflag(oflag);
        // SAFETY: the caller supplies the POSIX path for this call.
        if unsafe { observe_c_path_at(dirfd, path, |at| Op::Open { at, access }) } == Allowed::Stop {
            set_errno(c_int::from(Errno::Perm.raw()));
            return -1;
        }
        if needs_open_mode(oflag) {
            // SAFETY: these flags require a variadic mode argument from the caller.
            let mode: c_uint = unsafe { args.next_arg() };
            // SAFETY: forwards validated arguments to C-library `openat`.
            unsafe { libc_interpose::openat(dirfd, path, oflag, mode) }
        } else {
            // SAFETY: forwards validated arguments to C-library `openat`.
            unsafe { libc_interpose::openat(dirfd, path, oflag) }
        }
    }

    /// Recording wrapper for `stat(2)`.
    ///
    /// # Safety
    ///
    /// Same ABI and pointer preconditions as POSIX `stat(const char *path, struct stat *buf)`.
    // SAFETY: The caller supplies a readable C path and separate writable stat storage.
    pub unsafe extern "C" fn observe_stat(path: *const c_char, buf: *mut proc::stat) -> c_int {
        // SAFETY: the caller supplies the POSIX path for this call.
        if unsafe { observe_c_path_at(io::CWD.raw(), path, |at| Op::Stat { at }) } == Allowed::Stop {
            set_errno(c_int::from(Errno::Perm.raw()));
            return -1;
        }
        // SAFETY: forwards caller's arguments to C-library `stat`.
        unsafe { libc_interpose::stat(path, buf) }
    }

    /// Recording wrapper for `lstat(2)`.
    ///
    /// # Safety
    ///
    /// Same ABI and pointer preconditions as POSIX `lstat(const char *path, struct stat *buf)`.
    // SAFETY: The caller supplies a readable C path and separate writable stat storage.
    pub unsafe extern "C" fn observe_lstat(path: *const c_char, buf: *mut proc::stat) -> c_int {
        // SAFETY: the caller supplies the POSIX path for this call.
        if unsafe { observe_c_path_at(io::CWD.raw(), path, |at| Op::Stat { at }) } == Allowed::Stop {
            set_errno(c_int::from(Errno::Perm.raw()));
            return -1;
        }
        // SAFETY: forwards caller's arguments to C-library `lstat`.
        unsafe { libc_interpose::lstat(path, buf) }
    }

    /// Recording wrapper for `fstatat(2)`.
    ///
    /// # Safety
    ///
    /// Same ABI and pointer preconditions as POSIX `fstatat(int dirfd, const char *path, struct stat *buf, int flags)`.
    // SAFETY: The caller supplies the fstatat path and writable stat output for this call.
    pub unsafe extern "C" fn observe_fstatat(
        dirfd: c_int,
        path: *const c_char,
        buf: *mut proc::stat,
        flags: c_int,
    ) -> c_int {
        // SAFETY: the caller supplies the POSIX path for this call.
        if unsafe { observe_c_path_at(dirfd, path, |at| Op::Stat { at }) } == Allowed::Stop {
            set_errno(c_int::from(Errno::Perm.raw()));
            return -1;
        }
        // SAFETY: forwards caller's arguments to C-library `fstatat`.
        unsafe { libc_interpose::fstatat(dirfd, path, buf, flags) }
    }

    /// Recording wrapper for `opendir(3)`.
    ///
    /// # Safety
    ///
    /// Same ABI and pointer preconditions as POSIX `opendir(const char *path)`.
    // SAFETY: The caller keeps the C path live through the directory open.
    pub unsafe extern "C" fn observe_opendir(path: *const c_char) -> *mut libc_interpose::DIR {
        // SAFETY: the caller supplies the POSIX path for this call.
        if unsafe { observe_c_path_at(io::CWD.raw(), path, |at| Op::ReadDir { at }) } == Allowed::Stop {
            set_errno(c_int::from(Errno::Perm.raw()));
            return core::ptr::null_mut();
        }
        // SAFETY: forwards caller's `path` to C-library `opendir`.
        let dirp = unsafe { libc_interpose::opendir(path) };
        if let Some(_reentry) = (!dirp.is_null()).then(ReentryGuard::try_enter).flatten() {
            let mut guard = RECORDER.lock();
            if let Some(rec) = guard.as_mut() {
                let ptr_id = dirp.addr();
                if !rec.open_dirs.contains(&ptr_id) {
                    if rec.open_dirs.len() >= MAX_READS_PER_TEST {
                        rec.mark_not_kept(NotKept::Descriptor);
                    } else {
                        with alloc = PROCESS_ALLOC.handle() {
                            if let Err(failure) = rec.open_dirs.try_insert(ptr_id) {
                                rec.record_failure(failure.why);
                            }
                        }
                    }
                }
            }
        }
        dirp
    }

    /// Recording wrapper for `readdir(3)`. Verifies that `dirp` was opened via `observe_opendir`;
    /// an unseen directory stream marks `NotKept::Descriptor`.
    ///
    /// # Safety
    ///
    /// Same ABI and pointer preconditions as POSIX `readdir(DIR *dirp)`.
    // SAFETY: The caller serializes access to a live directory stream.
    pub unsafe extern "C" fn observe_readdir(dirp: *mut libc_interpose::DIR) -> *mut libc_interpose::dirent {
        if let Some(_reentry) = (!dirp.is_null()).then(ReentryGuard::try_enter).flatten() {
            let mut guard = RECORDER.lock();
            if let Some(rec) = guard.as_mut() {
                if !rec.open_dirs.contains(&dirp.addr()) {
                    let _ = rec.record_op(Op::UnseenDescriptor);
                }
            }
        }
        // SAFETY: forwards caller's `dirp` to C-library `readdir`.
        unsafe { libc_interpose::readdir(dirp) }
    }

    /// Recording wrapper for `closedir(3)` to keep tracked `DIR*` handles bounded.
    ///
    /// # Safety
    ///
    /// Same ABI and pointer preconditions as POSIX `closedir(DIR *dirp)`.
    // SAFETY: The caller transfers sole ownership of an open directory stream.
    pub unsafe extern "C" fn observe_closedir(dirp: *mut libc_interpose::DIR) -> c_int {
        if let Some(_reentry) = (!dirp.is_null()).then(ReentryGuard::try_enter).flatten() {
            let mut guard = RECORDER.lock();
            if let Some(rec) = guard.as_mut() {
                with alloc = PROCESS_ALLOC.handle() {
                    rec.open_dirs.remove(&dirp.addr());
                }
            }
        }
        // SAFETY: forwards caller's `dirp` to C-library `closedir`.
        unsafe { libc_interpose::closedir(dirp) }
    }

    /// Recording wrapper for `getenv(3)`.
    ///
    /// # Safety
    ///
    /// Same ABI and pointer preconditions as POSIX `getenv(const char *name)`.
    // SAFETY: The caller supplies a live C name and excludes concurrent environment mutation.
    pub unsafe extern "C" fn observe_getenv(name: *const c_char) -> *mut c_char {
        if let Some(_reentry) = ReentryGuard::try_enter() {
            let mut guard = RECORDER.lock();
            if let Some(rec) = guard.as_mut() {
                if name.is_null() {
                    rec.mark_not_kept(NotKept::Untraced);
                } else {
                    // SAFETY: `name` is a non-null NUL-terminated C string argument to `getenv`.
                    match unsafe { CStr::from_ptr(name) }.to_str() {
                        Ok(var) => {
                            let _ = rec.record_op(Op::Env { name: var });
                        }
                        Err(_) => rec.mark_not_kept(NotKept::Untraced),
                    }
                }
            }
        }
        // SAFETY: forwards caller's `name` to POSIX `getenv`.
        unsafe { proc::getenv(name) }
    }

    /// Recording wrapper for `clock_gettime(2)`. Allows `CLOCK_MONOTONIC` and CPU clocks
    /// (`Rule::Own`); marks `CLOCK_REALTIME` (and unknown clock ids) as `NotKept::Clock`.
    ///
    /// # Safety
    ///
    /// Same ABI and pointer preconditions as POSIX `clock_gettime(clockid_t clk_id, struct timespec *tp)`.
    // SAFETY: The caller provides writable timespec storage for the selected clock.
    pub unsafe extern "C" fn observe_clock_gettime(
        clk_id: clockid_t,
        tp: *mut Timespec,
    ) -> c_int {
        if let Some(_reentry) = ReentryGuard::try_enter() {
            let mut guard = RECORDER.lock();
            if let Some(rec) = guard.as_mut() {
                let _ = rec.record_op(Op::Clock(classify_clock_id(clk_id)));
            }
        }
        // SAFETY: forwards caller's arguments to C-library `clock_gettime`.
        unsafe { libc_interpose::clock_gettime(clk_id, tp) }
    }

    /// Resolves a C symbol name to its sandboxed test-read wrapper address for `run_mode::Bind`.
    pub fn test_intercept(name: &str) -> Option<u64> {
        use crate::fn_address;
        use libc_interpose::{DIR, dirent};
        let open: unsafe extern "C" fn(*const c_char, c_int, ...) -> c_int = observe_open;
        let openat: unsafe extern "C" fn(c_int, *const c_char, c_int, ...) -> c_int = observe_openat;
        let stat: unsafe extern "C" fn(*const c_char, *mut proc::stat) -> c_int = observe_stat;
        let lstat: unsafe extern "C" fn(*const c_char, *mut proc::stat) -> c_int = observe_lstat;
        let fstatat: unsafe extern "C" fn(c_int, *const c_char, *mut proc::stat, c_int) -> c_int = observe_fstatat;
        let opendir: unsafe extern "C" fn(*const c_char) -> *mut DIR = observe_opendir;
        let readdir: unsafe extern "C" fn(*mut DIR) -> *mut dirent = observe_readdir;
        let closedir: unsafe extern "C" fn(*mut DIR) -> c_int = observe_closedir;
        let getenv: unsafe extern "C" fn(*const c_char) -> *mut c_char = observe_getenv;
        let clock_gettime: unsafe extern "C" fn(clockid_t, *mut Timespec) -> c_int = observe_clock_gettime;
        // SAFETY: each wrapper above is typed as a thin C function pointer.
        Some(match name {
            "open" => unsafe { fn_address(open) },
            "openat" => unsafe { fn_address(openat) },
            "stat" => unsafe { fn_address(stat) },
            "lstat" => unsafe { fn_address(lstat) },
            "fstatat" => unsafe { fn_address(fstatat) },
            "opendir" => unsafe { fn_address(opendir) },
            "readdir" => unsafe { fn_address(readdir) },
            "closedir" => unsafe { fn_address(closedir) },
            "getenv" => unsafe { fn_address(getenv) },
            "clock_gettime" => unsafe { fn_address(clock_gettime) },
            _ => return None,
        })
    }
}

#[cfg(all(test, unix, target_arch = "aarch64"))]
mod tests {
    #[cfg(target_os = "macos")]
    use blaze_sys::posix::thread;

    use super::*;
    use crate::sys::Code;

    fn word(bytes: &[u8], at: usize) -> u32 {
        u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap())
    }

    fn quad(bytes: &[u8], at: usize) -> u64 {
        u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap())
    }

    /// The count stub's instructions and its body `.quad`, against known encodings.
    #[test]
    fn a_count_stub_encodes_to_known_bytes() {
        assert!(count(0x1004, 0x2000, 0).is_err());
        assert!(count(u64::MAX - 7, 0x2000, 0).is_err());
        let bytes = count(0x1000, 0x2000, 0xdead_beef_0000_0008).expect("in reach");
        let expect: [(usize, u32, &str); 11] = [
            (0, 0xd284_0010, "movz x16, #0x2000"),
            (16, 0xb940_0211, "ldr w17, [x16]"),
            (20, 0x3400_0091, "cbz w17, .+16"),
            (24, 0x5100_0631, "sub w17, w17, #1"),
            (28, 0xb900_0211, "str w17, [x16]"),
            (32, 0x1400_0003, "b .+12"),
            (36, 0x5280_0031, "movz w17, #1"),
            (40, 0xb900_0a11, "str w17, [x16, #8]"),
            (44, 0x1000_0070, "adr x16, .+12"),
            (48, 0xc8df_fe10, "ldar x16, [x16]"),
            (52, 0xd61f_0200, "br x16"),
        ];
        for (at, encoding, what) in expect {
            assert_eq!(word(&bytes, at), encoding, "{what} at {at}");
        }
        assert_eq!(body_offset(Kind::Count), 56);
        assert_eq!(quad(&bytes, 56), 0xdead_beef_0000_0008);
    }

    /// The mark stub's instructions and its body `.quad`.
    #[test]
    fn a_mark_stub_encodes_to_known_bytes() {
        assert!(mark(0x1004, 8, 0, 0).is_err());
        assert!(mark(u64::MAX - 7, 8, 0, 0).is_err());
        let bytes = mark(0x1000, 8, 0x12_3456, 0x1234_5678_0000_0010).expect("in reach");
        #[cfg(target_os = "macos")]
        assert_eq!(word(&bytes, 0), 0xd53b_d070, "mrs x16, TPIDRRO_EL0");
        #[cfg(target_os = "linux")]
        assert_eq!(word(&bytes, 0), 0xd53b_d050, "mrs x16, TPIDR_EL0");
        let expect: [(usize, u32, &str); 9] = [
            (4, 0x927d_f210, "and x16, x16, #~7"),
            (8, 0xf940_0610, "ldr x16, [x16, #8]"),
            (12, 0x9111_5a10, "add x16, x16, #0x456"),
            (16, 0x9144_8e10, "add x16, x16, #0x123, lsl 12"),
            (20, 0x5280_0031, "movz w17, #1"),
            (24, 0x3900_0211, "strb w17, [x16]"),
            (28, 0x1000_0070, "adr x16, .+12"),
            (32, 0xc8df_fe10, "ldar x16, [x16]"),
            (36, 0xd61f_0200, "br x16"),
        ];
        for (at, encoding, what) in expect {
            assert_eq!(word(&bytes, at), encoding, "{what} at {at}");
        }
        assert_eq!(body_offset(Kind::Mark), 40);
        assert_eq!(quad(&bytes, 40), 0x1234_5678_0000_0010);
    }

    /// A function id past two 12-bit immediates is refused, not truncated.
    #[test]
    fn a_mark_stub_refuses_an_id_past_its_reach() {
        assert!(mark(0x1000, 8, MARK_SLOTS - 1, 0).is_ok());
        assert!(mark(0x1000, 8, MARK_SLOTS, 0).is_err());
    }

    /// The hook stub: `adr x16, .; b hook_entry; .quad body`; and the veneer.
    #[test]
    fn a_hook_stub_and_a_veneer_encode_to_known_bytes() {
        let bytes = hook_stub(0x1000, 0x2000, 0xbeef).expect("in reach");
        assert_eq!(word(&bytes, 0), 0x1000_0010, "adr x16, .");
        // (0x2000 - 0x1004) / 4 = 0x3ff.
        assert_eq!(word(&bytes, 4), 0x1400_03ff, "b .+0xffc");
        assert_eq!(quad(&bytes, body_offset(Kind::Hook)), 0xbeef);
        assert!(hook_stub(0x1000, 0x1004 + (1 << 27), 0).is_err(), "128 MiB forward is out of reach");
        assert!(hook_stub(0x1000, 0x1004 + (1 << 27) - 4, 0).is_ok());

        let bytes = veneer(0x1122_3344_5566_7788);
        assert_eq!(word(&bytes, 0), 0x5800_0051, "ldr x17, .+8");
        assert_eq!(word(&bytes, 4), 0xd61f_0220, "br x17");
        assert_eq!(quad(&bytes, 8), 0x1122_3344_5566_7788);
    }

    /// Eight integer and eight floating-point arguments, folded so that any one changed or
    /// two swapped changes the sum.
    #[expect(clippy::too_many_arguments, reason = "every argument register is the point")]
    extern "C" fn sixteen(
        a: u64,
        b: u64,
        c: u64,
        d: u64,
        e: u64,
        f: u64,
        g: u64,
        h: u64,
        p: f64,
        q: f64,
        r: f64,
        s: f64,
        t: f64,
        u: f64,
        v: f64,
        w: f64,
    ) -> u64 {
        let mut sum = 0u64;
        for x in [a, b, c, d, e, f, g, h] {
            sum = sum.wrapping_mul(31).wrapping_add(x);
        }
        for x in [p, q, r, s, t, u, v, w] {
            sum = sum.wrapping_mul(31).wrapping_add(x.to_bits());
        }
        sum
    }

    type Sixteen = extern "C" fn(u64, u64, u64, u64, u64, u64, u64, u64, f64, f64, f64, f64, f64, f64, f64, f64) -> u64;

    /// Returned through x8: larger than 16 bytes, so AAPCS64 passes its address in x8.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    #[repr(C)]
    struct Wide {
        words: [u64; 6],
    }

    #[expect(clippy::too_many_arguments, reason = "every argument register beside x8 is the point")]
    extern "C" fn wide(a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64, h: u64, p: f64) -> Wide {
        Wide { words: [a ^ h, b ^ g, c ^ f, d ^ e, p.to_bits(), a.wrapping_add(h).wrapping_mul(3)] }
    }

    type WideFn = extern "C" fn(u64, u64, u64, u64, u64, u64, u64, u64, f64) -> Wide;

    /// Returns x8 in x0: what a body sees in the indirect-result register.
    // SAFETY: The probe must see the incoming x8 before any prologue.
    #[unsafe(naked)]
    extern "C" fn echo_x8() {
        // SAFETY: The assembly caller initializes x8 and consumes x0. No other registers change.
        core::arch::naked_asm!("mov x0, x8", "ret")
    }

    /// The stubs of each kind in one mapping in front of `body`, and what they write.
    struct Rig {
        code: Code,
        count: u64,
        #[cfg(target_os = "macos")]
        mark: u64,
        hook: u64,
        span: u64,
        /// The pthread key whose value is the bitmap base (macOS).
        #[cfg(target_os = "macos")]
        key: thread::pthread_key_t,
    }

    const MARKED: u32 = 5;
    const BITMAP: usize = 64;

    impl Rig {
        fn new(body: u64) -> Rig {
            let page = crate::sys::page().expect("a page");
            let mut code = Code::map_with_data(page, page).expect("a mapping");
            let base = crate::wide(code.base());
            let data = code.data_base();
            // SAFETY: `data` is the data region's writable base (`Code::data_base`), a whole
            // page, zero until written; the counter is its first 16 bytes and nothing else
            // in this test writes them.
            unsafe { core::ptr::with_exposed_provenance_mut::<Counter>(data).write(Counter::new(3)) };

            let count_at = 0u64;
            let stub = count(base + count_at, crate::wide(data), body).expect("in reach");
            code.write(usize::from_ne_bytes(count_at.to_ne_bytes()), &stub).expect("count stub written");

            #[cfg(target_os = "macos")]
            let (mark_at, key) = {
                let key = thread::key_create(None).expect("a pthread key");
                // SAFETY: key is live with no destructor. The bitmap stays live with the rig.
                assert_eq!(unsafe { thread::set_specific(key, core::ptr::with_exposed_provenance(data + BITMAP)) }, Ok(()));
                let at = 64u64;
                let tp_off = u32::try_from(key * 8).expect("a TSD offset");
                let stub = mark(base + at, tp_off, MARKED, body).expect("in reach");
                code.write(usize::from_ne_bytes(at.to_ne_bytes()), &stub).expect("mark stub written");
                (at, key)
            };

            // hook_entry is in the test binary, maybe beyond ±128 MiB: through a veneer.
            let veneer_at = 128u64;
            // SAFETY: the explicit signature coerces hook_entry to a thin function pointer.
            code.write(usize::from_ne_bytes(veneer_at.to_ne_bytes()), &veneer(unsafe { crate::fn_address::<unsafe extern "C" fn()>(hook_entry) })).expect("veneer written");
            let hook_at = 192u64;
            let stub = hook_stub_slot(base + hook_at, base + veneer_at, 42, body).expect("in reach");
            code.write(usize::from_ne_bytes(hook_at.to_ne_bytes()), &stub).expect("hook stub written");

            // span_entry through its own veneer.
            let span_veneer_at = 256u64;
            // SAFETY: the explicit signature coerces span_entry to a thin function pointer.
            code.write(usize::from_ne_bytes(span_veneer_at.to_ne_bytes()), &veneer(unsafe { crate::fn_address::<unsafe extern "C" fn()>(span_entry) })).expect("span veneer written");
            let span_at = 320u64;
            let sstub = span_stub(base + span_at, base + span_veneer_at, 77, body).expect("in reach");
            code.write(usize::from_ne_bytes(span_at.to_ne_bytes()), &sstub).expect("span stub written");

            Rig {
                code,
                count: base + count_at,
                #[cfg(target_os = "macos")]
                mark: base + mark_at,
                hook: base + hook_at,
                span: base + span_at,
                #[cfg(target_os = "macos")]
                key,
            }
        }

        /// The address of the stub of `kind`, after checking the instructions it runs as
        /// written in the run view against words hand-assembled (clang's assembler,
        /// 2026-11-15), so a wrong encoding fails here instead of jumping wild.
        fn stub(&self, kind: Kind) -> u64 {
            let read = |at: u64, n: usize| -> [u32; 10] {
                let mut words = [0u32; 10];
                for (i, word) in words.iter_mut().take(n).enumerate() {
                    // SAFETY: inside the run view, live with `code`, written by `Rig::new`.
                    *word = unsafe { core::ptr::with_exposed_provenance::<u32>(usize::from_ne_bytes(at.to_ne_bytes()) + 4 * i).read() };
                }
                words
            };
            match kind {
                Kind::Count => {
                    let words = read(self.count + 16, 10);
                    let hand = [
                        0xb940_0211, 0x3400_0091, 0x5100_0631, 0xb900_0211, 0x1400_0003, 0x5280_0031,
                        0xb900_0a11, 0x1000_0070, 0xc8df_fe10, 0xd61f_0200,
                    ];
                    assert_eq!(words, hand, "the count stub as it will run");
                    self.count
                }
                #[cfg(target_os = "macos")]
                Kind::Mark => {
                    let words = read(self.mark, 10);
                    // Word 2 is `ldr x16, [x16, #8 * key]`; MARKED is 5, so word 4 adds 0 << 12.
                    let ldr = 0xf940_0210 | (u32::try_from(self.key).expect("a key") << 10);
                    let hand = [
                        0xd53b_d070, 0x927d_f210, ldr, 0x9100_1610, 0x9140_0210, 0x5280_0031, 0x3900_0211,
                        0x1000_0070, 0xc8df_fe10, 0xd61f_0200,
                    ];
                    assert_eq!(words, hand, "the mark stub as it will run");
                    self.mark
                }
                #[cfg(not(target_os = "macos"))]
                Kind::Mark => panic!("the mark stub runs only on macOS here"),
                Kind::Hook => {
                    let words = read(self.hook, 1);
                    assert_eq!(words[0], 0x1000_0010, "adr x16, .");
                    let veneer = read(self.hook - 64, 2);
                    assert_eq!(&veneer[..2], &[0x5800_0051, 0xd61f_0220], "the veneer as it will run");
                    self.hook
                }
                Kind::Span => {
                    let words = read(self.span, 1);
                    assert_eq!(words[0], 0x1000_0010, "adr x16, .");
                    let veneer = read(self.span - 64, 2);
                    assert_eq!(&veneer[..2], &[0x5800_0051, 0xd61f_0220], "the span veneer as it will run");
                    self.span
                }
                Kind::Alloc => panic!("alloc_stub is tested directly in the_alloc_stub_tracks_custom_global_allocator_and_dedups_system_malloc"),
            }
        }

        fn counter(&self) -> Counter {
            // SAFETY: the counter is the data region's first 16 bytes, live with `code`.
            unsafe { core::ptr::with_exposed_provenance::<Counter>(self.code.data_base()).read() }
        }

        #[cfg(target_os = "macos")]
        fn marked(&self) -> u8 {
            // SAFETY: the bitmap is in the data region, live with `code`; byte MARKED of it.
            unsafe { core::ptr::with_exposed_provenance::<u8>(self.code.data_base() + BITMAP + blaze_own::blaze_int::idx(MARKED)).read() }
        }
    }

    #[cfg(target_os = "macos")]
    impl Drop for Rig {
        fn drop(&mut self) {
            let _ = thread::key_delete(self.key);
        }
    }

    /// The count stub counts down from its threshold, queues once it finds zero, and every
    /// call still reaches the body.
    #[test]
    fn a_count_stub_counts_down_and_queues_and_reaches_the_body() {
        // SAFETY: the explicit signature coerces sixteen to a thin function pointer.
        let rig = Rig::new(unsafe { crate::fn_address::<Sixteen>(sixteen) });
        let at = rig.stub(Kind::Count);
        // SAFETY: the count stub, checked by `Rig::stub`, forwards every argument register to
        // `sixteen` unchanged.
        let call: Sixteen = unsafe { core::mem::transmute::<u64, Sixteen>(at) };
        for n in 1..=5u32 {
            assert_eq!(call(1, 2, 3, 4, 5, 6, 7, 8, 1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0), sixteen(1, 2, 3, 4, 5, 6, 7, 8, 1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0));
            let seen = rig.counter();
            assert_eq!(seen.left, 3u32.saturating_sub(n), "counted down after call {n}");
            assert_eq!(seen.queued, u32::from(n > 3), "queued only once it found zero (call {n})");
        }
    }

    /// Through the stub of `kind`, sixteen argument registers reach the body as a direct call
    /// passes them; returns the rig to check what the stub wrote.
    fn sixteen_through(kind: Kind) -> Rig {
        // SAFETY: the explicit signature coerces sixteen to a thin function pointer.
        let rig = Rig::new(unsafe { crate::fn_address::<Sixteen>(sixteen) });
        let at = rig.stub(kind);
        let args = (
            0x0101_0101_0101_0101u64,
            0x0202,
            u64::MAX,
            0x8000_0000_0000_0000,
            5,
            6,
            7,
            0xfeed_face,
            -1.5f64,
            2.25,
            f64::MIN_POSITIVE,
            1e300,
            -0.0,
            3.5,
            7.125,
            f64::MAX,
        );
        let direct = sixteen(args.0, args.1, args.2, args.3, args.4, args.5, args.6, args.7, args.8, args.9, args.10, args.11, args.12, args.13, args.14, args.15);
        // SAFETY: the stub was checked against its hand-assembled words by `Rig::stub`; it
        // forwards every argument register to `sixteen` unchanged; the mapping is live with
        // `rig`.
        let call: Sixteen = unsafe { core::mem::transmute::<u64, Sixteen>(at) };
        let through = call(args.0, args.1, args.2, args.3, args.4, args.5, args.6, args.7, args.8, args.9, args.10, args.11, args.12, args.13, args.14, args.15);
        assert_eq!(through, direct, "through the {kind:?} stub");
        rig
    }

    /// Through the stub of `kind`, x8 reaches the body unchanged, and a struct returned
    /// through the x8 address arrives whole.
    fn x8_through(kind: Kind) {
        // SAFETY: the explicit signature coerces echo_x8 to a thin function pointer.
        let echo = Rig::new(unsafe { crate::fn_address::<extern "C" fn()>(echo_x8) });
        let at = echo.stub(kind);
        let sent = 0x5a5a_0000_1234_5678u64 ^ at;
        let got: u64;
        // SAFETY: the stub was checked by `Rig::stub` and forwards to `echo_x8`, which returns
        // x8 in x0 and touches nothing else; the C convention's clobbers (x30 among them)
        // cover what the stub, the veneer and the hook trampoline write.
        unsafe {
            core::arch::asm!(
                "blr {f}",
                f = in(reg) at,
                inout("x8") sent => _,
                lateout("x0") got,
                clobber_abi("C"),
            );
        }
        assert_eq!(got, sent, "x8 through the {kind:?} stub");

        // SAFETY: the explicit signature coerces wide to a thin function pointer.
        let rig = Rig::new(unsafe { crate::fn_address::<WideFn>(wide) });
        let at = rig.stub(kind);
        let direct = wide(1, 2, 3, 4, 5, 6, 7, 8, 9.5);
        // SAFETY: checked by `Rig::stub`; forwards every argument register and x8 to `wide`.
        let call: WideFn = unsafe { core::mem::transmute::<u64, WideFn>(at) };
        assert_eq!(call(1, 2, 3, 4, 5, 6, 7, 8, 9.5), direct, "a struct by pointer through the {kind:?} stub");
    }

    #[test]
    fn the_count_stub_passes_eight_integer_and_eight_float_arguments() {
        let rig = sixteen_through(Kind::Count);
        assert_eq!(rig.counter().left, 2, "the count stub counted");
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn the_mark_stub_passes_eight_integer_and_eight_float_arguments() {
        let rig = sixteen_through(Kind::Mark);
        assert_eq!(rig.marked(), 1, "the mark stub set its byte");
    }

    #[test]
    fn the_hook_stub_passes_eight_integer_and_eight_float_arguments() {
        let hooked = HOOKED.load(core::sync::atomic::Ordering::Relaxed);
        sixteen_through(Kind::Hook);
        assert!(HOOKED.load(core::sync::atomic::Ordering::Relaxed) > hooked, "the hook ran");
    }

    #[test]
    fn the_count_stub_keeps_x8_and_a_struct_returned_by_pointer() {
        x8_through(Kind::Count);
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn the_mark_stub_keeps_x8_and_a_struct_returned_by_pointer() {
        x8_through(Kind::Mark);
    }

    #[test]
    fn the_hook_stub_keeps_x8_and_a_struct_returned_by_pointer() {
        x8_through(Kind::Hook);
    }

    #[test]
    fn the_span_stub_passes_eight_integer_and_eight_float_arguments() {
        sixteen_through(Kind::Span);
    }

    #[test]
    fn the_span_stub_keeps_x8_and_a_struct_returned_by_pointer() {
        x8_through(Kind::Span);
    }

    /// Twelve integer arguments: 8 in x0..x7 and 4 on the caller's stack `[sp + 0..32]`.
    /// Proves `span_entry` leaves `sp` completely untouched for stack-passed arguments!
    #[expect(clippy::too_many_arguments, reason = "proves stack-passed arguments past x7 survive span_entry")]
    extern "C" fn twelve_ints(
        a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64, h: u64,
        s0: u64, s1: u64, s2: u64, s3: u64,
    ) -> u64 {
        a.wrapping_mul(1)
            .wrapping_add(b.wrapping_mul(2))
            .wrapping_add(c.wrapping_mul(3))
            .wrapping_add(d.wrapping_mul(5))
            .wrapping_add(e.wrapping_mul(7))
            .wrapping_add(f.wrapping_mul(11))
            .wrapping_add(g.wrapping_mul(13))
            .wrapping_add(h.wrapping_mul(17))
            .wrapping_add(s0.wrapping_mul(19))
            .wrapping_add(s1.wrapping_mul(23))
            .wrapping_add(s2.wrapping_mul(29))
            .wrapping_add(s3.wrapping_mul(31))
    }

    #[test]
    fn the_span_stub_preserves_stack_arguments_and_records_nested_spans() {
        let _guard = crate::telemetry::TEST_GLOBAL_LOCK.lock().unwrap_or_else(|e| e.into_inner());

        // Allocate an aligned in-memory telemetry ring and install it globally for this test.
        let cap = 256u32;
        let bytes = crate::telemetry::Telemetry::bytes_for(cap).expect("bytes");
        let layout = core::alloc::Layout::from_size_align(bytes, 128).expect("layout");
        // SAFETY: The checked layout has nonzero size and is retained for deallocation.
        let raw = unsafe { std::alloc::alloc_zeroed(layout) };
        let base = core::ptr::NonNull::new(raw).expect("nonnull");
        // SAFETY: The fresh zeroed allocation covers the ring and is aligned to 128 bytes.
        let ring = unsafe { crate::telemetry::Telemetry::init(base, bytes, cap) }.expect("init");
        crate::telemetry::install_global(base, bytes).expect("install");

        // 1. 12 integer args (4 on stack!) through Kind::Span.
        // SAFETY: the explicit signature coerces twelve_ints to a thin function pointer.
        let rig = Rig::new(unsafe { crate::fn_address::<Twelve>(twelve_ints) });
        let at = rig.stub(Kind::Span);
        type Twelve = extern "C" fn(u64, u64, u64, u64, u64, u64, u64, u64, u64, u64, u64, u64) -> u64;
        let direct = twelve_ints(1, 2, 3, 4, 5, 6, 7, 8, 100, 200, 300, 400);
        // SAFETY: The live rig forwards all twelve arguments to twelve_ints with this ABI.
        let call: Twelve = unsafe { core::mem::transmute::<u64, Twelve>(at) };
        let got = call(1, 2, 3, 4, 5, 6, 7, 8, 100, 200, 300, 400);
        assert_eq!(got, direct, "stack arguments must survive span_entry/span_exit unchanged");

        // 2. Nested call: outer (slot 10) calls inner (slot 20) through two span stubs.
        extern "C" fn inner_fn(x: u64) -> u64 {
            x.wrapping_mul(3).wrapping_add(1)
        }
        static INNER_STUB_ADDR: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);
        extern "C" fn outer_fn(x: u64) -> u64 {
            // SAFETY: The test publishes the live inner_fn stub before invoking outer_fn.
            let f: extern "C" fn(u64) -> u64 = unsafe {
                core::mem::transmute(INNER_STUB_ADDR.load(core::sync::atomic::Ordering::Acquire))
            };
            f(x) + 10
        }

        let page = crate::sys::page().expect("page");
        let mut code = Code::map(page).expect("code");
        let cbase = crate::wide(code.base());
        // SAFETY: the explicit signature coerces span_entry to a thin function pointer.
        code.write(0, &veneer(unsafe { crate::fn_address::<unsafe extern "C" fn()>(span_entry) })).expect("veneer");
        // SAFETY: the explicit signature coerces outer_fn to a thin function pointer.
        let outer_stub = span_stub(cbase + 64, cbase, 10, unsafe { crate::fn_address::<extern "C" fn(u64) -> u64>(outer_fn) }).expect("outer");
        // SAFETY: the explicit signature coerces inner_fn to a thin function pointer.
        let inner_stub = span_stub(cbase + 128, cbase, 20, unsafe { crate::fn_address::<extern "C" fn(u64) -> u64>(inner_fn) }).expect("inner");
        code.write(64, &outer_stub).expect("write outer");
        code.write(128, &inner_stub).expect("write inner");
        INNER_STUB_ADDR.store(code.base() + 128, core::sync::atomic::Ordering::Release);

        // Drain the twelve_ints events first (filtered to this thread so concurrent thread tests don't interfere).
        let my_tid = crate::telemetry::current_thread_id();
        let mut events = [crate::telemetry::Event::EMPTY; 64];
        let mut count = 0;
        ring.drain(64, |e| {
            if e.thread == my_tid {
                events[count] = e;
                count += 1;
            }
        });
        assert_eq!(count, 2, "twelve_ints emits SpanEnter + SpanExit");
        assert_eq!(events[0].event_kind(), Some(crate::telemetry::EventKind::SpanEnter));
        assert_eq!(events[1].event_kind(), Some(crate::telemetry::EventKind::SpanExit));
        assert_eq!(events[0].slot_or_op, 77);
        assert_eq!(events[0].b, events[1].b, "matching SpanId on enter and exit");

        count = 0;
        // SAFETY: The live stub at offset 64 forwards to outer_fn with this signature.
        let outer_call: extern "C" fn(u64) -> u64 = unsafe { core::mem::transmute(cbase + 64) };
        assert_eq!(outer_call(5), 26);

        ring.drain(64, |e| {
            if e.thread == my_tid {
                events[count] = e;
                count += 1;
            }
        });
        assert_eq!(count, 4, "outer+inner emits 4 span events: {events:?}");
        assert_eq!(events[0].event_kind(), Some(crate::telemetry::EventKind::SpanEnter));
        assert_eq!(events[0].slot_or_op, 10);
        assert_eq!(events[1].event_kind(), Some(crate::telemetry::EventKind::SpanEnter));
        assert_eq!(events[1].slot_or_op, 20);
        assert_eq!(events[1].c, events[0].b, "inner's parent SpanId must equal outer's SpanId");
        assert_eq!(events[2].event_kind(), Some(crate::telemetry::EventKind::SpanExit));
        assert_eq!(events[2].slot_or_op, 20);
        assert_eq!(events[3].event_kind(), Some(crate::telemetry::EventKind::SpanExit));
        assert_eq!(events[3].slot_or_op, 10);

        // 3. Deep recursion past SHADOW_DEPTH (256) returns exact value and records overflows.
        static REC_STUB_ADDR: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);
        extern "C" fn recurse(n: u64) -> u64 {
            if n == 0 {
                return 0;
            }
            // SAFETY: The recursive stub is published before the first call and stays mapped throughout.
            let f: extern "C" fn(u64) -> u64 = unsafe {
                core::mem::transmute(REC_STUB_ADDR.load(core::sync::atomic::Ordering::Acquire))
            };
            1 + f(n - 1)
        }
        // SAFETY: the explicit signature coerces recurse to a thin function pointer.
        let rec_stub = span_stub(cbase + 192, cbase, 30, unsafe { crate::fn_address::<extern "C" fn(u64) -> u64>(recurse) }).expect("rec");
        code.write(192, &rec_stub).expect("write rec");
        REC_STUB_ADDR.store(code.base() + 192, core::sync::atomic::Ordering::Release);
        // SAFETY: The live stub at offset 192 forwards to recurse with this signature.
        let rec_call: extern "C" fn(u64) -> u64 = unsafe { core::mem::transmute(cbase + 192) };
        let depth = (crate::wide(blaze_launch::telemetry::SHADOW_DEPTH)) + 20;
        assert_eq!(rec_call(depth), depth, "deep recursion past SHADOW_DEPTH must compute exact result");
        assert!(ring.stats().shadow_overflows >= 20, "overflows must be counted, not silent");

        // 4. Panic + catch_unwind through span_stub after restore_unwind_frames restores LR.
        extern "C-unwind" fn panicking_callee(trigger: u64) -> u64 {
            if trigger != 0 {
                // SAFETY: this is the active spanned callee, before the panic starts.
                let restored = unsafe { restore_unwind_frames() };
                assert!(restored >= 1, "must restore at least one span_exit frame on stack");
                panic!("intentional panic through span_stub");
            }
            99
        }
        // SAFETY: the explicit signature coerces panicking_callee to a thin function pointer.
        let panic_stub = span_stub(cbase + 256, cbase, 40, unsafe { crate::fn_address::<extern "C-unwind" fn(u64) -> u64>(panicking_callee) }).expect("panic stub");
        code.write(256, &panic_stub).expect("write panic stub");
        // SAFETY: The live stub targets panicking_callee and both sides permit unwinding.
        let panic_call: extern "C-unwind" fn(u64) -> u64 = unsafe { core::mem::transmute(cbase + 256) };
        let caught = std::panic::catch_unwind(|| panic_call(1));
        assert!(caught.is_err(), "panic through span_stub must be caught cleanly by catch_unwind");
        assert!(ring.stats().unwound_spans >= 1, "unwound span must be counted");
        // Subsequent normal call after caught panic still works cleanly!
        assert_eq!(panic_call(0), 99);

        crate::telemetry::clear_global();
        // SAFETY: Global access has drained and the original layout matches this allocation.
        unsafe { std::alloc::dealloc(raw, layout) };
    }

    /// Proves on real AArch64 hardware that [`alloc_stub`] + [`alloc_entry`]:
    /// 1. Tracks a completely custom bump/arena `#[global_allocator]` that NEVER touches libc
    ///    `malloc` across all 4 Rust allocator entry points (`__rust_alloc`, `__rust_alloc_zeroed`,
    ///    `__rust_realloc`, `__rust_dealloc`), capturing exact `(ptr, size, caller_frames)`.
    /// 2. Deduplicates `System`-style allocators calling `ObservedBind::malloc` underneath via
    ///    the shared `try_enter_alloc_hook` guard (emits 1 `RustAlloc` event, NOT 2).
    #[test]
    fn the_alloc_stub_tracks_custom_global_allocator_and_dedups_system_malloc() {
        use blaze_launch::telemetry::{AllocHookKind, AllocOp, EventKind};
        use core::sync::atomic::{AtomicUsize, Ordering};

        let _guard = crate::telemetry::TEST_GLOBAL_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let prev_stride = crate::telemetry::alloc_sample_bytes();
        crate::telemetry::set_alloc_sample_bytes(0); // exact mode for assertion

        let ring_bytes = crate::telemetry::Telemetry::bytes_for(64).expect("bytes");
        let layout = std::alloc::Layout::from_size_align(ring_bytes, 128).expect("layout");
        // SAFETY: The checked layout has nonzero size and is retained for deallocation.
        let raw = unsafe { std::alloc::alloc_zeroed(layout) };
        let base = core::ptr::NonNull::new(raw).expect("non-null");
        // SAFETY: The fresh zeroed allocation covers the ring and is aligned to 128 bytes.
        let ring = unsafe { crate::telemetry::Telemetry::init(base, ring_bytes, 64) }.expect("init");
        crate::telemetry::install_global(base, ring_bytes).expect("install");

        let mut code = crate::sys::Code::map(1 << 16).expect("code mapping");
        let cbase = crate::wide(code.base());
        // SAFETY: the explicit signature coerces alloc_entry to a thin function pointer.
        let v = veneer(unsafe { crate::fn_address::<unsafe extern "C" fn()>(alloc_entry) });
        code.write(0, &v).expect("write alloc veneer");

        // 1. Custom bump allocator (never touches libc malloc!).
        static mut BUMP_BUF: [u8; 4096] = [0; 4096];
        static BUMP_OFF: AtomicUsize = AtomicUsize::new(0);
        static FREED_SUM: AtomicUsize = AtomicUsize::new(0);

        extern "C" fn custom_alloc(size: usize, align: usize) -> *mut u8 {
            // The test observes pointer identities only. Never form a reference to the arena.
            let base = (&raw mut BUMP_BUF).cast::<u8>();
            if !align.is_power_of_two() {
                return core::ptr::null_mut();
            }
            let cur = BUMP_OFF.load(Ordering::Relaxed);
            let padding = base.wrapping_add(cur).align_offset(align);
            let Some(aligned) = cur.checked_add(padding) else { return core::ptr::null_mut() };
            let Some(end) = aligned.checked_add(size) else { return core::ptr::null_mut() };
            if end > 4096 {
                return core::ptr::null_mut();
            }
            BUMP_OFF.store(end, Ordering::Relaxed);
            base.wrapping_add(aligned)
        }
        extern "C" fn custom_alloc_zeroed(size: usize, align: usize) -> *mut u8 {
            custom_alloc(size, align)
        }
        extern "C" fn custom_realloc(_ptr: *mut u8, _old: usize, align: usize, new_size: usize) -> *mut u8 {
            custom_alloc(new_size, align)
        }
        extern "C" fn custom_dealloc(_ptr: *mut u8, size: usize, _align: usize) {
            FREED_SUM.fetch_add(size, Ordering::Relaxed);
        }

        // SAFETY: the explicit signature coerces custom_alloc to a thin function pointer.
        code.write(32, &alloc_stub(cbase + 32, cbase, AllocHookKind::Alloc, unsafe { crate::fn_address::<extern "C" fn(usize, usize) -> *mut u8>(custom_alloc) }).expect("s1")).expect("w1");
        // SAFETY: the explicit signature coerces custom_alloc_zeroed to a thin function pointer.
        code.write(64, &alloc_stub(cbase + 64, cbase, AllocHookKind::AllocZeroed, unsafe { crate::fn_address::<extern "C" fn(usize, usize) -> *mut u8>(custom_alloc_zeroed) }).expect("s2")).expect("w2");
        // SAFETY: the explicit signature coerces custom_realloc to a thin function pointer.
        code.write(96, &alloc_stub(cbase + 96, cbase, AllocHookKind::Realloc, unsafe { crate::fn_address::<extern "C" fn(*mut u8, usize, usize, usize) -> *mut u8>(custom_realloc) }).expect("s3")).expect("w3");
        // SAFETY: the explicit signature coerces custom_dealloc to a thin function pointer.
        code.write(128, &alloc_stub(cbase + 128, cbase, AllocHookKind::Dealloc, unsafe { crate::fn_address::<extern "C" fn(*mut u8, usize, usize)>(custom_dealloc) }).expect("s4")).expect("w4");

        // SAFETY: The live stub at 32 dispatches to custom_alloc with this signature.
        let f_alloc: extern "C" fn(usize, usize) -> *mut u8 = unsafe { core::mem::transmute(cbase + 32) };
        // SAFETY: The live stub at 64 dispatches to custom_alloc_zeroed with this signature.
        let f_zeroed: extern "C" fn(usize, usize) -> *mut u8 = unsafe { core::mem::transmute(cbase + 64) };
        // SAFETY: The live stub at 96 dispatches to custom_realloc with this signature.
        let f_realloc: extern "C" fn(*mut u8, usize, usize, usize) -> *mut u8 = unsafe { core::mem::transmute(cbase + 96) };
        // SAFETY: The live stub at 128 dispatches to custom_dealloc with this signature.
        let f_dealloc: extern "C" fn(*mut u8, usize, usize) = unsafe { core::mem::transmute(cbase + 128) };

        let p1 = f_alloc(128, 16);
        let p2 = f_zeroed(256, 32);
        let p3 = f_realloc(p1, 128, 16, 512);
        f_dealloc(p3, 512, 16);
        assert_eq!(FREED_SUM.load(Ordering::Relaxed), 512);

        let my_tid = crate::telemetry::current_thread_id();
        let mut events = [crate::telemetry::Event::EMPTY; 64];
        let mut count = 0;
        ring.drain(64, |e| {
            if e.thread == my_tid {
                events[count] = e;
                count += 1;
            }
        });
        assert_eq!(count, 4, "expected 4 custom allocator events: {events:?}");
        assert_eq!(events[0].event_kind(), Some(EventKind::Alloc));
        assert_eq!(events[0].slot_or_op, crate::telemetry::Event::alloc(0, AllocOp::RustAlloc, 0, 0, 0, [0; 3]).slot_or_op);
        assert_eq!(events[0].a, crate::wide(p1.addr()));
        assert_eq!(events[0].b, 128);
        assert_ne!(events[0].c, 0, "must capture caller return address");

        assert_eq!(events[1].slot_or_op, crate::telemetry::Event::alloc(0, AllocOp::RustAllocZeroed, 0, 0, 0, [0; 3]).slot_or_op);
        assert_eq!(events[1].a, crate::wide(p2.addr()));
        assert_eq!(events[1].b, 256);

        assert_eq!(events[2].slot_or_op, crate::telemetry::Event::alloc(0, AllocOp::RustRealloc, 0, 0, 0, [0; 3]).slot_or_op);
        assert_eq!(events[2].a, crate::wide(p3.addr()));
        assert_eq!(events[2].b, 512);

        assert_eq!(events[3].event_kind(), Some(EventKind::Free));
        assert_eq!(events[3].slot_or_op, crate::telemetry::Event::alloc(0, AllocOp::RustDealloc, 0, 0, 0, [0; 3]).slot_or_op);
        assert_eq!(events[3].a, crate::wide(p3.addr()));
        assert_eq!(events[3].b, 512);

        // 2. System-style allocator calling ObservedBind's `malloc` underneath: MUST NOT double-count!
        use crate::run_mode::{Bind, Dlsym, ObservedBind};
        let mut obs = ObservedBind::new(Dlsym);
        let traced_malloc_addr = obs.intercept("malloc").expect("ObservedBind intercepts malloc");
        static TRACED_MALLOC_PTR: AtomicUsize = AtomicUsize::new(0);
        TRACED_MALLOC_PTR.store(usize::from_ne_bytes(traced_malloc_addr.to_ne_bytes()), Ordering::Release);

        extern "C" fn system_like_alloc(size: usize, _align: usize) -> *mut u8 {
            let m: extern "C" fn(usize) -> *mut core::ffi::c_void =
                // SAFETY: The test published the resident malloc interceptor with this C ABI.
                unsafe { core::mem::transmute(TRACED_MALLOC_PTR.load(Ordering::Acquire)) };
            m(size).cast::<u8>()
        }
        // SAFETY: the explicit signature coerces system_like_alloc to a thin function pointer.
        code.write(160, &alloc_stub(cbase + 160, cbase, AllocHookKind::Alloc, unsafe { crate::fn_address::<extern "C" fn(usize, usize) -> *mut u8>(system_like_alloc) }).expect("s5")).expect("w5");
        // SAFETY: The live stub at 160 dispatches to system_like_alloc with this signature.
        let f_sys: extern "C" fn(usize, usize) -> *mut u8 = unsafe { core::mem::transmute(cbase + 160) };

        count = 0;
        let sys_ptr = f_sys(384, 8);
        assert!(!sys_ptr.is_null());
        // SAFETY: `sys_ptr` came from `malloc` inside `system_like_alloc` above.
        unsafe { crate::libc_interpose::free(sys_ptr.cast()) };

        ring.drain(64, |e| {
            if e.thread == my_tid {
                events[count] = e;
                count += 1;
            }
        });
        assert_eq!(
            count,
            1,
            "Rust __rust_alloc -> ObservedBind::malloc must emit EXACTLY 1 event (no double-counting!): {events:?}"
        );
        assert_eq!(events[0].slot_or_op, crate::telemetry::Event::alloc(0, AllocOp::RustAlloc, 0, 0, 0, [0; 3]).slot_or_op);
        assert_eq!(events[0].b, 384);

        crate::telemetry::set_alloc_sample_bytes(prev_stride);
        crate::telemetry::clear_global();
        // SAFETY: Global access has drained and the original layout matches this allocation.
        unsafe { std::alloc::dealloc(raw, layout) };
    }

    /// Verifies sandboxed OS-call wrappers record strictly checkout-relative reads without host
    /// absolute path leakage, allow `CLOCK_MONOTONIC` (`Rule::Own`), mark `CLOCK_REALTIME` as
    /// `NotKept::Clock`, and refuse writes inside the checkout with `EPERM`.
    #[test]
    fn test_read_wrappers_record_checkout_relative_reads_and_classify_clocks() {
        use std::ffi::CString;

        use blaze_run::oscall::ReadKind;
        use blaze_run::plan::NotKept;
        use blaze_run::result::Refusal;

        use super::test_reads::{
            finish_test_recorder, install_test_recorder, observe_clock_gettime,
            observe_closedir, observe_fstatat, observe_getenv, observe_lstat, observe_open,
            observe_openat, observe_opendir, observe_readdir, observe_stat, test_intercept,
        };

        let _guard = crate::telemetry::TEST_GLOBAL_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        for sym in [
            "open",
            "openat",
            "stat",
            "lstat",
            "fstatat",
            "opendir",
            "readdir",
            "closedir",
            "getenv",
            "clock_gettime",
        ] {
            assert!(test_intercept(sym).is_some(), "missing test_intercept for {sym}");
        }

        let pid = std::process::id();
        let root = std::env::temp_dir().join(format!("blaze-obs-root-{pid}"));
        let fixtures = root.join("fixtures");
        let temp = std::env::temp_dir().join(format!("blaze-obs-tmp-{pid}"));
        let _ = std::fs::create_dir_all(&fixtures);
        let _ = std::fs::create_dir_all(&temp);
        let file_a = fixtures.join("a.txt");
        let _ = std::fs::write(&file_a, b"hello");

        let root_str = root.to_string_lossy().into_owned();
        let temp_str = temp.to_string_lossy().into_owned();
        let file_a_c = CString::new(file_a.to_string_lossy().as_bytes()).ok();
        let fixtures_c = CString::new(fixtures.to_string_lossy().as_bytes()).ok();
        let env_c = CString::new("BLAZE_TEST_OBSERVE_VAR").ok();
        let tmpdir_c = CString::new("TMPDIR").ok();
        let (Some(file_a_c), Some(fixtures_c), Some(env_c), Some(tmpdir_c)) =
            (file_a_c, fixtures_c, env_c, tmpdir_c)
        else {
            panic!("CString construction failed");
        };

        // 1. Pure checkout-relative reads + CLOCK_MONOTONIC + TMPDIR stay kept with zero host paths!
        install_test_recorder(&root_str, &temp_str, &[]).expect("install recorder");
        // SAFETY: valid NUL-terminated paths and stack-allocated `stat`/`Timespec` structs.
        unsafe {
            use blaze_sys::Timespec;
            use blaze_sys::posix::{io, proc};
            let rdonly = io::OpenFlags::READ.bits().cast_signed();
            let fd = observe_open(file_a_c.as_ptr(), rdonly);
            if fd >= 0 {
                let _ = io::close(io::OwnedFd::from_raw(fd));
            }
            let fd2 = observe_openat(io::CWD.raw(), file_a_c.as_ptr(), rdonly);
            if fd2 >= 0 {
                let _ = io::close(io::OwnedFd::from_raw(fd2));
            }
            let mut st = proc::stat::zeroed();
            let _ = observe_stat(file_a_c.as_ptr(), &mut st);
            let _ = observe_lstat(file_a_c.as_ptr(), &mut st);
            let _ = observe_fstatat(io::CWD.raw(), file_a_c.as_ptr(), &mut st, 0);
            // Interleave closes with reads on the remaining streams.
            let dirs = core::array::from_fn::<_, 16, _>(|_| observe_opendir(fixtures_c.as_ptr()));
            for dirp in dirs.into_iter().rev() {
                assert!(!dirp.is_null());
                let _ = observe_readdir(dirp);
                assert_eq!(observe_closedir(dirp), 0);
            }
            let _ = observe_getenv(env_c.as_ptr());
            let _ = observe_getenv(tmpdir_c.as_ptr());
            let mut ts = Timespec::ZERO;
            let _ = observe_clock_gettime(io::CLOCK_MONOTONIC, &mut ts);
        }
        let Some(report) = finish_test_recorder() else { panic!("expected TestReadReport") };
        assert_eq!(report.keep, Ok(()), "checkout-relative reads + CLOCK_MONOTONIC must stay kept");
        assert!(report.refused().is_none());
        for (kind, name) in [
            (ReadKind::FileBytes, "fixtures/a.txt"),
            (ReadKind::FileStat, "fixtures/a.txt"),
            (ReadKind::DirListing, "fixtures"),
            (ReadKind::EnvVar, "BLAZE_TEST_OBSERVE_VAR"),
        ] {
            assert!(report.reads().iter().any(|read| read.kind == kind && read.name() == name));
        }
        for r in report.reads().iter() {
            assert!(!r.name().starts_with('/'), "host absolute path leaked into ReadName: {:?}", r.name());
        }

        // 2. CLOCK_REALTIME marks NotKept::Clock, and open(O_WRONLY) in checkout is refused!
        install_test_recorder(&root_str, &temp_str, &[]).expect("install recorder");
        // SAFETY: valid local `Timespec` and NUL-terminated path.
        let write_rc = unsafe {
            use blaze_sys::Timespec;
            use blaze_sys::posix::io;
            let mut ts = Timespec::ZERO;
            let _ = observe_clock_gettime(io::CLOCK_REALTIME, &mut ts);
            observe_open(file_a_c.as_ptr(), io::OpenFlags::WRITE.bits().cast_signed())
        };
        assert_eq!(write_rc, -1, "write inside checkout must be refused");
        let Some(impure) = finish_test_recorder() else { panic!("expected impure report") };
        assert_eq!(impure.keep, Err(NotKept::Clock));
        assert_eq!(
            impure.refused(),
            Some((Refusal::Write, "fixtures/a.txt"))
        );

        let _ = std::fs::remove_dir_all(&root);
        let _ = std::fs::remove_dir_all(&temp);
    }
}

/// The x86-64 hook, span and alloc stubs, run on the hardware: every register an argument can
/// be in and the stack arguments reach the body, a struct returned through the hidden pointer
/// arrives whole, spans nest, overflow and unwind, and an allocator call keeps its arguments and
/// its result.
#[cfg(all(test, unix, target_arch = "x86_64"))]
mod x64_tests {
    #[cfg(target_os = "linux")]
    #[test]
    fn observed_open_forwards_mode_for_tmpfile_but_not_directory() {
        use super::test_reads::needs_open_mode;
        use blaze_sys::posix::io::OpenFlags;

        let directory = OpenFlags::DIRECTORY.bits().cast_signed();
        assert!(!needs_open_mode(directory));
        assert!(needs_open_mode(OpenFlags::CREATE.bits().cast_signed()));
        assert!(needs_open_mode(directory | 0o20000000 | OpenFlags::WRITE.bits().cast_signed()));
    }

    use core::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

    use super::*;
    use crate::sys::Code;

    fn quad(bytes: &[u8], at: usize) -> u64 {
        u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap())
    }

    /// The stubs, mapped at the front of one page; `at(i)` is the address of the `i`th.
    struct Stubs {
        code: Code,
    }

    impl Stubs {
        fn new() -> Stubs {
            Stubs { code: Code::map(crate::sys::page().expect("a page")).expect("a mapping") }
        }

        /// Writes `bytes` as stub `i` (64 bytes apart) and returns its address.
        fn put(&mut self, i: usize, bytes: &[u8]) -> u64 {
            self.code.write(64 * i, bytes).expect("stub written");
            crate::wide(self.code.base() + 64 * i)
        }
    }

    fn hook(stubs: &mut Stubs, i: usize, slot: u32, body: u64) -> u64 {
        // SAFETY: the explicit signature coerces hook_entry to a thin function pointer.
        let bytes = hook_stub_slot(0, unsafe { crate::fn_address::<unsafe extern "C" fn()>(hook_entry) }, slot, body).expect("no reach limit");
        stubs.put(i, &bytes)
    }

    fn span(stubs: &mut Stubs, i: usize, slot: u32, body: u64) -> u64 {
        // SAFETY: the explicit signature coerces span_entry to a thin function pointer.
        let bytes = span_stub(0, unsafe { crate::fn_address::<unsafe extern "C" fn()>(span_entry) }, slot, body).expect("no reach limit");
        stubs.put(i, &bytes)
    }

    #[test]
    fn a_tagged_stub_encodes_to_known_bytes() {
        for at in [4, u64::MAX - 7] {
            assert!(hook_stub_slot(at, 0, 0, 0).is_err());
            assert!(count(at, 0x2000, 0).is_err());
        }
        let bytes = tagged_stub(0x1122_3344_5566_7788, 42, 0xbeef);
        assert_eq!(&bytes[0..7], &[0x4c, 0x8d, 0x1d, 0xf9, 0xff, 0xff, 0xff], "lea r11, [rip - 7]");
        assert_eq!(&bytes[7..13], &[0xff, 0x25, 3, 0, 0, 0], "jmp qword ptr [rip + 3]");
        assert_eq!(quad(&bytes, 16), 0x1122_3344_5566_7788, "the entry word");
        assert_eq!(quad(&bytes, TAGGED_TAG), 42, "the tag");
        for kind in [Kind::Hook, Kind::Span, Kind::Alloc] {
            assert_eq!(quad(&bytes, body_offset(kind)), 0xbeef, "the {kind:?} body word");
            assert_eq!(body_offset(kind) % 8, 0, "a body word is one aligned store");
        }
    }

    /// Eight integer arguments (six in registers, two on the stack) and eight in xmm0 to xmm7,
    /// folded so that any one changed or two swapped changes the sum.
    #[expect(clippy::too_many_arguments, reason = "every argument register is the point")]
    extern "C" fn sixteen(
        a: u64,
        b: u64,
        c: u64,
        d: u64,
        e: u64,
        f: u64,
        g: u64,
        h: u64,
        p: f64,
        q: f64,
        r: f64,
        s: f64,
        t: f64,
        u: f64,
        v: f64,
        w: f64,
    ) -> u64 {
        let mut sum = 0u64;
        for x in [a, b, c, d, e, f, g, h] {
            sum = sum.wrapping_mul(31).wrapping_add(x);
        }
        for x in [p, q, r, s, t, u, v, w] {
            sum = sum.wrapping_mul(31).wrapping_add(x.to_bits());
        }
        sum
    }

    type Sixteen = extern "C" fn(u64, u64, u64, u64, u64, u64, u64, u64, f64, f64, f64, f64, f64, f64, f64, f64) -> u64;

    /// Returned in memory: larger than 16 bytes, so its address is the hidden first argument
    /// (rdi) and comes back in rax.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    #[repr(C)]
    struct Wide {
        words: [u64; 6],
    }

    extern "C" fn wide(a: u64, b: u64, c: u64, d: u64, e: u64, p: f64) -> Wide {
        Wide { words: [a ^ e, b ^ d, c, p.to_bits(), a.wrapping_add(e), b.wrapping_mul(3)] }
    }

    type WideFn = extern "C" fn(u64, u64, u64, u64, u64, f64) -> Wide;

    /// rax ^ r10: what a body sees in the variadic count and the static chain.
    // SAFETY: read both registers before any compiler-generated prologue can modify them.
    #[unsafe(naked)]
    extern "C" fn xor_rax_r10() {
        // SAFETY: the assembly caller initializes rax and r10 and consumes the result in rax.
        core::arch::naked_asm!("xor rax, r10", "ret")
    }

    fn sixteen_args() -> (u64, u64, u64, u64, u64, u64, u64, u64, f64, f64, f64, f64, f64, f64, f64, f64) {
        (1, 2, 3, 4, 5, 6, 7, 8, 1.5, 2.5, 3.5, 4.5, 5.5, 6.5, 7.5, 8.5)
    }

    /// Through the stub at `at`: sixteen arguments, a struct returned by pointer, and rax and
    /// r10 as the caller left them.
    fn every_argument_through(at_sixteen: u64, at_wide: u64, at_xor: u64, kind: Kind) {
        let a = sixteen_args();
        let direct = sixteen(a.0, a.1, a.2, a.3, a.4, a.5, a.6, a.7, a.8, a.9, a.10, a.11, a.12, a.13, a.14, a.15);
        // SAFETY: a stub in front of `sixteen`, which it forwards every argument to.
        let call: Sixteen = unsafe { core::mem::transmute::<u64, Sixteen>(at_sixteen) };
        let through = call(a.0, a.1, a.2, a.3, a.4, a.5, a.6, a.7, a.8, a.9, a.10, a.11, a.12, a.13, a.14, a.15);
        assert_eq!(through, direct, "sixteen arguments through the {kind:?} stub");

        // SAFETY: a stub in front of `wide`; the hidden result pointer is rdi.
        let call: WideFn = unsafe { core::mem::transmute::<u64, WideFn>(at_wide) };
        assert_eq!(call(1, 2, 3, 4, 5, 9.5), wide(1, 2, 3, 4, 5, 9.5), "a struct by pointer through the {kind:?} stub");

        let (rax, r10) = (0x0123_4567_89ab_cdefu64, 0x5a5a_0000_1234_5678u64);
        let got: u64;
        // SAFETY: a stub in front of `xor_rax_r10`, which reads rax and r10 and returns in rax;
        // the C convention's clobbers cover what the stub and its entry write.
        unsafe {
            core::arch::asm!(
                "call {f}",
                f = in(reg) at_xor,
                inout("rax") rax => got,
                in("r10") r10,
                clobber_abi("C"),
            );
        }
        assert_eq!(got, rax ^ r10, "rax and r10 through the {kind:?} stub");
    }

    #[test]
    fn the_hook_stub_passes_every_argument_register_and_runs_the_hook() {
        let _guard = crate::telemetry::TEST_GLOBAL_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let mut stubs = Stubs::new();
        // SAFETY: the explicit signature coerces sixteen to a thin function pointer.
        let s = hook(&mut stubs, 0, 1, unsafe { crate::fn_address::<Sixteen>(sixteen) });
        // SAFETY: the explicit signature coerces wide to a thin function pointer.
        let w = hook(&mut stubs, 1, 2, unsafe { crate::fn_address::<WideFn>(wide) });
        // SAFETY: the explicit signature coerces xor_rax_r10 to a thin function pointer.
        let x = hook(&mut stubs, 2, 3, unsafe { crate::fn_address::<extern "C" fn()>(xor_rax_r10) });
        let hooked = HOOKED.load(Ordering::Relaxed);
        every_argument_through(s, w, x, Kind::Hook);
        assert!(HOOKED.load(Ordering::Relaxed) >= hooked + 3, "the hook ran on each call");
    }

    #[test]
    fn the_span_stub_passes_every_argument_register_and_returns_through_span_exit() {
        let _guard = crate::telemetry::TEST_GLOBAL_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let mut stubs = Stubs::new();
        // SAFETY: the explicit signature coerces sixteen to a thin function pointer.
        let s = span(&mut stubs, 0, 1, unsafe { crate::fn_address::<Sixteen>(sixteen) });
        // SAFETY: the explicit signature coerces wide to a thin function pointer.
        let w = span(&mut stubs, 1, 2, unsafe { crate::fn_address::<WideFn>(wide) });
        // SAFETY: the explicit signature coerces xor_rax_r10 to a thin function pointer.
        let x = span(&mut stubs, 2, 3, unsafe { crate::fn_address::<extern "C" fn()>(xor_rax_r10) });
        every_argument_through(s, w, x, Kind::Span);
    }

    #[test]
    fn span_exit_preserves_both_sysv_float_results() {
        #[repr(C)]
        #[derive(Debug, PartialEq)]
        struct Pair {
            first: f64,
            second: f64,
        }
        extern "C" fn pair(x: f64) -> Pair {
            Pair { first: x + 1.0, second: -x }
        }
        let _guard = crate::telemetry::TEST_GLOBAL_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let mut stubs = Stubs::new();
        // SAFETY: the explicit signature coerces pair to a thin function pointer.
        let at = span(&mut stubs, 0, 1, unsafe { crate::fn_address::<extern "C" fn(f64) -> Pair>(pair) });
        // SAFETY: the live stub forwards to pair, returning its two doubles in xmm0 and xmm1.
        let call: extern "C" fn(f64) -> Pair = unsafe { core::mem::transmute(at) };
        assert_eq!(call(3.25), pair(3.25));
    }

    /// Twelve integer arguments: six in registers and six on the caller's stack, which the
    /// span entry must leave where they are.
    #[expect(clippy::too_many_arguments, reason = "stack-passed arguments are the point")]
    extern "C" fn twelve(
        a: u64,
        b: u64,
        c: u64,
        d: u64,
        e: u64,
        f: u64,
        s0: u64,
        s1: u64,
        s2: u64,
        s3: u64,
        s4: u64,
        s5: u64,
    ) -> u64 {
        let mut sum = 0u64;
        for (k, x) in [a, b, c, d, e, f, s0, s1, s2, s3, s4, s5].into_iter().enumerate() {
            sum = sum.wrapping_add(x.wrapping_mul(2 * crate::wide(k) + 3));
        }
        sum
    }

    type Twelve = extern "C" fn(u64, u64, u64, u64, u64, u64, u64, u64, u64, u64, u64, u64) -> u64;

    static INNER: AtomicUsize = AtomicUsize::new(0);
    static RECURSE: AtomicUsize = AtomicUsize::new(0);

    extern "C" fn inner_fn(x: u64) -> u64 {
        x.wrapping_mul(3).wrapping_add(1)
    }

    extern "C" fn outer_fn(x: u64) -> u64 {
        // SAFETY: INNER is the address of a span stub in front of `inner_fn`.
        let f: extern "C" fn(u64) -> u64 = unsafe { core::mem::transmute(INNER.load(Ordering::Acquire)) };
        f(x) + 10
    }

    extern "C" fn recurse(n: u64) -> u64 {
        if n == 0 {
            return 0;
        }
        // SAFETY: RECURSE is the address of a span stub in front of `recurse`.
        let f: extern "C" fn(u64) -> u64 = unsafe { core::mem::transmute(RECURSE.load(Ordering::Acquire)) };
        1 + f(n - 1)
    }

    extern "C-unwind" fn panicking(trigger: u64) -> u64 {
        if trigger != 0 {
            // SAFETY: the spanned callee has not yet unwound or reused its return slot.
            let restored = unsafe { restore_unwind_frames() };
            assert!(restored >= 1, "the span_exit return slot is put back");
            panic!("intentional panic through a span stub");
        }
        99
    }

    #[test]
    fn spans_keep_stack_arguments_nest_overflow_and_unwind() {
        let _guard = crate::telemetry::TEST_GLOBAL_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let cap = 512u32;
        let bytes = crate::telemetry::Telemetry::bytes_for(cap).expect("bytes");
        let layout = core::alloc::Layout::from_size_align(bytes, 128).expect("layout");
        // SAFETY: a nonzero layout; freed at the end of the test.
        let raw = unsafe { std::alloc::alloc_zeroed(layout) };
        let base = core::ptr::NonNull::new(raw).expect("nonnull");
        // SAFETY: `base` is `bytes` zeroed bytes aligned to 128, live until freed below.
        let ring = unsafe { crate::telemetry::Telemetry::init(base, bytes, cap) }.expect("init");
        crate::telemetry::install_global(base, bytes).expect("install");
        let me = crate::telemetry::current_thread_id();
        let mut stubs = Stubs::new();

        // 1. Six stack arguments survive the entry and the exit.
        // SAFETY: the explicit signature coerces twelve to a thin function pointer.
        let at = span(&mut stubs, 0, 77, unsafe { crate::fn_address::<Twelve>(twelve) });
        // SAFETY: a span stub in front of `twelve`.
        let call: Twelve = unsafe { core::mem::transmute::<u64, Twelve>(at) };
        let args = (1, 2, 3, 4, 5, 6, 100, 200, 300, 400, 500, 600);
        let direct = twelve(args.0, args.1, args.2, args.3, args.4, args.5, args.6, args.7, args.8, args.9, args.10, args.11);
        assert_eq!(call(args.0, args.1, args.2, args.3, args.4, args.5, args.6, args.7, args.8, args.9, args.10, args.11), direct);
        let drain_spans = |expected: usize| {
            let mut events = [crate::telemetry::Event::EMPTY; 4];
            let mut count = 0;
            ring.drain(64, |e| {
                if e.thread == me {
                    events[count] = e;
                    count += 1;
                }
            });
            assert_eq!(count, expected, "span events: {events:?}");
            events
        };
        let events = drain_spans(2);
        assert_eq!(events[0].event_kind(), Some(crate::telemetry::EventKind::SpanEnter));
        assert_eq!(events[1].event_kind(), Some(crate::telemetry::EventKind::SpanExit));
        assert_eq!(events[0].slot_or_op, 77);
        assert_eq!(events[0].b, events[1].b, "the same SpanId enters and exits");

        // 2. outer (slot 10) calls inner (slot 20), each through its span stub.
        // SAFETY: the explicit signature coerces outer_fn to a thin function pointer.
        let outer = span(&mut stubs, 1, 10, unsafe { crate::fn_address::<extern "C" fn(u64) -> u64>(outer_fn) });
        // SAFETY: the explicit signature coerces inner_fn to a thin function pointer.
        let inner = span(&mut stubs, 2, 20, unsafe { crate::fn_address::<extern "C" fn(u64) -> u64>(inner_fn) });
        INNER.store(usize::from_ne_bytes(inner.to_ne_bytes()), Ordering::Release);
        // SAFETY: a span stub in front of `outer_fn`.
        let call: extern "C" fn(u64) -> u64 = unsafe { core::mem::transmute(outer) };
        assert_eq!(call(5), 26);
        let events = drain_spans(4);
        let kinds = events.map(|e| (e.event_kind(), e.slot_or_op));
        use crate::telemetry::EventKind::{SpanEnter, SpanExit};
        assert_eq!(kinds, [(Some(SpanEnter), 10), (Some(SpanEnter), 20), (Some(SpanExit), 20), (Some(SpanExit), 10)]);
        assert_eq!(events[1].c, events[0].b, "inner's parent is outer");

        // 3. Recursion past the shadow stack's depth computes the same and counts overflows.
        // SAFETY: the explicit signature coerces recurse to a thin function pointer.
        let rec = span(&mut stubs, 3, 30, unsafe { crate::fn_address::<extern "C" fn(u64) -> u64>(recurse) });
        RECURSE.store(usize::from_ne_bytes(rec.to_ne_bytes()), Ordering::Release);
        // SAFETY: a span stub in front of `recurse`.
        let call: extern "C" fn(u64) -> u64 = unsafe { core::mem::transmute(rec) };
        let depth = crate::wide(blaze_launch::telemetry::SHADOW_DEPTH) + 20;
        assert_eq!(call(depth), depth);
        assert!(ring.stats().shadow_overflows >= 20, "overflows are counted");

        // 4. A panic through a span is caught once its return slot is put back.
        // SAFETY: the explicit signature coerces panicking to a thin function pointer.
        let at = span(&mut stubs, 4, 40, unsafe { crate::fn_address::<extern "C-unwind" fn(u64) -> u64>(panicking) });
        // SAFETY: a span stub in front of `panicking`.
        let call: extern "C-unwind" fn(u64) -> u64 = unsafe { core::mem::transmute(at) };
        assert!(std::panic::catch_unwind(|| call(1)).is_err(), "caught through the span");
        assert!(ring.stats().unwound_spans >= 1, "the unwound span is counted");
        assert_eq!(call(0), 99, "the span stub works after the caught panic");

        crate::telemetry::clear_global();
        // SAFETY: allocated above with `layout`; the ring is no longer installed.
        unsafe { std::alloc::dealloc(raw, layout) };
    }

    static SEEN: [AtomicU64; 4] = [AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0)];

    extern "C" fn fake_alloc(size: usize, align: usize) -> *mut u8 {
        SEEN[0].store(crate::wide(size), Ordering::Relaxed);
        SEEN[1].store(crate::wide(align), Ordering::Relaxed);
        core::ptr::without_provenance_mut::<u8>(0x7000_0000_1000)
    }

    extern "C" fn fake_realloc(ptr: *mut u8, old: usize, align: usize, new: usize) -> *mut u8 {
        for (i, v) in [ptr.addr(), old, align, new].into_iter().enumerate() {
            SEEN[i].store(crate::wide(v), Ordering::Relaxed);
        }
        core::ptr::without_provenance_mut::<u8>(0x7000_0000_2000)
    }

    #[test]
    fn the_alloc_stub_keeps_the_allocators_arguments_and_result() {
        use blaze_launch::telemetry::AllocHookKind;
        let _guard = crate::telemetry::TEST_GLOBAL_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let mut stubs = Stubs::new();
        // SAFETY: the explicit signature coerces alloc_entry to a thin function pointer.
        let entry = unsafe { crate::fn_address::<unsafe extern "C" fn()>(alloc_entry) };
        // SAFETY: the explicit signature coerces fake_alloc to a thin function pointer.
        let bytes = alloc_stub(0, entry, AllocHookKind::Alloc, unsafe { crate::fn_address::<extern "C" fn(usize, usize) -> *mut u8>(fake_alloc) }).expect("stub");
        let at = stubs.put(0, &bytes);
        // SAFETY: an alloc stub in front of `fake_alloc`, `__rust_alloc`'s signature.
        let call: extern "C" fn(usize, usize) -> *mut u8 = unsafe { core::mem::transmute(at) };
        assert_eq!(call(48, 16).addr(), 0x7000_0000_1000);
        assert_eq!((SEEN[0].load(Ordering::Relaxed), SEEN[1].load(Ordering::Relaxed)), (48, 16));

        // SAFETY: the explicit signature coerces fake_realloc to a thin function pointer.
        let bytes = alloc_stub(0, entry, AllocHookKind::Realloc, unsafe { crate::fn_address::<extern "C" fn(*mut u8, usize, usize, usize) -> *mut u8>(fake_realloc) }).expect("stub");
        let at = stubs.put(1, &bytes);
        // SAFETY: an alloc stub in front of `fake_realloc`, `__rust_realloc`'s signature.
        let call: extern "C" fn(*mut u8, usize, usize, usize) -> *mut u8 = unsafe { core::mem::transmute(at) };
        assert_eq!(call(core::ptr::without_provenance_mut::<u8>(0x1234), 8, 8, 64).addr(), 0x7000_0000_2000);
        let seen: [u64; 4] = core::array::from_fn(|i| SEEN[i].load(Ordering::Relaxed));
        assert_eq!(seen, [0x1234, 8, 8, 64]);
    }
}
