//! One-shot private executable memory (`Executable`): code written once then sealed read+execute,
//! with adjacent zeroed writable data within PC-relative reach.
//!
//! Used by in-process JIT tests (`blaze-emit`, `blaze-build`) and direct native LIR comptime
//! (`blaze-ladder::direct_comptime`) without duplicating OS mapping FFI outside `blaze-launch-rt`.

use core::ptr::NonNull;

use blaze_sfi_verify::VerifiedAarch64Blob;
use blaze_sfi_verify::constants_gen::{AARCH64_HOSTCALL_LDR_BITS, AARCH64_HOSTCALL_LDR_MASK};
#[cfg(unix)]
use blaze_sys::posix::io::{MapFlags, Prot, mmap, mprotect, munmap};

use crate::sys::{SysError, flush_exec_icache, page};

/// Private memory of this process: code pages sealed `R+X`, followed immediately by `data_len`
/// writable bytes (`R+W`) in the same mapping so PC-relative addressing reaches both.
pub struct Executable {
    at: NonNull<u8>,
    code_pages: usize,
    #[cfg_attr(windows, expect(dead_code, reason = "Windows VirtualFree(MEM_RELEASE) frees the whole reservation by base pointer"))]
    len: usize,
    data: usize,
}

// SAFETY: code pages are immutable once `Executable::written` returns; data is accessed only
// through `&mut self`; nothing in the mapping is thread-bound.
unsafe impl Send for Executable {}
// SAFETY: `&self` reads only immutable addresses and sealed RX code.
unsafe impl Sync for Executable {}

impl Drop for Executable {
    fn drop(&mut self) {
        // Drop cannot return an OS release error. Retrying risks unmapping a reused address.
        // SAFETY: `at..at + len` is this `Executable`'s own private mapping; every slice borrowed
        // `self` or ended when `written`'s closure returned.
        #[cfg(unix)]
        let _ = unsafe { munmap(self.at, self.len) };
        #[cfg(windows)]
        // SAFETY: Release takes the original reservation base. Drop owns it
        // exclusively and callers of as_fn must have finished executing it.
        let _ = unsafe {
            blaze_sys::windows::memory::virtual_free(
                self.at.cast(),
                blaze_sys::windows::memory::MemFree::Release,
            )
        };
    }
}

impl Executable {
    /// Maps `code` as sealed read+execute pages followed by `data_len` zeroed writable bytes.
    pub fn new(code: &[u8], data_len: usize) -> Result<Executable, SysError> {
        Executable::written(code.len(), data_len, |out, _| out.copy_from_slice(code))
    }

    /// Maps `code_len` bytes of code and `data_len` zeroed writable bytes right after them,
    /// invokes `write(code, data)` at the exact runtime addresses, then seals the code pages
    /// `R+X` and invalidates instruction caches.
    pub fn written(
        code_len: usize,
        data_len: usize,
        write: impl FnOnce(&mut [u8], &mut [u8]),
    ) -> Result<Executable, SysError> {
        let pg = page()?;
        // The entire reservation must fit the pointer offsets and slices below.
        let invalid = SysError {
            call: "executable layout",
            errno: i32::from(blaze_sys::Errno::Inval.raw()),
            at: code_len,
            len: data_len,
        };
        let code_pages = code_len.max(1).checked_next_multiple_of(pg).ok_or(invalid)?;
        let len = data_len.checked_next_multiple_of(pg)
            .and_then(|data_pages| code_pages.checked_add(data_pages))
            .filter(|&total| total <= isize::MAX.cast_unsigned())
            .ok_or(invalid)?;
        #[cfg(unix)]
        let at = {
            // SAFETY: anonymous private mapping with no fixed address hint; replaces no existing map.
            unsafe {
                mmap(
                    None,
                    len,
                    Prot::READ | Prot::WRITE,
                    MapFlags::PRIVATE | MapFlags::ANONYMOUS,
                    None,
                    0,
                )
            }
            .map_err(|e| SysError { call: "mmap", errno: i32::from(e.raw()), at: 0, len })?
        };
        #[cfg(windows)]
        let at = {
            use blaze_sys::windows::memory::{Allocation, Protect, virtual_alloc};
            // SAFETY: null base allocates a fresh committed RW reservation owned exclusively by `exec`.
            unsafe {
                virtual_alloc(
                    core::ptr::null_mut(),
                    len,
                    Allocation::RESERVE | Allocation::COMMIT,
                    Protect::ReadWrite,
                )
            }
            .map_err(|e| SysError { call: "VirtualAlloc", errno: e.code().cast_signed(), at: 0, len })?
            .cast::<u8>()
        };
        let exec = Executable { at, code_pages, len, data: data_len };
        // SAFETY: `at..at + len` is freshly mapped RW and exclusively owned by `exec`;
        // `code_len <= code_pages` and `code_pages + data_len <= len`, so the two slices are
        // disjoint and bounded within the mapping for the duration of `write`.
        let (code_bytes, data_bytes) = unsafe {
            (
                core::slice::from_raw_parts_mut(exec.at.as_ptr(), code_len),
                core::slice::from_raw_parts_mut(exec.at.as_ptr().add(code_pages), data_len),
            )
        };
        write(code_bytes, data_bytes);
        // SAFETY: code pages are no longer mutated after `write` returns; transitioning RW -> RX
        // maintains W^X.
        #[cfg(unix)]
        unsafe { mprotect(exec.at, code_pages, Prot::READ | Prot::EXEC) }.map_err(|e| SysError {
            call: "mprotect",
            errno: i32::from(e.raw()),
            at: exec.at.addr().get(),
            len: code_pages,
        })?;
        #[cfg(windows)]
        // SAFETY: the committed reservation starts at exec.at and covers the
        // page-rounded code prefix. The write closure's borrows have ended.
        unsafe {
            blaze_sys::windows::memory::virtual_protect(
                exec.at.cast(),
                code_pages,
                blaze_sys::windows::memory::Protect::ExecuteRead,
            )
        }
        .map_err(|e| SysError {
            call: "VirtualProtect",
            errno: e.code().cast_signed(),
            at: exec.at.addr().get(),
            len: code_pages,
        })?;
        if code_len > 0 {
            flush_exec_icache(exec.at, code_len)?;
        }
        Ok(exec)
    }

    /// Virtual address of the first byte of executable code.
    pub fn code_address(&self) -> u64 {
        // Relocations and callers reconstruct executable pointers from this integer.
        crate::wide(self.at.as_ptr().expose_provenance())
    }

    /// Virtual address of the first byte of adjacent writable data.
    pub fn data_address(&self) -> u64 {
        self.code_address() + crate::wide(self.code_pages)
    }

    /// Reinterprets the sealed executable entry point at `code_address()` as a typed function
    /// pointer `F`.
    ///
    /// # Safety
    /// - `F` must be a function pointer type (`extern "C" fn(...) -> ...`) with pointer size &
    ///   alignment.
    /// - The sealed code inside this `Executable` must match `F`'s ABI and remain live while
    ///   called.
    /// - Every call must respect Rust's aliasing rules for the adjacent data,
    ///   including any outstanding borrow from `data()`. A safe function pointer
    ///   must be valid for every input permitted by its signature.
    // SAFETY: only the caller can establish the entry's signature and lifetime.
    #[inline]
    pub unsafe fn as_fn<F: Copy>(&self) -> F {
        const {
            assert!(
                core::mem::size_of::<F>() == core::mem::size_of::<*const u8>(),
                "as_fn target must have pointer size"
            );
            assert!(
                core::mem::align_of::<F>() == core::mem::align_of::<*const u8>(),
                "as_fn target must have pointer alignment"
            );
        }
        let ptr = self.at.as_ptr().cast_const();
        // SAFETY: `F` has pointer size & alignment (asserted above) and caller guarantees the
        // sealed RX code matches `F`'s ABI.
        unsafe { core::ptr::read((&raw const ptr).cast::<F>()) }
    }

    /// Mutable view of the adjacent writable data region.
    pub fn data(&mut self) -> &mut [u8] {
        // SAFETY: `at + code_pages .. at + code_pages + data` is writable and owned by `self`.
        unsafe { core::slice::from_raw_parts_mut(self.at.as_ptr().add(self.code_pages), self.data) }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum InProcessExecOutcome {
    Returned { remaining_fuel: i64 },
    Unwound,
    FuelExhausted,
    HostcallOutOfBounds { index: u16 },
    UnsupportedArch,
    MapFailed(SysError),
    /// The SFI proof does not certify the entry for execution on the host's stack.
    UnsupportedHostEntry,
    /// The entry would exceed the synchronous executor's instruction bound.
    WorkLimitExceeded,
}

const HOSTCALL_TABLE_LEN: usize = 64;

/// Run a verified stackless, hostcall-free unit entry on AArch64. General SFI entries require
/// additional confinement for stack-relative memory, hostcalls and synchronous CPU exceptions.
pub fn execute_verified_sfi_unit(
    verified: VerifiedAarch64Blob<'_>,
    fuel_budget: i64,
) -> InProcessExecOutcome {
    for &word in verified.words() {
        if word & AARCH64_HOSTCALL_LDR_MASK == AARCH64_HOSTCALL_LDR_BITS {
            let Ok(index) = u16::try_from((word >> 10) & 0x0fff) else {
                return InProcessExecOutcome::UnsupportedHostEntry;
            };
            if usize::from(index) >= HOSTCALL_TABLE_LEN {
                return InProcessExecOutcome::HostcallOutOfBounds { index };
            }
        }
    }

    #[cfg(target_arch = "aarch64")]
    {
        host_unit::execute(verified, fuel_budget)
    }
    #[cfg(not(target_arch = "aarch64"))]
    {
        let _ = fuel_budget;
        InProcessExecOutcome::UnsupportedArch
    }
}

#[cfg(target_arch = "aarch64")]
mod host_unit {
    use super::{Executable, HOSTCALL_TABLE_LEN, InProcessExecOutcome, SysError, VerifiedAarch64Blob};
    use blaze_sfi_verify::constants_gen::{
        AARCH64_BCOND_BITS, AARCH64_BRK_BITS, AARCH64_BRK_MASK, AARCH64_NOP, AARCH64_RET,
        AARCH64_SUBS_IMM_BITS, FUEL_REG,
    };

    const SLICE_LEN: usize = 1 << 16;
    const MAX_UNIT_INSTRUCTIONS: u64 = 1 << 20;
    const FUEL: u32 = u32::from_le_bytes([FUEL_REG, 0, 0, 0]);
    const FUEL_SUBS: u32 = AARCH64_SUBS_IMM_BITS | (FUEL << 5) | FUEL;
    const FUEL_SUBS_MASK: u32 = !(0xfff << 10);
    const LE_TO_EXIT: u32 = AARCH64_BCOND_BITS | (2 << 5) | 13;
    const BACK_TWO_WORDS: u32 = 0x17ff_fffe;

    /// These two shapes preserve the host stack, callee-saved registers and LR. The
    /// fuel loop is lowered to a normal return when its verified exhaustion edge is taken.
    enum HostStackUnit<'a> {
        StraightLine(&'a [u32]),
        FuelLoop(u32),
    }

    impl<'a> HostStackUnit<'a> {
        fn admit(verified: VerifiedAarch64Blob<'a>) -> Option<Self> {
            match verified.words() {
                [prefix @ .., AARCH64_RET] if prefix.iter().all(|&word| word == AARCH64_NOP) => {
                    Some(Self::StraightLine(verified.words()))
                }
                &[subs, LE_TO_EXIT, BACK_TWO_WORDS, trap]
                    if subs & FUEL_SUBS_MASK == FUEL_SUBS
                        && trap & AARCH64_BRK_MASK == AARCH64_BRK_BITS =>
                {
                    Some(Self::FuelLoop(subs))
                }
                _ => None,
            }
        }
    }

    pub(super) fn execute(verified: VerifiedAarch64Blob<'_>, mut fuel: i64) -> InProcessExecOutcome {
        let Some(unit) = HostStackUnit::admit(verified) else {
            return InProcessExecOutcome::UnsupportedHostEntry;
        };
        let Ok(budget) = u64::try_from(fuel) else {
            return InProcessExecOutcome::FuelExhausted;
        };
        let instructions = match &unit {
            HostStackUnit::StraightLine(body) => u64::try_from(body.len()).unwrap_or(u64::MAX),
            HostStackUnit::FuelLoop(subs) => {
                let charge = u64::from((subs >> 10) & 0x0fff);
                if charge == 0 {
                    return InProcessExecOutcome::UnsupportedHostEntry;
                }
                budget.div_ceil(charge).max(1).saturating_mul(3)
            }
        };
        if instructions > MAX_UNIT_INSTRUCTIONS {
            return InProcessExecOutcome::WorkLimitExceeded;
        }

        let (words, exhausts, replacement);
        match unit {
            HostStackUnit::StraightLine(body) => {
                words = body;
                exhausts = false;
            }
            HostStackUnit::FuelLoop(subs) => {
                // Preserve both relative branch targets. The former trap is reached only
                // with nonpositive fuel, and RET returns directly to the host.
                replacement = [subs, LE_TO_EXIT, BACK_TWO_WORDS, AARCH64_RET];
                words = &replacement;
                exhausts = true;
            }
        }
        let mapping = Executable::written(core::mem::size_of_val(words), 0, |bytes, _| {
            for (dst, word) in bytes.chunks_exact_mut(4).zip(words) {
                dst.copy_from_slice(&word.to_le_bytes());
            }
        });
        let entry = match mapping {
            Ok(ref code) => code.at.as_ptr(),
            Err(error) => return InProcessExecOutcome::MapFailed(error),
        };

        let Ok(layout) = core::alloc::Layout::from_size_align(SLICE_LEN, SLICE_LEN) else {
            return InProcessExecOutcome::MapFailed(SysError {
                call: "SFI tenant layout", errno: blaze_sys::Errno::Inval.raw().into(), at: 0, len: SLICE_LEN,
            });
        };
        // SAFETY: layout has nonzero size and valid alignment. The allocation remains live
        // through the entry call and is reclaimed below with the same layout.
        let Some(slice) = core::ptr::NonNull::new(unsafe { std::alloc::alloc_zeroed(layout) }) else {
            return InProcessExecOutcome::MapFailed(SysError {
                call: "allocate SFI tenant slice", errno: 0, at: 0, len: SLICE_LEN,
            });
        };
        extern "C-unwind" fn refused_hostcall() {
            crate::observe::abort_process()
        }
        let hostcalls: [extern "C-unwind" fn(); HOSTCALL_TABLE_LEN] = [refused_hostcall; HOSTCALL_TABLE_LEN];

        // SAFETY: HostStackUnit admits only NOP/RET or the exact verified fuel loop.
        // The loop only writes x27 and NZCV and reaches RET after a bounded number
        // of iterations. Neither shape accesses memory or calls a host function,
        // so no exception can unwind through this assembly. BLR supplies the live
        // return address and the mapping, slice and call table outlive the call.
        // Callee-saved x23..x27 are spilled and restored around the call using only
        // caller-saved operands so baseline-tier emission (which saves no x20..x28
        // asm operands) emits this trampoline identically to optimizing tiers.
        let remaining_fuel: i64;
        unsafe {
            core::arch::asm!(
                "sub sp, sp, #48",
                "stp x23, x24, [sp, #0]",
                "stp x25, x26, [sp, #16]",
                "str x27, [sp, #32]",
                "mov x23, x10",
                "mov x24, x11",
                "mov x25, x12",
                "mov x26, x13",
                "mov x27, x14",
                "blr x9",
                "mov x0, x27",
                "ldr x27, [sp, #32]",
                "ldp x25, x26, [sp, #16]",
                "ldp x23, x24, [sp, #0]",
                "add sp, sp, #48",
                in("x9") entry,
                in("x10") hostcalls.as_ptr(),
                in("x11") SLICE_LEN,
                in("x12") SLICE_LEN - 1,
                in("x13") slice.as_ptr(),
                in("x14") fuel,
                lateout("x0") remaining_fuel,
                clobber_abi("C"),
            );
        }
        fuel = remaining_fuel;
        // SAFETY: the unique allocation is still live and owned here, and the admitted
        // guest had no memory accesses. This uses precisely the layout used above.
        unsafe { std::alloc::dealloc(slice.as_ptr(), layout) };
        if exhausts {
            InProcessExecOutcome::FuelExhausted
        } else {
            InProcessExecOutcome::Returned { remaining_fuel: fuel }
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use blaze_sfi_verify::{SfiVerifyPolicy, verify_aarch64_blob};

        #[test]
        fn verified_ret_returns_with_its_fuel() {
            let Ok(proof) = verify_aarch64_blob(&[AARCH64_RET], SfiVerifyPolicy::Basic) else {
                panic!("verifier rejected RET");
            };
            assert_eq!(
                super::super::execute_verified_sfi_unit(proof, 42),
                InProcessExecOutcome::Returned { remaining_fuel: 42 },
            );
        }

        #[test]
        fn verified_fuel_loop_exits_without_a_hardware_exception() {
            let words = [FUEL_SUBS | (3 << 10), LE_TO_EXIT, BACK_TWO_WORDS, AARCH64_BRK_BITS];
            let Ok(proof) = verify_aarch64_blob(&words, SfiVerifyPolicy::Basic) else {
                panic!("verifier rejected the fuel loop");
            };
            for budget in [0, 3, 10] {
                assert_eq!(
                    super::super::execute_verified_sfi_unit(proof, budget),
                    InProcessExecOutcome::FuelExhausted,
                );
            }
            assert_eq!(
                super::super::execute_verified_sfi_unit(proof, i64::MAX),
                InProcessExecOutcome::WorkLimitExceeded,
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use super::Executable;

    #[test]
    fn executable_rejects_unrepresentable_layouts_before_writing() {
        let half = 1usize << (usize::BITS - 1);
        for (code, data) in [(usize::MAX, 1), (1, usize::MAX), (half, half), (1, half)] {
            let Err(error) = Executable::written(code, data, |_, _| panic!("invalid layout reached writer")) else {
                panic!("accepted invalid executable layout");
            };
            assert_eq!(error.call, "executable layout");
            assert_eq!((error.at, error.len), (code, data));
        }
    }

    #[test]
    fn executable_wx_runs_sealed_code_and_keeps_adjacent_data() {
        #[cfg(target_arch = "x86_64")]
        let code: [u8; 6] = [0xb8, 0x2a, 0x00, 0x00, 0x00, 0xc3]; // mov eax, 42; ret
        #[cfg(target_arch = "aarch64")]
        let code: [u8; 8] = {
            let mov = (0x5280_0000u32 | (42u32 << 5)).to_le_bytes();
            let ret = 0xd65f_03c0u32.to_le_bytes();
            [mov[0], mov[1], mov[2], mov[3], ret[0], ret[1], ret[2], ret[3]]
        };
        let mut exec = Executable::written(code.len(), 16, |out, data| {
            out.copy_from_slice(&code);
            data[..4].copy_from_slice(&0x1234_5678u32.to_le_bytes());
        })
        .expect("W^X Executable mapping succeeds");
        assert!(exec.data_address() > exec.code_address());
        assert_eq!(&exec.data()[..4], &0x1234_5678u32.to_le_bytes());
        // SAFETY: `code` implements `extern "C" fn() -> u32` returning 42 with no side effects.
        let func: extern "C" fn() -> u32 = unsafe { exec.as_fn() };
        assert_eq!(func(), 42);
    }
}
