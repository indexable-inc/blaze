//! One-shot private executable memory (`Executable`): code written once then sealed read+execute,
//! with adjacent zeroed writable data within PC-relative reach.
//!
//! Used by in-process JIT tests (`blaze-emit`, `blaze-build`) and direct native LIR comptime
//! (`blaze-ladder::direct_comptime`) without duplicating OS mapping FFI outside `blaze-launch-rt`.

use core::ptr::NonNull;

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
        // SAFETY: `at..at + len` is this `Executable`'s own private mapping; every slice borrowed
        // `self` or ended when `written`'s closure returned.
        #[cfg(unix)]
        let _ = unsafe { munmap(self.at, self.len) };
        #[cfg(windows)]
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
        let code_pages = code_len.max(1).next_multiple_of(pg);
        let len = code_pages + data_len.next_multiple_of(pg);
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
        self.at.addr().get() as u64
    }

    /// Virtual address of the first byte of adjacent writable data.
    pub fn data_address(&self) -> u64 {
        self.at.addr().get() as u64 + self.code_pages as u64
    }

    /// Reinterprets the sealed executable entry point at `code_address()` as a typed function
    /// pointer `F`.
    ///
    /// # Safety
    /// - `F` must be a function pointer type (`extern "C" fn(...) -> ...`) with pointer size &
    ///   alignment.
    /// - The sealed code inside this `Executable` must match `F`'s ABI and remain live while
    ///   called.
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

#[cfg(test)]
mod tests {
    use super::Executable;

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
