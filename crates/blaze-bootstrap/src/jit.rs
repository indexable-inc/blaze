//! Host side of the lazy bootstrap compiler. All mutations occur under the
//! resolver lock. Published bodies and address-taking thunks never move.
use blaze_bootstrap::cache::FnCodeCache;
use blaze_bootstrap::codegen::{self, LazyEmitKind};
use blaze_bootstrap::error::{BootstrapError, fmt_msg};
use blaze_bootstrap::front::{CompiledStatic, EntryKind, LazyBody, LazyFront};
use blaze_bootstrap::guarded::{Buffer, Text};
use blaze_bootstrap::target::TargetSpec;
use blaze_code::image::ImageError;
use blaze_code::place::{At, Words};
use blaze_code::record::{OWN_CODE, Space, Symbol, Target};
use blaze_code::tls;
use blaze_export::Tier;
use blaze_hash::{FixedState, Map, MapOpts};
use blaze_own::{Alloc, Heap, HeapArena, LinearGuard};
use blaze_tier::record::{RelocKind, place, read};
use core::sync::atomic::{AtomicUsize, Ordering};

type Result<T> = core::result::Result<T, String>;

// SAFETY: mblaze_std_shim.c uses size_t for lengths, keys and addresses,
// C bool for code, and int32_t for status. Linux AArch64 clears the cache
// with the C compiler's two-pointer builtin.
#[cfg(mblaze)]
unsafe extern "C" {
    // mblaze_sys_pal.h reads this thread's errno with no preconditions.
    safe fn mb_sys_errno() -> i32;
    #[cfg(target_os = "macos")]
    fn mb_std_jit_map(len: usize, code: bool) -> *mut u8;
    fn mb_std_jit_unmap(p: *mut u8, len: usize) -> i32;
    #[cfg(target_os = "macos")]
    fn mb_std_jit_begin();
    #[cfg(target_os = "macos")]
    fn mb_std_jit_publish(p: *mut u8, len: usize) -> i32;
    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    fn __builtin___clear_cache(start: *mut (), end: *mut ());
    fn mb_std_jit_lock();
    fn mb_std_jit_unlock();
    fn mb_std_exit(code: i32);
    fn mb_std_dlsym(name: *const u8) -> *mut u8;
    fn mb_std_jit_key(key: *mut usize, ender: usize) -> i32;
    fn mb_std_jit_delete(key: usize) -> i32;
    #[cfg(target_os = "linux")]
    fn mb_std_jit_root() -> usize;
    #[cfg(target_os = "linux")]
    fn mb_std_jit_page_size() -> usize;
}

// SAFETY: both supported LP64 libc ABIs use 64-bit off_t and size_t,
// 32-bit int for descriptors, flags and status.
#[cfg(any(not(mblaze), target_os = "linux"))]
unsafe extern "C" {
    fn mmap(addr: *mut u8, len: usize, prot: i32, flags: i32, fd: i32, offset: i64) -> *mut u8;
    fn munmap(p: *mut u8, len: usize) -> i32;
    #[cfg(target_os = "linux")]
    fn mprotect(p: *mut u8, len: usize, prot: i32) -> i32;
    #[cfg(target_os = "linux")]
    fn close(fd: i32) -> i32;
}

// SAFETY: libc abort takes no arguments and never returns, including
// when teardown fails during unwinding.
unsafe extern "C" {
    fn abort() -> !;
}

// SAFETY: these match the host loader, cache and pthread C ABIs. NativeKey
// matches pthread_key_t on each host and the destructor takes one void *.
#[cfg(not(mblaze))]
unsafe extern "C" {
    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    fn __clear_cache(start: *mut u8, end: *mut u8);
    fn dlsym(handle: *mut u8, name: *const u8) -> *mut u8;
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    fn pthread_jit_write_protect_np(enable: i32);
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    fn sys_icache_invalidate(start: *mut u8, len: usize);
    #[cfg(target_os = "linux")]
    fn getpagesize() -> i32;
    fn pthread_key_create(key: *mut NativeKey, ender: unsafe extern "C" fn(*mut u8)) -> i32;
    fn pthread_key_delete(key: NativeKey) -> i32;
}

#[cfg(any(mblaze, target_os = "macos"))]
type NativeKey = usize;
#[cfg(all(not(mblaze), target_os = "linux"))]
type NativeKey = u32;

fn lookup_name(name: &str, macos: bool) -> &str {
    if let Some(verbatim) = name.strip_prefix('\x01') {
        // Only verbatim names already include the underscore added by Darwin's dlsym.
        if macos {
            if let Some(bare) = verbatim.strip_prefix('_') {
                return bare;
            }
        }
        return verbatim;
    }
    name
}

fn external_names<'a, 's>(
    entries: &[(Symbol, &'a str)], alloc: Alloc<'s>,
) -> Result<Map<Symbol, &'a str, FixedState, Alloc<'s>>> {
    let mut names: Map<Symbol, &'a str, FixedState, Alloc<'s>> =
        Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(entries.len()) });
    for &(symbol, name) in entries {
        if let Some(prev) = names.insert(symbol, name) {
            if prev != name {
                return Err(format!("conflicting external names for {symbol}: {prev:?} and {name:?}"));
            }
        }
    }
    Ok(names)
}

// Stage 0's mb_host_var conflates absent and non-UTF-8 values. On error
// query the same libc environment for presence, without reading its bytes.
#[cfg(mblaze)]
pub(super) fn environment_absent(name: &str) -> Result<bool> {
    if name.contains('\0') {
        return Err("NUL in environment variable name".to_owned());
    }
    let address = lookup("getenv");
    if address == 0 {
        return Err("host getenv unavailable".to_owned());
    }
    let mut key = Buffer::from_slice_in(name.as_bytes(), Heap::process().alloc());
    key.push(0);
    // SAFETY: on LP64 AAPCS64 and SysV AMD64 all object pointers pass in GP
    // registers identically; Stage-0's C99 indirect call uses *const u8 / *mut u8
    // to avoid C header conflicts on char *. The validated key is NUL-terminated
    // and live during the call. No returned pointer escapes.
    unsafe {
        let query = core::mem::transmute::<usize, extern "C" fn(*const u8) -> *mut u8>(address);
        Ok(query(key.as_ptr()).is_null())
    }
}

#[cfg(mblaze)]
pub(super) enum StageInput {
    Missing,
    Directory,
    File,
}

#[cfg(mblaze)]
pub(super) fn stage_is_directory(path: &str) -> Result<bool> {
    match stage_input(path)? {
        StageInput::Missing => Err("missing stage input".to_owned()),
        StageInput::Directory => Ok(true),
        StageInput::File => Ok(false),
    }
}

// mb_os_lstat is static inline in the C shim. Use the inode64 ABI on both
// Darwin hosts (only x86_64 needs the suffix). Never open a special file.
#[cfg(mblaze)]
pub(super) fn stage_input(path: &str) -> Result<StageInput> {
    const ENOENT: i32 = 2; // Darwin and Linux.
    let mut name = path;
    while name.len() > 1 {
        if let Some(rest) = name.strip_suffix("/") {
            name = rest;
        } else if let Some(rest) = name.strip_suffix("/.") {
            name = if rest.is_empty() { "/" } else { rest };
        } else {
            break;
        }
    }
    if name.contains('\0') {
        return Err("NUL in stage path".to_owned());
    }
    #[cfg(all(target_os = "macos", target_arch = "x86_64"))]
    let address = lookup("lstat$INODE64");
    #[cfg(any(target_os = "linux", target_arch = "aarch64"))]
    let address = lookup("lstat");
    if address == 0 {
        return Err("host lstat unavailable".to_owned());
    }
    let mut key = Buffer::from_slice_in(name.as_bytes(), Heap::process().alloc());
    key.push(0);
    let mut stat = [0u64; 32];
    // SAFETY: both lstat symbols take (const char *, struct stat *) -> int.
    // On LP64 AAPCS64 and SysV AMD64 all object pointers pass identically in GP
    // registers; Stage-0's C99 indirect call uses *const u8 / *mut u64 because
    // strict C99 headers omit struct stat. The terminated path and aligned
    // 256-byte output live through the call; Darwin stat64 and both Linux stat
    // layouts fit in 144 bytes.
    unsafe {
        let query = core::mem::transmute::<usize, extern "C" fn(*const u8, *mut u64) -> i32>(address);
        if query(key.as_ptr(), stat.as_mut_ptr()) != 0 {
            // Capture errno before allocation or cleanup can overwrite it.
            let errno = mb_sys_errno();
            if errno == ENOENT {
                return Ok(StageInput::Missing);
            }
            return Err(format!("lstat failed with errno {errno}"));
        }
    }
    // Low 16 bits of st_mode on little-endian hosts. See blaze-sys
    // posix/proc/status.rs (byte 4) and linux/task.rs (bytes 24 and 16).
    #[cfg(target_os = "macos")]
    let mode = {
        let [first, ..] = stat;
        first >> 32
    };
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    let [_, _, _, mode, ..] = stat;
    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    let [_, _, mode, ..] = stat;
    match mode & 0xf000 {
        0x4000 => Ok(StageInput::Directory),
        0x8000 => Ok(StageInput::File),
        _ => Err("refusing link or special file".to_owned()),
    }
}

fn lookup(name: &str) -> usize {
    if name.contains('\0') {
        return 0;
    }
    let mut bytes = Buffer::from_slice_in(name.as_bytes(), Heap::process().alloc());
    bytes.push(0);
    // SAFETY: bytes remains NUL terminated and live throughout dlsym.
    unsafe {
        #[cfg(mblaze)]
        { mb_std_dlsym(bytes.as_ptr()).expose_provenance() }
        #[cfg(not(mblaze))]
        {
            let handle = if cfg!(target_os = "macos") { -2isize } else { 0 };
            let default = core::ptr::without_provenance_mut::<u8>(handle.cast_unsigned());
            dlsym(default, bytes.as_ptr()).expose_provenance()
        }
    }
}

// On Apple Silicon one branch span makes every hot patch a single aligned
// instruction. Leave room for nearby data within RIP-relative (x86-64)
// or ADRP (AArch64) reach, including on Linux with 64 KiB pages.
#[cfg(target_os = "macos")]
const CODE_BYTES: usize = 128 << 20;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const CODE_BYTES: usize = 512 << 20;
#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
const CODE_BYTES: usize = 2usize << 30;
const DATA_BYTES: usize = 256 << 20;

struct Slab {
    code: bool,
    base: usize,
    next: usize,
    end: usize,
    #[cfg(target_os = "linux")]
    page: usize,
    #[cfg(target_os = "linux")]
    writer: usize,
    published: usize,
}

impl Slab {
    // A guest can still be executing an earlier function on the same 64 KiB
    // page. Flipping exec to RW would SIGSEGV that thread, while dedicating a
    // page to each lazy demand exhausts the slab. Two shared memfd mappings
    // keep exec permanently RX and writer PROT_NONE outside the locked copy.
    // This packs functions densely with O(1) VMAs and no ambient write access.
    #[cfg(target_os = "linux")]
    fn linux_code(len: usize, page: usize) -> Result<Self> {
        // Both Linux hosts are LP64. Stage 0 checks usize -> i64 against
        // UINT64_MAX, so enforce the signed off_t limit before conversion.
        if len > usize::MAX / 2 {
            return Err(format!("JIT memfd length {len} exceeds off_t"));
        }
        let file_len = crate::len64(len).cast_signed();
        // Strict C99 Stage-0 headers may hide these libc declarations.
        let create = lookup("memfd_create");
        let truncate = lookup("ftruncate");
        if create == 0 || truncate == 0 {
            return Err("Linux JIT requires memfd_create and ftruncate".to_owned());
        }
        const JIT_MFD_CLOEXEC: u32 = 1;
        const JIT_MAP_SHARED: i32 = 1;
        const JIT_PROT_NONE: i32 = 0;
        const JIT_RX: i32 = 5;
        // SAFETY: both supported Linux LP64 ABIs use unsigned int (u32), 64-bit
        // off_t (i64), and identical GP register passing for const char * vs
        // *const u8 (Stage-0's C99 indirect call avoids strict-C99 header gaps).
        // The name is NUL-terminated and both views cover the file at offset 0.
        // Only MAP_FAILED means no mapping. On rejection unmap even a
        // successful mapping at address zero and close the owned fd once.
        unsafe {
            let create_fd = core::mem::transmute::<usize, extern "C" fn(*const u8, u32) -> i32>(create);
            let resize_fd = core::mem::transmute::<usize, extern "C" fn(i32, i64) -> i32>(truncate);
            let fd = create_fd(b"blaze-jit\0".as_ptr(), JIT_MFD_CLOEXEC);
            if fd < 0 {
                return Err("JIT memfd_create failed".to_owned());
            }
            if resize_fd(fd, file_len) != 0 {
                let rc = close(fd);
                return Err(format!("JIT ftruncate failed for {len} bytes (close={rc})"));
            }
            // Map writer first to keep exec near the subsequent data slab.
            let writer_ptr = mmap(core::ptr::null_mut(), len, JIT_PROT_NONE, JIT_MAP_SHARED, fd, 0);
            let writer = writer_ptr.expose_provenance();
            if writer == usize::MAX || writer == 0 || writer.checked_add(len).is_none() {
                let rc = close(fd);
                let unmap = if writer == usize::MAX { 0 } else { munmap(writer_ptr, len) };
                return Err(format!("invalid JIT writer mapping {writer:#x} for {len} bytes (close={rc}, munmap={unmap})"));
            }
            let exec_ptr = mmap(core::ptr::null_mut(), len, JIT_RX, JIT_MAP_SHARED, fd, 0);
            let base = exec_ptr.expose_provenance();
            let rc = close(fd);
            if base != usize::MAX && base != 0 && rc == 0 {
                if let Some(end) = base.checked_add(len) {
                    return Ok(Self { code: true, base, next: base, end, page, writer, published: base });
                }
            }
            let writer_rc = munmap(writer_ptr, len);
            let exec_rc = if base == usize::MAX { 0 } else { munmap(exec_ptr, len) };
            Err(format!("JIT exec mmap or close failed (address={base:#x}, bytes={len}, close={rc}, writer munmap={writer_rc}, exec munmap={exec_rc})"))
        }
    }

    fn new(len: usize, code: bool) -> Result<Self> {
        if len == 0 {
            return Err("empty JIT slab".to_owned());
        }
        #[cfg(target_os = "linux")]
        let page = {
            // Stage-0's C headers do not declare personality. Query the
            // current flags before creating any readable writable mapping.
            let address = lookup("personality");
            if address == 0 {
                return Err("JIT cannot query Linux personality".to_owned());
            }
            // SAFETY: libc personality(unsigned long), with the read-only
            // query argument. Both supported Linux ABIs use 64-bit long.
            let flags = unsafe {
                let query = core::mem::transmute::<usize, extern "C" fn(usize) -> i32>(address);
                query(0xffff_ffffusize)
            };
            if flags == -1 {
                return Err("JIT Linux personality query failed".to_owned());
            }
            const READ_IMPLIES_EXEC: i32 = 0x0040_0000;
            if flags & READ_IMPLIES_EXEC != 0 {
                return Err("JIT requires READ_IMPLIES_EXEC to be disabled".to_owned());
            }
            // SAFETY: both functions return the host page size without inputs.
            #[cfg(mblaze)]
            let size = unsafe { mb_std_jit_page_size() };
            #[cfg(not(mblaze))]
            let size = usize::try_from(unsafe { getpagesize() })
                .map_err(|_| "negative JIT page size".to_owned())?;
            if size < 16 || !size.is_power_of_two() || len % size != 0 {
                return Err(format!("invalid JIT slab length {len} for page size {size}"));
            }
            size
        };
        #[cfg(target_os = "linux")]
        if code {
            return Self::linux_code(len, page);
        }
        // SAFETY: anonymous private mapping, no existing address replaced.
        // Darwin reserves page zero, so the Stage-0 Darwin shim can safely
        // use null for MAP_FAILED. Linux must distinguish these outcomes.
        let base = unsafe {
            #[cfg(all(mblaze, target_os = "macos"))]
            {
                let ptr = mb_std_jit_map(len, code);
                if ptr.is_null() { usize::MAX } else { ptr.expose_provenance() }
            }
            #[cfg(any(not(mblaze), target_os = "linux"))]
            {
                let mac = cfg!(target_os = "macos");
                let flags = if mac { 0x1002 } else { 0x22 };
                let jit = mac && code;
                mmap(core::ptr::null_mut(), len, if jit { 7 } else { 3 },
                    flags | if jit { 0x800 } else { 0 }, -1, 0).expose_provenance()
            }
        };
        if base == usize::MAX {
            return Err(format!("JIT mmap failed (code={code}, bytes={len})"));
        }
        let end = match base.checked_add(len) {
            Some(end) if base != 0 => end,
            Some(_) | None => {
                // SAFETY: mmap succeeded, but this range cannot back a Rust pointer.
                #[cfg(mblaze)]
                let rc = unsafe { mb_std_jit_unmap(core::ptr::with_exposed_provenance_mut::<u8>(base), len) };
                #[cfg(not(mblaze))]
                let rc = unsafe { munmap(core::ptr::with_exposed_provenance_mut::<u8>(base), len) };
                return Err(format!("invalid JIT mapping {base:#x} for {len} bytes (munmap={rc})"));
            }
        };
        Ok(Self {
            code, base, next: base, end,
            #[cfg(target_os = "linux")]
            page,
            #[cfg(target_os = "linux")]
            writer: 0,
            published: base,
        })
    }

    fn reserve(&mut self, len: usize, align: usize) -> Result<usize> {
        if !align.is_power_of_two() {
            return Err(format!("invalid JIT alignment {align}"));
        }
        let at = self.next.checked_add(align - 1)
            .ok_or_else(|| format!("JIT alignment overflow at {align}"))? & !(align - 1);
        if at > self.end || len > self.end - at {
            return Err(format!("JIT slab exhausted at {} bytes (need {len})", self.next - self.base));
        }
        let end = at + len;
        #[cfg(target_os = "linux")]
        let end = if self.code {
            // The slab ends on a page boundary, so padding always fits.
            end.checked_add(15).ok_or_else(|| "JIT code padding overflow".to_owned())? & !15
        } else { end };
        self.next = end;
        Ok(at)
    }

    fn write(&self, at: usize, bytes: &[u8]) -> Result<()> {
        if at < self.published || at > self.next || bytes.len() > self.next - at {
            return Err(format!("JIT write outside reserved range at {at:#x}"));
        }
        if bytes.is_empty() {
            return Ok(());
        }
        // SAFETY: the session serializes initialization of reserved bytes from
        // disjoint staging buffers. Data stays RW. macOS x86-64 MAP_JIT stays
        // RWX with coherent instruction fetch. On Apple Silicon only this
        // thread switches to write mode, restores execute mode immediately
        // after the copy and invalidates the copied instruction range.
        unsafe {
            #[cfg(target_os = "linux")]
            if self.code {
                // Both aliases have page-aligned bases and checked ends.
                // Round offsets before translating into the writer mapping.
                let offset = at - self.base;
                let first = offset & !(self.page - 1);
                let last = (offset + bytes.len()).checked_add(self.page - 1)
                    .ok_or_else(|| "JIT writer page rounding overflow".to_owned())? & !(self.page - 1);
                if last > self.end - self.base {
                    return Err("JIT writer range exceeds mapping".to_owned());
                }
                let dst = core::ptr::with_exposed_provenance_mut::<u8>(self.writer + offset);
                let lo = self.writer + first;
                let pages = core::ptr::with_exposed_provenance_mut::<u8>(lo);
                let len = last - first;
                let rc = mprotect(pages, len, 3);
                if rc == 0 {
                    core::ptr::copy_nonoverlapping(bytes.as_ptr(), dst, bytes.len());
                }
                // Even a failed mprotect could have changed some pages.
                // Never unwind or return to guest code with a writable alias.
                if mprotect(pages, len, 0) != 0 {
                    abort();
                }
                if rc != 0 {
                    return Err(format!("JIT mprotect RW failed at {lo:#x} for {len} bytes"));
                }
                return Ok(());
            }
            let dst = core::ptr::with_exposed_provenance_mut::<u8>(at);
            #[cfg(target_os = "macos")]
            if !self.code {
                core::ptr::copy_nonoverlapping(bytes.as_ptr(), dst, bytes.len());
                return Ok(());
            }
            #[cfg(all(mblaze, target_os = "macos"))]
            mb_std_jit_begin();
            #[cfg(all(not(mblaze), target_os = "macos", target_arch = "aarch64"))]
            pthread_jit_write_protect_np(0);
            core::ptr::copy_nonoverlapping(bytes.as_ptr(), dst, bytes.len());
            #[cfg(all(not(mblaze), target_os = "macos", target_arch = "aarch64"))]
            {
                pthread_jit_write_protect_np(1);
                sys_icache_invalidate(dst, bytes.len());
            }
            #[cfg(all(mblaze, target_os = "macos"))]
            if mb_std_jit_publish(dst, bytes.len()) != 0 {
                return Err("JIT code publication failed".to_owned());
            }
        }
        Ok(())
    }

    fn store(&self, at: usize, value: usize) -> Result<()> {
        if self.code || at < self.base || at > self.next
            || core::mem::size_of::<usize>() > self.next - at
            || at % core::mem::align_of::<AtomicUsize>() != 0
        {
            return Err(format!("invalid JIT atomic slot at {at:#x}"));
        }
        // SAFETY: the entire aligned word lies in the live RW data mapping.
        // Slot updates after initialization use atomic stores exclusively.
        unsafe { (*core::ptr::with_exposed_provenance::<AtomicUsize>(at)).store(value, Ordering::Release) }
        Ok(())
    }

    // Flush the executable addresses of the entire batch before exposing
    // any of its entry points through a release store.
    fn publish(&mut self) -> Result<()> {
        let start = self.published;
        if !self.code || start > self.next || self.next > self.end {
            return Err("invalid JIT code publication range".to_owned());
        }
        if self.next > start {
            #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
            // SAFETY: the range belongs to the live RX mapping. Stage-0
            // uses the same compiler builtin as its C publication shim.
            unsafe {
                #[cfg(mblaze)]
                __builtin___clear_cache(
                    core::ptr::with_exposed_provenance_mut::<()>(start),
                    core::ptr::with_exposed_provenance_mut::<()>(self.next),
                );
                #[cfg(not(mblaze))]
                __clear_cache(
                    core::ptr::with_exposed_provenance_mut::<u8>(start),
                    core::ptr::with_exposed_provenance_mut::<u8>(self.next),
                );
            }
            self.published = self.next;
        }
        Ok(())
    }
}

impl Drop for Slab {
    fn drop(&mut self) {
        // SAFETY: after guest shutdown the session exclusively owns the
        // original mapping and, for Linux code, its full-length writer alias.
        unsafe {
            #[cfg(mblaze)]
            let rc = mb_std_jit_unmap(core::ptr::with_exposed_provenance_mut::<u8>(self.base), self.end - self.base);
            #[cfg(not(mblaze))]
            let rc = munmap(core::ptr::with_exposed_provenance_mut::<u8>(self.base), self.end - self.base);
            #[cfg(target_os = "linux")]
            let writer_rc = if self.code {
                munmap(core::ptr::with_exposed_provenance_mut::<u8>(self.writer), self.end - self.base)
            } else { 0 };
            #[cfg(target_os = "macos")]
            let writer_rc = 0;
            if rc != 0 || writer_rc != 0 {
                // Drop may already be unwinding.
                abort();
            }
        }
    }
}

#[cfg(target_arch = "aarch64")]
fn words(insns: &[u32]) -> Buffer<'static, u8> {
    let mut out = Buffer::with_capacity_in(insns.len() * 4, Heap::process().alloc());
    for word in insns {
        out.extend_from_slice(&word.to_le_bytes());
    }
    out
}

#[cfg(target_arch = "aarch64")]
fn branch(from: usize, to: usize) -> Result<u32> {
    let delta = i128::from(crate::len64(to)) - i128::from(crate::len64(from));
    if delta % 4 != 0 || delta < -(1 << 27) || delta >= 1 << 27 {
        return Err(format!("invalid JIT branch from {from:#x} to {to:#x}"));
    }
    let imm = u32::try_from((delta >> 2) & 0x03ffffff)
        .map_err(|_| "invalid JIT branch immediate".to_owned())?;
    Ok(0x14000000 | imm)
}

#[cfg(target_arch = "aarch64")]
fn dispatch(ctx: usize, resolver: usize) -> Buffer<'static, u8> {
    // [sp, +80) x0..x9 (including indirect result x8), +80 fp/lr,
    // [+96, +224) q0..q7. Pair immediates are in register-sized units.
    let mut out = words(&[
        0xd10383ff, // sub sp, sp, #224
        0xa90007e0, 0xa9010fe2, 0xa90217e4, 0xa9031fe6, 0xa90427e8, 0xa9057bfd,
        0xad0307e0, 0xad040fe2, 0xad0517e4, 0xad061fe6,
        0x58000260, // 11: ldr x0, [pc + (30-11)*4]
        0x2a1003e1, // mov w1, w16
        0x58000271, // 13: ldr x17, [pc + (32-13)*4]
        0xd63f0220, // blr x17
        0xaa0003f0, // mov x16, x0
        0xad4307e0, 0xad440fe2, 0xad4517e4, 0xad461fe6,
        0xa94007e0, 0xa9410fe2, 0xa94217e4, 0xa9431fe6, 0xa94427e8, 0xa9457bfd,
        0x910383ff, 0xd61f0200, // add sp, sp, #224; br x16
        0xd503201f, 0xd503201f,
    ]);
    out.extend_from_slice(&ctx.to_le_bytes());
    out.extend_from_slice(&resolver.to_le_bytes());
    out
}

#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
const SLOW_ENTRY: usize = 20;
#[cfg(any(target_arch = "x86_64", target_os = "linux"))]
const SLOW_ENTRY: usize = 16;

#[cfg(target_arch = "aarch64")]
fn stub(at: usize, slot: usize, common: usize, id: u32) -> Result<Buffer<'static, u8>> {
    // Only Darwin patches a running stub. Reserve a NOP for the B so the
    // exchange never replaces an ADRP while another core is executing it.
    let slow = at.checked_add(SLOW_ENTRY).ok_or_else(|| "JIT stub overflow".to_owned())?;
    let jump = slow.checked_add(8).ok_or_else(|| "JIT branch address overflow".to_owned())?;
    let page = blaze_code::a64::adrp(0x90000011, crate::len64(slow - 16), crate::len64(slot), Symbol([0; 32]))
        .map_err(|err| format!("stub GOT: {err}"))?;
    let slot_offset = u32::try_from(slot & 4095).map_err(|_| "invalid JIT slot offset".to_owned())?;
    let mut insns = [blaze_code::a64::NOP; 8];
    let first = (SLOW_ENTRY - 16) / 4;
    let body = insns.get_mut(first..first + 7).ok_or_else(|| "invalid JIT stub layout".to_owned())?;
    body.copy_from_slice(&[
        page, 0x91000231 | (slot_offset << 10), // adrp/add x17
        0xc8dffe31, 0xd61f0220, // ldar x17,[x17]; br x17
        0x52800010 | ((id & 0xffff) << 5), 0x72a00010 | ((id >> 16) << 5),
        branch(jump, common)?,
    ]);
    Ok(words(&insns))
}

#[cfg(target_arch = "x86_64")]
fn dispatch(ctx: usize, resolver: usize) -> Buffer<'static, u8> {
    // SysV: seven pushes align rsp before call, including variadic AL.
    let mut out = Buffer::from_slice_in(&[0x50,0x57,0x56,0x52,0x51,0x41,0x50,0x41,0x51,
        0x48,0x81,0xec,128,0,0,0], Heap::process().alloc());
    for i in 0..8u8 {
        out.extend_from_slice(&[0xf3,0x0f,0x7f,0x44 | (i << 3),0x24,i * 16]);
    }
    out.extend_from_slice(&[0x44,0x89,0xde,0x48,0xbf]); // esi=r11d, rdi=ctx
    out.extend_from_slice(&ctx.to_le_bytes());
    out.extend_from_slice(&[0x48,0xb8]);
    out.extend_from_slice(&resolver.to_le_bytes());
    out.extend_from_slice(&[0xff,0xd0,0x49,0x89,0xc3]); // call rax; r11=rax
    for i in 0..8u8 {
        out.extend_from_slice(&[0xf3,0x0f,0x6f,0x44 | (i << 3),0x24,i * 16]);
    }
    out.extend_from_slice(&[0x48,0x81,0xc4,128,0,0,0,
        0x41,0x59,0x41,0x58,0x59,0x5a,0x5e,0x5f,0x58,0x41,0xff,0xe3]);
    out
}

#[cfg(target_arch = "x86_64")]
fn stub(at: usize, slot: usize, common: usize, id: u32) -> Result<Buffer<'static, u8>> {
    let disp = i32::try_from(i128::from(crate::len64(slot)) - i128::from(crate::len64(at)) - 6)
        .map_err(|_| "JIT GOT beyond RIP-relative range".to_owned())?;
    let jump = i32::try_from(i128::from(crate::len64(common)) - i128::from(crate::len64(at)) - 27)
        .map_err(|_| "JIT dispatcher beyond RIP-relative range".to_owned())?;
    let mut out = Buffer::with_capacity_in(32, Heap::process().alloc());
    out.extend_from_slice(&[0xff,0x25]); // jmp [rip+disp32]
    out.extend_from_slice(&disp.to_le_bytes());
    out.resize(SLOW_ENTRY, 0x90);
    out.extend_from_slice(&[0x41,0xbb]); // mov r11d,id
    out.extend_from_slice(&id.to_le_bytes());
    out.push(0xe9);
    out.extend_from_slice(&jump.to_le_bytes());
    out.resize(32, 0x90);
    Ok(out)
}

fn veneer(target: usize) -> Buffer<'static, u8> {
    #[cfg(target_arch = "aarch64")]
    let mut out = words(&[0x58000050, 0xd61f0200]);
    #[cfg(target_arch = "x86_64")]
    let mut out = Buffer::from_slice_in(&[0xff,0x25,2,0,0,0,0x90,0x90], Heap::process().alloc());
    out.extend_from_slice(&target.to_le_bytes());
    out
}

#[derive(Clone, Copy, Default, Debug)]
pub(super) struct Stats {
    pub(super) compiled_fns: usize,
    pub(super) stub_allocs: usize,
    pub(super) resolutions: usize,
    pub(super) cache_hits: usize,
    pub(super) cache_misses: usize,
    pub(super) fast_direct: usize,
    pub(super) fast_emitted: usize,
    pub(super) opt_fallback: usize,
    pub(super) opt_requested: usize,
    #[cfg(all(test, not(mblaze)))]
    waiters: usize,
    external_syms: usize,
}

impl Stats {
    // Disjoint outcomes for successfully installed functions, including cache hits.
    fn record(&mut self, kind: LazyEmitKind) {
        self.compiled_fns += 1;
        match kind {
            LazyEmitKind::CacheHit => self.cache_hits += 1,
            LazyEmitKind::FastDirect => self.fast_direct += 1,
            LazyEmitKind::FastEmit => self.fast_emitted += 1,
            LazyEmitKind::OptFallback => self.opt_fallback += 1,
            LazyEmitKind::OptRequested => self.opt_requested += 1,
        }
    }
}

#[cfg(all(test, not(mblaze)))]
static LAST: std::sync::Mutex<Option<Stats>> = std::sync::Mutex::new(None);

#[cfg(all(test, not(mblaze)))]
pub(super) fn last_stats() -> Stats {
    let stats = crate::must_ok(LAST.lock(), "lock JIT stats");
    crate::must_some(*stats, "missing JIT stats")
}

#[derive(Clone, Copy)]
struct Binding {
    value: usize,
    word: usize,
    call: usize,
}

impl Binding {
    fn callable(&self, target: Target) -> bool {
        (target.space == Space::Func || target.space.is_outside())
            && self.value != 0 && (!cfg!(target_arch = "aarch64") || self.value % 4 == 0)
    }
}

struct Imports<'a> {
    bindings: Map<Target, Binding, FixedState, Alloc<'a>>,
    added: Buffer<'a, Target>,
    // Tier requests one value per non-local direct relocation in record
    // order, followed by relro words. A target can be both called and taken
    // by address, so never substitute a veneer for every use of a symbol.
    branches: Buffer<'a, (usize, Target, usize)>,
    ordinal: usize,
}

impl Words for Imports<'_> {
    fn word(&mut self, target: Target, call: bool) -> core::result::Result<u64, ImageError> {
        let b = self.bindings.get(&target).ok_or(ImageError::Unbound { target })?;
        // A missing weak import may be loaded as a null pointer, but its
        // non-null GOT slot must never make a call to address zero valid.
        if call && !b.callable(target) {
            return Err(ImageError::Unbound { target });
        }
        Ok(crate::len64(if call { b.call } else { b.word }))
    }

    fn value(&mut self, target: Target) -> core::result::Result<u64, ImageError> {
        let b = self.bindings.get(&target).ok_or(ImageError::Unbound { target })?;
        let current = self.ordinal;
        self.ordinal += 1;
        if let Some(&(index, expected, addr)) = self.branches.last() {
            if current == index {
                if target != expected { return Err(ImageError::Unbound { target }); }
                self.branches.pop();
                return Ok(crate::len64(addr));
            }
        }
        Ok(crate::len64(b.value))
    }
}

#[derive(Clone, Copy)]
enum FnState {
    Uncompiled,
    Compiling,
    Ready(usize),
}

struct Function {
    symbol: Symbol,
    stub: usize,
    slot: usize,
    state: FnState,
}

struct JitSession<'s, 'a> {
    entry: EntryKind,
    front: &'s mut dyn LazyFront<'a>,
    cache: Option<&'s dyn FnCodeCache>,
    tier: Tier,
    // Delete the pthread key before unmapping its destructor or descriptor.
    tls: Option<Tls>,
    code: Slab,
    data: Slab,
    common: usize,
    functions: Buffer<'a, Function>,
    // Discovered static batches not yet materialized, retained across failed
    // prepare() batches so front-end discovery never desynchronizes on retry.
    pending_statics: Buffer<'a, Buffer<'a, CompiledStatic<'a>>>,
    imports: Imports<'a>,
    stats: Stats,
}

impl<'s, 'a> JitSession<'s, 'a> {
    // Under the resolver lock only the final publication can expose this
    // batch. Undo just its new bindings and reservations on placement error.
    fn batch<T>(&mut self, build: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        let code = self.code.next;
        let data = self.data.next;
        let common = self.common;
        let functions = self.functions.len();
        let stats = self.stats;
        let count = self.tls.as_ref().map(|t: &Tls| t.count);
        self.imports.added.clear();
        let result = match build(self) {
            Ok(value) => match self.code.publish() {
                Ok(()) => Ok(value),
                Err(err) => Err(err),
            },
            Err(err) => Err(err),
        };
        self.imports.branches.clear();
        self.imports.ordinal = 0;
        if result.is_err() {
            while let Some(target) = self.imports.added.pop() {
                self.imports.bindings.remove(&target);
            }
            while self.functions.len() > functions {
                self.functions.pop();
            }
            if let Some(n) = count {
                if let Some(t) = self.tls.as_mut() {
                    t.count = n;
                }
            } else {
                self.tls = None;
            }
            self.stats = stats;
            self.common = common;
            self.data.next = data;
            self.code.next = code;
        } else {
            self.imports.added.clear();
        }
        result
    }

    fn bind(&mut self, target: Target, value: usize, lazy: Option<usize>) -> Result<()> {
        use blaze_hash::hash_map::Entry;
        let entry = match self.imports.bindings.entry(target) {
            Entry::Occupied(_) => return Err(format!("duplicate JIT definition {target:?}")),
            Entry::Vacant(entry) => entry,
        };
        let word = self.data.reserve(8, 8)?;
        self.data.store(word, value)?;
        let binding = Binding { value, word, call: lazy.unwrap_or(word) };
        entry.insert(binding);
        self.imports.added.push(target);
        Ok(())
    }

    fn address(&mut self, target: Target, name: Option<&str>) -> Result<usize> {
        if let Some(binding) = self.imports.bindings.get(&target) {
            return Ok(binding.value);
        }
        let symbol = target.symbol;
        match target.space {
            Space::Func => {
                let id = u32::try_from(self.functions.len()).map_err(|_| "JIT id overflow".to_owned())?;
                #[cfg(all(target_arch = "aarch64", target_os = "linux"))]
                if self.code.next - self.common >= (120 << 20) {
                    let near = self.code.reserve(16, 16)?;
                    // Preserve w16 (id) across the jump to the shared dispatcher.
                    self.code.write(near, &words(&[0x58000051, 0xd61f0220]))?;
                    self.code.write(near + 8, &self.common.to_le_bytes())?;
                    self.common = near;
                }
                let at = self.code.reserve(32, 16)?;
                let slot = self.data.reserve(8, 8)?;
                self.code.write(at, &stub(at, slot, self.common, id)?)?;
                // This private slot is unreachable until batch publication.
                self.data.store(slot, at + SLOW_ENTRY)?;
                self.bind(target, at, Some(slot))?;
                self.functions.push(Function { symbol, stub: at, slot, state: FnState::Uncompiled });
                self.stats.stub_allocs += 1;
                Ok(at)
            }
            Space::Outside | Space::WeakOutside => {
                let name = name.ok_or_else(|| format!("missing external name for {symbol}"))?;
                if name.as_bytes().contains(&0) || Symbol::of_name(name) != symbol {
                    return Err(format!("invalid external symbol {name:?}"));
                }
                let addr = if name == "blaze_poll_page" {
                    // Fast-tier loop back-edges emit a direct load from `blaze_poll_page`.
                    // The bootstrap JIT does not arm OSR mid-loop, so a readable zeroed page
                    // carved from `self.data` (within `adrp`/`pc32` reach of `self.code`)
                    // satisfies every safepoint poll with zero faults.
                    let page = self.data.reserve(4096, 4096)?;
                    // A failed batch may have used this range for other data.
                    self.data.write(page, &[0; 4096])?;
                    page
                } else {
                    lookup(lookup_name(name, cfg!(target_os = "macos")))
                };
                if addr == 0 && target.space == Space::Outside {
                    return Err(format!("dlsym could not resolve {name}"));
                }
                self.bind(target, addr, None)?;
                self.stats.external_syms += 1;
                Ok(addr)
            }
            Space::Static | Space::Vtable | Space::Tls => Err(format!("missing JIT data {target:?}")),
        }
    }

    fn install(&mut self, symbol: Symbol, bytes: &[u8]) -> Result<usize> {
        self.batch(|s: &mut Self| s.place_record(symbol, bytes))
    }

    fn place_record(&mut self, symbol: Symbol, bytes: &[u8]) -> Result<usize> {
        self.imports.branches.clear();
        self.imports.ordinal = 0;
        let view = read(bytes).map_err(|err| format!("JIT record {symbol}: {err:?}"))?;
        // A record may end in literal data. Require one full instruction at entry.
        let min_instruction = if view.is_x86_64() { 1 } else { 4 };
        if view.code().len() < min_instruction || view.is_x86_64() != cfg!(target_arch = "x86_64") {
            return Err(format!("empty, truncated or wrong-architecture JIT body {symbol}"));
        }
        let code_align = 1usize.checked_shl(u32::from(view.code_align()))
            .ok_or_else(|| format!("JIT code alignment overflow for {symbol}"))?;
        let relro_align = 1usize.checked_shl(u32::from(view.relro_align()))
            .ok_or_else(|| format!("JIT relro alignment overflow for {symbol}"))?;
        let code = self.code.reserve(view.code().len(), code_align)?;
        let relro = self.data.reserve(view.relro().len(), relro_align)?;
        for i in 0..view.targets() {
            let target = view.target(i);
            self.address(target, view.name(target.symbol))?;
        }
        // Only out-of-range branches need extension. All other
        // relocation arithmetic and instruction validation belongs to tier.
        let mut ordinal = 0;
        for i in 0..view.relocs() {
            let r = view.reloc(i);
            let direct = match r.kind {
                RelocKind::Branch26 => true,
                RelocKind::Pc32 => r.at > 0 && matches!(view.code().get(crate::index(r.at) - 1).copied(), Some(0xe8 | 0xe9)),
                RelocKind::GotPage21 | RelocKind::GotPageOff12 | RelocKind::GotPc32 => continue,
                RelocKind::Page21 | RelocKind::PageOff12 { .. } | RelocKind::Abs64 => false,
            };
            // x86 RIP is four bytes past the displacement. A local branch
            // may name an instruction inside this record. Other calls must
            // land exactly on an entry, including when a veneer is needed:
            // tier applies the original addend to the veneer address.
            let entry_addend: i64 = if r.kind == RelocKind::Pc32 { -4 } else { 0 };
            let target_index = crate::index(r.target);
            if target_index >= view.targets() {
                if direct {
                    let offset = i128::from(r.addend) - i128::from(entry_addend);
                    let last = i128::from(crate::len64(view.code().len() - min_instruction));
                    if r.target != OWN_CODE || offset < 0 || offset > last {
                        return Err(format!("invalid local branch at {} in {symbol}", r.at));
                    }
                }
                continue;
            }
            let target = view.target(target_index);
            if direct {
                let binding = self.imports.bindings.get(&target)
                    .ok_or_else(|| format!("unbound JIT target {target:?}"))?;
                if r.addend != entry_addend || !binding.callable(target) {
                    return Err(format!("invalid branch target {target:?} at {} in {symbol}", r.at));
                }
                let addr = binding.value;
                let delta = i128::from(crate::len64(addr)) + i128::from(r.addend)
                    - i128::from(crate::len64(code)) - i128::from(r.at);
                let limit = if r.kind == RelocKind::Branch26 { 1i128 << 27 } else { 1i128 << 31 };
                if delta < -limit || delta >= limit {
                    let near = self.code.reserve(16, 16)?;
                    self.code.write(near, &veneer(addr))?;
                    self.imports.branches.push((ordinal, target, near));
                }
            }
            ordinal += 1;
        }
        self.imports.branches.reverse();
        let scratch = Heap::process().alloc();
        let mut text = Buffer::from_elem_in(0u8, view.code().len(), scratch);
        let mut data = Buffer::from_elem_in(0u8, view.relro().len(), scratch);
        place(&view, symbol, At { code: crate::len64(code), relro: crate::len64(relro) },
            &mut self.imports, &mut text, &mut data).map_err(|err| format!("{err}"))?;
        if !self.imports.branches.is_empty() {
            return Err(format!("unapplied branch veneer in {symbol}"));
        }
        self.data.write(relro, &data)?;
        self.code.write(code, &text)?;
        Ok(code)
    }

    fn materialize(&mut self, batches: &[Buffer<'a, CompiledStatic<'a>>]) -> Result<()> {
        let mut total = 0usize;
        for batch in batches {
            total = total.checked_add(batch.len()).ok_or_else(|| "JIT static count overflow".to_owned())?;
        }
        let mut addresses = Buffer::with_capacity_in(total, Heap::process().alloc());
        // Assign every address first, including cyclic static initializers.
        for batch in batches {
            for row in batch.as_slice() {
                let at = self.data.reserve(row.bytes.len().max(1), crate::index(row.align))?;
                addresses.push(at);
                let value = if row.space == Space::Tls {
                    self.ensure_tls()?;
                    let t = self.tls.as_mut().ok_or_else(|| "missing JIT TLS descriptor".to_owned())?;
                    if crate::len64(t.count) >= tls::CAP { return Err("JIT TLS table full".to_owned()); }
                    let index = t.count;
                    t.count += 1;
                    let len = crate::len64(row.bytes.len());
                    self.data.write(t.desc + tls::DESC_BYTES + index * tls::ROW_BYTES,
                        &tls::var_row(len, u64::from(row.align), crate::len64(at), len))?;
                    index
                } else { at };
                self.bind(Target { space: row.space, symbol: row.symbol }, value, None)?;
            }
        }
        let mut idx = 0usize;
        for batch in batches {
            for row in batch.as_slice() {
                let at = *addresses.get(idx).ok_or_else(|| format!("missing JIT address for {}", row.symbol))?;
                idx += 1;
                self.data.write(at, row.bytes.as_slice())?;
                let outside = if !row.outside.is_empty() {
                    Some(external_names(row.outside.as_slice(), *self.imports.bindings.allocator())?)
                } else {
                    None
                };
                let mut next = 0usize;
                for word in row.words.iter() {
                    let off = crate::index(word.at);
                    if off < next || off > row.bytes.len() || row.bytes.len() - off < 8 {
                        return Err(format!("bad relocation at {off} in {}", row.symbol));
                    }
                    next = off + 8;
                    let base = if let Some(target) = word.target {
                        if target.space == Space::Tls {
                            return Err(format!("static {} holds a thread-local address", row.symbol));
                        }
                        let mut name: Option<&str> = None;
                        if matches!(target.space, Space::Outside | Space::WeakOutside) {
                            if let Some(names) = &outside {
                                name = names.get(&target.symbol).copied();
                            }
                        }
                        self.address(target, name)?
                    } else { at };
                    let value = u64::try_from(i128::from(crate::len64(base)) + i128::from(word.addend))
                        .map_err(|_| format!("relocation address overflow at {off} in {}", row.symbol))?;
                    self.data.write(at + off, &value.to_le_bytes())?;
                }
            }
        }
        Ok(())
    }

    fn prepare(&mut self, id: usize, symbol: Symbol) -> Result<LazyBody<'a>> {
        let mut body = self.front.lower_one(symbol).map_err(|err| format!("{err}"))?;
        if !body.statics.is_empty() {
            let empty = Buffer::with_capacity_in(0, *self.imports.bindings.allocator());
            self.pending_statics.push(core::mem::replace(&mut body.statics, empty));
        }
        if body.function.symbol != symbol {
            return Err(format!("wrong instance lowered for {symbol}"));
        }
        if id == 0 {
            use blaze_lir::Ty;
            use blaze_lir::func::{Conv, ParamKind, SigId};
            let view = body.function.func.view();
            let sig = view.try_sig(SigId(view.head.sig))
                .ok_or_else(|| "invalid JIT entry signature".to_owned())?;
            let valid = match self.entry {
                EntryKind::CMain => matches!(sig.params, [argc, argv]
                    if argc.ty == Ty::I32.0 && argv.ty == Ty::PTR.0)
                    && matches!(sig.rets, [status] if status.ty == Ty::I32.0),
                EntryKind::RustMain => sig.params.is_empty() && sig.rets.is_empty(),
            };
            if !valid || !matches!(Conv::from_byte(sig.conv), Some(Conv::C)) || sig.bits != 0
                || sig.params.iter().chain(sig.rets).any(|p| !matches!(ParamKind::from_byte(p.kind), Some(ParamKind::Value)))
            {
                return Err("run requires fn main() or C main(i32, argv) -> i32".to_owned());
            }
        }
        // A static initializer may create callable stubs or TLS helpers.
        // Publish that batch before any other resolver can see the bindings.
        if !self.pending_statics.is_empty() {
            let empty = Buffer::new_in(*self.imports.bindings.allocator());
            let pending = core::mem::replace(&mut self.pending_statics, empty);
            let materialized = self.batch(|s: &mut Self| s.materialize(&pending));
            if materialized.is_err() {
                self.pending_statics = pending;
                materialized?;
            }
            if let Some(t) = &self.tls {
                let offset = usize::try_from(tls::DESC_COUNT)
                    .map_err(|_| "invalid JIT TLS count offset".to_owned())?;
                self.data.store(t.desc + offset, t.count)?;
            }
        }
        let f = self.functions.get_mut(id).ok_or_else(|| format!("unknown JIT function {id}"))?;
        f.state = FnState::Compiling;
        Ok(body)
    }

    fn complete(&mut self, id: usize, symbol: Symbol, bytes: &[u8], kind: LazyEmitKind) -> Result<usize> {
        let addr = self.install(symbol, bytes)?;
        let f = self.functions.get_mut(id).ok_or_else(|| format!("missing installed JIT function {id}"))?;
        // install flushed the executable range. The stub pairs this release
        // with LDAR on AArch64 or the ordered indirect load on x86-64.
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        let jump = branch(f.stub, addr)?;
        self.data.store(f.slot, addr)?;
        f.state = FnState::Ready(addr);
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            // SAFETY: this live 16-byte-aligned MAP_JIT stub starts with
            // a NOP. AArch64 permits concurrent replacement of NOP by B.
            // The old path still loads the released slot. Only this thread
            // enables writes and it restores protection before invalidation.
            unsafe {
                #[cfg(mblaze)]
                mb_std_jit_begin();
                #[cfg(not(mblaze))]
                pthread_jit_write_protect_np(0);
                let stub = core::ptr::with_exposed_provenance_mut::<u8>(f.stub);
                (*stub.cast::<core::sync::atomic::AtomicU32>()).store(jump, Ordering::Release);
                #[cfg(mblaze)]
                if mb_std_jit_publish(stub, 4) != 0 {
                    // The live stub has already been patched and cannot be rolled back.
                    abort();
                }
                #[cfg(not(mblaze))]
                {
                    pthread_jit_write_protect_np(1);
                    sys_icache_invalidate(stub, 4);
                }
            }
        }
        self.stats.record(kind);
        Ok(addr)
    }
}

struct Tls {
    key: NativeKey,
    desc: usize,
    count: usize,
}

impl Drop for Tls {
    fn drop(&mut self) {
        // SAFETY: key created once below, never shared with another session.
        unsafe {
            #[cfg(mblaze)]
            let rc = mb_std_jit_delete(self.key);
            #[cfg(not(mblaze))]
            let rc = pthread_key_delete(self.key);
            // A live key could call into unmapped code. Never unwind from
            // teardown, even during another panic.
            if rc != 0 {
                abort();
            }
        }
    }
}

#[cfg(all(target_os = "linux", not(mblaze)))]
fn hosted_root() -> Result<u64> {
    // Self-hosted ELF binaries reserve the second of two trailing PT_TLS
    // words for an embedded runtime. Never use the host's own root.
    // SAFETY: Linux LP64 getauxval takes and returns unsigned long.
    unsafe extern "C" { fn getauxval(tag: usize) -> usize; }
    // SAFETY: AT_PHDR, AT_PHENT, AT_PHNUM delimit the kernel's immutable
    // program headers for this ELF64 executable.
    unsafe {
        let base = core::ptr::with_exposed_provenance::<u64>(getauxval(3));
        if !base.is_null() && getauxval(4) == 56 && !cfg!(blaze_stage0_rustc) {
            let words = getauxval(5).checked_mul(7)
                .ok_or_else(|| "ELF program header count overflow".to_owned())?;
            if base.addr() % core::mem::align_of::<u64>() != 0 || words > (usize::MAX / 2) / 8
                || base.addr().checked_add(words * 8).is_none()
            {
                return Err("invalid ELF program header range".to_owned());
            }
            // SAFETY: the kernel supplies the contiguous table above. Its
            // aligned extent fits isize and cannot wrap the address space.
            for ph in core::slice::from_raw_parts(base, words).chunks_exact(7) {
                let &[kind, _, _, _, _, size, align] = ph else {
                    return Err("invalid ELF program header length".to_owned());
                };
                if kind & 0xffff_ffff != 7 { continue; }
                if size < tls::ELF_TLS_ROOT_MEMSZ || size % 8 != 0 || !align.is_power_of_two() {
                    break;
                }
                #[cfg(target_arch = "aarch64")]
                if let Some(offset) = tls::aarch64_hosted_root_offset_from_pt_tls(size, align) {
                    return Ok(offset);
                }
                #[cfg(target_arch = "x86_64")]
                {
                    let mask = align.max(16) - 1;
                    let total = size.checked_add(mask)
                        .ok_or_else(|| "ELF TLS alignment overflow".to_owned())? & !mask;
                    return Ok((size - 8).wrapping_sub(total));
                }
            }
        }
    }
    Err("host lacks Blaze's reserved ELF TLS slot".to_owned())
}

impl JitSession<'_, '_> {
    fn ensure_tls(&mut self) -> Result<()> {
        if self.tls.is_some() { return Ok(()); }
        let capacity = usize::try_from(tls::CAP)
            .map_err(|_| "JIT TLS capacity exceeds address space".to_owned())?;
        let desc = self.data.reserve(tls::DESC_BYTES + tls::ROW_BYTES * capacity, 16)?;
        self.bind(Target { space: Space::Static, symbol: codegen::tls_descriptor() }, desc, None)?;
        let arena = HeapArena::new();
        let (getter, ender) = codegen::tls_records(TargetSpec::host_default(), arena.alloc())
            .map_err(|err| format!("{err}"))?;
        let destructor = self.place_record(codegen::tls_ender(), &ender)?;
        let get = self.place_record(codegen::tls_getter(), &getter)?;
        self.bind(Target { space: Space::Func, symbol: codegen::tls_getter() }, get, None)?;
        #[cfg(all(target_os = "linux", not(mblaze)))]
        let root = hosted_root()? | tls::ROOT_OWN;
        #[cfg(all(target_os = "linux", mblaze))]
        // SAFETY: offset of the shim's private static TLS word.
        let root = unsafe { crate::len64(mb_std_jit_root()) } | tls::ROOT_OWN;
        let mut key: NativeKey = 0;
        // SAFETY: the generated ender has pthread's void(void*) ABI. Key
        // creation never calls it. Only the getter can set a non-null value,
        // and the lock keeps both helpers private until batch publication.
        // A failed batch deletes the unused key before recycling its code.
        let rc = unsafe {
            #[cfg(mblaze)]
            { mb_std_jit_key(&mut key, destructor) }
            #[cfg(not(mblaze))]
            { pthread_key_create(&mut key, core::mem::transmute::<usize, unsafe extern "C" fn(*mut u8)>(destructor)) }
        };
        if rc != 0 { return Err(format!("pthread_key_create failed ({rc})")); }
        let tls = Tls { key, desc, count: 0 };
        #[cfg(any(mblaze, target_os = "macos"))]
        let key_word = crate::len64(key);
        #[cfg(all(not(mblaze), target_os = "linux"))]
        let key_word = u64::from(key);
        #[cfg(target_os = "macos")]
        let root = key_word.checked_mul(8).ok_or_else(|| "JIT TLS key overflow".to_owned())?;
        self.data.write(desc, &tls::descriptor(key_word, root, 0, tls::CAP, crate::len64(desc + tls::DESC_BYTES)))?;
        self.tls = Some(tls);
        Ok(())
    }
}

#[cfg(not(mblaze))]
static RESOLVER: std::sync::Mutex<()> = std::sync::Mutex::new(());

#[cfg(mblaze)]
struct ResolverGuard;

#[cfg(mblaze)]
impl Drop for ResolverGuard {
    fn drop(&mut self) {
        // SAFETY: locked constructs one guard per successful acquisition
        // and keeps it on the acquiring thread until the callback ends.
        unsafe { mb_std_jit_unlock() };
    }
}

// SAFETY: ctx must point to a live, stationary session accessed exclusively
// through this function for the entire duration of guest execution.
unsafe fn locked<'s, 'a, T>(
    ctx: *mut JitSession<'s, 'a>, f: impl FnOnce(&mut JitSession<'s, 'a>) -> T,
) -> T {
    #[cfg(not(mblaze))]
    let _guard = match RESOLVER.lock() {
        Ok(guard) => guard,
        // LinearGuard may need the arena lock while unwinding. Preserve
        // the original panic and leave the mutex poisoned for later calls.
        Err(poison) if std::thread::panicking() => poison.into_inner(),
        Err(_) => std::process::abort(),
    };
    #[cfg(mblaze)]
    let _guard = {
        // SAFETY: the shim acquires its process-wide mutex or aborts.
        unsafe { mb_std_jit_lock() };
        ResolverGuard
    };
    // SAFETY: no session borrow escapes the protected callback.
    f(unsafe { &mut *ctx })
}

enum Demand<'s, 'a> {
    Ready(usize),
    Wait,
    Emit(LazyBody<'a>, Option<&'s dyn FnCodeCache>, Tier),
}

// SAFETY: same session lifetime and exclusive access contract as locked.
unsafe fn resolve_one(ctx: *mut JitSession<'_, '_>, id: usize) -> Result<usize> {
    let mut first = true;
    let (body, cache, tier) = loop {
        // SAFETY: only owned snapshots and the shared Sync cache leave the lock.
        let demand = unsafe {
            locked(ctx, |session| -> Result<Demand<'_, '_>> {
                if first {
                    session.stats.resolutions = session.stats.resolutions.checked_add(1)
                        .ok_or_else(|| "JIT resolution counter overflow".to_owned())?;
                }
                // Published function IDs never move or disappear. Batch rollback
                // removes only private stubs appended after this lookup.
                let f = session.functions.get(id).ok_or_else(|| format!("unknown JIT function {id}"))?;
                match f.state {
                    FnState::Ready(addr) => Ok(Demand::Ready(addr)),
                    FnState::Compiling => {
                        #[cfg(all(test, not(mblaze)))]
                        if first { session.stats.waiters += 1; }
                        Ok(Demand::Wait)
                    }
                    FnState::Uncompiled => {
                        let body = session.prepare(id, f.symbol)?;
                        Ok(Demand::Emit(body, session.cache, session.tier))
                    }
                }
            })
        }?;
        match demand {
            Demand::Ready(addr) => return Ok(addr),
            Demand::Emit(body, cache, tier) => break (body, cache, tier),
            Demand::Wait => {
                first = false;
                #[cfg(not(mblaze))]
                std::thread::yield_now();
                #[cfg(mblaze)]
                core::hint::spin_loop();
            }
        }
    };

    // The snapshot never crosses threads. Reading its frozen columns and
    // directories touches no allocator, but destruction uses the front's bump.
    // Stage-0 captures by pointer without disarming outer drop flags; take out
    // of an Option inside each locked callback so neither path double-drops.
    let mut pending = Some(LinearGuard::new(body, move |body| {
        let mut body = Some(body);
        // SAFETY: this resolver owns the Compiling state until commit or error.
        unsafe {
            locked(ctx, |session| {
                if let Some(f) = session.functions.get_mut(id) {
                    f.state = FnState::Uncompiled;
                }
                drop(body.take());
            });
        }
    }));
    let scratch = HeapArena::new();
    let (bytes, kind) = codegen::emit_one_record(
        &**pending.as_ref().ok_or_else(|| "missing pending JIT body".to_owned())?,
        TargetSpec::host_default(), cache, tier, scratch.alloc(),
    ).map_err(|err| format!("{err}"))?;
    // SAFETY: reacquire before touching any session data or dropping the body.
    // Other installs may have moved both the functions vector and code cursor.
    unsafe {
        locked(ctx, |session| {
            // Clear the claim before disarming cleanup or running fallible
            // installation. Only complete can publish Ready under this lock.
            let claimed = session.functions.get_mut(id).ok_or_else(|| format!("unknown JIT function {id}"))?;
            claimed.state = FnState::Uncompiled;
            let symbol = claimed.symbol;
            let guard = pending.take().ok_or_else(|| "missing pending JIT body".to_owned())?;
            drop(LinearGuard::dismiss(guard));
            session.complete(id, symbol, bytes.as_slice(), kind)
        })
    }
}

// Guest frames cannot unwind through this C ABI. Native Rust aborts if a
// panic escapes resolve, and mblaze aborts directly in mb_std_panic.
// SAFETY: only the dispatcher may call this with its embedded live context.
unsafe extern "C" fn resolve(ctx: *mut u8, id: u32) -> usize {
    // SAFETY: run embeds its live session pointer in the dispatcher and
    // accesses it only under the resolver lock while the guest can run.
    let result = unsafe { resolve_one(ctx.cast::<JitSession<'_, '_>>(), crate::index(id)) };
    match result {
        Ok(addr) => addr,
        Err(err) => {
            drop(super::write_err(&format!("blaze-bootstrap: JIT function {id}: {err}\n")));
            finish(1)
        }
    }
}

fn finish(code: i32) -> ! {
    #[cfg(mblaze)]
    {
        // SAFETY: the shim exits the process and consumes no borrowed data.
        unsafe {
            mb_std_exit(code);
            abort()
        }
    }
    #[cfg(not(mblaze))]
    std::process::exit(code)
}

pub(super) fn run<'a>(
    front: &mut dyn LazyFront<'a>, entry: Symbol, kind: EntryKind, bin: &str,
    args: &[Text<'_>], cache: Option<&dyn FnCodeCache>, opt: bool, trace: bool, alloc: Alloc<'a>,
) -> core::result::Result<i32, BootstrapError<'a>> {
    let start = move || -> Result<i32> {
        let mut session = JitSession {
            entry: kind,
            tier: if opt { Tier::Optimized } else { Tier::Fast },
            front, cache, code: Slab::new(CODE_BYTES, true)?, data: Slab::new(DATA_BYTES, false)?,
            common: 0, functions: Buffer::new_in(alloc), pending_statics: Buffer::new_in(alloc), stats: Stats::default(), tls: None,
            imports: Imports {
                bindings: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
                added: Buffer::new_in(alloc), branches: Buffer::new_in(alloc), ordinal: 0,
            },
        };
        // SAFETY: on both supported LP64 ABIs the dispatcher embeds a
        // one-word C function pointer, called with resolve's exact signature.
        let resolver = unsafe {
            core::mem::transmute::<unsafe extern "C" fn(*mut u8, u32) -> usize, usize>(resolve)
        };
        session.common = session.code.reserve(160, 16)?;
        let ctx = &raw mut session;
        let common = dispatch(ctx.expose_provenance(), resolver);
        if common.len() > 160 {
            return Err("JIT dispatcher exceeds reserved space".to_owned());
        }
        // SAFETY: initialize through the same pointer used by guest callbacks.
        let main: usize = unsafe {
            locked(ctx, |s| -> Result<usize> {
                s.code.write(s.common, &common)?;
                s.batch(|jit: &mut JitSession<'_, '_>| {
                    jit.address(Target { space: Space::Func, symbol: entry }, None)
                })
            })
        }?;
        let count = args.len().checked_add(1).ok_or_else(|| "guest argument count overflow".to_owned())?;
        let argc = i32::try_from(count).map_err(|_| "too many guest arguments".to_owned())?;
        let mut strings = Buffer::with_capacity_in(count, alloc);
        for arg in core::iter::once(bin).chain(args.iter().map(|arg| arg.as_str())) {
            if arg.as_bytes().contains(&0) { return Err("NUL in guest argument".to_owned()); }
            let mut bytes = Buffer::from_slice_in(arg.as_bytes(), alloc);
            bytes.push(0);
            strings.push(bytes);
        }
        let mut argv: Buffer<'_, *mut u8> = Buffer::with_capacity_in(count + 1, alloc);
        for string in strings.iter_mut() {
            argv.push(string.as_mut_ptr());
        }
        argv.push(core::ptr::null_mut());
        // SAFETY: the published stub preserves C arguments and results.
        // The resolver checks the selected entry ABI before tail transfer.
        // C main may modify argv and its strings. Both remain exclusively
        // lent to the guest, with a trailing null and no further growth.
        // Production exits with the session live. Test guests must join
        // all threads and leave no callbacks before returning.
        let code = unsafe {
            match kind {
                EntryKind::CMain => {
                    let call = core::mem::transmute::<usize, extern "C" fn(i32, *mut *mut u8) -> i32>(main);
                    call(argc, argv.as_mut_ptr())
                }
                EntryKind::RustMain => {
                    let call = core::mem::transmute::<usize, extern "C" fn()>(main);
                    call();
                    0
                }
            }
        };
        if trace || cfg!(test) {
            // SAFETY: detached guest threads can still resolve during shutdown.
            let mut stats = unsafe { locked(ctx, |s| s.stats) };
            if let Some(cache) = cache {
                stats.cache_misses = cache.stats().misses;
            }
            if trace {
                drop(super::write_err(&format!(
                    "blaze-bootstrap: jit compiled={} fast_direct={} fast_emitted={} opt_fallback={} opt_requested={} cache_hits={} cache_misses={}\n",
                    stats.compiled_fns, stats.fast_direct, stats.fast_emitted, stats.opt_fallback,
                    stats.opt_requested, stats.cache_hits, stats.cache_misses,
                )));
            }
            #[cfg(all(test, not(mblaze)))]
            {
                *crate::must_ok(LAST.lock(), "lock JIT stats") = Some(stats);
            }
        }
        // A detached guest thread or atexit callback may still enter a stub.
        // Keep the process-owned compiler world and mappings alive through exit.
        #[cfg(not(test))]
        finish(code);
        #[cfg(test)]
        {
            Ok(code)
        }
    };
    start().map_err(|err| BootstrapError::Emit(fmt_msg(format_args!("JIT: {err}"), alloc)))
}

#[cfg(test)]
#[test]
fn external_names_index_unique_symbols_and_reject_conflicts() {
    let arena = HeapArena::new();
    let strlen = Symbol::of_name("strlen");
    let puts = Symbol::of_name("puts");
    let entries = [(strlen, "strlen"), (puts, "puts"), (strlen, "strlen")];
    let names = crate::must_ok(external_names(&entries, arena.alloc()), "identical names may repeat");
    assert_eq!(names.get(&strlen).copied(), Some("strlen"));
    assert_eq!(names.get(&puts).copied(), Some("puts"));
    assert!(names.get(&Symbol::of_name("absent")).is_none());
    assert!(external_names(&[(strlen, "strlen"), (strlen, "puts")], arena.alloc()).is_err());
}

#[cfg(test)]
#[test]
fn lookup_name_strips_only_verbatim_macho_prefixes() {
    assert_eq!(lookup("strlen\0suffix"), 0);
    assert_eq!(lookup_name("_strlen", true), "_strlen");
    assert_eq!(lookup_name("\x01_strlen", true), "strlen");
    assert_eq!(lookup_name("\x01__strlen", true), "_strlen");
    assert_eq!(lookup_name("\x01strlen", true), "strlen");
    assert_eq!(lookup_name("\x01_strlen", false), "_strlen");
    assert_eq!(lookup_name("_strlen", false), "_strlen");
}

#[cfg(all(test, not(mblaze)))]
mod tests {
    use super::{
        Alloc, AtomicUsize, BootstrapError, Buffer, EntryKind, FixedState, FnCodeCache, FnState,
        HeapArena, Imports, JitSession, LazyBody, LazyEmitKind, LazyFront, Map, MapOpts, Ordering,
        SLOW_ENTRY, Slab, Space, Stats, Symbol, Target, Tier, dispatch, locked, lookup, resolve,
        resolve_one, stub, veneer,
    };
    #[cfg(target_arch = "aarch64")]
    use super::branch;
    #[cfg(target_os = "linux")]
    use super::{TargetSpec, codegen, read};
    use blaze_bootstrap::cache::{FnCacheKey, FnCacheStats};
    use blaze_bootstrap::front::CompiledFn;
    use blaze_lir::builder::Variadic;
    use blaze_lir::func::Conv;
    use blaze_lir::{BlockKind, Builder, Full};
    use blaze_typeck::ItemKey;
    use std::sync::{Mutex, mpsc};
    use std::time::Duration;

    struct TestFront<'a> {
        alloc: Alloc<'a>,
        lowered: usize,
    }

    impl<'a> LazyFront<'a> for TestFront<'a> {
        fn lower_one(&mut self, symbol: Symbol) -> core::result::Result<LazyBody<'a>, BootstrapError<'a>> {
            let alloc = self.alloc;
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
            b.set_signature(sig);
            let block = b.create_block(BlockKind::Normal);
            b.begin(block);
            b.ret(&[]);
            self.lowered += 1;
            let mut items = Buffer::with_capacity_in(2, alloc);
            if self.lowered == 1 {
                // Fail inside emit_one_record before consulting the cache.
                items.push((symbol, ItemKey(1)));
                items.push((symbol, ItemKey(2)));
            }
            Ok(LazyBody {
                function: CompiledFn {
                    symbol, display_name: "entry", export_c_name: None,
                    func: crate::must_ok(b.finish_verified(), "verify test function"),
                    traps: &[], statics: &[],
                    thread_locals: &[], vtables: &[], foreign: &[],
                },
                items,
                functions: Buffer::with_capacity_in(0, alloc),
                static_names: Buffer::with_capacity_in(0, alloc),
                tls_names: Buffer::with_capacity_in(0, alloc),
                vtable_names: Buffer::with_capacity_in(0, alloc),
                statics: Buffer::with_capacity_in(0, alloc),
                positions: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            })
        }
    }

    struct PausedCache {
        entered: mpsc::Sender<()>,
        release: Mutex<mpsc::Receiver<()>>,
        resumed: core::sync::atomic::AtomicBool,
        misses: AtomicUsize,
        stores: AtomicUsize,
    }

    impl FnCodeCache for PausedCache {
        fn get<'a>(&self, _key: &FnCacheKey, _alloc: Alloc<'a>) -> Option<(Buffer<'a, u8>, usize)> {
            if self.misses.fetch_add(1, Ordering::Relaxed) == 0 {
                crate::must_ok(self.entered.send(()), "signal cache lookup");
                // Let a lock regression fail the waiter assertion instead of
                // blocking the owner forever or panicking across the guest ABI.
                let resumed = crate::must_ok(self.release.lock(), "lock cache receiver")
                    .recv_timeout(Duration::from_secs(5))
                    .is_ok();
                self.resumed.store(resumed, Ordering::Relaxed);
            }
            None
        }

        fn put(&self, _key: &FnCacheKey, _bytes: &[u8]) {
            self.stores.fetch_add(1, Ordering::Relaxed);
        }

        fn stats(&self) -> FnCacheStats {
            FnCacheStats {
                misses: self.misses.load(Ordering::Relaxed),
                stores: self.stores.load(Ordering::Relaxed),
                ..FnCacheStats::default()
            }
        }
    }

    #[test]
    fn failed_emit_releases_claim_and_two_guest_calls_share_unlocked_emission() {
        let arena = HeapArena::new();
        let alloc = arena.alloc();
        let mut front = TestFront { alloc, lowered: 0 };
        let (entered, lookup) = mpsc::channel();
        let (resume, release) = mpsc::channel();
        let cache = PausedCache {
            entered, release: Mutex::new(release),
            resumed: core::sync::atomic::AtomicBool::new(false),
            misses: AtomicUsize::new(0), stores: AtomicUsize::new(0),
        };
        let mut session = JitSession {
            entry: EntryKind::RustMain, front: &mut front, cache: Some(&cache), tier: Tier::Fast,
            code: crate::must_ok(Slab::new(1 << 20, true), "map code slab"),
            data: crate::must_ok(Slab::new(1 << 20, false), "map data slab"),
            common: 0, functions: Buffer::new_in(alloc), pending_statics: Buffer::new_in(alloc), stats: Stats::default(), tls: None,
            imports: Imports {
                bindings: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
                added: Buffer::new_in(alloc), branches: Buffer::new_in(alloc), ordinal: 0,
            },
        };
        session.common = crate::must_ok(session.code.reserve(160, 16), "reserve dispatcher");
        let target = Target { space: Space::Func, symbol: Symbol([1; 32]) };
        let entry = crate::must_ok(session.address(target, None), "allocate entry stub");
        let other = Target { space: Space::Func, symbol: Symbol([2; 32]) };
        crate::must_ok(session.address(other, None), "allocate second stub");
        let ctx = &raw mut session;
        let common = dispatch(ctx.expose_provenance(), (resolve as *const ()).expose_provenance());
        // SAFETY: no guest can run yet, and the session stays in place until join.
        unsafe {
            locked(ctx, |s| {
                crate::must_ok(s.code.write(s.common, &common), "write dispatcher");
                crate::must_ok(s.code.publish(), "publish dispatcher");
                // Fail after writing a new stub and recording a veneer. The
                // retry below must see only the original two functions.
                let before = (s.code.next, s.data.next);
                let extra = Target { space: Space::Func, symbol: Symbol([3; 32]) };
                let failed = s.batch(|jit| {
                    let stub = jit.address(extra, None)?;
                    jit.imports.branches.push((0, extra, stub));
                    jit.bind(target, stub, None)
                });
                assert!(failed.unwrap_err().contains("duplicate JIT definition"));
                assert_eq!((s.code.next, s.data.next), before);
                assert_eq!(s.code.published, before.0);
                assert_eq!(s.functions.len(), 2);
                assert!(s.imports.branches.is_empty());
                assert!(!s.imports.bindings.contains_key(&extra));
                assert_eq!(s.imports.bindings[&target].value, entry);
            });
            let error = resolve_one(ctx, 0).unwrap_err();
            assert!(error.contains("conflicting declarations"));
            assert!(locked(ctx, |s| matches!(s.functions[0].state, FnState::Uncompiled)));
        }

        // SAFETY: TestFront lowers the entry with this exact ABI. All concurrent
        // access to the session goes through the resolver lock until both return.
        let call = unsafe { core::mem::transmute::<usize, extern "C" fn()>(entry) };
        std::thread::scope(|scope| {
            let first = scope.spawn(move || call());
            crate::must_ok(lookup.recv_timeout(Duration::from_secs(5)), "wait for cache lookup");
            let second = scope.spawn(move || call());
            // SAFETY: the locked resolver is the only access to the live session.
            // A different function must be able to install and advance the code
            // cursor while the owner of the entry is still inside cache.get.
            crate::must_ok(unsafe { resolve_one(ctx, 1) }, "resolve independent function");
            loop {
                // SAFETY: both guest callers use the same locked session.
                let stats = unsafe { locked(ctx, |s| s.stats) };
                if stats.waiters != 0 || stats.compiled_fns >= 2 { break; }
                std::thread::yield_now();
            }
            crate::must_ok(resume.send(()), "resume cache lookup");
            crate::must_ok(first.join(), "join first guest");
            crate::must_ok(second.join(), "join second guest");
        });
        assert!(cache.resumed.load(Ordering::Relaxed));
        assert_eq!(session.stats.waiters, 1);
        assert_eq!(session.stats.compiled_fns, 2);
        assert_eq!(session.stats.fast_emitted + session.stats.fast_direct, 2);
        assert_eq!(session.stats.opt_fallback, 0);
        assert_eq!(cache.stats().misses, 2);
        assert_eq!(cache.stats().stores, 2);
        drop(session);
        assert_eq!(front.lowered, 3); // failed attempt, retry and independent symbol
    }

    #[test]
    fn fast_and_optimized_emission_counts_are_disjoint() {
        let mut stats = Stats::default();
        stats.record(LazyEmitKind::FastEmit);
        stats.record(LazyEmitKind::FastDirect);
        stats.record(LazyEmitKind::OptFallback);
        stats.record(LazyEmitKind::OptRequested);
        stats.record(LazyEmitKind::CacheHit);
        assert_eq!(stats.fast_emitted, 1);
        assert_eq!(stats.fast_direct, 1);
        assert_eq!(stats.opt_fallback, 1);
        assert_eq!(stats.opt_requested, 1);
        assert_eq!(stats.cache_hits, 1);
        assert_eq!(stats.compiled_fns, 5);
    }

    #[repr(C)]
    #[derive(Debug, PartialEq, Eq)]
    struct Answer(u64, u64, u64);

    type Mixed = extern "C" fn(u64, u64, u64, u64, u64, u64, u64, u64,
        f64, f64, f64, f64, f64, f64, f64, f64) -> Answer;

    extern "C" fn mixed(
        a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64, h: u64,
        i: f64, j: f64, k: f64, l: f64, m: f64, n: f64, o: f64, p: f64,
    ) -> Answer {
        Answer(a + b + c + d + e + f + g + h, (i + j + k + l + m + n + o + p).to_bits(), h)
    }

    struct Probe {
        slot: usize,
        calls: AtomicUsize,
        id: AtomicUsize,
    }

    // SAFETY: dispatch must supply the live Probe for this test invocation.
    unsafe extern "C" fn probe(ctx: *const Probe, id: u32) -> usize {
        let body = (mixed as *const ()).expose_provenance();
        // SAFETY: the test owns the live context and its aligned slot.
        unsafe {
            let p = &*ctx;
            p.calls.fetch_add(1, Ordering::Relaxed);
            p.id.store(blaze_own::blaze_int::idx(id), Ordering::Relaxed);
            (*(p.slot as *const AtomicUsize)).store(body, Ordering::Release);
        }
        body
    }

    #[test]
    #[cfg(target_os = "linux")]
    fn lazy_single_function_publications_pack_and_keep_old_code_callable() {
        let arena = HeapArena::new();
        let alloc = arena.alloc();
        // Skip TestFront's deliberately malformed first lowering.
        let mut front = TestFront { alloc, lowered: 1 };
        let symbol = Symbol([3; 32]);
        let body = crate::must_ok(front.lower_one(symbol), "lower test function");
        let (bytes, _) = crate::must_ok(
            codegen::emit_one_record(&body, TargetSpec::host_default(), None, Tier::Fast, alloc),
            "emit test function",
        );
        let view = crate::must_ok(read(bytes.as_slice()), "read emitted record");
        let align = crate::must_some(
            1usize.checked_shl(u32::from(view.code_align())),
            "code alignment exceeds address width",
        );
        let mask = align.max(16) - 1;
        let stride = (view.code().len() + mask) & !mask;
        let mut session = JitSession {
            entry: EntryKind::RustMain, front: &mut front, cache: None, tier: Tier::Fast,
            code: crate::must_ok(Slab::new(1 << 20, true), "map code slab"),
            data: crate::must_ok(Slab::new(1 << 20, false), "map data slab"),
            common: 0, functions: Buffer::new_in(alloc), pending_statics: Buffer::new_in(alloc), stats: Stats::default(), tls: None,
            imports: Imports {
                bindings: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
                added: Buffer::new_in(alloc), branches: Buffer::new_in(alloc), ordinal: 0,
            },
        };
        let first = session.code.next;
        let mut last = first;
        let count = 8200usize;
        for i in 0..count {
            last = crate::must_ok(session.install(symbol, bytes.as_slice()), "install test function");
            assert_eq!(last, first + stride * i);
        }
        let code = &session.code;
        let used = code.next - code.base;
        assert!(used <= count * stride);
        // No fragmented VMAs or writable alias survive publication.
        let maps = crate::must_ok(std::fs::read_to_string("/proc/self/maps"), "read process mappings");
        let mut ranges = Buffer::new_in(alloc);
        let writer_end = code.writer + (code.end - code.base);
        for row in maps.lines() {
            let mut fields = row.split_whitespace();
            let range = crate::must_some(fields.next(), "missing mapping range");
            let (lo, hi) = crate::must_some(range.split_once('-'), "invalid mapping range");
            let start = crate::must_ok(usize::from_str_radix(lo, 16), "parse mapping start");
            let end = crate::must_ok(usize::from_str_radix(hi, 16), "parse mapping end");
            if (start < code.end && end > code.base) || (start < writer_end && end > code.writer) {
                ranges.push((start, end, crate::must_some(fields.next(), "missing permissions")));
            }
        }
        assert_eq!(ranges.len(), 2);
        assert!(ranges.contains(&(first, code.end, "r-xs")));
        assert!(ranges.contains(&(code.writer, writer_end, "---s")));
        // SAFETY: TestFront emits a C-ABI function with no arguments or results.
        for addr in [first, last] {
            let call = unsafe { core::mem::transmute::<usize, extern "C" fn()>(addr) };
            call();
        }
    }

    #[test]
    fn native_dispatch_preserves_arguments_hidden_result_and_return_address() {
        let mut code = crate::must_ok(Slab::new(1 << 20, true), "map code slab");
        let mut data = crate::must_ok(Slab::new(1 << 20, false), "map data slab");
        let slot = crate::must_ok(data.reserve(8, 8), "reserve probe slot");
        let state = Probe { slot, calls: AtomicUsize::new(0), id: AtomicUsize::new(0) };
        let bytes = dispatch((&raw const state).expose_provenance(), (probe as *const ()).expose_provenance());
        let start = crate::must_ok(code.reserve(bytes.len(), 16), "reserve dispatcher");
        crate::must_ok(code.write(start, &bytes), "write dispatcher");
        let entry = crate::must_ok(code.reserve(32, 16), "reserve entry stub");
        crate::must_ok(data.store(slot, entry + SLOW_ENTRY), "initialize probe slot");
        crate::must_ok(
            code.write(entry, &crate::must_ok(stub(entry, slot, start, 0xfedc1234), "build stub")),
            "write entry stub",
        );
        let strlen = lookup("strlen");
        assert_ne!(strlen, 0);
        let external = crate::must_ok(code.reserve(16, 16), "reserve veneer");
        crate::must_ok(code.write(external, &veneer(strlen)), "write strlen veneer");
        crate::must_ok(code.publish(), "publish probe code");
        // SAFETY: probe returns mixed with exactly this ABI, and the veneer
        // tail-jumps to libc strlen. Mappings are live until both calls finish.
        unsafe {
            let call = core::mem::transmute::<usize, Mixed>(entry);
            for _ in 0..2 {
                assert_eq!(
                    call(1, 2, 3, 4, 5, 6, 7, 8, 2., 3., 4., 5., 6., 7., 8., 9.),
                    Answer(36, 44.0_f64.to_bits(), 8),
                );
            }
            let len = core::mem::transmute::<usize, extern "C" fn(*const u8) -> usize>(external);
            assert_eq!(len(b"native\0".as_ptr()), 6);
        }
        assert_eq!(state.id.load(Ordering::Relaxed), 0xfedc1234);
        assert_eq!(state.calls.load(Ordering::Relaxed), 1);
    }

    #[cfg(target_arch = "aarch64")]
    #[test]
    fn arm64_branch_limits_and_literal_offsets() {
        assert_eq!(crate::must_ok(branch(1 << 27, 0), "backward branch limit"), 0x16000000);
        assert_eq!(crate::must_ok(branch(0, (1 << 27) - 4), "forward branch limit"), 0x15ffffff);
        let bytes = dispatch(17, 29);
        assert_eq!(&bytes[120..128], &17usize.to_le_bytes());
        assert_eq!(&bytes[128..136], &29usize.to_le_bytes());
        let stub = crate::must_ok(stub(4096, 8192, 0, 0), "build arm64 stub");
        assert_eq!(stub.len(), 32);
        #[cfg(target_os = "macos")]
        assert_eq!(&stub[..4], &blaze_code::a64::NOP.to_le_bytes());
        assert_eq!(&stub[SLOW_ENTRY..SLOW_ENTRY + 4], &0x52800010u32.to_le_bytes());
        let jump = crate::must_ok(branch(4096 + SLOW_ENTRY + 8, 0), "branch to dispatcher");
        assert_eq!(&stub[SLOW_ENTRY + 8..SLOW_ENTRY + 12], &jump.to_le_bytes());
    }
}
