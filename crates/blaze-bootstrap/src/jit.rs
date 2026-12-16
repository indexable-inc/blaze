//! Host side of the lazy bootstrap compiler. All mutations occur under the
//! resolver lock. Published bodies and address-taking thunks never move.
use blaze_bootstrap::cache::FnCodeCache;
use blaze_bootstrap::codegen::{self, LazyEmitKind};
use blaze_bootstrap::error::{BootstrapError, fmt_msg};
use blaze_bootstrap::front::{CompiledStatic, EntryKind, LazyBody, LazyFront};
use blaze_bootstrap::guarded::Text;
use blaze_bootstrap::target::TargetSpec;
use blaze_code::image::ImageError;
use blaze_code::place::{At, Words};
use blaze_code::record::{Space, Symbol, Target};
use blaze_code::tls;
use blaze_export::Tier;
use blaze_hash::{FixedState, Map, MapOpts};
use blaze_own::{Alloc, HeapArena, LinearGuard};
use blaze_tier::record::{RelocKind, place, read};
use core::sync::atomic::{AtomicUsize, Ordering};

type Result<T> = core::result::Result<T, String>;

#[cfg(mblaze)]
unsafe extern "C" {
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

#[cfg(any(not(mblaze), target_os = "linux"))]
unsafe extern "C" {
    fn mmap(addr: *mut u8, len: usize, prot: i32, flags: i32, fd: i32, offset: i64) -> *mut u8;
    fn munmap(p: *mut u8, len: usize) -> i32;
    #[cfg(target_os = "linux")]
    fn mprotect(p: *mut u8, len: usize, prot: i32) -> i32;
    #[cfg(target_os = "linux")]
    fn close(fd: i32) -> i32;
    #[cfg(target_os = "linux")]
    fn abort() -> !;
}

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

#[cfg(all(not(mblaze), target_os = "macos"))]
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
    let address = lookup("getenv");
    if address == 0 {
        return Err("host getenv unavailable".to_owned());
    }
    let mut key: Vec<u8> = name.as_bytes().to_vec();
    key.push(0);
    // SAFETY: getenv has this C ABI on both hosts. The validated key is
    // NUL-terminated and live during the call. No returned pointer escapes.
    unsafe {
        let query = core::mem::transmute::<usize, extern "C" fn(*const u8) -> *mut u8>(address);
        Ok(query(key.as_ptr()).is_null())
    }
}

// mb_os_lstat is static inline in the C shim. Use the inode64 ABI on both
// Darwin hosts (only x86_64 needs the suffix). Never open a special file.
#[cfg(mblaze)]
pub(super) fn stage_is_directory(path: &str) -> Result<bool> {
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
    let mut key = name.as_bytes().to_vec();
    key.push(0);
    let mut stat = [0u64; 32];
    // SAFETY: the terminated path and aligned 256-byte output live through
    // lstat. Darwin stat64 and both Linux stat layouts fit in 144 bytes.
    unsafe {
        let query = core::mem::transmute::<usize, extern "C" fn(*const u8, *mut u64) -> i32>(address);
        if query(key.as_ptr(), stat.as_mut_ptr()) != 0 {
            return Err("lstat failed".to_owned());
        }
    }
    // Low 16 bits of st_mode on little-endian hosts. See blaze-sys
    // posix/proc/status.rs (byte 4) and linux/task.rs (bytes 24 and 16).
    #[cfg(target_os = "macos")]
    let mode = stat[0] >> 32;
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    let mode = stat[3];
    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    let mode = stat[2];
    match mode & 0xf000 {
        0x4000 => Ok(true),
        0x8000 => Ok(false),
        _ => Err("refusing link or special file".to_owned()),
    }
}

fn lookup(name: &str) -> usize {
    let mut bytes = name.as_bytes().to_vec();
    bytes.push(0);
    // SAFETY: bytes remains NUL terminated and live throughout dlsym.
    unsafe {
        #[cfg(mblaze)]
        { mb_std_dlsym(bytes.as_ptr()) as usize }
        #[cfg(not(mblaze))]
        {
            let handle = if cfg!(target_os = "macos") { -2isize } else { 0 };
            dlsym(handle as *mut u8, bytes.as_ptr()) as usize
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
    #[cfg(target_os = "linux")]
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
        // SAFETY: both supported Linux ABIs use 64-bit off_t. The name is
        // NUL-terminated. Both views cover the entire file at offset zero.
        unsafe {
            let create_fd = core::mem::transmute::<usize, extern "C" fn(*const u8, u32) -> i32>(create);
            let resize_fd = core::mem::transmute::<usize, extern "C" fn(i32, i64) -> i32>(truncate);
            let fd = create_fd(b"blaze-jit\0".as_ptr(), JIT_MFD_CLOEXEC);
            if fd < 0 {
                return Err("JIT memfd_create failed".to_owned());
            }
            if resize_fd(fd, len as i64) != 0 {
                let rc = close(fd);
                return Err(format!("JIT ftruncate failed for {len} bytes (close={rc})"));
            }
            // Map writer first to keep exec near the subsequent data slab.
            let writer = mmap(core::ptr::null_mut(), len, JIT_PROT_NONE, JIT_MAP_SHARED, fd, 0) as usize;
            if writer == usize::MAX || writer == 0 {
                let rc = close(fd);
                if writer == 0 { assert_eq!(munmap(writer as *mut u8, len), 0); }
                return Err(format!("JIT writer mmap failed for {len} bytes (close={rc})"));
            }
            let base = mmap(core::ptr::null_mut(), len, JIT_RX, JIT_MAP_SHARED, fd, 0) as usize;
            let rc = close(fd);
            if base == usize::MAX || base == 0 || rc != 0 {
                assert_eq!(munmap(writer as *mut u8, len), 0);
                if base != usize::MAX { assert_eq!(munmap(base as *mut u8, len), 0); }
                return Err(format!("JIT exec mmap or close failed (address={base:#x}, close={rc})"));
            }
            Ok(Self { code: true, base, next: base, end: base + len, page, writer, published: base })
        }
    }

    fn new(len: usize, code: bool) -> Result<Self> {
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
            let size = unsafe { getpagesize() as usize };
            if !size.is_power_of_two() || len % size != 0 {
                return Err(format!("invalid JIT slab length {len} for page size {size}"));
            }
            size
        };
        #[cfg(target_os = "linux")]
        if code {
            return Self::linux_code(len, page);
        }
        // SAFETY: anonymous private mapping, no existing address replaced.
        let base = unsafe {
            #[cfg(mblaze)]
            { mb_std_jit_map(len, code) as usize }
            #[cfg(not(mblaze))]
            {
                let mac = cfg!(target_os = "macos");
                let flags = if mac { 0x1002 } else { 0x22 };
                let jit = mac && code;
                mmap(core::ptr::null_mut(), len, if jit { 7 } else { 3 },
                    flags | if jit { 0x800 } else { 0 }, -1, 0) as usize
            }
        };
        if base == 0 || base == usize::MAX {
            return Err(format!("JIT mmap failed (code={code}, bytes={len})"));
        }
        Ok(Self {
            code, base, next: base, end: base + len,
            #[cfg(target_os = "linux")]
            page,
            #[cfg(target_os = "linux")]
            writer: 0,
            #[cfg(target_os = "linux")]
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
        self.next = at + len;
        #[cfg(target_os = "linux")]
        if self.code {
            // The slab ends on a page boundary, so padding always fits.
            self.next = self.next.next_multiple_of(16);
        }
        Ok(at)
    }

    fn write(&self, at: usize, bytes: &[u8]) -> Result<()> {
        assert!(at >= self.base && at <= self.next && bytes.len() <= self.next - at);
        // SAFETY: the caller exclusively owns the reserved, unpublished range.
        // No fallible operation runs with thread write protection disabled.
        unsafe {
            if bytes.is_empty() {
                return Ok(());
            }
            #[cfg(target_os = "linux")]
            if self.code {
                assert!(at >= self.published);
                let dst = self.writer + (at - self.base);
                let lo = dst & !(self.page - 1);
                let len = (dst + bytes.len()).next_multiple_of(self.page) - lo;
                let rc = mprotect(lo as *mut u8, len, 3);
                if rc == 0 {
                    core::ptr::copy_nonoverlapping(bytes.as_ptr(), dst as *mut u8, bytes.len());
                }
                // Even a failed mprotect could have changed some pages.
                // Never unwind or return to guest code with a writable alias.
                if mprotect(lo as *mut u8, len, 0) != 0 {
                    abort();
                }
                if rc != 0 {
                    return Err(format!("JIT mprotect RW failed at {lo:#x} for {len} bytes"));
                }
                return Ok(());
            }
            #[cfg(target_os = "macos")]
            if !self.code {
                core::ptr::copy_nonoverlapping(bytes.as_ptr(), at as *mut u8, bytes.len());
                return Ok(());
            }
            #[cfg(all(mblaze, target_os = "macos"))]
            mb_std_jit_begin();
            #[cfg(all(not(mblaze), target_os = "macos", target_arch = "aarch64"))]
            pthread_jit_write_protect_np(0);
            core::ptr::copy_nonoverlapping(bytes.as_ptr(), at as *mut u8, bytes.len());
            #[cfg(all(not(mblaze), target_os = "macos", target_arch = "aarch64"))]
            {
                pthread_jit_write_protect_np(1);
                sys_icache_invalidate(at as *mut u8, bytes.len());
            }
            #[cfg(all(mblaze, target_os = "macos"))]
            assert_eq!(mb_std_jit_publish(at as *mut u8, bytes.len()), 0);
        }
        Ok(())
    }

    fn store(&self, at: usize, value: usize) {
        assert!(!self.code && at >= self.base && at + 8 <= self.next && at % 8 == 0);
        // SAFETY: reserved aligned word, only ever updated atomically.
        unsafe { (*(at as *const AtomicUsize)).store(value, Ordering::Release) }
    }

    // Flush the executable addresses of the entire batch before exposing
    // any of its entry points through a release store.
    fn publish(&mut self, start: usize) {
        #[cfg(target_os = "linux")]
        if self.next > start {
            assert!(self.code && start == self.published);
            #[cfg(target_arch = "aarch64")]
            // SAFETY: the range belongs to the live RX mapping. Stage-0
            // uses the same compiler builtin as its C publication shim.
            unsafe {
                #[cfg(mblaze)]
                __builtin___clear_cache(start as *mut (), self.next as *mut ());
                #[cfg(not(mblaze))]
                __clear_cache(start as *mut u8, self.next as *mut u8);
            }
            self.published = self.next;
        }
        #[cfg(not(target_os = "linux"))]
        let _ = start;
    }
}

impl Drop for Slab {
    fn drop(&mut self) {
        // SAFETY: the session owns this entire mapping until guest shutdown.
        unsafe {
            #[cfg(mblaze)]
            let rc = mb_std_jit_unmap(self.base as *mut u8, self.end - self.base);
            #[cfg(not(mblaze))]
            let rc = munmap(self.base as *mut u8, self.end - self.base);
            #[cfg(target_os = "linux")]
            if self.code {
                let writer_rc = munmap(self.writer as *mut u8, self.end - self.base);
                assert_eq!(writer_rc, 0);
            }
            assert_eq!(rc, 0);
        }
    }
}

#[cfg(target_arch = "aarch64")]
fn words(insns: &[u32]) -> Vec<u8> {
    let mut out = Vec::with_capacity(insns.len() * 4);
    for word in insns {
        out.extend_from_slice(&word.to_le_bytes());
    }
    out
}

#[cfg(target_arch = "aarch64")]
fn branch(from: usize, to: usize) -> u32 {
    let delta = to as i64 - from as i64;
    assert!(delta % 4 == 0 && delta >= -(1 << 27) && delta < 1 << 27);
    0x14000000 | (((delta >> 2) as u32) & 0x03ffffff)
}

#[cfg(target_arch = "aarch64")]
fn dispatch(ctx: usize, resolver: usize) -> Vec<u8> {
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

#[cfg(target_arch = "aarch64")]
fn stub(at: usize, slot: usize, common: usize, id: u32) -> Result<Vec<u8>> {
    let page = blaze_code::a64::adrp(0x90000011, at as u64, slot as u64, Symbol([0; 32]))
        .map_err(|err| format!("stub GOT: {err}"))?;
    Ok(words(&[
        page, 0x91000231 | (((slot & 4095) as u32) << 10), // adrp/add x17
        0xc8dffe31, 0xd61f0220, // ldar x17,[x17]; br x17
        0x52800010 | ((id & 0xffff) << 5), 0x72a00010 | ((id >> 16) << 5),
        branch(at + 24, common), 0xd503201f,
    ]))
}

#[cfg(target_arch = "x86_64")]
fn dispatch(ctx: usize, resolver: usize) -> Vec<u8> {
    // SysV: seven pushes align rsp before call, including variadic AL.
    let mut out = vec![0x50,0x57,0x56,0x52,0x51,0x41,0x50,0x41,0x51,
        0x48,0x81,0xec,128,0,0,0];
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
fn stub(at: usize, slot: usize, common: usize, id: u32) -> Result<Vec<u8>> {
    let disp = i32::try_from(slot as i64 - (at + 6) as i64)
        .map_err(|_| "JIT GOT beyond RIP-relative range".to_owned())?;
    let mut out = vec![0x90; 32];
    out[..2].copy_from_slice(&[0xff,0x25]); // jmp [rip+disp32]
    out[2..6].copy_from_slice(&disp.to_le_bytes());
    out[16..18].copy_from_slice(&[0x41,0xbb]); // mov r11d,id
    out[18..22].copy_from_slice(&id.to_le_bytes());
    out[22] = 0xe9;
    out[23..27].copy_from_slice(&((common as i64 - (at + 27) as i64) as i32).to_le_bytes());
    Ok(out)
}

fn veneer(target: usize) -> Vec<u8> {
    #[cfg(target_arch = "aarch64")]
    let mut out = words(&[0x58000050, 0xd61f0200]);
    #[cfg(target_arch = "x86_64")]
    let mut out = vec![0xff,0x25,2,0,0,0,0x90,0x90];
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
    LAST.lock().unwrap().unwrap()
}

#[derive(Clone, Copy)]
struct Binding {
    value: usize,
    word: usize,
    call: usize,
}

struct Imports<'a> {
    bindings: Map<Target, Binding, FixedState, Alloc<'a>>,
    // Tier requests one value per non-local direct relocation in record
    // order, followed by relro words. A target can be both called and taken
    // by address, so never substitute a veneer for every use of a symbol.
    branches: Vec<(usize, Target, usize)>,
    ordinal: usize,
}

impl Words for Imports<'_> {
    fn word(&mut self, target: Target, call: bool) -> core::result::Result<u64, ImageError> {
        let b = self.bindings.get(&target).ok_or(ImageError::Unbound { target })?;
        Ok(if call { b.call } else { b.word } as u64)
    }

    fn value(&mut self, target: Target) -> core::result::Result<u64, ImageError> {
        let b = self.bindings.get(&target).ok_or(ImageError::Unbound { target })?;
        let current = self.ordinal;
        self.ordinal += 1;
        if let Some(&(index, expected, addr)) = self.branches.last() {
            if current == index {
                if target != expected { return Err(ImageError::Unbound { target }); }
                self.branches.pop();
                return Ok(addr as u64);
            }
        }
        Ok(b.value as u64)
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
    code: Slab,
    data: Slab,
    common: usize,
    functions: Vec<Function>,
    imports: Imports<'a>,
    stats: Stats,
    tls: Option<Tls>,
}

impl<'s, 'a> JitSession<'s, 'a> {
    fn bind(&mut self, target: Target, value: usize, lazy: Option<usize>) -> Result<()> {
        let word = self.data.reserve(8, 8)?;
        self.data.store(word, value);
        let binding = Binding { value, word, call: lazy.unwrap_or(word) };
        if self.imports.bindings.insert(target, binding).is_some() {
            return Err(format!("duplicate JIT definition {target:?}"));
        }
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
                self.data.store(slot, at + 16);
                self.code.write(at, &stub(at, slot, self.common, id)?)?;
                self.functions.push(Function { symbol, stub: at, slot, state: FnState::Uncompiled });
                self.bind(target, at, Some(slot))?;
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
                    self.data.reserve(4096, 4096)?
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
        let view = read(bytes).map_err(|err| format!("JIT record {symbol}: {err:?}"))?;
        if view.code().is_empty() || view.is_x86_64() != cfg!(target_arch = "x86_64") {
            return Err(format!("empty or wrong-architecture JIT body {symbol}"));
        }
        let code = self.code.reserve(view.code().len(), 1usize << view.code_align())?;
        let relro = self.data.reserve(view.relro().len(), 1usize << view.relro_align())?;
        for i in 0..view.targets() {
            let target = view.target(i);
            self.address(target, view.name(target.symbol))?;
        }
        // Only out-of-range branches need extension. All other
        // relocation arithmetic and instruction validation belongs to tier.
        self.imports.ordinal = 0;
        let mut ordinal = 0;
        for i in 0..view.relocs() {
            let r = view.reloc(i);
            if r.target as usize >= view.targets() { continue; }
            let direct = match r.kind {
                RelocKind::Branch26 => true,
                RelocKind::Pc32 => r.at > 0 && matches!(view.code()[r.at as usize - 1], 0xe8 | 0xe9),
                RelocKind::GotPage21 | RelocKind::GotPageOff12 | RelocKind::GotPc32 => continue,
                RelocKind::Page21 | RelocKind::PageOff12 { .. } | RelocKind::Abs64 => false,
            };
            let target = view.target(r.target as usize);
            if direct {
                let addr = self.imports.bindings[&target].value;
                if addr == 0 { return Err(format!("call to missing weak symbol {}", target.symbol)); }
                let delta = addr as i128 + i128::from(r.addend) - (code + r.at as usize) as i128;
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
        let mut text = vec![0u8; view.code().len()];
        let mut data = vec![0u8; view.relro().len()];
        place(&view, symbol, At { code: code as u64, relro: relro as u64 },
            &mut self.imports, &mut text, &mut data).map_err(|err| format!("{err}"))?;
        if !self.imports.branches.is_empty() {
            return Err(format!("unapplied branch veneer in {symbol}"));
        }
        self.data.write(relro, &data)?;
        self.code.write(code, &text)?;
        Ok(code)
    }

    fn materialize(&mut self, rows: &[CompiledStatic<'_>]) -> Result<()> {
        let mut addresses = Vec::with_capacity(rows.len());
        // Assign every address first, including cyclic static initializers.
        for row in rows {
            let at = self.data.reserve(row.bytes.len().max(1), row.align as usize)?;
            addresses.push(at);
            let value = if row.space == Space::Tls {
                self.ensure_tls()?;
                let t = self.tls.as_mut().expect("descriptor allocated");
                if t.count >= tls::CAP as usize { return Err("JIT TLS table full".to_owned()); }
                let index = t.count;
                t.count += 1;
                let len = row.bytes.len() as u64;
                self.data.write(t.desc + tls::DESC_BYTES + index * tls::ROW_BYTES,
                    &tls::var_row(len, u64::from(row.align), at as u64, len))?;
                index
            } else { at };
            self.bind(Target { space: row.space, symbol: row.symbol }, value, None)?;
        }
        for i in 0..rows.len() {
            let row = &rows[i];
            let at = addresses[i];
            self.data.write(at, row.bytes.as_slice())?;
            let outside = if !row.outside.is_empty() {
                Some(external_names(row.outside.as_slice(), *self.imports.bindings.allocator())?)
            } else {
                None
            };
            for word in row.words.iter() {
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
                let off = word.at as usize;
                if off + 8 > row.bytes.len() {
                    return Err(format!("bad relocation at {off} in {}", row.symbol));
                }
                self.data.write(at + off, &(base as u64).wrapping_add_signed(word.addend).to_le_bytes())?;
            }
        }
        if let Some(t) = &self.tls {
            self.data.store(t.desc + tls::DESC_COUNT as usize, t.count);
        }
        Ok(())
    }

    fn prepare(&mut self, id: usize, symbol: Symbol) -> Result<LazyBody<'a>> {
        let body = self.front.lower_one(symbol).map_err(|err| format!("{err}"))?;
        if body.function.symbol != symbol {
            return Err(format!("wrong instance lowered for {symbol}"));
        }
        if id == 0 {
            use blaze_lir::Ty;
            use blaze_lir::func::{ParamKind, SigId};
            let view = body.function.func.view();
            let sig = view.sig(SigId(view.head.sig));
            let valid = match self.entry {
                EntryKind::CMain => sig.params.len() == 2 && sig.rets.len() == 1
                    && sig.params[0].ty == Ty::I32.0 && sig.params[1].ty == Ty::PTR.0
                    && sig.rets[0].ty == Ty::I32.0,
                EntryKind::RustMain => sig.params.is_empty() && sig.rets.is_empty(),
            };
            if !valid || sig.bits != 0 || sig.params.iter().chain(sig.rets).any(|p| p.kind != ParamKind::Value as u8) {
                return Err("run requires fn main() or C main(i32, argv) -> i32".to_owned());
            }
        }
        // A static initializer may create callable stubs or TLS helpers.
        // Publish that batch before any other resolver can see the bindings.
        let start = self.code.next;
        self.materialize(&body.statics)?;
        self.code.publish(start);
        self.functions[id].state = FnState::Compiling;
        Ok(body)
    }

    fn complete(&mut self, id: usize, bytes: &[u8], kind: LazyEmitKind) -> Result<usize> {
        let symbol = self.functions[id].symbol;
        let start = self.code.next;
        let addr = self.install(symbol, bytes)?;
        self.code.publish(start);
        let f = &mut self.functions[id];
        f.state = FnState::Ready(addr);
        self.data.store(f.slot, addr);
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let jump = branch(f.stub, addr);
            // SAFETY: one naturally aligned instruction. A racing core may
            // execute either the old slot load or the new direct branch.
            unsafe {
                #[cfg(mblaze)]
                mb_std_jit_begin();
                #[cfg(not(mblaze))]
                pthread_jit_write_protect_np(0);
                (*(f.stub as *const core::sync::atomic::AtomicU32)).store(jump, Ordering::Release);
                #[cfg(mblaze)]
                assert_eq!(mb_std_jit_publish(f.stub as *mut u8, 4), 0);
                #[cfg(not(mblaze))]
                {
                    pthread_jit_write_protect_np(1);
                    sys_icache_invalidate(f.stub as *mut u8, 4);
                }
            }
        }
        self.stats.record(kind);
        Ok(addr)
    }
}

struct Tls {
    key: usize,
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
            let rc = pthread_key_delete(self.key as NativeKey);
            assert_eq!(rc, 0);
        }
    }
}

#[cfg(all(target_os = "linux", not(mblaze)))]
fn hosted_root() -> Result<u64> {
    // Self-hosted ELF binaries reserve the second of two trailing PT_TLS
    // words for an embedded runtime. Never use the host's own root.
    unsafe extern "C" { fn getauxval(tag: usize) -> usize; }
    // SAFETY: AT_PHDR, AT_PHENT, AT_PHNUM delimit the kernel's immutable
    // program headers for this ELF64 executable.
    unsafe {
        let base = getauxval(3) as *const u64;
        if !base.is_null() && getauxval(4) == 56 && !cfg!(blaze_stage0_rustc) {
            for i in 0..getauxval(5) {
                let ph = base.add(i * 7);
                if *ph as u32 != 7 { continue; }
                let size = *ph.add(5);
                let align = *ph.add(6);
                if size < tls::ELF_TLS_ROOT_MEMSZ || size % 8 != 0 || !align.is_power_of_two() {
                    break;
                }
                #[cfg(target_arch = "aarch64")]
                if let Some(offset) = tls::aarch64_hosted_root_offset_from_pt_tls(size, align) {
                    return Ok(offset);
                }
                #[cfg(target_arch = "x86_64")]
                if let Some(total) = size.checked_next_multiple_of(align.max(16)) {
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
        let desc = self.data.reserve(tls::DESC_BYTES + tls::ROW_BYTES * tls::CAP as usize, 16)?;
        self.bind(Target { space: Space::Static, symbol: codegen::tls_descriptor() }, desc, None)?;
        let arena = HeapArena::new();
        let (getter, ender) = codegen::tls_records(TargetSpec::host_default(), arena.alloc())
            .map_err(|err| format!("{err}"))?;
        let destructor = self.install(codegen::tls_ender(), &ender)?;
        let get = self.install(codegen::tls_getter(), &getter)?;
        self.bind(Target { space: Space::Func, symbol: codegen::tls_getter() }, get, None)?;
        #[cfg(all(target_os = "linux", not(mblaze)))]
        let root = hosted_root()? | tls::ROOT_OWN;
        #[cfg(all(target_os = "linux", mblaze))]
        // SAFETY: offset of the shim's private static TLS word.
        let root = unsafe { mb_std_jit_root() as u64 } | tls::ROOT_OWN;
        #[cfg(mblaze)]
        let mut key = 0usize;
        #[cfg(not(mblaze))]
        let mut key: NativeKey = 0;
        // SAFETY: the generated ender has pthread's void(void*) ABI. It
        // cannot run before the first body using the key is published.
        let rc = unsafe {
            #[cfg(mblaze)]
            { mb_std_jit_key(&mut key, destructor) }
            #[cfg(not(mblaze))]
            { pthread_key_create(&mut key, core::mem::transmute::<usize, unsafe extern "C" fn(*mut u8)>(destructor)) }
        };
        if rc != 0 { return Err(format!("pthread_key_create failed ({rc})")); }
        #[cfg(target_os = "macos")]
        let root = key as u64 * 8;
        self.data.write(desc, &tls::descriptor(key as u64, root, 0, tls::CAP, (desc + tls::DESC_BYTES) as u64))?;
        self.tls = Some(Tls { key: key as usize, desc, count: 0 });
        Ok(())
    }
}

#[cfg(not(mblaze))]
static RESOLVER: std::sync::Mutex<()> = std::sync::Mutex::new(());

// SAFETY: ctx must point to a live, stationary session accessed exclusively
// through this function for the entire duration of guest execution.
unsafe fn locked<'s, 'a, T>(
    ctx: *mut JitSession<'s, 'a>, f: impl FnOnce(&mut JitSession<'s, 'a>) -> T,
) -> T {
    #[cfg(not(mblaze))]
    let _guard = RESOLVER.lock().expect("poisoned bootstrap JIT resolver");
    #[cfg(mblaze)]
    // SAFETY: the shim provides the same mutual exclusion as RESOLVER.
    unsafe { mb_std_jit_lock() };
    // SAFETY: no session borrow escapes the protected callback.
    let result = f(unsafe { &mut *ctx });
    #[cfg(mblaze)]
    // SAFETY: the sole mutable borrow has ended.
    unsafe { mb_std_jit_unlock() };
    result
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
                    session.stats.resolutions += 1;
                }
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
                drop(body.take());
                session.functions[id].state = FnState::Uncompiled;
            });
        }
    }));
    let scratch = HeapArena::new();
    let (bytes, kind) = codegen::emit_one_record(
        &**pending.as_ref().expect("pending JIT body"), TargetSpec::host_default(), cache, tier, scratch.alloc(),
    ).map_err(|err| format!("{err}"))?;
    // SAFETY: reacquire before touching any session data or dropping the body.
    // Other installs may have moved both the functions vector and code cursor.
    unsafe {
        locked(ctx, |session| {
            drop(LinearGuard::dismiss(pending.take().expect("pending JIT body")));
            let result = session.complete(id, bytes.as_slice(), kind);
            if result.is_err() {
                session.functions[id].state = FnState::Uncompiled;
            }
            result
        })
    }
}

extern "C" fn resolve(ctx: *mut u8, id: u32) -> usize {
    // SAFETY: run embeds its live session pointer in the dispatcher and
    // accesses it only under the resolver lock while the guest can run.
    let result = unsafe { resolve_one(ctx as *mut JitSession<'_, '_>, id as usize) };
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
        unsafe { mb_std_exit(code) };
        panic!("mb_std_exit returned")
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
            common: 0, functions: Vec::new(), stats: Stats::default(), tls: None,
            imports: Imports {
                bindings: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
                branches: Vec::new(), ordinal: 0,
            },
        };
        #[cfg(mblaze)]
        // SAFETY: Stage-0 stores a C function pointer in one machine word.
        let resolver = unsafe {
            core::mem::transmute::<extern "C" fn(*mut u8, u32) -> usize, usize>(resolve)
        };
        #[cfg(not(mblaze))]
        let resolver = resolve as *const () as usize;
        session.common = session.code.reserve(160, 16)?;
        let ctx = &raw mut session;
        let common = dispatch(ctx as usize, resolver);
        assert!(common.len() <= 160);
        // SAFETY: initialize through the same pointer used by guest callbacks.
        let main: usize = unsafe {
            locked(ctx, |s| -> Result<usize> {
                let addr = s.address(Target { space: Space::Func, symbol: entry }, None)?;
                s.code.write(s.common, &common)?;
                s.code.publish(s.common);
                Ok(addr)
            })
        }?;
        let mut strings = Vec::with_capacity(args.len() + 1);
        for arg in core::iter::once(bin).chain(args.iter().map(|arg| arg.as_str())) {
            if arg.as_bytes().contains(&0) { return Err("NUL in guest argument".to_owned()); }
            let mut bytes = arg.as_bytes().to_vec();
            bytes.push(0);
            strings.push(bytes);
        }
        let argc = i32::try_from(strings.len()).map_err(|_| "too many guest arguments".to_owned())?;
        let mut argv: Vec<*const u8> = strings.iter().map(|s| s.as_ptr()).collect();
        argv.push(core::ptr::null());
        // SAFETY: the resolver checks the entry ABI before tail transfer.
        // All pointers and the locked session outlive guest execution.
        let code = unsafe {
            match kind {
                EntryKind::CMain => {
                    let call = core::mem::transmute::<usize, extern "C" fn(i32, *const *const u8) -> i32>(main);
                    call(argc, argv.as_ptr())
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
            { *LAST.lock().unwrap() = Some(stats); }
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
    let names = external_names(&entries, arena.alloc()).expect("identical names may repeat");
    assert_eq!(names.get(&strlen).copied(), Some("strlen"));
    assert_eq!(names.get(&puts).copied(), Some("puts"));
    assert!(names.get(&Symbol::of_name("absent")).is_none());
    assert!(external_names(&[(strlen, "strlen"), (strlen, "puts")], arena.alloc()).is_err());
}

#[cfg(test)]
#[test]
fn lookup_name_strips_only_verbatim_macho_prefixes() {
    assert_eq!(lookup_name("_strlen", true), "_strlen");
    assert_eq!(lookup_name("\x01_strlen", true), "strlen");
    assert_eq!(lookup_name("\x01__strlen", true), "_strlen");
    assert_eq!(lookup_name("\x01strlen", true), "strlen");
    assert_eq!(lookup_name("\x01_strlen", false), "_strlen");
    assert_eq!(lookup_name("_strlen", false), "_strlen");
}

#[cfg(all(test, not(mblaze)))]
mod tests {
    use super::*;
    use blaze_bootstrap::cache::{FnCacheKey, FnCacheStats};
    use blaze_bootstrap::front::CompiledFn;
    use blaze_bootstrap::guarded::Buffer;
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
                    func: b.finish_verified().unwrap(), traps: &[], statics: &[],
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
        fn get<'a>(&self, _key: &FnCacheKey, _alloc: Alloc<'a>) -> Option<Buffer<'a, u8>> {
            if self.misses.fetch_add(1, Ordering::Relaxed) == 0 {
                self.entered.send(()).unwrap();
                // Let a lock regression fail the waiter assertion instead of
                // blocking the owner forever or panicking across the guest ABI.
                let resumed = self.release.lock().unwrap().recv_timeout(Duration::from_secs(5)).is_ok();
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
            code: Slab::new(1 << 20, true).unwrap(), data: Slab::new(1 << 20, false).unwrap(),
            common: 0, functions: Vec::new(), stats: Stats::default(), tls: None,
            imports: Imports {
                bindings: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
                branches: Vec::new(), ordinal: 0,
            },
        };
        session.common = session.code.reserve(160, 16).unwrap();
        let target = Target { space: Space::Func, symbol: Symbol([1; 32]) };
        let entry = session.address(target, None).unwrap();
        session.address(Target { space: Space::Func, symbol: Symbol([2; 32]) }, None).unwrap();
        let ctx = &raw mut session;
        let common = dispatch(ctx as usize, resolve as *const () as usize);
        // SAFETY: no guest can run yet, and the session stays in place until join.
        unsafe {
            locked(ctx, |s| {
                s.code.write(s.common, &common).unwrap();
                s.code.publish(s.common);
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
            lookup.recv_timeout(Duration::from_secs(5)).unwrap();
            let second = scope.spawn(move || call());
            // SAFETY: the locked resolver is the only access to the live session.
            // A different function must be able to install and advance the code
            // cursor while the owner of the entry is still inside cache.get.
            unsafe { resolve_one(ctx, 1) }.unwrap();
            loop {
                // SAFETY: both guest callers use the same locked session.
                let stats = unsafe { locked(ctx, |s| s.stats) };
                if stats.waiters != 0 || stats.compiled_fns >= 2 { break; }
                std::thread::yield_now();
            }
            resume.send(()).unwrap();
            first.join().unwrap();
            second.join().unwrap();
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
        Answer(a + b + c + d + e + f + g + h, (i + j + k + l + m + n + o + p) as u64, h)
    }

    struct Probe {
        slot: usize,
        calls: AtomicUsize,
        id: AtomicUsize,
    }

    extern "C" fn probe(ctx: *const Probe, id: u32) -> usize {
        let body = mixed as *const () as usize;
        // SAFETY: the test owns the live context and its aligned slot.
        unsafe {
            let p = &*ctx;
            p.calls.fetch_add(1, Ordering::Relaxed);
            p.id.store(id as usize, Ordering::Relaxed);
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
        let body = front.lower_one(symbol).unwrap();
        let (bytes, _) = codegen::emit_one_record(
            &body, TargetSpec::host_default(), None, Tier::Fast, alloc,
        ).unwrap();
        let view = read(bytes.as_slice()).unwrap();
        let stride = view.code().len().next_multiple_of((1usize << view.code_align()).max(16));
        let mut session = JitSession {
            entry: EntryKind::RustMain, front: &mut front, cache: None, tier: Tier::Fast,
            code: Slab::new(1 << 20, true).unwrap(), data: Slab::new(1 << 20, false).unwrap(),
            common: 0, functions: Vec::new(), stats: Stats::default(), tls: None,
            imports: Imports {
                bindings: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
                branches: Vec::new(), ordinal: 0,
            },
        };
        let first = session.code.next;
        let mut last = first;
        let count = 8200usize;
        for i in 0..count {
            let start = session.code.next;
            last = session.install(symbol, bytes.as_slice()).unwrap();
            session.code.publish(start);
            assert_eq!(last, first + stride * i);
        }
        let code = &session.code;
        let used = code.next - code.base;
        assert!(used <= count * stride);
        // No fragmented VMAs or writable alias survive publication.
        let maps = std::fs::read_to_string("/proc/self/maps").unwrap();
        let mut ranges: Vec<(usize, usize, &str)> = Vec::new();
        let writer_end = code.writer + (code.end - code.base);
        for row in maps.lines() {
            let mut fields = row.split_whitespace();
            let (lo, hi) = fields.next().unwrap().split_once('-').unwrap();
            let start = usize::from_str_radix(lo, 16).unwrap();
            let end = usize::from_str_radix(hi, 16).unwrap();
            if (start < code.end && end > code.base) || (start < writer_end && end > code.writer) {
                ranges.push((start, end, fields.next().unwrap()));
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
        let mut code = Slab::new(1 << 20, true).unwrap();
        let mut data = Slab::new(1 << 20, false).unwrap();
        let slot = data.reserve(8, 8).unwrap();
        let state = Probe { slot, calls: AtomicUsize::new(0), id: AtomicUsize::new(0) };
        let bytes = dispatch(&state as *const Probe as usize, probe as *const () as usize);
        let start = code.reserve(bytes.len(), 16).unwrap();
        code.write(start, &bytes).unwrap();
        let entry = code.reserve(32, 16).unwrap();
        data.store(slot, entry + 16);
        code.write(entry, &stub(entry, slot, start, 0xfedc1234).unwrap()).unwrap();
        let strlen = lookup("strlen");
        assert_ne!(strlen, 0);
        let external = code.reserve(16, 16).unwrap();
        code.write(external, &veneer(strlen)).unwrap();
        code.publish(start);
        // SAFETY: probe returns mixed with exactly this ABI, and the veneer
        // tail-jumps to libc strlen. Mappings are live until both calls finish.
        unsafe {
            let call = core::mem::transmute::<usize, Mixed>(entry);
            for _ in 0..2 {
                assert_eq!(call(1,2,3,4,5,6,7,8, 2.,3.,4.,5.,6.,7.,8.,9.), Answer(36,44,8));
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
        assert_eq!(branch(1 << 27, 0), 0x16000000);
        assert_eq!(branch(0, (1 << 27) - 4), 0x15ffffff);
        let bytes = dispatch(17, 29);
        assert_eq!(&bytes[120..128], &17usize.to_le_bytes());
        assert_eq!(&bytes[128..136], &29usize.to_le_bytes());
    }
}
