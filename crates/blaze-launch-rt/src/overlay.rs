//! Process-startup `CodeRecord` GOT-Overlay (`BZOV01`) applier.
//!
//! When `BLAZE_OVERLAY=/path/to/overlay.bzov` is set at startup (or launched via `blaze patch`),
//! this module:
//! 1. Reads and checksum-verifies the `BZOV01` overlay and the running executable's `BLZSLT01`
//!    `.blaze-slots` sidecar (or `BLAZE_OVERLAY_SLOTS` override).
//! 2. Resolves the executable's ASLR slide (`_dyld_get_image_vmaddr_slide(0)` on macOS,
//!    `dl_iterate_phdr` main-image `dlpi_addr` on Linux).
//! 3. Maps a `W^X`-safe executable code slab (`MAP_JIT` + `pthread_jit_write_protect_np` on
//!    Apple Silicon; `mmap(RW)` -> copy/relocate -> `mprotect(RX)` on Linux) and flushes the
//!    instruction cache.
//! 4. Verifies EVERY `expected_abi_hash` against the baseline `SlotTable` and verifies EVERY
//!    baseline 8-byte GOT word before publishing any replacement. Temporarily unprotects
//!    read-only GOT pages (`__DATA_CONST` / `PT_GNU_RELRO`) for the atomic loads.
//! 5. With the same pages writable,
//!    atomically swaps each 8-byte GOT pointer (`AtomicU64::store(..., Ordering::Release)`),
//!    and checks restoration of `PROT_READ` before returning.

use core::fmt;
use core::ptr::NonNull;
use core::sync::atomic::{AtomicU64, Ordering};
use std::path::{Path, PathBuf};

use blaze_code::record::Symbol;
use blaze_export::{
    GotSwap, OverlayApplyError, OverlayCodecError, OverlayManifest, Platform, SlotTable, SlotTableCodecError,
    executable_matches_slots_identity, measure_overlay_slab, plan_overlay_application,
};
use blaze_sys::posix::io::{MapFlags, Prot, mmap, mprotect, munmap};

use crate::run_mode::{native_arch, validate_executable_record};
use crate::sys::{self, SysError};

fn host_platform() -> Platform {
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    { Platform::MacosArm64 }
    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    { Platform::LinuxArm64 }
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    { Platform::LinuxX86_64 }
}

/// Environment variable pointing to a `BZOV01` overlay file to apply before `main`.
pub const ENV_BLAZE_OVERLAY: &str = "BLAZE_OVERLAY";
/// Optional environment variable overriding the baseline `.blaze-slots` sidecar path.
pub const ENV_BLAZE_OVERLAY_SLOTS: &str = "BLAZE_OVERLAY_SLOTS";
/// Canonical sidecar suffix appended to the running executable path when `BLAZE_OVERLAY_SLOTS`
/// is not set.
pub const SLOTS_SIDECAR_SUFFIX: &str = ".blaze-slots";

/// Summary returned after successfully installing a startup `BZOV01` GOT overlay.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct AppliedOverlay {
    pub applied_fns: usize,
    pub live_got_stubs: usize,
    pub in_slot_without_stub: usize,
    pub slab_base: usize,
    pub slab_len: usize,
}

/// Typed startup failure when applying a `BZOV01` overlay (Rule 3: never silently run unpatched
/// or mismatched code).
#[derive(Debug)]
pub enum StartupOverlayError {
    AlreadyStarted,
    CurrentExe(std::io::Error),
    ReadOverlay { path: PathBuf, error: std::io::Error },
    ReadSlots { path: PathBuf, error: std::io::Error },
    ReadCurrentExe { path: PathBuf, error: std::io::Error },
    ExecutableIdentityMismatch { exe: PathBuf, slots: PathBuf },
    DecodeOverlay(OverlayCodecError),
    DecodeSlots(SlotTableCodecError),
    Plan(OverlayApplyError),
    SlideUnavailable,
    Sys(SysError),
    MmapFailed { call: &'static str, errno: i32 },
    MprotectFailed { addr: usize, len: usize, errno: i32 },
    UnalignedGotAddr { symbol: Symbol, got_vm_addr: u64 },
    GotValueMismatch { symbol: Symbol, got_vm_addr: u64, expected: u64, found: u64 },
}

impl fmt::Display for StartupOverlayError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            StartupOverlayError::AlreadyStarted => write!(f, "startup overlay application already attempted"),
            StartupOverlayError::CurrentExe(err) => {
                write!(f, "failed to locate running executable for BLAZE_OVERLAY: {err}")
            }
            StartupOverlayError::ReadOverlay { path, error } => {
                write!(f, "failed to read BLAZE_OVERLAY `{}`: {error}", path.display())
            }
            StartupOverlayError::ReadSlots { path, error } => {
                write!(f, "failed to read baseline slot sidecar `{}`: {error}", path.display())
            }
            StartupOverlayError::ReadCurrentExe { path, error } => {
                write!(f, "failed to read running executable header `{}`: {error}", path.display())
            }
            StartupOverlayError::ExecutableIdentityMismatch { exe, slots } => {
                write!(
                    f,
                    "running executable `{}` UUID/build-id does not match slot sidecar `{}`",
                    exe.display(),
                    slots.display()
                )
            }
            StartupOverlayError::DecodeOverlay(err) => write!(f, "{err}"),
            StartupOverlayError::DecodeSlots(err) => write!(f, "{err}"),
            StartupOverlayError::Plan(err) => write!(f, "{err}"),
            StartupOverlayError::SlideUnavailable => {
                write!(f, "failed to query main executable ASLR slide from dynamic loader")
            }
            StartupOverlayError::Sys(err) => write!(f, "{err}"),
            StartupOverlayError::MmapFailed { call, errno } => {
                write!(f, "{call} failed with errno {errno}")
            }
            StartupOverlayError::MprotectFailed { addr, len, errno } => {
                write!(f, "mprotect({addr:#x}, {len}) failed with errno {errno}")
            }
            StartupOverlayError::UnalignedGotAddr { symbol, got_vm_addr } => {
                write!(f, "GOT slot address {got_vm_addr:#x} for symbol {symbol} is null or unaligned")
            }
            StartupOverlayError::GotValueMismatch { symbol, got_vm_addr, expected, found } => {
                write!(
                    f,
                    "GOT slot {got_vm_addr:#x} for symbol {symbol} holds {found:#x}, expected baseline {expected:#x}"
                )
            }
        }
    }
}

impl core::error::Error for StartupOverlayError {}

/// Fast-path startup hook invoked at the very beginning of `main`:
/// - When `BLAZE_OVERLAY` is unset or empty, returns `Ok(None)` immediately with zero I/O.
/// - When set, treats the overlay and sidecar as trusted native program inputs.
///   Checksums and image IDs detect mismatches but do not authenticate these files.
pub fn maybe_apply_env_overlay() -> Result<Option<AppliedOverlay>, StartupOverlayError> {
    let Some(overlay_os) = std::env::var_os(ENV_BLAZE_OVERLAY) else {
        return Ok(None);
    };
    if overlay_os.is_empty() {
        return Ok(None);
    }
    let overlay_path = PathBuf::from(overlay_os);
    let slots_path = match std::env::var_os(ENV_BLAZE_OVERLAY_SLOTS) {
        Some(custom) if !custom.is_empty() => PathBuf::from(custom),
        Some(_) | None => {
            let exe = std::env::current_exe().map_err(StartupOverlayError::CurrentExe)?;
            let mut raw = exe.into_os_string();
            raw.push(SLOTS_SIDECAR_SUFFIX);
            PathBuf::from(raw)
        }
    };
    static STARTED: core::sync::atomic::AtomicBool = core::sync::atomic::AtomicBool::new(false);
    if STARTED.swap(true, Ordering::AcqRel) {
        return Err(StartupOverlayError::AlreadyStarted);
    }
    // SAFETY: relies on the launcher's trusted startup environment supplying
    // the native code and slot metadata for this image. Only one invocation
    // can enter the page-protection and publication sequence.
    unsafe { apply_overlay_from_paths(&overlay_path, &slots_path) }.map(Some)
}

/// Reads `overlay_path` (`BZOV01`) and `slots_path` (`BLZSLT01`), compares the
/// running executable's on-disk Mach-O `LC_UUID` / ELF GNU build-id to `slots.binary_uuid()`,
/// queries the process ASLR slide, and applies the overlay atomically to the running GOT.
///
/// # Safety
/// Both files must be trusted through the read. Their decoded contents must
/// satisfy [`apply_overlay_manifest`] for the actual loaded process image.
/// Exclude competing page protection changes throughout this call.
// SAFETY: only the caller can establish the trust and lifetime of the live GOT.
pub unsafe fn apply_overlay_from_paths(
    overlay_path: &Path,
    slots_path: &Path,
) -> Result<AppliedOverlay, StartupOverlayError> {
    use std::io::Read as _;

    let exe_path = std::env::current_exe().map_err(StartupOverlayError::CurrentExe)?;
    let alloc = crate::PROCESS_ALLOC.handle();
    let bytes = with alloc = alloc { blaze_own::cap::Vec::try_from_elem(0u8, 64 * 1024) }
        .map_err(|cause| StartupOverlayError::Plan(OverlayApplyError::Allocation { what: "executable header", cause }))?;
    let mut exe_head = crate::guarded::guard(bytes, alloc);
    let read_error = |error| StartupOverlayError::ReadCurrentExe { path: exe_path.clone(), error };
    let mut file = std::fs::File::open(&exe_path).map_err(read_error)?;
    let mut tail = exe_head.as_mut_slice();
    while !tail.is_empty() {
        match file.read(tail) {
            Ok(0) => break,
            Ok(n) => {
                tail = tail.get_mut(n..).ok_or_else(|| read_error(std::io::Error::new(
                    std::io::ErrorKind::InvalidData, "file read exceeded executable header buffer",
                )))?;
            }
            Err(error) if error.kind() == std::io::ErrorKind::Interrupted => {}
            Err(error) => return Err(read_error(error)),
        }
    }
    drop(file);
    let unread = tail.len();
    let len = exe_head.as_slice().len() - unread;
    exe_head.get_mut().0.truncate(len);

    let overlay_bytes = std::fs::read(overlay_path).map_err(|error| {
        StartupOverlayError::ReadOverlay { path: overlay_path.to_path_buf(), error }
    })?;
    let slots_bytes = std::fs::read(slots_path).map_err(|error| {
        StartupOverlayError::ReadSlots { path: slots_path.to_path_buf(), error }
    })?;
    let manifest = OverlayManifest::decode(&overlay_bytes, alloc)
        .map_err(StartupOverlayError::DecodeOverlay)?;
    let slots = SlotTable::decode(&slots_bytes, alloc).map_err(StartupOverlayError::DecodeSlots)?;
    if !executable_matches_slots_identity(exe_head.as_slice(), &slots) {
        return Err(StartupOverlayError::ExecutableIdentityMismatch {
            exe: exe_path,
            slots: slots_path.to_path_buf(),
        });
    }
    let slide = current_image_slide()?;
    let image_base_addr = slots.image_base_vaddr().wrapping_add(slide);
    // SAFETY: the caller guarantees live GOT cells and valid replacement code.
    // The additional image-ID comparison only guards against stale artifacts.
    unsafe { apply_overlay_manifest(&manifest, &slots, image_base_addr, true, true) }
}

/// Applies raw `BZOV01` + `BLZSLT01` bytes against a target image base (`image_base_vaddr + slide`).
///
/// # Safety
/// The caller must guarantee that `slots_bytes` describes the live executable (or test GOT
/// mapping) loaded at `slots.image_base_vaddr().wrapping_add(slide)` so every referenced
/// `image_base_addr + slot.got_at` is a mapped, 8-byte-aligned GOT cell owned by this process.
/// The decoded inputs must also satisfy [`apply_overlay_manifest`]'s code,
/// access and page protection requirements.
// SAFETY: the caller supplies the relationship between decoded offsets and live memory.
pub unsafe fn apply_overlay_bytes(
    overlay_bytes: &[u8],
    slots_bytes: &[u8],
    slide: u64,
    got_memory_is_readonly: bool,
    verify_expected_got: bool,
) -> Result<AppliedOverlay, StartupOverlayError> {
    let alloc = crate::PROCESS_ALLOC.handle();
    let manifest = OverlayManifest::decode(overlay_bytes, alloc)
        .map_err(StartupOverlayError::DecodeOverlay)?;
    let slots = SlotTable::decode(slots_bytes, alloc).map_err(StartupOverlayError::DecodeSlots)?;
    let image_base_addr = slots.image_base_vaddr().wrapping_add(slide);
    // SAFETY: caller upholds the contract that `image_base_addr + slot.got_at` points to live
    // mapped 8-byte GOT cells in this process.
    unsafe {
        apply_overlay_manifest(&manifest, &slots, image_base_addr, got_memory_is_readonly, verify_expected_got)
    }
}

/// Core runtime driver over a decoded [`OverlayManifest`] and [`SlotTable`].
/// A protection error can occur after publication. In that case the new
/// GOT targets remain mapped and startup must still fail.
///
/// # Safety
/// The caller must guarantee that every `image_base_addr.wrapping_add(slot.got_at)` for entries
/// in `manifest` is a live, initialized, 8-byte-aligned GOT cell suitable for
/// atomic access with exposed provenance. Exclude competing patchers,
/// page protection changes and concurrent non-atomic accesses during patching.
/// No cell may overlap any borrowed input or other immutable storage.
/// If `got_memory_is_readonly`, the entire affected pages must permit temporary
/// read-write access and restoration to read-only. Otherwise cells must be writable.
/// Published entries must implement the replaced functions' ABI and safety contracts.
// SAFETY: the caller must establish these requirements even when expected
// pointer verification is disabled.
pub unsafe fn apply_overlay_manifest(
    manifest: &OverlayManifest<'_, '_>,
    slots: &SlotTable<'_>,
    image_base_addr: u64,
    got_memory_is_readonly: bool,
    verify_expected_got: bool,
) -> Result<AppliedOverlay, StartupOverlayError> {
    let alloc = crate::PROCESS_ALLOC.handle();
    // Phase 1: fail-fast ABI + UUID + target verification BEFORE mapping any executable memory.
    if manifest.platform != host_platform() {
        return Err(StartupOverlayError::Plan(OverlayApplyError::PlatformMismatch {
            overlay: manifest.platform,
            baseline: host_platform(),
        }));
    }
    // An empty record would share its entry address with the next body or veneer.
    for entry in manifest.entries() {
        let invalid = |error| {
            StartupOverlayError::DecodeOverlay(OverlayCodecError::InvalidRecord { symbol: entry.symbol, error })
        };
        validate_executable_record(&entry.record, Some(native_arch())).map_err(invalid)?;
        // Exportable x86-64 frames can use Windows saves that SysV cannot unwind.
        entry.record.unwind().map_err(|why| invalid(blaze_tier::record::FormError::Unwind(why)))?;
    }
    let measure = measure_overlay_slab(manifest, slots).map_err(StartupOverlayError::Plan)?;
    if measure.entry_count == 0 {
        return Ok(AppliedOverlay {
            applied_fns: 0,
            live_got_stubs: 0,
            in_slot_without_stub: 0,
            slab_base: 0,
            slab_len: 0,
        });
    }

    let page_size = sys::page().map_err(StartupOverlayError::Sys)?;
    let mapped_len = measure.slab_len.max(1).checked_next_multiple_of(page_size)
        .filter(|&len| len <= isize::MAX.cast_unsigned())
        .ok_or(StartupOverlayError::Plan(OverlayApplyError::AddressOverflow {
            what: "page-aligned overlay slab length",
        }))?;
    let mut slab = MappedOverlaySlab::allocate(mapped_len)?;

    // Phase 2: relocate replacement CodeRecords against the real mapped W^X address.
    let slab_base_u64 = crate::wide(slab.base.as_ptr().expose_provenance());
    let plan = plan_overlay_application(manifest, slots, image_base_addr, slab_base_u64, alloc)
        .map_err(StartupOverlayError::Plan)?;

    // Phase 3: write relocated bytes under strict W^X discipline and flush instruction cache.
    slab.write_and_make_executable(plan.code_bytes())?;

    // Phase 4: verify every baseline GOT cell and atomically swap all 8-byte GOT pointers.
    let swaps = plan.got_swaps();
    // SAFETY: the caller supplies live GOT cells and permits protection changes.
    // The replacement slab is executable and remains mapped after publication.
    let (slab_base, slab_len) = unsafe {
        apply_got_swaps(slab, swaps, page_size, got_memory_is_readonly, verify_expected_got)
    }?;

    let live_got_stubs = swaps.iter().filter(|s| s.has_live_got_stub).count();
    let in_slot_without_stub = swaps.len().saturating_sub(live_got_stubs);

    Ok(AppliedOverlay {
        applied_fns: swaps.len(),
        live_got_stubs,
        in_slot_without_stub,
        slab_base,
        slab_len,
    })
}

/// Queries the running executable's ASLR slide (`_dyld_get_image_vmaddr_slide(0)` on macOS,
/// `dl_iterate_phdr` main-executable `dlpi_addr` on Linux).
pub fn current_image_slide() -> Result<u64, StartupOverlayError> {
    #[cfg(target_os = "macos")]
    {
        Ok(blaze_sys::macos_sample::main_image_slide())
    }
    #[cfg(target_os = "linux")]
    {
        use core::ffi::{c_int, c_void};
        use blaze_sys::posix::thread::{dl_iterate_phdr, dl_phdr_info};

        struct State {
            found: bool,
            base: u64,
        }

        // SAFETY: the loader must supply a live program header descriptor and
        // return our exclusive State pointer unchanged for each callback.
        unsafe extern "C" fn on_phdr(
            info: *mut dl_phdr_info,
            size: usize,
            data: *mut c_void,
        ) -> c_int {
            if info.is_null() || data.is_null() || size < core::mem::offset_of!(dl_phdr_info, dlpi_phdr) {
                return 0;
            }
            // SAFETY: only read the two fields in the loader-supplied prefix.
            // Older loaders need not provide the trailing counters and TLS fields.
            let (name, base) = unsafe { ((*info).dlpi_name, (*info).dlpi_addr) };
            // SAFETY: callbacks are serial and the caller suspends access to
            // its local State until the walk returns.
            let state = unsafe { &mut *data.cast::<State>() };
            // The main executable always has an empty `dlpi_name` (or null).
            let is_main = name.is_null()
                // SAFETY: non-null `dlpi_name` points to a NUL-terminated C string owned by ld.so.
                || unsafe { *name == 0 };
            if is_main {
                state.base = base;
                state.found = true;
                return 1;
            }
            0
        }

        let mut state = State { found: false, base: 0 };
        // SAFETY: `on_phdr` only touches `info` (read-only) and `&mut state` synchronously on
        // this thread during `dl_iterate_phdr`.
        let _ = unsafe { dl_iterate_phdr(Some(on_phdr), core::ptr::from_mut(&mut state).cast::<c_void>()) };
        if state.found {
            Ok(state.base)
        } else {
            Err(StartupOverlayError::SlideUnavailable)
        }
    }
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
// SAFETY: Darwin declares this pthread toggle with one C int and void return.
unsafe extern "C" {
    /// `<pthread.h>` Apple Silicon W^X per-thread toggle for `MAP_JIT` regions.
    fn pthread_jit_write_protect_np(enabled: core::ffi::c_int);
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
struct JitWriteGuard;

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
impl JitWriteGuard {
    fn enter() -> Self {
        // SAFETY: switching the calling thread's `MAP_JIT` write-protection bit to writable
        // before copying code bytes. Drop re-enables write protection before publication.
        unsafe { pthread_jit_write_protect_np(0) };
        Self
    }
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
impl Drop for JitWriteGuard {
    fn drop(&mut self) {
        // SAFETY: the copy scope drops this guard on the same thread that enabled writes.
        unsafe { pthread_jit_write_protect_np(1) };
    }
}

/// RAII handle over an allocated W^X overlay code slab; automatically `munmap`s on error paths
/// until [`MappedOverlaySlab::leak_for_process_lifetime`] commits it for publication.
struct MappedOverlaySlab {
    base: NonNull<u8>,
    len: usize,
}

impl MappedOverlaySlab {
    fn allocate(len: usize) -> Result<Self, StartupOverlayError> {
        #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
        let base = {
            let prot = Prot::READ | Prot::WRITE | Prot::EXEC;
            let flags = MapFlags::PRIVATE | MapFlags::ANONYMOUS | MapFlags::JIT;
            // SAFETY: anonymous `MAP_JIT` mapping without `MAP_FIXED`; affects no existing memory.
            unsafe { mmap(None, len, prot, flags, None, 0) }.map_err(|errno| {
                StartupOverlayError::MmapFailed { call: "mmap(MAP_JIT)", errno: i32::from(errno.raw()) }
            })?
        };
        #[cfg(not(all(target_os = "macos", target_arch = "aarch64")))]
        let base = {
            let prot = Prot::READ | Prot::WRITE;
            let flags = MapFlags::PRIVATE | MapFlags::ANONYMOUS;
            // SAFETY: anonymous private RW mapping without `MAP_FIXED`; affects no existing memory.
            unsafe { mmap(None, len, prot, flags, None, 0) }.map_err(|errno| {
                StartupOverlayError::MmapFailed { call: "mmap(RW)", errno: i32::from(errno.raw()) }
            })?
        };
        Ok(Self { base, len })
    }

    fn write_and_make_executable(&mut self, bytes: &[u8]) -> Result<(), StartupOverlayError> {
        if bytes.len() > self.len {
            return Err(StartupOverlayError::Plan(OverlayApplyError::AddressOverflow {
                what: "overlay code exceeds mapped slab",
            }));
        }
        #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
        {
            let _guard = JitWriteGuard::enter();
            // SAFETY: `self.base` points to `self.len >= bytes.len()` uniquely owned bytes of a
            // newly allocated `MAP_JIT` slab with write protection disabled by `JitWriteGuard`.
            unsafe {
                core::ptr::copy_nonoverlapping(bytes.as_ptr(), self.base.as_ptr(), bytes.len());
            }
            drop(_guard);
            sys::flush_exec_icache(self.base, bytes.len()).map_err(StartupOverlayError::Sys)?;
        }
        #[cfg(not(all(target_os = "macos", target_arch = "aarch64")))]
        {
            // SAFETY: `self.base` points to `self.len >= bytes.len()` uniquely owned RW bytes.
            unsafe {
                core::ptr::copy_nonoverlapping(bytes.as_ptr(), self.base.as_ptr(), bytes.len());
            }
            // SAFETY: no live mutable Rust references exist to `self.base..self.base + self.len`;
            // transitioning strictly from RW to RX enforces W^X before any call can target it.
            unsafe { mprotect(self.base, self.len, Prot::READ | Prot::EXEC) }.map_err(|errno| {
                StartupOverlayError::MprotectFailed {
                    addr: self.base.addr().get(),
                    len: self.len,
                    errno: i32::from(errno.raw()),
                }
            })?;
            sys::flush_exec_icache(self.base, bytes.len()).map_err(StartupOverlayError::Sys)?;
        }
        Ok(())
    }

    fn leak_for_process_lifetime(self) -> (usize, usize) {
        // Published entry points remain callable for the process lifetime.
        let published = core::mem::ManuallyDrop::new(self);
        (published.base.addr().get(), published.len)
    }
}

impl Drop for MappedOverlaySlab {
    fn drop(&mut self) {
        // Drop cannot propagate an unmap failure. Leave the unused mapping to process
        // teardown in that case and preserve the original overlay error.
        // SAFETY: publication consumes the slab, so only unpublished slabs reach Drop.
        let _ = unsafe { munmap(self.base, self.len) };
    }
}

/// RAII guard restoring read-only protection on temporarily writable GOT pages (`__DATA_CONST` /
/// `PT_GNU_RELRO`) even if an error or unwind occurs mid-batch.
struct GotPageRwGuard {
    pages: crate::guarded::Guarded<'static, blaze_own::cap::Vec<NonNull<u8>>>,
    unlocked: usize,
    page_size: usize,
}

impl GotPageRwGuard {
    // SAFETY: caller must own protection changes on every affected page
    // through guard drop and supply the actual system page size.
    unsafe fn unlock_pages(
        swaps: &[GotSwap],
        page_size: usize,
    ) -> Result<Self, StartupOverlayError> {
        let mask = !(page_size - 1);
        let alloc = crate::PROCESS_ALLOC.handle();
        let pages = with alloc = alloc { blaze_own::cap::Vec::try_with_capacity(swaps.len()) }
            .map_err(|cause| StartupOverlayError::Plan(OverlayApplyError::Allocation { what: "GOT pages", cause }))?;
        let mut guard = Self { pages: crate::guarded::guard(pages, alloc), unlocked: 0, page_size };
        let addrs = &mut guard.pages.get_mut().0;
        for swap in swaps {
            let addr = usize::from_ne_bytes(swap.got_vm_addr.to_ne_bytes());
            let page_addr = addr & mask;
            let ptr = NonNull::new(core::ptr::with_exposed_provenance_mut::<u8>(page_addr)).ok_or(
                StartupOverlayError::MprotectFailed { addr: page_addr, len: page_size, errno: 14 },
            )?;
            with alloc = alloc { addrs.push(ptr); }
        }
        // Swaps are in symbol order. Avoid scanning all prior pages for each slot.
        addrs.sort_unstable();
        addrs.dedup();
        while let Some(&ptr) = guard.pages.as_slice().get(guard.unlocked) {
            // SAFETY: the caller permits changing the containing page's protection.
            // Masking by the system page size gives that page's aligned base.
            if let Err(errno) = unsafe { mprotect(ptr, page_size, Prot::READ | Prot::WRITE) } {
                guard.finish()?;
                return Err(StartupOverlayError::MprotectFailed {
                    addr: ptr.addr().get(),
                    len: page_size,
                    errno: i32::from(errno.raw()),
                });
            }
            guard.unlocked += 1;
        }
        Ok(guard)
    }

    fn finish(mut self) -> Result<(), StartupOverlayError> {
        self.restore()
    }

    fn restore(&mut self) -> Result<(), StartupOverlayError> {
        // Drain even on failure so every unlocked page gets a restoration
        // attempt and Drop has nothing left to do after explicit finish.
        let mut result = Ok(());
        let pages = &mut self.pages.get_mut().0;
        pages.truncate(self.unlocked);
        self.unlocked = 0;
        while let Some(ptr) = pages.pop() {
            // SAFETY: these are the same live page bases and size used to unlock the GOT.
            if let Err(errno) = unsafe { mprotect(ptr, self.page_size, Prot::READ) } {
                if result.is_ok() {
                    result = Err(StartupOverlayError::MprotectFailed {
                        addr: ptr.addr().get(),
                        len: self.page_size,
                        errno: i32::from(errno.raw()),
                    });
                }
            }
        }
        result
    }
}

impl Drop for GotPageRwGuard {
    fn drop(&mut self) {
        // During unwinding there is no caller to receive the error. Never
        // resume execution with unexpectedly writable RELRO pages.
        if self.restore().is_err() {
            std::process::abort();
        }
    }
}

// SAFETY: the caller must satisfy apply_overlay_manifest's GOT and page
// requirements and supply the executable slab backing the new addresses.
unsafe fn apply_got_swaps(
    slab: MappedOverlaySlab,
    swaps: &[GotSwap],
    page_size: usize,
    got_memory_is_readonly: bool,
    verify_expected_got: bool,
) -> Result<(usize, usize), StartupOverlayError> {
    // Validate all addresses before changing any protection.
    for swap in swaps {
        if swap.got_vm_addr == 0 || swap.got_vm_addr % 8 != 0 {
            return Err(StartupOverlayError::UnalignedGotAddr {
                symbol: swap.symbol,
                got_vm_addr: swap.got_vm_addr,
            });
        }
    }
    // Even an atomic load requires a location valid for writes. Keep the guard
    // through verification and publication, restoring protection on mismatch.
    let rw_guard = if got_memory_is_readonly {
        // SAFETY: the caller grants protection changes for these live GOT pages.
        Some(unsafe { GotPageRwGuard::unlock_pages(swaps, page_size) }?)
    } else {
        None
    };
    if verify_expected_got {
        for swap in swaps {
            let addr = usize::from_ne_bytes(swap.got_vm_addr.to_ne_bytes());
            // SAFETY: the checks above establish non-nullness and alignment.
            // The manifest caller supplies a live initialized cell for atomic access.
            let cell = unsafe { &*core::ptr::with_exposed_provenance::<AtomicU64>(addr) };
            let found = cell.load(Ordering::Acquire);
            if found != swap.expected_old_addr {
                if let Some(guard) = rw_guard {
                    guard.finish()?;
                }
                return Err(StartupOverlayError::GotValueMismatch {
                    symbol: swap.symbol,
                    got_vm_addr: swap.got_vm_addr,
                    expected: swap.expected_old_addr,
                    found,
                });
            }
        }
    }

    // Commit before the first store. Once a reader can observe a new target,
    // even a failed protection restore must leave the slab executable.
    let mapping = slab.leak_for_process_lifetime();
    for swap in swaps {
        let addr = usize::from_ne_bytes(swap.got_vm_addr.to_ne_bytes());
        // SAFETY: `addr` was verified non-null and 8-byte aligned in Pass 1, its page is writable
        // (either unlocked by `GotPageRwGuard` or caller-provided writable memory), and the new
        // executable slab bytes were already written and icache-invalidated.
        let cell = unsafe { &*core::ptr::with_exposed_provenance::<AtomicU64>(addr) };
        cell.store(swap.new_exec_addr, Ordering::Release);
    }
    if let Some(guard) = rw_guard {
        guard.finish()?;
    }
    Ok(mapping)
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_code::record::Symbol;
    use blaze_export::{
        Entry, IncrementalLayoutConfig, OverlayEntryIn, Panic, VecImageSink,
        RecordFunction, RecordsProgramIn, SequentialExportRunner, Tier, encode_overlay,
        export_records_par_into_sink_with_slots,
    };
    use blaze_tier::record::{BasicDeclares, Emitted, declare, encoded, read, seal, seal_x86_64};

    fn overlay_bytes(
        slots: &SlotTable<'_>,
        entry: OverlayEntryIn<'_>,
    ) -> crate::guarded::Guarded<'static, blaze_own::cap::Vec<u8>> {
        let alloc = blaze_own::testing::heap().alloc();
        let bytes = with alloc = alloc {
            encode_overlay(slots.platform(), slots.binary_uuid(), slots.generation(), &[entry])
                .expect("encode BZOV01")
        };
        crate::guarded::guard(bytes, alloc)
    }

    fn make_const_fn(platform: Platform, val: u16) -> blaze_tier::record::RecordBytes<'static> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut rec = Emitted::new_in(alloc);
        with alloc = alloc {
            if platform.is_x86_64() {
                rec.code.push(0xB8); // mov eax, imm32
                rec.code.extend_from_slice(&u32::from(val).to_le_bytes());
                rec.code.push(0xC3); // ret
            } else {
                let mov = 0x5280_0000u32 | (u32::from(val) << 5); // mov w0, #imm16
                rec.code.extend_from_slice(&mov.to_le_bytes());
                rec.code.extend_from_slice(&0xD65F_03C0u32.to_le_bytes()); // ret
            }
        }
        declare(&mut rec, &BasicDeclares).expect("declare");
        let sealed = if platform.is_x86_64() { seal_x86_64(rec) } else { seal(rec) }.expect("seal");
        encoded(&sealed, alloc)
    }

    #[test]
    fn got_guard_unlocks_interleaved_pages_once_in_address_order() {
        let page = sys::page().expect("page size");
        // SAFETY: private anonymous pages owned exclusively by this test.
        let base = unsafe {
            mmap(None, 2 * page, Prot::READ, MapFlags::PRIVATE | MapFlags::ANONYMOUS, None, 0)
        }
        .expect("map GOT pages");
        let first = base.as_ptr().expose_provenance();
        let swaps = [page, 0, page + 8, 8].map(|offset| GotSwap {
            symbol: Symbol::of_name("overlay_page"),
            got_vm_addr: crate::wide(first + offset),
            expected_old_addr: 0,
            new_exec_addr: 0,
            home_vm_addr: 0,
            has_live_got_stub: false,
        });
        // SAFETY: both pages are private to this test and remain mapped until guard drop.
        let guard = unsafe { GotPageRwGuard::unlock_pages(&swaps, page) }.expect("unlock GOT pages");
        assert_eq!(guard.pages.as_slice().len(), 2);
        assert_eq!(guard.pages.as_slice()[0], base);
        assert_eq!(guard.pages.as_slice()[1].addr().get(), first + page);
        guard.finish().expect("restore read-only GOT pages");
        // SAFETY: the guard has released the two pages and no references remain.
        unsafe { munmap(base, 2 * page) }.expect("unmap GOT pages");
    }

    #[test]
    fn runtime_wx_overlay_executes_patched_code_and_swaps_readonly_got_page() {
        let platform = host_platform();
        let alloc = blaze_own::testing::heap().alloc();
        let main_sym = Symbol::of_name("overlay_rt_main");
        let new_rec = make_const_fn(platform, 77);
        let slots = baseline(main_sym);
        let slot = *slots.slot_of(main_sym).expect("main slot");

        // Allocate a real read-only mapped page standing in for `__DATA_CONST` / `PT_GNU_RELRO`
        // at synthetic `image_base_addr` so `image_base_addr + slot.got_at` lands inside our page.
        let page = sys::page().expect("page size");
        // SAFETY: anonymous private RW mapping solely owned by this test.
        let got_page = unsafe {
            mmap(None, page, Prot::READ | Prot::WRITE, MapFlags::PRIVATE | MapFlags::ANONYMOUS, None, 0)
        }
        .expect("mmap got page");
        let page_off = usize::try_from(slot.got_at % u64::try_from(page).unwrap()).unwrap();
        assert!(page_off % 8 == 0 && page_off <= page - 8);
        let got_cell_addr = got_page.as_ptr().expose_provenance() + page_off;
        let image_base_addr = u64::try_from(got_cell_addr).unwrap().wrapping_sub(slot.got_at);
        let expected_old = image_base_addr.wrapping_add(slot.at);
        // SAFETY: `got_cell_addr` is 8-byte aligned inside our freshly mapped RW page.
        unsafe { (*core::ptr::with_exposed_provenance::<AtomicU64>(got_cell_addr)).store(expected_old, Ordering::Release) };
        // Lock the GOT page read-only, mirroring dyld `__DATA_CONST` / ld.so `PT_GNU_RELRO`.
        // SAFETY: `got_page` is uniquely owned by this test and no mutable refs exist.
        unsafe { mprotect(got_page, page, Prot::READ) }.expect("mprotect RO");

        // Build BZOV01 overlay with matching ABI hash.
        let entry = OverlayEntryIn {
            symbol: main_sym,
            expected_abi_hash: slot.abi_hash,
            record: read(new_rec.as_slice()).expect("read new"),
        };
        let ov_bytes = overlay_bytes(&slots, entry);
        let manifest = OverlayManifest::decode(ov_bytes.as_slice(), alloc).expect("decode BZOV01");

        // Apply overlay: must unlock RO GOT page, swap atomically, re-lock RO, and map W^X code!
        // SAFETY: `image_base_addr + slot.got_at` lands on the 8-byte aligned `got_cell_addr`
        // inside `got_page` owned exclusively by this test.
        let applied = unsafe { apply_overlay_manifest(&manifest, &slots, image_base_addr, true, true) }
            .expect("apply startup overlay");
        assert_eq!(applied.applied_fns, 1);

        // Read back the swapped function pointer and execute it directly!
        // SAFETY: the aligned word is initialized, read-only and private to
        // this thread. No concurrent access or live atomic borrow remains.
        let fn_ptr_u64 = unsafe { core::ptr::with_exposed_provenance::<u64>(got_cell_addr).read() };
        assert_ne!(fn_ptr_u64, expected_old);
        let code = core::ptr::with_exposed_provenance::<()>(usize::from_ne_bytes(fn_ptr_u64.to_ne_bytes()));
        // SAFETY: `code` points to valid, icache-flushed executable code with C ABI `() -> u32`.
        let patched_fn: extern "C" fn() -> u32 = unsafe { core::mem::transmute(code) };
        assert_eq!(patched_fn(), 77);

        // Clean up the test's synthetic GOT page.
        // SAFETY: `got_page` is no longer referenced after assertions complete.
        unsafe { munmap(got_page, page) }.expect("munmap got page");
    }

    fn baseline(main_sym: Symbol) -> SlotTable<'static> {
        let platform = host_platform();
        let alloc = blaze_own::testing::heap().alloc();
        let base_rec = make_const_fn(platform, 5);
        let fns = [RecordFunction {
            symbol: main_sym,
            record: read(base_rec.as_slice()).expect("read base"),
            tier: Tier::Optimized,
        }];
        let prog = RecordsProgramIn {
            name: "overlay-abi-test",
            functions: &fns,
            data: &[],
            entry: Entry::CMain { main: main_sym },
            panic: Panic::Abort,
            personality: None,
            tls: None,
            profile: None,
            natives: None,
            exports: &[],
            inits: &[],
            bootstrap_init: None,
            symbol_names: &[],
            producer: None,
        };
        let mut image = crate::guarded::guard(blaze_own::cap::Vec::new(), alloc);
        let mut sink = VecImageSink::new(&mut image.get_mut().0, alloc);
        let (_, _, slots) = export_records_par_into_sink_with_slots(
            &prog,
            &[],
            platform,
            IncrementalLayoutConfig::PADDED,
            &mut sink,
            alloc,
            &SequentialExportRunner,
        )
        .expect("sink")
        .expect("export");
        slots.expect("slot table")
    }

    #[test]
    fn overlay_refuses_empty_entry_and_foreign_platform_before_publication() {
        let alloc = blaze_own::testing::heap().alloc();
        let symbol = Symbol::of_name("overlay_empty");
        let slots = baseline(symbol);
        let mut rec = Emitted::new_in(alloc);
        declare(&mut rec, &BasicDeclares).expect("declare");
        let sealed = if host_platform().is_x86_64() { seal_x86_64(rec) } else { seal(rec) }.expect("seal");
        let empty = encoded(&sealed, alloc);
        let entry = OverlayEntryIn {
            symbol,
            expected_abi_hash: slots.slot_of(symbol).expect("slot").abi_hash,
            record: read(empty.as_slice()).expect("valid container"),
        };
        let bytes = overlay_bytes(&slots, entry);
        let mut manifest = OverlayManifest::decode(bytes.as_slice(), alloc).expect("manifest");
        let cell = AtomicU64::new(0);
        let base = crate::wide(cell.as_ptr().expose_provenance()).wrapping_sub(slots.slot_of(symbol).expect("slot").got_at);
        // SAFETY: the only GOT cell is the live, aligned atomic above.
        let err = unsafe { apply_overlay_manifest(&manifest, &slots, base, false, true) }
            .expect_err("empty entry");
        assert!(matches!(err, StartupOverlayError::DecodeOverlay(OverlayCodecError::InvalidRecord {
            error: blaze_tier::record::FormError::Length { have: 0, .. }, ..
        })));
        manifest.platform = Platform::WindowsArm64;
        // SAFETY: same live GOT cell as above.
        let err = unsafe { apply_overlay_manifest(&manifest, &slots, base, false, true) }
            .expect_err("foreign platform");
        assert!(matches!(err, StartupOverlayError::Plan(OverlayApplyError::PlatformMismatch { .. })));
        assert_eq!(cell.load(Ordering::Acquire), 0);
    }

    #[cfg(target_arch = "x86_64")]
    #[test]
    fn sysv_overlay_refuses_windows_saves_before_publication() {
        let alloc = blaze_own::testing::heap().alloc();
        let symbol = Symbol::of_name("overlay_windows_saves");
        let slots = baseline(symbol);
        let slot = slots.slot_of(symbol).expect("slot");
        let mut rec = Emitted::new_in(alloc);
        with alloc = alloc {
            rec.code.extend_from_slice(&[0x55, 0x48, 0x89, 0xe5, 0x57, 0x56, 0x5e, 0x5f, 0x5d, 0xc3]);
        }
        rec.frame = 16;
        rec.unwind_frame = Some(blaze_code::unwind::Frame { x_pairs: 0, d_pairs: 3 });
        let sealed = seal_x86_64(rec).expect("exportable Windows frame");
        let record = encoded(&sealed, alloc);
        let bytes = overlay_bytes(&slots, OverlayEntryIn {
            symbol,
            expected_abi_hash: slot.abi_hash,
            record: read(record.as_slice()).expect("valid container"),
        });
        let manifest = OverlayManifest::decode(bytes.as_slice(), alloc).expect("manifest");
        let cell = AtomicU64::new(0);
        let base = crate::wide(cell.as_ptr().expose_provenance()).wrapping_sub(slot.got_at);
        // SAFETY: the sole GOT address resolves to the live, aligned atomic above.
        let err = unsafe { apply_overlay_manifest(&manifest, &slots, base, false, true) }
            .expect_err("Windows frame on SysV");
        assert!(matches!(err, StartupOverlayError::DecodeOverlay(OverlayCodecError::InvalidRecord {
            error: blaze_tier::record::FormError::Unwind(blaze_code::unwind::UnwindError::FrameBits { .. }), ..
        })));
        assert_eq!(cell.load(Ordering::Acquire), 0);
    }

    #[test]
    fn runtime_overlay_refuses_abi_hash_mismatch_without_touching_got() {
        let alloc = blaze_own::testing::heap().alloc();
        let main_sym = Symbol::of_name("overlay_abi_mismatch");
        let slots = baseline(main_sym);
        let new_rec = make_const_fn(host_platform(), 9);
        let slot = *slots.slot_of(main_sym).expect("main slot");

        let mut bad_abi = slot.abi_hash;
        bad_abi[0] ^= 0xFF;
        let entry = OverlayEntryIn {
            symbol: main_sym,
            expected_abi_hash: bad_abi,
            record: read(new_rec.as_slice()).expect("read new"),
        };
        let ov_bytes = overlay_bytes(&slots, entry);
        let manifest = OverlayManifest::decode(ov_bytes.as_slice(), alloc).expect("decode BZOV01");

        let cell = AtomicU64::new(0);
        let base = crate::wide(cell.as_ptr().expose_provenance()).wrapping_sub(slot.got_at);
        // SAFETY: the sole GOT address resolves to the live, aligned atomic above.
        let err = unsafe { apply_overlay_manifest(&manifest, &slots, base, false, false) }
            .expect_err("must refuse ABI mismatch");
        assert_eq!(cell.load(Ordering::Acquire), 0);
        assert!(matches!(
            err,
            StartupOverlayError::Plan(OverlayApplyError::AbiHashMismatch { symbol, .. })
                if symbol == main_sym
        ));
    }
}
