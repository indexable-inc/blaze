//! Optional Darwin entry points and the packed directory attribute request.

use core::ffi::{CStr, c_char, c_void};
use core::num::NonZeroU64;
use core::sync::atomic::{AtomicPtr, AtomicU32, Ordering};
use crate::{Errno, Fd, Path};
use crate::posix::thread::{RTLD_DEFAULT, symbol};
use super::{ATTR_BIT_MAP_COUNT, ATTR_CMN_MODTIME, ATTR_CMN_NAME, ATTR_CMN_OBJTYPE,
    ATTR_CMN_RETURNED_ATTRS, ATTR_FILE_DATALENGTH, CloneFlags, attrlist, getattrlistbulk, said};

fn lookup(name: &CStr) -> Result<*mut c_void, Errno> {
    // SAFETY: the process-wide lookup handle is always live.
    unsafe { symbol(RTLD_DEFAULT, name) }.map(|p| p.as_ptr()).ok_or(Errno::NoSys)
}

struct Entry(&'static CStr, AtomicPtr<c_void>);

impl Entry {
    const fn new(name: &'static CStr) -> Self {
        Self(name, AtomicPtr::new(core::ptr::null_mut()))
    }

    fn address(&self) -> Result<*mut c_void, Errno> {
        let cached = self.1.load(Ordering::Acquire);
        if !cached.is_null() {
            return Ok(cached);
        }
        let address = lookup(self.0)?;
        self.1.store(address, Ordering::Release);
        Ok(address)
    }
}

static CLONE: Entry = Entry::new(c"clonefileat");
static WAIT: Entry = Entry::new(c"__ulock_wait2");
static WAKE: Entry = Entry::new(c"__ulock_wake");

/// Entry points available in libSystem. Clone support also depends on the volume.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct DarwinCaps {
    /// Bulk attribute enumeration.
    pub getattrlistbulk: bool,
    /// Path-relative cloning.
    pub clonefileat: bool,
    /// Open file cloning.
    pub fclonefileat: bool,
    /// Nanosecond address waits.
    pub ulock_wait2: bool,
    /// Address wakeups.
    pub ulock_wake: bool,
}

impl DarwinCaps {
    /// Resolve optional symbols without touching files or blocking on a wait.
    pub fn probe() -> Self {
        Self {
            getattrlistbulk: lookup(c"getattrlistbulk").is_ok(),
            clonefileat: CLONE.address().is_ok(),
            fclonefileat: lookup(c"fclonefileat").is_ok(),
            ulock_wait2: WAIT.address().is_ok(),
            ulock_wake: WAKE.address().is_ok(),
        }
    }
}

/// Fetch one batch of packed Darwin records. Returns the entry count (zero at EOF).
/// Each record starts with its byte length and returned attribute bitmap. Consult
/// that bitmap before reading the name reference, object type, mtime and data size.
pub fn directory_batch(dir: Fd, buffer: &mut [u8]) -> Result<usize, Errno> {
    let mut attrs = attrlist {
        bitmapcount: ATTR_BIT_MAP_COUNT,
        commonattr: ATTR_CMN_RETURNED_ATTRS | ATTR_CMN_NAME | ATTR_CMN_OBJTYPE | ATTR_CMN_MODTIME,
        fileattr: ATTR_FILE_DATALENGTH,
        ..attrlist::default()
    };
    // SAFETY: the request and exclusive output buffer live through the synchronous call.
    let count = unsafe {
        getattrlistbulk(dir.raw(), (&raw mut attrs).cast(), buffer.as_mut_ptr().cast(), buffer.len(), 0)
    };
    usize::try_from(said(count)?).map_err(crate::overflow)
}

/// Create a copy-on-write clone relative to two directory descriptors.
pub fn clonefile_at(src_dir: Fd, src: Path<'_>, dst_dir: Fd, dst: Path<'_>, flags: CloneFlags) -> Result<(), Errno> {
    type CloneAt = unsafe extern "C" fn(i32, *const c_char, i32, *const c_char, u32) -> i32;
    // SAFETY: sys/clonefile.h signature, with both NUL-terminated paths live.
    let result = unsafe {
        let call: CloneAt = core::mem::transmute(CLONE.address()?);
        call(src_dir.raw(), src.as_ptr().cast(), dst_dir.raw(), dst.as_ptr().cast(), flags.bits())
    };
    said(result).map(drop)
}

// XNU bsd/sys/ulock.h, process-private 32-bit word.
const UL_COMPARE_AND_WAIT: u32 = 1;

/// Wait while the word matches. Recheck it after any wake. Zero would mean forever.
pub fn ulock_wait2(word: &AtomicU32, expected: u32, timeout_ns: NonZeroU64) -> Result<(), Errno> {
    type Wait = unsafe extern "C" fn(u32, *mut c_void, u64, u64, u64) -> i32;
    // SAFETY: __ulock_wait2 ABI, live aligned atomic, no secondary operand.
    let result = unsafe {
        let call: Wait = core::mem::transmute(WAIT.address()?);
        call(UL_COMPARE_AND_WAIT, word.as_ptr().cast(), expected.into(), timeout_ns.get(), 0)
    };
    said(result).map(drop)
}

/// Wake one waiter, returning false if no thread was waiting.
pub fn ulock_wake(word: &AtomicU32) -> Result<bool, Errno> {
    type Wake = unsafe extern "C" fn(u32, *mut c_void, u64) -> i32;
    // SAFETY: __ulock_wake ABI, same address and operation as the wait.
    let result = unsafe {
        let call: Wake = core::mem::transmute(WAKE.address()?);
        call(UL_COMPARE_AND_WAIT, word.as_ptr().cast(), 0)
    };
    match said(result) {
        Ok(_) => Ok(true),
        Err(Errno::NoEnt) => Ok(false),
        Err(error) => Err(error),
    }
}
