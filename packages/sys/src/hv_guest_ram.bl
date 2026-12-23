use crate::bulk_io::slab::AlignedByteLen;

// Both hypervisor drivers are AArch64-only.
#[cfg(target_os = "linux")]
const GUEST_PAGE_BYTES: usize = usize::from_ne_bytes(HV_PAGE_SIZE_4K.to_ne_bytes());
#[cfg(target_os = "macos")]
const GUEST_PAGE_BYTES: usize = usize::from_ne_bytes(HV_PAGE_SIZE_16K.to_ne_bytes());

/// Fresh anonymous private host RAM (`mmap(MAP_PRIVATE | MAP_ANONYMOUS, PROT_READ | PROT_WRITE)`),
/// never executable on the host, never `MAP_JIT`, never file-backed, never shared.
///
/// On Apple Silicon only a validated slice of this allocation may reach `hv_vm_map`
/// to avoid the SPTM `XNU_USER_EXEC` stage-2 kernel panic.
pub struct AnonymousPrivateGuestRam {
    base: NonNull<u8>,
    len: AlignedByteLen<GUEST_PAGE_BYTES>,
}

// SAFETY: ownership of private anonymous pages and their unmapping have no thread affinity.
unsafe impl Send for AnonymousPrivateGuestRam {}
// SAFETY: safe shared access is read-only. Unsafe mapping callers must exclude guest
// execution for the entire lifetime of any host slice, including on other threads.
unsafe impl Sync for AnonymousPrivateGuestRam {}

impl AnonymousPrivateGuestRam {
    #[blaze::noalloc]
    #[blaze::nopanic]
    fn map_pages(bytes: usize) -> Result<Self, Errno> {
        // The platform allocator already checked its guest page multiple.
        let len = AlignedByteLen::<GUEST_PAGE_BYTES>::new(bytes).ok_or(Errno::Overflow)?;
        // SAFETY: `hint = None`, `file = None`, `MAP_PRIVATE | MAP_ANONYMOUS`, `PROT_READ | PROT_WRITE`
        // allocates brand-new non-executable private anonymous pages owned exclusively by this struct.
        let base = unsafe {
            mmap(
                None,
                len.get(),
                Prot::READ.with(Prot::WRITE),
                MapFlags::PRIVATE.with(MapFlags::ANONYMOUS),
                None,
                0,
            )
        }?;
        Ok(AnonymousPrivateGuestRam { base, len })
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn len(&self) -> usize {
        self.len.get()
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn is_empty(&self) -> bool {
        self.len.get() == 0
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn as_slice(&self) -> &[u8] {
        // SAFETY: one non-null, zero-filled mapping of at most isize::MAX bytes, live
        // for this borrow. Mapping callers exclude guest access while slices exist.
        unsafe { core::slice::from_raw_parts(self.base.as_ptr(), self.len.get()) }
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn as_mut_slice(&mut self) -> &mut [u8] {
        // SAFETY: the non-null initialized RW mapping fits in isize. The exclusive
        // borrow excludes host aliases and mapping callers must exclude guest access.
        unsafe { core::slice::from_raw_parts_mut(self.base.as_ptr(), self.len.get()) }
    }

    /// Leaks the host allocation on VM teardown failure so the kernel never frees live stage-2 RAM.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn leak_on_teardown_failure(self) {
        core::mem::forget(self);
    }
}

impl Drop for AnonymousPrivateGuestRam {
    fn drop(&mut self) {
        // SAFETY: `self.base` and `self.len.get()` come directly from our private `mmap`, and no VM maps it.
        if unsafe { munmap(self.base, self.len.get()) }.is_err() {}
    }
}
