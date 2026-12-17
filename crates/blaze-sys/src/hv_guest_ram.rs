/// Fresh anonymous private host RAM (`mmap(MAP_PRIVATE | MAP_ANONYMOUS, PROT_READ | PROT_WRITE)`),
/// never executable on the host, never `MAP_JIT`, never file-backed, never shared.
///
/// On Apple Silicon only a validated slice of this allocation may reach `hv_vm_map`
/// to avoid the SPTM `XNU_USER_EXEC` stage-2 kernel panic.
pub struct AnonymousPrivateGuestRam {
    base: NonNull<u8>,
    len: usize,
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
        // Both slice accessors require the entire mapping to fit in an isize.
        if bytes > usize::from_ne_bytes(isize::MAX.to_ne_bytes()) {
            return Err(Errno::Overflow);
        }
        // SAFETY: `hint = None`, `file = None`, `MAP_PRIVATE | MAP_ANONYMOUS`, `PROT_READ | PROT_WRITE`
        // allocates brand-new non-executable private anonymous pages owned exclusively by this struct.
        let base = unsafe {
            mmap(
                None,
                bytes,
                Prot::READ.with(Prot::WRITE),
                MapFlags::PRIVATE.with(MapFlags::ANONYMOUS),
                None,
                0,
            )
        }?;
        Ok(AnonymousPrivateGuestRam { base, len: bytes })
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn len(&self) -> usize {
        self.len
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn as_slice(&self) -> &[u8] {
        // SAFETY: one non-null, zero-filled mapping of at most isize::MAX bytes, live
        // for this borrow. Mapping callers exclude guest access while slices exist.
        unsafe { core::slice::from_raw_parts(self.base.as_ptr(), self.len) }
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn as_mut_slice(&mut self) -> &mut [u8] {
        // SAFETY: the non-null initialized RW mapping fits in isize. The exclusive
        // borrow excludes host aliases and mapping callers must exclude guest access.
        unsafe { core::slice::from_raw_parts_mut(self.base.as_ptr(), self.len) }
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
        // SAFETY: `self.base` and `self.len` come directly from our private `mmap`, and no VM maps it.
        if unsafe { munmap(self.base, self.len) }.is_err() {}
    }
}
