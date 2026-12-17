//! Virtual memory (V8-ready lazy/COW 4 KiB page table + VMA tree), COW overlay VFS + pseudo-FS,
//! open file descriptor table, pipes/eventfd/timerfd/epoll, and zero-trust virtual socket models
//! for [`crate::linux_sentry::LinuxSentry`] (`#![no_std]`, `#![forbid(unsafe_code)]`,
//! `#![blaze::sans_io]`).

#![forbid(unsafe_code)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use blaze_own::cap::{BTreeMap, Vec};
use blaze_own::{ABTreeMap, ARc, Alloc, AllocFailure, DropWith, LinearGuard, Refused};

use crate::elf64::{LINUX_PAGE_SIZE, LINUX_USER_END, page_align_down, page_align_up};
use crate::guarded::{ByteQueue, Guard, GuardedString, GuardedVec, InsertError, guard};
use crate::linux_abi::{
    EACCES, EEXIST, EFAULT, EFBIG, EINVAL, EISDIR, ELOOP, ENAMETOOLONG, ENOENT, ENOMEM, ENOSPC,
    ENOTDIR, ENOTEMPTY, EOPNOTSUPP, EROFS, LinuxTermios, LinuxWinsize, MAP_ANONYMOUS,
    MAP_DENYWRITE, MAP_EXECUTABLE, MAP_FIXED, MAP_FIXED_NOREPLACE, MAP_NORESERVE, MAP_PRIVATE,
    MAP_SHARED, MAP_STACK,
    O_ACCMODE, O_WRONLY, PROT_EXEC, PROT_READ, PROT_WRITE, S_IFDIR, S_IFLNK, S_IFREG,
};

// ---------------------------------------------------------------------------
// Bounds & Constants (Rule 18)
// ---------------------------------------------------------------------------

pub const PAGE_SIZE_USIZE: usize = 4096;
pub const PAGE_SHIFT: u32 = 12;
pub const DEFAULT_MMAP_BASE: u64 = 0x0000_7000_0000_0000;
pub const MAX_VMAS: usize = 4096;
pub const MAX_RESIDENT_PAGES: usize = 131_072; // 512 MiB default cap
pub const MAX_SYMLINK_DEPTH: usize = 40;
pub const MAX_PATH_LEN: usize = 4096;
pub const MAX_PIPE_BYTES: usize = 65_536;
pub const MAX_FDS_PER_PROC: usize = 1024;
pub const MAX_EPOLL_INTERESTS: usize = 1024;
pub const MAX_SOCKETS: usize = 256;

// ---------------------------------------------------------------------------
// AArch64 EL0 Register File
// ---------------------------------------------------------------------------

/// Complete AArch64 EL0 thread register context transferred between hypervisor drivers and
/// [`crate::linux_sentry::LinuxSentry`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Aarch64Regs {
    /// General-purpose registers `x0..=x30` (`x8` = Linux syscall nr, `x0..=x5` = args, `x0` = ret).
    pub x: [u64; 31],
    /// `SP_EL0` (user stack pointer, 16-byte aligned).
    pub sp: u64,
    /// `ELR_EL1` / `PC` (instruction address of next EL0 instruction).
    pub pc: u64,
    /// `SPSR_EL1` / `PSTATE` (NZCV flags and EL0t mode).
    pub pstate: u64,
    /// `TPIDR_EL0` (AArch64 TLS base register used by glibc/musl/V8).
    pub tpidr_el0: u64,
}

// ---------------------------------------------------------------------------
// O(1) Copy-on-Write Guest Address Space (V8-Ready Lazy + COW Page Table)
// ---------------------------------------------------------------------------

/// One 4 KiB physical guest page frame shared via `ARc` for O(1) COW fork and snapshots.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PageFrame {
    pub bytes: [u8; PAGE_SIZE_USIZE],
}

impl PageFrame {
    pub fn zeroed() -> PageFrame {
        PageFrame { bytes: [0u8; PAGE_SIZE_USIZE] }
    }
}

/// One virtual memory area (`VMA`) in a guest process address space.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Vma<'a> {
    pub start: u64,
    pub end: u64,
    pub prot: u32,
    pub flags: u32,
    pub label: GuardedString<'a>,
}

impl<'a> Vma<'a> {
    pub fn contains(&self, addr: u64) -> bool {
        addr >= self.start && addr < self.end
    }
}

/// Reason a guest memory access or page fault failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PageFaultOutcome {
    /// Fault resolved (lazy zero-page allocated or COW frame split); guest may retry instruction.
    Resolved { page_va: u64, cow_split: bool, lazy_alloc: bool },
    /// Invalid address or permission violation -> deliver `SIGSEGV`.
    Segfault { addr: u64 },
    /// Resident page budget exceeded (`MAX_RESIDENT_PAGES`).
    OutOfMemory,
}

// Linux exposes one errno for both allocation limits and refused layouts.
pub(crate) fn allocation_errno(why: AllocFailure) -> u16 {
    match why {
        AllocFailure::CapacityOverflow { .. } | AllocFailure::Refused { .. } => ENOMEM,
    }
}

fn refused_errno<T>(refused: Refused<T>) -> u16 {
    allocation_errno(refused.why)
}

/// A snapshot owns the sparse table and shares only the resident frames. Frame
/// handles have ordinary drop glue so removal and table teardown release each share.
pub(crate) struct ResidentPages<'a>(Guard<'a, BTreeMap<u64, ARc<'a, PageFrame>>>);

impl<'a> ResidentPages<'a> {
    fn allocate_zeroed(&mut self, page: u64) -> Result<(), u16> {
        let frame = ARc::try_new_in(PageFrame::zeroed(), self.0.1).map_err(refused_errno)?;
        self.insert(page, frame)
    }

    fn writable(&mut self, page: u64, splits: &mut u64) -> Result<&mut PageFrame, u16> {
        let alloc = self.0.1;
        let frame = self.0.0.get_mut(&page).ok_or(EFAULT)?;
        if ARc::get_mut(frame).is_none() {
            // Only replace the live share once its private copy exists.
            *frame = ARc::try_new_in((**frame).clone(), alloc).map_err(refused_errno)?;
            *splits = splits.saturating_add(1);
        }
        ARc::get_mut(frame).ok_or(EFAULT)
    }

    pub(crate) fn insert(&mut self, page: u64, frame: ARc<'a, PageFrame>) -> Result<(), u16> {
        if self.as_map().contains_key(&page) {
            return Err(EEXIST);
        }
        let inserted = with alloc = self.0.1 { self.0.0.try_insert(page, frame) };
        inserted.map(|_| ()).map_err(refused_errno)
    }

    pub(crate) fn as_map(&self) -> &BTreeMap<u64, ARc<'a, PageFrame>> {
        &self.0.0
    }
}

impl Clone for ResidentPages<'_> {
    fn clone(&self) -> Self {
        let alloc = self.0.1;
        let pages = with alloc = alloc { self.0.0.clone_in() };
        Self(guard(pages, alloc))
    }
}

impl core::fmt::Debug for ResidentPages<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_map().entries(self.as_map().iter()).finish()
    }
}

/// Per-process guest virtual address space supporting lazy allocation, V8 multi-GB `PROT_NONE`
/// virtual reservations, W^X `mprotect` splitting, `MADV_DONTNEED`, and O(1) COW `ARc` sharing.
#[derive(Clone, Debug)]
pub struct GuestAddressSpace<'a> {
    alloc: Alloc<'a>,
    /// Sorted, non-overlapping VMAs.
    pub vmas: GuardedVec<'a, Vma<'a>>,
    /// Sparse resident 4 KiB pages keyed by `va >> 12`, wrapped in `ARc` for O(1) COW sharing!
    pub(crate) pages: ResidentPages<'a>,
    pub brk_base: u64,
    pub brk_current: u64,
    pub mmap_cursor: u64,
    pub cow_splits: u64,
    pub lazy_allocs: u64,
    pub max_resident_pages: usize,
}

impl<'a> GuestAddressSpace<'a> {
    pub fn new(alloc: Alloc<'a>) -> GuestAddressSpace<'a> {
        GuestAddressSpace {
            alloc,
            vmas: GuardedVec::new_in(alloc),
            pages: ResidentPages(guard(BTreeMap::new(), alloc)),
            brk_base: 0x0000_0000_1000_0000,
            brk_current: 0x0000_0000_1000_0000,
            mmap_cursor: DEFAULT_MMAP_BASE,
            cow_splits: 0,
            lazy_allocs: 0,
            max_resident_pages: MAX_RESIDENT_PAGES,
        }
    }

    pub fn resident_pages(&self) -> usize {
        self.pages.as_map().len()
    }

    /// Finds the VMA covering `addr`, if any.
    pub fn find_vma(&self, addr: u64) -> Option<&Vma<'a>> {
        let idx = self.vmas.as_slice().partition_point(|v| v.end <= addr);
        let vma = self.vmas.get(idx)?;
        if vma.contains(addr) { Some(vma) } else { None }
    }

    /// Inserts a VMA covering `[start..end)`, replacing any overlapping range.
    pub fn map_region(
        &mut self,
        start: u64,
        len: u64,
        prot: u32,
        flags: u32,
        label: &str,
    ) -> Result<u64, u16> {
        if len == 0 || prot & !(PROT_READ | PROT_WRITE | PROT_EXEC) != 0 {
            return Err(EINVAL);
        }
        // This address space implements private COW pages only. Never silently
        // turn a shared mapping into a private copy, even for anonymous memory.
        if flags & MAP_SHARED != 0 {
            return Err(EOPNOTSUPP);
        }
        // Linux ignores these legacy loader flags, including on private file mappings.
        let flags = flags & !(MAP_DENYWRITE | MAP_EXECUTABLE);
        let supported = MAP_PRIVATE | MAP_FIXED | MAP_FIXED_NOREPLACE | MAP_ANONYMOUS
            | MAP_NORESERVE | MAP_STACK;
        if flags & MAP_PRIVATE == 0 || flags & !supported != 0 {
            return Err(EINVAL);
        }
        if label.len() >= MAX_PATH_LEN {
            return Err(ENAMETOOLONG);
        }
        let aligned_len = page_align_up(len, LINUX_PAGE_SIZE).ok_or(ENOMEM)?;
        let label = with alloc = self.alloc { GuardedString::try_from_str(label) }.map_err(allocation_errno)?;
        let mut next_cursor = self.mmap_cursor;
        let addr = if (flags & MAP_FIXED) != 0 || (flags & MAP_FIXED_NOREPLACE) != 0 {
            if (start & (LINUX_PAGE_SIZE - 1)) != 0 {
                return Err(EINVAL);
            }
            let end = start.checked_add(aligned_len).ok_or(ENOMEM)?;
            if end > LINUX_USER_END {
                return Err(ENOMEM);
            }
            if self.has_overlap(start, end) {
                if (flags & MAP_FIXED_NOREPLACE) != 0 {
                    return Err(EEXIST);
                }
                // Reserve the replacement's slot before committing any splits or page drops.
                self.remove_range(start, end, MAX_VMAS - 1)?;
            } else if self.vmas.len() >= MAX_VMAS {
                return Err(ENOMEM);
            }
            start
        } else if self.vmas.len() >= MAX_VMAS {
            return Err(ENOMEM);
        } else if start != 0
            && (start & (LINUX_PAGE_SIZE - 1)) == 0
            && start.checked_add(aligned_len).is_some_and(|e| {
                e <= LINUX_USER_END && !self.has_overlap(start, e)
            })
        {
            start
        } else {
            next_cursor = self.find_free_range(aligned_len)?;
            next_cursor
        };

        let end = addr.checked_add(aligned_len).ok_or(ENOMEM)?;
        let idx = self.vmas.as_slice().partition_point(|v| v.start < addr);
        self.vmas.insert_shift(
            idx,
            Vma {
                start: addr,
                end,
                prot,
                flags,
                label,
            },
        ).map_err(|cause| match cause {
            InsertError::Allocation(why) => allocation_errno(why),
            InsertError::OutOfBounds { .. } => EINVAL,
        })?;
        self.mmap_cursor = next_cursor;
        Ok(addr)
    }

    /// Unmaps `[start..start+len)`, splitting partial VMAs and releasing resident pages.
    pub fn unmap_region(&mut self, start: u64, len: u64) -> Result<(), u16> {
        if len == 0 || (start & (LINUX_PAGE_SIZE - 1)) != 0 {
            return Err(EINVAL);
        }
        let aligned_len = page_align_up(len, LINUX_PAGE_SIZE).ok_or(EINVAL)?;
        let end = start.checked_add(aligned_len).ok_or(EINVAL)?;
        if end > LINUX_USER_END {
            return Err(EINVAL);
        }
        self.remove_range(start, end, MAX_VMAS)
    }

    fn remove_range(&mut self, start: u64, end: u64, max_remaining: usize) -> Result<(), u16> {
        let mut next_vmas = self.split_range(start, end, None, max_remaining)?;
        // A fixed replacement must be insertable before the old mapping goes away.
        next_vmas.try_reserve(MAX_VMAS.saturating_sub(max_remaining)).map_err(allocation_errno)?;
        self.vmas = next_vmas;
        self.drop_pages_in_range(start, end);
        Ok(())
    }

    /// Changes protections on `[start..start+len)`, splitting boundary VMAs (V8 JIT W^X!).
    pub fn protect_region(&mut self, start: u64, len: u64, new_prot: u32) -> Result<(), u16> {
        if (start & (LINUX_PAGE_SIZE - 1)) != 0
            || new_prot & !(PROT_READ | PROT_WRITE | PROT_EXEC) != 0
        {
            return Err(EINVAL);
        }
        if len == 0 {
            return Ok(());
        }
        let aligned_len = page_align_up(len, LINUX_PAGE_SIZE).ok_or(ENOMEM)?;
        let end = start.checked_add(aligned_len).ok_or(ENOMEM)?;
        if !self.is_range_fully_mapped(start, end) {
            return Err(ENOMEM);
        }

        self.vmas = self.split_range(start, end, Some(new_prot), MAX_VMAS)?;
        Ok(())
    }

    // Stage all labels and splits before changing the live mappings. None
    // removes the intersection, Some changes its protection.
    fn split_range(
        &self,
        start: u64,
        end: u64,
        protection: Option<u32>,
        limit: usize,
    ) -> Result<GuardedVec<'a, Vma<'a>>, u16> {
        let extra = if protection.is_some() { 2 } else { 1 };
        let capacity = self.vmas.len().checked_add(extra).ok_or(ENOMEM)?.min(limit);
        let mut next = GuardedVec::with_capacity_in(capacity, self.alloc).map_err(allocation_errno)?;
        for vma in self.vmas.iter() {
            let mut append = |start, end, prot| -> Result<(), u16> {
                if next.len() >= limit {
                    return Err(ENOMEM);
                }
                let label = with alloc = self.alloc { GuardedString::try_from_str(vma.label.as_str()) }
                    .map_err(allocation_errno)?;
                next.try_push(Vma { start, end, prot, flags: vma.flags, label }).map_err(refused_errno)
            };
            if vma.end <= start || vma.start >= end || protection == Some(vma.prot) {
                append(vma.start, vma.end, vma.prot)?;
            } else {
                if vma.start < start {
                    append(vma.start, start, vma.prot)?;
                }
                if let Some(prot) = protection {
                    append(vma.start.max(start), vma.end.min(end), prot)?;
                }
                if vma.end > end {
                    append(end, vma.end, vma.prot)?;
                }
            }
        }
        Ok(next)
    }

    /// Returns `true` iff every byte in `[start..end)` is covered by contiguous VMAs.
    pub fn is_range_fully_mapped(&self, start: u64, end: u64) -> bool {
        self.covers_range(start, end, 0)
    }

    fn covers_range(&self, start: u64, end: u64, required: u32) -> bool {
        if start > end || end > LINUX_USER_END {
            return false;
        }
        if start == end {
            return true;
        }
        let mut cursor = start;
        let idx = self.vmas.as_slice().partition_point(|v| v.end <= start);
        for vma in self.vmas.iter().skip(idx) {
            if vma.start > cursor || (vma.prot & required) != required {
                return false;
            }
            if vma.end > cursor {
                cursor = vma.end;
                if cursor >= end {
                    return true;
                }
            }
        }
        cursor >= end
    }

    /// Drops resident physical pages in `[start..end)` (used by `MADV_DONTNEED` / `MADV_FREE` and `munmap`).
    pub fn drop_pages_in_range(&mut self, start: u64, end: u64) {
        if start >= end {
            return;
        }
        let p_start = start >> PAGE_SHIFT;
        let p_end = ((end - 1) >> PAGE_SHIFT) + 1;
        with alloc = self.alloc { self.pages.0.0.retain(|&page_no, _| page_no < p_start || page_no >= p_end) }
    }

    /// Adjusts the process program break (`brk`), mapping/unmapping `[heap]` VMA as needed.
    pub fn set_brk(&mut self, requested: u64) -> u64 {
        if requested == 0 || requested < self.brk_base {
            return self.brk_current;
        }
        let Some(old_end) = page_align_up(self.brk_current, LINUX_PAGE_SIZE) else {
            return self.brk_current;
        };
        let Some(new_end) = page_align_up(requested, LINUX_PAGE_SIZE) else {
            return self.brk_current;
        };
        if new_end > old_end {
            if self.has_overlap(old_end, new_end) {
                return self.brk_current;
            }
            if self
                .map_region(
                    old_end,
                    new_end - old_end,
                    PROT_READ | PROT_WRITE,
                    MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED,
                    "[heap]",
                )
                .is_err()
            {
                return self.brk_current;
            }
        } else if new_end < old_end {
            if self.unmap_region(new_end, old_end - new_end).is_err() {
                return self.brk_current;
            }
        }
        self.brk_current = requested;
        self.brk_current
    }

    /// Resolves a hardware Data or Instruction Abort at `far` (lazy zero-page fill or COW split).
    pub fn handle_page_fault(&mut self, far: u64, is_write: bool, is_exec: bool) -> PageFaultOutcome {
        let Some(vma) = self.find_vma(far) else {
            return PageFaultOutcome::Segfault { addr: far };
        };
        let prot = vma.prot;
        if is_exec && (prot & PROT_EXEC) == 0 {
            return PageFaultOutcome::Segfault { addr: far };
        }
        if is_write && (prot & PROT_WRITE) == 0 {
            return PageFaultOutcome::Segfault { addr: far };
        }
        if !is_write && !is_exec && (prot & PROT_READ) == 0 {
            return PageFaultOutcome::Segfault { addr: far };
        }

        let page_no = far >> PAGE_SHIFT;
        let page_va = page_align_down(far, LINUX_PAGE_SIZE);

        if let Some(frame) = self.pages.as_map().get(&page_no) {
            if is_write && ARc::strong_count(frame) > 1 {
                if self.pages.writable(page_no, &mut self.cow_splits).is_err() {
                    return PageFaultOutcome::OutOfMemory;
                }
                return PageFaultOutcome::Resolved { page_va, cow_split: true, lazy_alloc: false };
            }
            return PageFaultOutcome::Resolved { page_va, cow_split: false, lazy_alloc: false };
        }

        if self.pages.as_map().len() >= self.max_resident_pages {
            return PageFaultOutcome::OutOfMemory;
        }
        if self.pages.allocate_zeroed(page_no).is_err() {
            return PageFaultOutcome::OutOfMemory;
        }
        self.lazy_allocs = self.lazy_allocs.saturating_add(1);
        PageFaultOutcome::Resolved { page_va, cow_split: false, lazy_alloc: true }
    }

    /// Writes bytes directly into guest memory, performing COW splits and lazy allocation.
    ///
    /// Validate the entire range and page budget before touching any frame.
    /// If `check_vma_write` is `false`, allows initial ELF loading into read-only/exec segments.
    pub fn write_bytes(
        &mut self,
        va: u64,
        data: &[u8],
        check_vma_write: bool,
    ) -> Result<(), u16> {
        if data.is_empty() {
            return Ok(());
        }
        let Ok(length) = u64::try_from(data.len()) else { return Err(EFAULT) };
        let end = va.checked_add(length).ok_or(EFAULT)?;
        let required = if check_vma_write { PROT_WRITE } else { 0 };
        if !self.covers_range(va, end, required) {
            return Err(EFAULT);
        }
        // One frame at most per touched page. Only count holes when the budget is tight.
        let first = va >> PAGE_SHIFT;
        let past_last = ((end - 1) >> PAGE_SHIFT) + 1;
        let mut available = self.max_resident_pages.saturating_sub(self.pages.as_map().len());
        let Ok(budget) = u64::try_from(available) else { return Err(ENOMEM) };
        if budget < past_last.checked_sub(first).ok_or(EFAULT)? {
            for page in first..past_last {
                if !self.pages.as_map().contains_key(&page) {
                    available = available.checked_sub(1).ok_or(ENOMEM)?;
                }
            }
        }
        // A later frame or COW allocation can still fail despite the page budget.
        // Make the entire range writable before copying the first guest byte.
        for page_no in first..past_last {
            if !self.pages.as_map().contains_key(&page_no) {
                if self.pages.as_map().len() >= self.max_resident_pages {
                    return Err(ENOMEM);
                }
                self.pages.allocate_zeroed(page_no)?;
                self.lazy_allocs = self.lazy_allocs.saturating_add(1);
            }
            self.pages.writable(page_no, &mut self.cow_splits)?;
        }
        let mut cursor = va;
        let mut rem = data;
        while !rem.is_empty() {
            let page_no = cursor >> PAGE_SHIFT;
            let Ok(page_off) = usize::try_from(cursor & (LINUX_PAGE_SIZE - 1)) else { return Err(EFAULT) };
            let take = rem.len().min(PAGE_SIZE_USIZE.checked_sub(page_off).ok_or(EFAULT)?);
            let page_end = page_off.checked_add(take).ok_or(EFAULT)?;
            let frame = self.pages.0.0.get_mut(&page_no).ok_or(EFAULT)?;
            let frame_mut = ARc::get_mut(frame).ok_or(EFAULT)?;
            frame_mut.bytes.get_mut(page_off..page_end).ok_or(EFAULT)?
                .copy_from_slice(rem.get(..take).ok_or(EFAULT)?);
            let Ok(step) = u64::try_from(take) else { return Err(EFAULT) };
            cursor = cursor.checked_add(step).ok_or(EFAULT)?;
            rem = rem.get(take..).ok_or(EFAULT)?;
        }
        Ok(())
    }

    /// Reads bytes from guest memory (unallocated pages inside valid readable VMAs read as zeros).
    /// Leaves `dst` unchanged if any byte lies outside readable mappings.
    pub fn read_bytes(&self, va: u64, dst: &mut [u8]) -> Result<(), u16> {
        if dst.is_empty() {
            return Ok(());
        }
        let Ok(length) = u64::try_from(dst.len()) else { return Err(EFAULT) };
        let end = va.checked_add(length).ok_or(EFAULT)?;
        if !self.covers_range(va, end, PROT_READ) {
            return Err(EFAULT);
        }
        let mut cursor = va;
        let mut out = dst;
        while !out.is_empty() {
            let page_no = cursor >> PAGE_SHIFT;
            let Ok(page_off) = usize::try_from(cursor & (LINUX_PAGE_SIZE - 1)) else { return Err(EFAULT) };
            let take = out.len().min(PAGE_SIZE_USIZE.checked_sub(page_off).ok_or(EFAULT)?);
            let page_end = page_off.checked_add(take).ok_or(EFAULT)?;
            let chunk = out.get_mut(..take).ok_or(EFAULT)?;
            if let Some(frame) = self.pages.as_map().get(&page_no) {
                chunk.copy_from_slice(frame.bytes.get(page_off..page_end).ok_or(EFAULT)?);
            } else {
                chunk.fill(0);
            }
            let Ok(step) = u64::try_from(take) else { return Err(EFAULT) };
            cursor = cursor.checked_add(step).ok_or(EFAULT)?;
            out = out.get_mut(take..).ok_or(EFAULT)?;
        }
        Ok(())
    }

    pub fn read_u32(&self, va: u64) -> Result<u32, u16> {
        let mut buf = [0u8; 4];
        self.read_bytes(va, &mut buf)?;
        Ok(u32::from_le_bytes(buf))
    }

    pub fn write_u32(&mut self, va: u64, value: u32) -> Result<(), u16> {
        self.write_bytes(va, &value.to_le_bytes(), true)
    }

    pub fn read_u64(&self, va: u64) -> Result<u64, u16> {
        let mut buf = [0u8; 8];
        self.read_bytes(va, &mut buf)?;
        Ok(u64::from_le_bytes(buf))
    }

    pub fn write_u64(&mut self, va: u64, value: u64) -> Result<(), u16> {
        self.write_bytes(va, &value.to_le_bytes(), true)
    }

    /// Reads a NUL-terminated UTF-8 guest string within both `max_len` and `MAX_PATH_LEN`.
    pub fn read_cstr(&self, va: u64, max_len: usize) -> Result<GuardedString<'a>, u16> {
        if va == 0 {
            return Err(EFAULT);
        }
        let alloc = self.alloc;
        let mut bytes = LinearGuard::new(Vec::new(), move |v: Vec<u8>| v.drop_with(alloc));
        let mut cursor = va;
        for _ in 0..max_len.min(MAX_PATH_LEN) {
            let mut b = [0u8; 1];
            self.read_bytes(cursor, &mut b)?;
            let [byte] = b;
            if byte == 0 {
                let Ok(s) = core::str::from_utf8(bytes.as_slice()) else { return Err(EINVAL) };
                let text = with alloc = alloc { GuardedString::try_from_str(s) };
                return text.map_err(allocation_errno);
            }
            with alloc = alloc { bytes.try_push(byte).map_err(refused_errno)?; }
            cursor = cursor.checked_add(1).ok_or(EFAULT)?;
        }
        Err(ENAMETOOLONG)
    }

    /// Formats `/proc/self/maps` deterministically.
    pub fn format_proc_maps(&self) -> GuardedString<'a> {
        use core::fmt::Write as _;
        let mut out = GuardedString::new_in(self.alloc);
        for vma in self.vmas.iter() {
            let r = if (vma.prot & PROT_READ) != 0 { 'r' } else { '-' };
            let w = if (vma.prot & PROT_WRITE) != 0 { 'w' } else { '-' };
            let x = if (vma.prot & PROT_EXEC) != 0 { 'x' } else { '-' };
            let p = if (vma.flags & MAP_PRIVATE) != 0 { 'p' } else { 's' };
            if writeln!(
                out,
                "{:012x}-{:012x} {}{}{}{} 00000000 00:00 0 {}",
                vma.start,
                vma.end,
                r,
                w,
                x,
                p,
                vma.label.as_str()
            )
            .is_err()
            {
                break;
            }
        }
        out
    }

    fn has_overlap(&self, start: u64, end: u64) -> bool {
        let idx = self.vmas.as_slice().partition_point(|v| v.end <= start);
        self.vmas.get(idx).is_some_and(|v| v.start < end)
    }

    fn find_free_range(&self, aligned_len: u64) -> Result<u64, u16> {
        let mut candidate = page_align_down(self.mmap_cursor.min(LINUX_USER_END), LINUX_PAGE_SIZE);
        // Visit each gap once. An overlap moves the upper bound to the VMA's start,
        // which can be above the previous trial start.
        let idx = self.vmas.as_slice().partition_point(|v| v.start < candidate);
        for vma in self.vmas.iter().take(idx).rev() {
            if vma.end <= candidate.checked_sub(aligned_len).ok_or(ENOMEM)? {
                break;
            }
            candidate = vma.start;
        }
        let start = candidate.checked_sub(aligned_len).ok_or(ENOMEM)?;
        if start < self.brk_base.checked_add(64 * 1024 * 1024).ok_or(ENOMEM)? {
            return Err(ENOMEM);
        }
        Ok(start)
    }
}

// ---------------------------------------------------------------------------
// COW Overlay Virtual Filesystem + Synthetic Pseudo-FS
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VfsEntryKind {
    File,
    Dir,
    Symlink,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VfsEntry<'a> {
    pub kind: VfsEntryKind,
    pub inode: u64,
    pub mode: u32,
    pub bytes: GuardedVec<'a, u8>,
    pub symlink_target: GuardedString<'a>,
    pub mtime_ns: u64,
    pub readonly: bool,
}

impl<'a> VfsEntry<'a> {
    fn file(inode: u64, mode: u32, bytes: GuardedVec<'a, u8>, mtime_ns: u64, readonly: bool) -> Self
    using alloc: Alloc<'a> {
        Self {
            kind: VfsEntryKind::File,
            inode,
            mode,
            bytes,
            symlink_target: GuardedString::new(),
            mtime_ns,
            readonly,
        }
    }

    fn dir(inode: u64, permissions: u32, mtime_ns: u64, readonly: bool) -> Self using alloc: Alloc<'a> {
        Self {
            kind: VfsEntryKind::Dir,
            inode,
            mode: S_IFDIR | permissions,
            bytes: GuardedVec::new(),
            symlink_target: GuardedString::new(),
            mtime_ns,
            readonly,
        }
    }

    fn symlink(inode: u64, target: &str, mtime_ns: u64) -> Self using alloc: Alloc<'a> {
        Self {
            kind: VfsEntryKind::Symlink,
            inode,
            mode: S_IFLNK | 0o777,
            bytes: GuardedVec::new(),
            symlink_target: GuardedString::from_str(target),
            mtime_ns,
            readonly: false,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OverlaySlot<'a> {
    Present(VfsEntry<'a>),
    Whiteout,
}

/// Copy-on-Write layered virtual filesystem:
/// - `base`: shared immutable root image (O(1) cloned via `ARc` on snapshot/fork!).
/// - `overlay`: mutable COW delta with whiteout tombstones for `unlinkat`/`renameat2`.
#[derive(Clone, Debug)]
pub struct CowVfs<'a> {
    alloc: Alloc<'a>,
    base: ARc<'a, ABTreeMap<'a, GuardedString<'a>, VfsEntry<'a>>>,
    overlay: ABTreeMap<'a, GuardedString<'a>, OverlaySlot<'a>>,
    next_inode: u64,
}

impl<'a> CowVfs<'a> {
    pub fn new(alloc: Alloc<'a>) -> CowVfs<'a> {
        let mut base_map = ABTreeMap::new_in(alloc);
        let dirs: [(&str, bool); 6] = [
            ("/", false),
            ("/bin", false),
            ("/dev", true),
            ("/lib", true),
            ("/proc", true),
            ("/tmp", false),
        ];
        let mut next_inode = 1u64;
        for (path, ro) in dirs {
            base_map.insert(
                GuardedString::from_str_in(path, alloc),
                with alloc = alloc { VfsEntry::dir(next_inode, 0o755, 0, ro) },
            );
            next_inode += 1;
        }
        CowVfs {
            alloc,
            base: ARc::new_in(base_map, alloc),
            overlay: ABTreeMap::new_in(alloc),
            next_inode,
        }
    }

    /// Seeds a file, directory, or symlink into the immutable base layer before execution.
    pub fn seed_base_file(&mut self, path: &str, bytes: &[u8], mode: u32, readonly: bool) {
        let norm = with alloc = self.alloc { normalize_abs_path("", path) };
        self.ensure_base_parents(norm.as_str(), readonly);
        let ino = self.alloc_inode();
        let map = ARc::make_mut(&mut self.base);
        map.insert(
            norm,
            with alloc = self.alloc {
                VfsEntry::file(ino, S_IFREG | (mode & 0o7777), GuardedVec::from_slice(bytes), 0, readonly)
            },
        );
    }

    pub fn seed_base_dir(&mut self, path: &str, readonly: bool) {
        let norm = with alloc = self.alloc { normalize_abs_path("", path) };
        self.ensure_base_parents(norm.as_str(), readonly);
        if self.base.contains_key(norm.as_str()) {
            return;
        }
        let ino = self.alloc_inode();
        let map = ARc::make_mut(&mut self.base);
        map.insert(
            norm,
            with alloc = self.alloc { VfsEntry::dir(ino, 0o755, 0, readonly) },
        );
    }

    pub fn seed_base_symlink(&mut self, path: &str, target: &str) {
        let norm = with alloc = self.alloc { normalize_abs_path("", path) };
        self.ensure_base_parents(norm.as_str(), false);
        let ino = self.alloc_inode();
        let map = ARc::make_mut(&mut self.base);
        map.insert(
            norm,
            with alloc = self.alloc { VfsEntry::symlink(ino, target, 0) },
        );
    }

    fn ensure_base_parents(&mut self, norm: &str, readonly: bool) {
        let mut cursor = norm;
        while let Some((prefix, _)) = cursor.rsplit_once('/') {
            let parent = if prefix.is_empty() { "/" } else { prefix };
            if !self.base.contains_key(parent) {
                let ino = self.alloc_inode();
                let map = ARc::make_mut(&mut self.base);
                map.insert(
                    GuardedString::from_str_in(parent, self.alloc),
                    with alloc = self.alloc { VfsEntry::dir(ino, 0o755, 0, readonly) },
                );
            }
            if prefix.is_empty() {
                break;
            }
            cursor = parent;
        }
    }

    fn alloc_inode(&mut self) -> u64 {
        let ino = self.next_inode;
        self.next_inode = self.next_inode.saturating_add(1);
        ino
    }

    /// Looks up a normalized canonical path without following a trailing symlink.
    pub fn lookup_raw(&self, canonical: &str) -> Option<&VfsEntry<'a>> {
        if let Some(slot) = self.overlay.get(canonical) {
            return match slot {
                OverlaySlot::Present(entry) => Some(entry),
                OverlaySlot::Whiteout => None,
            };
        }
        self.base.get(canonical)
    }

    /// Walk links before applying later `..` components. Missing paths may be synthetic
    /// or creation targets, so only known non-directories fail traversal here.
    pub fn resolve_path(
        &self,
        base_dir: &str,
        raw_path: &str,
        follow_last_symlink: bool,
    ) -> Result<GuardedString<'a>, u16> {
        use blaze_own::cap::String;

        if raw_path.is_empty() {
            return Err(ENOENT);
        }
        let base = if raw_path.starts_with('/') { "" } else { base_dir };
        if raw_path.len() >= MAX_PATH_LEN || base.len() >= MAX_PATH_LEN {
            return Err(ENAMETOOLONG);
        }
        if raw_path.contains('\0') || base.contains('\0') {
            return Err(EINVAL);
        }
        // Each link adds at most one borrowed suffix. Never rebuild or rescan
        // the remaining path when substituting a target.
        let alloc = self.alloc;
        let mut pending = GuardedVec::new_in(alloc);
        pending.try_push(raw_path).map_err(refused_errno)?;
        if !base.is_empty() {
            pending.try_push(base).map_err(refused_errno)?;
        }
        let mut current = LinearGuard::new(String::new(), move |s: String| s.drop_with(alloc));
        let mut followed = 0;
        while let Some(path) = pending.pop() {
            let part = match path.split_once('/') {
                Some((part, rest)) => {
                    pending.try_push(rest).map_err(refused_errno)?;
                    part
                }
                None => path,
            };
            if part.is_empty() || part == "." {
                continue;
            }
            if part == ".." {
                if let Some(end) = current.as_str().rfind('/') {
                    current.truncate(end);
                }
                continue;
            }
            let parent_len = current.len();
            let next_len = parent_len.checked_add(1)
                .and_then(|n| n.checked_add(part.len())).ok_or(ENAMETOOLONG)?;
            if next_len >= MAX_PATH_LEN {
                return Err(ENAMETOOLONG);
            }
            with alloc = alloc {
                current.try_push('/').map_err(allocation_errno)?;
                current.try_push_str(part).map_err(allocation_errno)?;
            }
            if pending.is_empty() && !follow_last_symlink {
                break;
            }
            let Some(entry) = self.lookup_raw(current.as_str()) else {
                continue;
            };
            match entry.kind {
                VfsEntryKind::Dir => continue,
                VfsEntryKind::File if pending.is_empty() => break,
                VfsEntryKind::File => return Err(ENOTDIR),
                VfsEntryKind::Symlink => {}
            }
            if followed == MAX_SYMLINK_DEPTH {
                return Err(ELOOP);
            }
            followed += 1;
            let target = entry.symlink_target.as_str();
            if target.is_empty() {
                return Err(ENOENT);
            }
            if target.len() >= MAX_PATH_LEN {
                return Err(ENAMETOOLONG);
            }
            if target.contains('\0') {
                return Err(EINVAL);
            }
            current.truncate(if target.starts_with('/') { 0 } else { parent_len });
            pending.try_push(target).map_err(refused_errno)?;
        }
        let resolved = if current.is_empty() { "/" } else { current.as_str() };
        with alloc = alloc { GuardedString::try_from_str(resolved) }.map_err(allocation_errno)
    }

    // Overlay files are dense. Bound growth, including holes, before allocating a copy.
    pub(crate) const MAX_FILE_BYTES: usize = MAX_RESIDENT_PAGES * PAGE_SIZE_USIZE;

    fn check_overlay_size(len: usize) -> Result<(), u16> {
        if len > Self::MAX_FILE_BYTES { Err(EFBIG) } else { Ok(()) }
    }

    fn writable_file(entry: &VfsEntry<'_>) -> Result<(), u16> {
        match entry.kind {
            VfsEntryKind::Dir => Err(EISDIR),
            VfsEntryKind::Symlink => Err(ELOOP),
            VfsEntryKind::File if entry.readonly => Err(EROFS),
            VfsEntryKind::File => Ok(()),
        }
    }

    fn writable_parent(&self, canonical: &str) -> Result<(), u16> {
        if canonical.len() >= MAX_PATH_LEN {
            return Err(ENAMETOOLONG);
        }
        if !canonical.starts_with('/') || canonical.contains('\0')
            || canonical.split('/').skip(1).any(|part| matches!(part, "" | "." | ".."))
        {
            return Err(EINVAL);
        }
        let parent = self.lookup_raw(parent_dir(canonical)).ok_or(ENOENT)?;
        if parent.kind != VfsEntryKind::Dir {
            return Err(ENOTDIR);
        }
        if parent.readonly {
            return Err(EROFS);
        }
        Ok(())
    }

    /// Creates or overwrites a regular file in the COW overlay.
    pub fn write_file(
        &mut self,
        canonical: &str,
        data: &[u8],
        mode: u32,
        mtime_ns: u64,
    ) -> Result<u64, u16> {
        if let Some(existing) = self.lookup_raw(canonical) {
            Self::writable_file(existing)?;
            Self::check_overlay_size(data.len())?;
            let ino = existing.inode;
            let keep_mode = existing.mode;
            self.overlay.insert(
                GuardedString::from_str_in(canonical, self.alloc),
                OverlaySlot::Present(with alloc = self.alloc {
                    VfsEntry::file(ino, keep_mode, GuardedVec::from_slice(data), mtime_ns, false)
                }),
            );
            return Ok(ino);
        }

        self.writable_parent(canonical)?;
        Self::check_overlay_size(data.len())?;

        let ino = self.alloc_inode();
        self.overlay.insert(
            GuardedString::from_str_in(canonical, self.alloc),
            OverlaySlot::Present(with alloc = self.alloc {
                VfsEntry::file(ino, S_IFREG | (mode & 0o7777), GuardedVec::from_slice(data), mtime_ns, false)
            }),
        );
        Ok(ino)
    }

    /// Writes bytes at `offset` into an existing file in the COW overlay (materializing COW copy).
    pub fn pwrite_file(
        &mut self,
        canonical: &str,
        offset: usize,
        data: &[u8],
        mtime_ns: u64,
    ) -> Result<usize, u16> {
        let existing = self.lookup_raw(canonical).ok_or(ENOENT)?;
        Self::writable_file(existing)?;
        if data.is_empty() {
            return Ok(0);
        }
        let end = offset.checked_add(data.len()).ok_or(ENOSPC)?;
        Self::check_overlay_size(end.max(existing.bytes.len()))?;
        let (inode, mode) = (existing.inode, existing.mode);
        let mut bytes = with alloc = self.alloc { GuardedVec::try_from_slice(existing.bytes.as_slice()) }
            .map_err(allocation_errno)?;
        if end > bytes.len() {
            bytes.resize(end, 0).map_err(allocation_errno)?;
        }
        bytes.as_mut_slice().get_mut(offset..end).ok_or(ENOSPC)?.copy_from_slice(data);
        self.overlay.insert(
            GuardedString::from_str_in(canonical, self.alloc),
            OverlaySlot::Present(with alloc = self.alloc {
                VfsEntry::file(inode, mode, bytes, mtime_ns, false)
            }),
        );
        Ok(data.len())
    }

    pub fn truncate_file(&mut self, canonical: &str, new_len: usize, mtime_ns: u64) -> Result<(), u16> {
        let existing = self.lookup_raw(canonical).ok_or(ENOENT)?;
        Self::writable_file(existing)?;
        Self::check_overlay_size(new_len)?;
        let (inode, mode) = (existing.inode, existing.mode);
        let keep = new_len.min(existing.bytes.len());
        let prefix = existing.bytes.as_slice().get(..keep).ok_or(ENOSPC)?;
        let mut bytes = with alloc = self.alloc { GuardedVec::try_from_slice(prefix) }.map_err(allocation_errno)?;
        bytes.resize(new_len, 0).map_err(allocation_errno)?;
        self.overlay.insert(
            GuardedString::from_str_in(canonical, self.alloc),
            OverlaySlot::Present(with alloc = self.alloc {
                VfsEntry::file(inode, mode, bytes, mtime_ns, false)
            }),
        );
        Ok(())
    }

    pub fn mkdir(&mut self, canonical: &str, mode: u32, mtime_ns: u64) -> Result<u64, u16> {
        if self.lookup_raw(canonical).is_some() {
            return Err(EEXIST);
        }
        self.writable_parent(canonical)?;
        let ino = self.alloc_inode();
        self.overlay.insert(
            GuardedString::from_str_in(canonical, self.alloc),
            OverlaySlot::Present(with alloc = self.alloc { VfsEntry::dir(ino, mode & 0o7777, mtime_ns, false) }),
        );
        Ok(ino)
    }

    pub fn symlink(&mut self, canonical: &str, target: &str, mtime_ns: u64) -> Result<u64, u16> {
        if target.is_empty() {
            return Err(ENOENT);
        }
        if target.len() >= MAX_PATH_LEN {
            return Err(ENAMETOOLONG);
        }
        if target.contains('\0') {
            return Err(EINVAL);
        }
        if self.lookup_raw(canonical).is_some() {
            return Err(EEXIST);
        }
        self.writable_parent(canonical)?;
        let ino = self.alloc_inode();
        self.overlay.insert(
            GuardedString::from_str_in(canonical, self.alloc),
            OverlaySlot::Present(with alloc = self.alloc { VfsEntry::symlink(ino, target, mtime_ns) }),
        );
        Ok(ino)
    }

    pub fn unlink(&mut self, canonical: &str, remove_dir: bool) -> Result<(), u16> {
        if canonical == "/" {
            return Err(crate::linux_abi::EBUSY);
        }
        let Some(entry) = self.lookup_raw(canonical) else {
            return Err(ENOENT);
        };
        if entry.readonly {
            return Err(EROFS);
        }
        self.writable_parent(canonical)?;
        if remove_dir {
            if entry.kind != VfsEntryKind::Dir {
                return Err(ENOTDIR);
            }
            if !self.list_dir(canonical)?.is_empty() {
                return Err(ENOTEMPTY);
            }
        } else if entry.kind == VfsEntryKind::Dir {
            return Err(EISDIR);
        }
        self.overlay.insert(GuardedString::from_str_in(canonical, self.alloc), OverlaySlot::Whiteout);
        Ok(())
    }

    /// Renames a file, symlink, or empty directory. Subtree moves return `EOPNOTSUPP`.
    pub fn rename(&mut self, old_path: &str, new_path: &str, mtime_ns: u64) -> Result<(), u16> {
        if old_path == "/" || new_path == "/" {
            return Err(crate::linux_abi::EBUSY);
        }
        if old_path == new_path {
            return if self.lookup_raw(old_path).is_some() { Ok(()) } else { Err(ENOENT) };
        }
        let entry = self.lookup_raw(old_path).ok_or(ENOENT)?;
        if entry.readonly {
            return Err(EROFS);
        }
        self.writable_parent(old_path)?;
        self.writable_parent(new_path)?;
        let moving_dir = entry.kind == VfsEntryKind::Dir;
        if moving_dir && new_path.strip_prefix(old_path).is_some_and(|tail| tail.starts_with('/')) {
            return Err(EINVAL);
        }
        if let Some(dst) = self.lookup_raw(new_path) {
            if dst.readonly {
                return Err(EROFS);
            }
            if dst.kind == VfsEntryKind::Dir {
                if !moving_dir {
                    return Err(EISDIR);
                }
                if !self.list_dir(new_path)?.is_empty() {
                    return Err(ENOTEMPTY);
                }
            } else if moving_dir {
                return Err(ENOTDIR);
            }
        }
        // Entries are keyed by absolute path. Moving only the parent would orphan its children.
        if moving_dir && !self.list_dir(old_path)?.is_empty() {
            return Err(crate::linux_abi::EOPNOTSUPP);
        }
        Self::check_overlay_size(entry.bytes.len())?;
        let mut entry = entry.clone();
        entry.mtime_ns = mtime_ns;
        self.overlay
            .insert(GuardedString::from_str_in(new_path, self.alloc), OverlaySlot::Present(entry));
        self.overlay.insert(GuardedString::from_str_in(old_path, self.alloc), OverlaySlot::Whiteout);
        Ok(())
    }

    pub fn chmod(&mut self, canonical: &str, mode: u32) -> Result<(), u16> {
        let entry = self.lookup_raw(canonical).ok_or(ENOENT)?;
        if entry.readonly {
            return Err(EROFS);
        }
        Self::check_overlay_size(entry.bytes.len())?;
        let mut entry = entry.clone();
        entry.mode = (entry.mode & 0o170000) | (mode & 0o7777);
        self.overlay
            .insert(GuardedString::from_str_in(canonical, self.alloc), OverlaySlot::Present(entry));
        Ok(())
    }

    /// Lists direct children of `dir_path` in deterministic lexicographic order.
    pub fn list_dir(&self, dir_path: &str) -> Result<GuardedVec<'a, (GuardedString<'a>, u64, VfsEntryKind)>, u16> {
        // Borrow names until whiteouts have been applied, then own only the returned names.
        let alloc = self.alloc;
        let mut merged = LinearGuard::new(BTreeMap::new(), move |map: BTreeMap<&str, (u64, VfsEntryKind)>| map.drop_with(alloc));
        for (path, entry) in self.base.iter() {
            if let Some(child) = direct_child(dir_path, path.as_str()) {
                let _previous = with alloc = alloc { merged.try_insert(child, (entry.inode, entry.kind)) }
                    .map_err(refused_errno)?;
            }
        }
        for (path, slot) in self.overlay.iter() {
            if let Some(child) = direct_child(dir_path, path.as_str()) {
                match slot {
                    OverlaySlot::Present(entry) => {
                        let _previous = with alloc = alloc { merged.try_insert(child, (entry.inode, entry.kind)) }
                            .map_err(refused_errno)?;
                    }
                    OverlaySlot::Whiteout => {
                        let _hidden = with alloc = alloc { merged.remove(child) };
                    }
                }
            }
        }
        let mut out = GuardedVec::with_capacity_in(merged.len(), alloc).map_err(allocation_errno)?;
        for (name, (ino, kind)) in merged.iter() {
            let name = with alloc = alloc { GuardedString::try_from_str(name) }.map_err(allocation_errno)?;
            out.try_push((name, *ino, *kind)).map_err(refused_errno)?;
        }
        Ok(out)
    }

    /// Validates whether `flags` are permitted against `entry`.
    pub fn check_access(&self, canonical: &str, open_flags: u32) -> Result<(), u16> {
        let acc = open_flags & O_ACCMODE;
        if acc == O_ACCMODE && (open_flags & crate::linux_abi::O_PATH) == 0 {
            return Err(EINVAL);
        }
        let wants_write = (open_flags & crate::linux_abi::O_PATH) == 0
            && (acc == O_WRONLY || acc == crate::linux_abi::O_RDWR
                || (open_flags & crate::linux_abi::O_TRUNC) != 0);
        if let Some(entry) = self.lookup_raw(canonical) {
            if wants_write && entry.kind == VfsEntryKind::Dir {
                return Err(EISDIR);
            }
            if wants_write && entry.readonly {
                return Err(EACCES);
            }
            return Ok(());
        }
        Err(ENOENT)
    }
}

/// Normalize a guest path without allocating an intermediate joined path.
pub fn normalize_abs_path<'a>(base_dir: &str, raw: &str) -> GuardedString<'a> using alloc: Alloc<'a> {
    let base = if raw.starts_with('/') { "" } else { base_dir };
    let mut parts = LinearGuard::new(Vec::new(), move |v: Vec<&str>| v.drop_with(alloc));
    for seg in base.split('/').chain(raw.split('/')) {
        if seg.is_empty() || seg == "." {
            continue;
        }
        if seg == ".." {
            let _ = parts.pop();
            continue;
        }
        parts.push(seg);
    }
    if parts.is_empty() {
        return GuardedString::from_str("/");
    }
    let mut out = GuardedString::new();
    for part in parts.iter() {
        out.push('/');
        out.push_str(part);
    }
    out
}

pub fn parent_dir(canonical: &str) -> &str {
    if canonical == "/" {
        return "/";
    }
    match canonical.rsplit_once('/') {
        Some(("", _)) | None => "/",
        Some((parent, _)) => parent,
    }
}

fn direct_child<'p>(dir: &str, candidate: &'p str) -> Option<&'p str> {
    if dir == "/" {
        let rest = candidate.strip_prefix('/')?;
        if rest.is_empty() || rest.contains('/') {
            return None;
        }
        return Some(rest);
    }
    let rest = candidate.strip_prefix(dir)?.strip_prefix('/')?;
    if rest.is_empty() || rest.contains('/') {
        return None;
    }
    Some(rest)
}

// ---------------------------------------------------------------------------
// Zero-Trust Virtual Socket Effects (`NetOp` / `NetReply`, `ix`-Actor Aligned)
// ---------------------------------------------------------------------------

/// Stable guest virtual socket identifier emitted in [`NetOp`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
pub struct SocketId(pub u64);

/// Network policy for [`crate::linux_sentry::LinuxSentry`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NetPolicy {
    /// Hermetic build mode: refuse all sockets with `-EPERM` (zero effects emitted).
    RefuseAll,
    /// Zero-trust agent/sandbox mode: emit typed [`NetOp`] effects for host egress proxy or `ix` actor bridge.
    EmitEffects,
}

/// Sans-IO network operation emitted to the host egress proxy / `ix` actor bridge.
///
/// The guest never touches host sockets directly; every socket syscall translates into one
/// of these typed requests.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NetOp<'a> {
    Socket { sock_id: SocketId, domain: u32, sock_type: u32, protocol: u32 },
    Bind { sock_id: SocketId, addr: GuardedVec<'a, u8> },
    Listen { sock_id: SocketId, backlog: i32 },
    Accept { sock_id: SocketId, flags: u32 },
    Connect { sock_id: SocketId, addr: GuardedVec<'a, u8> },
    SendTo { sock_id: SocketId, data: GuardedVec<'a, u8>, flags: u32, dest_addr: Option<GuardedVec<'a, u8>> },
    RecvFrom { sock_id: SocketId, max_len: usize, flags: u32 },
    Shutdown { sock_id: SocketId, how: u32 },
    SetSockOpt { sock_id: SocketId, level: i32, optname: i32, optval: GuardedVec<'a, u8> },
    GetSockOpt { sock_id: SocketId, level: i32, optname: i32 },
    Close { sock_id: SocketId },
}

/// Reply injected back by the host egress proxy / `ix` actor bridge to complete a [`NetOp`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NetReply<'a> {
    Ok,
    Accepted { peer_sock_id: SocketId, peer_addr: GuardedVec<'a, u8> },
    Sent { bytes: usize },
    Received { data: GuardedVec<'a, u8>, src_addr: Option<GuardedVec<'a, u8>> },
    SockOptValue { optval: GuardedVec<'a, u8> },
    Errno(u16),
}

// ---------------------------------------------------------------------------
// Open File Descriptions, Pipes, Epoll, EventFd, TimerFd, Sockets
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
pub struct FileDescId(pub u64);

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
pub struct PipeId(pub u64);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StdioKind {
    Stdin,
    Stdout,
    Stderr,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EpollInterest {
    pub fd: i32,
    pub desc_id: FileDescId,
    pub delivered: u32,
    pub read_epoch: u64,
    pub write_epoch: u64,
    pub events: u32,
    pub data: u64,
    pub edge_triggered: bool,
    pub oneshot: bool,
    pub armed: bool,
}

#[derive(Clone, Debug)]
pub struct PipeState<'a> {
    pub(crate) buf: ByteQueue<'a>,
    pub readers: u32,
    pub writers: u32,
}

#[derive(Clone, Debug)]
pub struct VirtualSocketState<'a> {
    pub sock_id: SocketId,
    pub domain: u32,
    pub sock_type: u32,
    pub protocol: u32,
    pub bound: bool,
    pub listening: bool,
    pub connected: bool,
    pub shutdown_rd: bool,
    pub shutdown_wr: bool,
    pub local_addr: GuardedVec<'a, u8>,
    pub peer_addr: GuardedVec<'a, u8>,
    pub(crate) rx_buf: ByteQueue<'a>,
}

#[derive(Clone, Debug)]
pub enum OpenFileKind<'a> {
    RegularFile { path: GuardedString<'a>, offset: u64 },
    Directory { path: GuardedString<'a>, dir_index: usize },
    ProcFile { content: GuardedVec<'a, u8>, offset: u64 },
    ProcFdDir { dir_index: usize },
    Stdio { kind: StdioKind, termios: LinuxTermios, winsize: LinuxWinsize },
    DevNull,
    DevZero,
    DevUrandom,
    DevTty { termios: LinuxTermios, winsize: LinuxWinsize },
    Pipe { pipe_id: PipeId, is_write_end: bool },
    EventFd { counter: u64, semaphore: bool },
    TimerFd { clock_id: u32, next_expiry_ns: u64, interval_ns: u64, expirations: u64 },
    Epoll { interests: GuardedVec<'a, EpollInterest> },
    MemFd { name: GuardedString<'a>, data: GuardedVec<'a, u8>, offset: u64 },
    Socket(VirtualSocketState<'a>),
}

#[derive(Clone, Debug)]
pub struct OpenFileDesc<'a> {
    pub kind: OpenFileKind<'a>,
    pub flags: u32,
    pub refcount: u32,
    // Falling edges survive a drain and refill between epoll waits. Duplicates
    // share the epochs, but each registration observes them independently.
    pub read_epoch: u64,
    pub write_epoch: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FdSlot {
    pub desc_id: FileDescId,
    pub cloexec: bool,
}
