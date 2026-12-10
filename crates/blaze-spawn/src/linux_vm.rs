//! Virtual memory (V8-ready lazy/COW 4 KiB page table + VMA tree), COW overlay VFS + pseudo-FS,
//! open file descriptor table, pipes/eventfd/timerfd/epoll, and zero-trust virtual socket models
//! for [`crate::linux_sentry::LinuxSentry`] (`#![no_std]`, `#![forbid(unsafe_code)]`,
//! `#![blaze::sans_io]`).

#![forbid(unsafe_code)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use blaze_own::{ABTreeMap, ADeque, ARc, AString, AVec, Alloc};

use crate::elf64::{LINUX_PAGE_SIZE, page_align_down, page_align_up};
use crate::linux_abi::{
    EACCES, EEXIST, EFAULT, EINVAL, EISDIR, ELOOP, ENOENT, ENOMEM, ENOSPC, ENOTDIR, ENOTEMPTY,
    EROFS, LinuxTermios, LinuxWinsize, MAP_ANONYMOUS, MAP_FIXED, MAP_FIXED_NOREPLACE, MAP_PRIVATE,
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
    pub label: AString<'a>,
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

/// Per-process guest virtual address space supporting lazy allocation, V8 multi-GB `PROT_NONE`
/// virtual reservations, W^X `mprotect` splitting, `MADV_DONTNEED`, and O(1) COW `ARc` sharing.
#[derive(Clone, Debug)]
pub struct GuestAddressSpace<'a> {
    alloc: Alloc<'a>,
    /// Sorted, non-overlapping VMAs.
    pub vmas: AVec<'a, Vma<'a>>,
    /// Sparse resident 4 KiB pages keyed by `va >> 12`, wrapped in `ARc` for O(1) COW sharing!
    pub pages: ABTreeMap<'a, u64, ARc<'a, PageFrame>>,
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
            vmas: AVec::new_in(alloc),
            pages: ABTreeMap::new_in(alloc),
            brk_base: 0x0000_0000_1000_0000,
            brk_current: 0x0000_0000_1000_0000,
            mmap_cursor: DEFAULT_MMAP_BASE,
            cow_splits: 0,
            lazy_allocs: 0,
            max_resident_pages: MAX_RESIDENT_PAGES,
        }
    }

    pub fn resident_pages(&self) -> usize {
        self.pages.len()
    }

    /// Finds the VMA covering `addr`, if any.
    pub fn find_vma(&self, addr: u64) -> Option<&Vma<'a>> {
        let idx = self.vmas.partition_point(|v| v.end <= addr);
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
        if len == 0 {
            return Err(EINVAL);
        }
        let aligned_len = page_align_up(len, LINUX_PAGE_SIZE).ok_or(ENOMEM)?;
        let addr = if (flags & MAP_FIXED) != 0 || (flags & MAP_FIXED_NOREPLACE) != 0 {
            if (start & (LINUX_PAGE_SIZE - 1)) != 0 {
                return Err(EINVAL);
            }
            let end = start.checked_add(aligned_len).ok_or(ENOMEM)?;
            if (flags & MAP_FIXED_NOREPLACE) != 0 && self.has_overlap(start, end) {
                return Err(EEXIST);
            }
            self.unmap_region(start, aligned_len)?;
            start
        } else if start != 0
            && (start & (LINUX_PAGE_SIZE - 1)) == 0
            && start.checked_add(aligned_len).is_some_and(|e| !self.has_overlap(start, e))
        {
            start
        } else {
            self.find_free_range(aligned_len)?
        };

        let end = addr.checked_add(aligned_len).ok_or(ENOMEM)?;
        if self.vmas.len() >= MAX_VMAS {
            return Err(ENOMEM);
        }
        let idx = self.vmas.partition_point(|v| v.start < addr);
        self.vmas.insert_shift(
            idx,
            Vma {
                start: addr,
                end,
                prot,
                flags,
                label: AString::from_str_in(label, self.alloc),
            },
        );
        Ok(addr)
    }

    /// Unmaps `[start..start+len)`, splitting partial VMAs and releasing resident pages.
    pub fn unmap_region(&mut self, start: u64, len: u64) -> Result<(), u16> {
        if len == 0 || (start & (LINUX_PAGE_SIZE - 1)) != 0 {
            return Err(EINVAL);
        }
        let aligned_len = page_align_up(len, LINUX_PAGE_SIZE).ok_or(EINVAL)?;
        let end = start.checked_add(aligned_len).ok_or(EINVAL)?;

        let mut next_vmas = AVec::with_capacity_in(self.vmas.len(), self.alloc);
        for vma in self.vmas.iter() {
            if vma.end <= start || vma.start >= end {
                next_vmas.push(vma.clone());
            } else {
                if vma.start < start {
                    next_vmas.push(Vma {
                        start: vma.start,
                        end: start,
                        prot: vma.prot,
                        flags: vma.flags,
                        label: vma.label.clone(),
                    });
                }
                if vma.end > end {
                    next_vmas.push(Vma {
                        start: end,
                        end: vma.end,
                        prot: vma.prot,
                        flags: vma.flags,
                        label: vma.label.clone(),
                    });
                }
            }
        }
        self.vmas = next_vmas;
        self.drop_pages_in_range(start, end);
        Ok(())
    }

    /// Changes protections on `[start..start+len)`, splitting boundary VMAs (V8 JIT W^X!).
    pub fn protect_region(&mut self, start: u64, len: u64, new_prot: u32) -> Result<(), u16> {
        if (start & (LINUX_PAGE_SIZE - 1)) != 0 {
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

        let mut next_vmas = AVec::with_capacity_in(self.vmas.len() + 2, self.alloc);
        for vma in self.vmas.iter() {
            if vma.end <= start || vma.start >= end {
                next_vmas.push(vma.clone());
            } else {
                if vma.start < start {
                    next_vmas.push(Vma {
                        start: vma.start,
                        end: start,
                        prot: vma.prot,
                        flags: vma.flags,
                        label: vma.label.clone(),
                    });
                }
                let mid_start = vma.start.max(start);
                let mid_end = vma.end.min(end);
                next_vmas.push(Vma {
                    start: mid_start,
                    end: mid_end,
                    prot: new_prot,
                    flags: vma.flags,
                    label: vma.label.clone(),
                });
                if vma.end > end {
                    next_vmas.push(Vma {
                        start: end,
                        end: vma.end,
                        prot: vma.prot,
                        flags: vma.flags,
                        label: vma.label.clone(),
                    });
                }
            }
        }
        if next_vmas.len() > MAX_VMAS {
            return Err(ENOMEM);
        }
        self.vmas = next_vmas;
        Ok(())
    }

    /// Returns `true` iff every byte in `[start..end)` is covered by contiguous VMAs.
    pub fn is_range_fully_mapped(&self, start: u64, end: u64) -> bool {
        if start >= end {
            return true;
        }
        let mut cursor = start;
        let idx = self.vmas.partition_point(|v| v.end <= start);
        for vma in &self.vmas[idx..] {
            if vma.start > cursor {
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
        let p_start = start >> PAGE_SHIFT;
        let p_end = end >> PAGE_SHIFT;
        self.pages.retain(|&page_no, _| page_no < p_start || page_no >= p_end);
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

        if let Some(frame) = self.pages.get_mut(&page_no) {
            if is_write && ARc::strong_count(frame) > 1 {
                let _ = ARc::make_mut(frame);
                self.cow_splits = self.cow_splits.saturating_add(1);
                return PageFaultOutcome::Resolved { page_va, cow_split: true, lazy_alloc: false };
            }
            return PageFaultOutcome::Resolved { page_va, cow_split: false, lazy_alloc: false };
        }

        if self.pages.len() >= self.max_resident_pages {
            return PageFaultOutcome::OutOfMemory;
        }
        self.pages.insert(page_no, ARc::new_in(PageFrame::zeroed(), self.alloc));
        self.lazy_allocs = self.lazy_allocs.saturating_add(1);
        PageFaultOutcome::Resolved { page_va, cow_split: false, lazy_alloc: true }
    }

    /// Writes bytes directly into guest memory, performing COW splits and lazy allocation.
    ///
    /// If `check_vma_write` is `false`, allows initial ELF loading into read-only/exec segments.
    pub fn write_bytes(
        &mut self,
        va: u64,
        data: &[u8],
        check_vma_write: bool,
    ) -> Result<(), u16> {
        let mut cursor = va;
        let mut rem = data;
        while !rem.is_empty() {
            if check_vma_write {
                let vma = self.find_vma(cursor).ok_or(EFAULT)?;
                if (vma.prot & PROT_WRITE) == 0 {
                    return Err(EFAULT);
                }
            } else if self.find_vma(cursor).is_none() {
                return Err(EFAULT);
            }
            let page_no = cursor >> PAGE_SHIFT;
            let page_off = usize::try_from(cursor & (LINUX_PAGE_SIZE - 1)).map_err(|_| EFAULT)?;
            let take = rem.len().min(PAGE_SIZE_USIZE - page_off);

            let frame_mut = if let Some(existing) = self.pages.get_mut(&page_no) {
                if ARc::strong_count(existing) > 1 {
                    self.cow_splits = self.cow_splits.saturating_add(1);
                }
                ARc::make_mut(existing)
            } else {
                if self.pages.len() >= self.max_resident_pages {
                    return Err(ENOMEM);
                }
                self.pages.insert(page_no, ARc::new_in(PageFrame::zeroed(), self.alloc));
                self.lazy_allocs = self.lazy_allocs.saturating_add(1);
                let Some(entry) = self.pages.get_mut(&page_no) else {
                    return Err(ENOMEM);
                };
                ARc::make_mut(entry)
            };

            frame_mut.bytes[page_off..page_off + take].copy_from_slice(&rem[..take]);
            cursor = cursor.checked_add(u64::try_from(take).map_err(|_| EFAULT)?).ok_or(EFAULT)?;
            rem = &rem[take..];
        }
        Ok(())
    }

    /// Reads bytes from guest memory (unallocated pages inside valid readable VMAs read as zeros).
    pub fn read_bytes(&self, va: u64, dst: &mut [u8]) -> Result<(), u16> {
        let mut cursor = va;
        let mut out = dst;
        while !out.is_empty() {
            let vma = self.find_vma(cursor).ok_or(EFAULT)?;
            if (vma.prot & PROT_READ) == 0 {
                return Err(EFAULT);
            }
            let page_no = cursor >> PAGE_SHIFT;
            let page_off = usize::try_from(cursor & (LINUX_PAGE_SIZE - 1)).map_err(|_| EFAULT)?;
            let take = out.len().min(PAGE_SIZE_USIZE - page_off);
            if let Some(frame) = self.pages.get(&page_no) {
                out[..take].copy_from_slice(&frame.bytes[page_off..page_off + take]);
            } else {
                out[..take].fill(0);
            }
            cursor = cursor.checked_add(u64::try_from(take).map_err(|_| EFAULT)?).ok_or(EFAULT)?;
            out = &mut out[take..];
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

    /// Reads a NUL-terminated UTF-8 guest string up to `max_len` bytes.
    pub fn read_cstr(&self, va: u64, max_len: usize) -> Result<AString<'a>, u16> {
        if va == 0 {
            return Err(EFAULT);
        }
        let mut bytes = AVec::new_in(self.alloc);
        let mut cursor = va;
        for _ in 0..max_len {
            let mut b = [0u8; 1];
            self.read_bytes(cursor, &mut b)?;
            if b[0] == 0 {
                let s = core::str::from_utf8(bytes.as_slice()).map_err(|_| EINVAL)?;
                return Ok(AString::from_str_in(s, self.alloc));
            }
            bytes.push(b[0]);
            cursor = cursor.checked_add(1).ok_or(EFAULT)?;
        }
        Err(EINVAL)
    }

    /// Formats `/proc/self/maps` deterministically.
    pub fn format_proc_maps(&self) -> AString<'a> {
        use core::fmt::Write as _;
        let mut out = AString::new_in(self.alloc);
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
        self.vmas.iter().any(|v| v.start < end && start < v.end)
    }

    fn find_free_range(&mut self, aligned_len: u64) -> Result<u64, u16> {
        let mut candidate = self.mmap_cursor;
        // Scan down from mmap_cursor to avoid colliding with existing VMAs.
        for _ in 0..(self.vmas.len() + 2) {
            let Some(start) = candidate.checked_sub(aligned_len) else {
                return Err(ENOMEM);
            };
            if start < self.brk_base.saturating_add(64 * 1024 * 1024) {
                return Err(ENOMEM);
            }
            if !self.has_overlap(start, candidate) {
                self.mmap_cursor = start;
                return Ok(start);
            }
            // Jump below the highest overlapping VMA.
            let mut next_cand = start;
            for vma in self.vmas.iter() {
                if vma.start < candidate && start < vma.end && vma.start < next_cand {
                    next_cand = vma.start;
                }
            }
            if next_cand >= candidate {
                return Err(ENOMEM);
            }
            candidate = page_align_down(next_cand, LINUX_PAGE_SIZE);
        }
        Err(ENOMEM)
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
    pub bytes: AVec<'a, u8>,
    pub symlink_target: AString<'a>,
    pub mtime_ns: u64,
    pub readonly: bool,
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
    base: ARc<'a, ABTreeMap<'a, AString<'a>, VfsEntry<'a>>>,
    overlay: ABTreeMap<'a, AString<'a>, OverlaySlot<'a>>,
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
                AString::from_str_in(path, alloc),
                VfsEntry {
                    kind: VfsEntryKind::Dir,
                    inode: next_inode,
                    mode: S_IFDIR | 0o755,
                    bytes: AVec::new_in(alloc),
                    symlink_target: AString::new_in(alloc),
                    mtime_ns: 0,
                    readonly: ro,
                },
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
        let norm = normalize_abs_path(path, self.alloc);
        self.ensure_base_parents(norm.as_str(), readonly);
        let ino = self.alloc_inode();
        let map = ARc::make_mut(&mut self.base);
        map.insert(
            norm,
            VfsEntry {
                kind: VfsEntryKind::File,
                inode: ino,
                mode: S_IFREG | (mode & 0o7777),
                bytes: AVec::from_slice_in(bytes, self.alloc),
                symlink_target: AString::new_in(self.alloc),
                mtime_ns: 0,
                readonly,
            },
        );
    }

    pub fn seed_base_dir(&mut self, path: &str, readonly: bool) {
        let norm = normalize_abs_path(path, self.alloc);
        self.ensure_base_parents(norm.as_str(), readonly);
        if self.base.contains_key(norm.as_str()) {
            return;
        }
        let ino = self.alloc_inode();
        let map = ARc::make_mut(&mut self.base);
        map.insert(
            norm,
            VfsEntry {
                kind: VfsEntryKind::Dir,
                inode: ino,
                mode: S_IFDIR | 0o755,
                bytes: AVec::new_in(self.alloc),
                symlink_target: AString::new_in(self.alloc),
                mtime_ns: 0,
                readonly,
            },
        );
    }

    pub fn seed_base_symlink(&mut self, path: &str, target: &str) {
        let norm = normalize_abs_path(path, self.alloc);
        self.ensure_base_parents(norm.as_str(), false);
        let ino = self.alloc_inode();
        let map = ARc::make_mut(&mut self.base);
        map.insert(
            norm,
            VfsEntry {
                kind: VfsEntryKind::Symlink,
                inode: ino,
                mode: S_IFLNK | 0o777,
                bytes: AVec::new_in(self.alloc),
                symlink_target: AString::from_str_in(target, self.alloc),
                mtime_ns: 0,
                readonly: false,
            },
        );
    }

    fn ensure_base_parents(&mut self, norm: &str, readonly: bool) {
        let mut cursor = norm;
        while let Some(slash) = cursor.rfind('/') {
            let parent = if slash == 0 { "/" } else { &cursor[..slash] };
            if !self.base.contains_key(parent) {
                let ino = self.alloc_inode();
                let map = ARc::make_mut(&mut self.base);
                map.insert(
                    AString::from_str_in(parent, self.alloc),
                    VfsEntry {
                        kind: VfsEntryKind::Dir,
                        inode: ino,
                        mode: S_IFDIR | 0o755,
                        bytes: AVec::new_in(self.alloc),
                        symlink_target: AString::new_in(self.alloc),
                        mtime_ns: 0,
                        readonly,
                    },
                );
            }
            if slash == 0 {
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

    /// Resolves `raw_path` relative to `base_dir`, following symlinks up to `MAX_SYMLINK_DEPTH`.
    pub fn resolve_path(
        &self,
        base_dir: &str,
        raw_path: &str,
        follow_last_symlink: bool,
    ) -> Result<AString<'a>, u16> {
        if raw_path.is_empty() {
            return Err(ENOENT);
        }
        let mut current = if raw_path.starts_with('/') {
            normalize_abs_path(raw_path, self.alloc)
        } else {
            let mut joined = AString::from_str_in(base_dir, self.alloc);
            if !joined.as_str().ends_with('/') {
                joined.push('/');
            }
            joined.push_str(raw_path);
            normalize_abs_path(joined.as_str(), self.alloc)
        };

        for _ in 0..MAX_SYMLINK_DEPTH {
            if !follow_last_symlink {
                return Ok(current);
            }
            let Some(entry) = self.lookup_raw(current.as_str()) else {
                return Ok(current);
            };
            if entry.kind != VfsEntryKind::Symlink {
                return Ok(current);
            }
            let target = entry.symlink_target.as_str();
            current = if target.starts_with('/') {
                normalize_abs_path(target, self.alloc)
            } else {
                let parent = parent_dir(current.as_str());
                let mut joined = AString::from_str_in(parent, self.alloc);
                if !joined.as_str().ends_with('/') {
                    joined.push('/');
                }
                joined.push_str(target);
                normalize_abs_path(joined.as_str(), self.alloc)
            };
        }
        Err(ELOOP)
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
            if existing.kind == VfsEntryKind::Dir {
                return Err(EISDIR);
            }
            if existing.readonly {
                return Err(EROFS);
            }
            let ino = existing.inode;
            let keep_mode = existing.mode;
            self.overlay.insert(
                AString::from_str_in(canonical, self.alloc),
                OverlaySlot::Present(VfsEntry {
                    kind: VfsEntryKind::File,
                    inode: ino,
                    mode: keep_mode,
                    bytes: AVec::from_slice_in(data, self.alloc),
                    symlink_target: AString::new_in(self.alloc),
                    mtime_ns,
                    readonly: false,
                }),
            );
            return Ok(ino);
        }

        let parent = parent_dir(canonical);
        match self.lookup_raw(parent) {
            Some(p) if p.kind == VfsEntryKind::Dir => {
                if p.readonly {
                    return Err(EROFS);
                }
            }
            Some(_) => return Err(ENOTDIR),
            None => return Err(ENOENT),
        }

        let ino = self.alloc_inode();
        self.overlay.insert(
            AString::from_str_in(canonical, self.alloc),
            OverlaySlot::Present(VfsEntry {
                kind: VfsEntryKind::File,
                inode: ino,
                mode: S_IFREG | (mode & 0o7777),
                bytes: AVec::from_slice_in(data, self.alloc),
                symlink_target: AString::new_in(self.alloc),
                mtime_ns,
                readonly: false,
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
        let Some(existing) = self.lookup_raw(canonical).cloned() else {
            return Err(ENOENT);
        };
        if existing.kind == VfsEntryKind::Dir {
            return Err(EISDIR);
        }
        if existing.readonly {
            return Err(EROFS);
        }
        let mut bytes = existing.bytes;
        let end = offset.checked_add(data.len()).ok_or(ENOSPC)?;
        if end > bytes.len() {
            bytes.resize(end, 0);
        }
        bytes.as_mut_slice()[offset..end].copy_from_slice(data);
        self.overlay.insert(
            AString::from_str_in(canonical, self.alloc),
            OverlaySlot::Present(VfsEntry {
                kind: VfsEntryKind::File,
                inode: existing.inode,
                mode: existing.mode,
                bytes,
                symlink_target: AString::new_in(self.alloc),
                mtime_ns,
                readonly: false,
            }),
        );
        Ok(data.len())
    }

    pub fn truncate_file(&mut self, canonical: &str, new_len: usize, mtime_ns: u64) -> Result<(), u16> {
        let Some(existing) = self.lookup_raw(canonical).cloned() else {
            return Err(ENOENT);
        };
        if existing.kind == VfsEntryKind::Dir {
            return Err(EISDIR);
        }
        if existing.readonly {
            return Err(EROFS);
        }
        let mut bytes = existing.bytes;
        bytes.resize(new_len, 0);
        self.overlay.insert(
            AString::from_str_in(canonical, self.alloc),
            OverlaySlot::Present(VfsEntry {
                kind: VfsEntryKind::File,
                inode: existing.inode,
                mode: existing.mode,
                bytes,
                symlink_target: AString::new_in(self.alloc),
                mtime_ns,
                readonly: false,
            }),
        );
        Ok(())
    }

    pub fn mkdir(&mut self, canonical: &str, mode: u32, mtime_ns: u64) -> Result<u64, u16> {
        if self.lookup_raw(canonical).is_some() {
            return Err(EEXIST);
        }
        let parent = parent_dir(canonical);
        match self.lookup_raw(parent) {
            Some(p) if p.kind == VfsEntryKind::Dir => {
                if p.readonly {
                    return Err(EROFS);
                }
            }
            Some(_) => return Err(ENOTDIR),
            None => return Err(ENOENT),
        }
        let ino = self.alloc_inode();
        self.overlay.insert(
            AString::from_str_in(canonical, self.alloc),
            OverlaySlot::Present(VfsEntry {
                kind: VfsEntryKind::Dir,
                inode: ino,
                mode: S_IFDIR | (mode & 0o7777),
                bytes: AVec::new_in(self.alloc),
                symlink_target: AString::new_in(self.alloc),
                mtime_ns,
                readonly: false,
            }),
        );
        Ok(ino)
    }

    pub fn symlink(&mut self, canonical: &str, target: &str, mtime_ns: u64) -> Result<u64, u16> {
        if self.lookup_raw(canonical).is_some() {
            return Err(EEXIST);
        }
        let parent = parent_dir(canonical);
        match self.lookup_raw(parent) {
            Some(p) if p.kind == VfsEntryKind::Dir => {
                if p.readonly {
                    return Err(EROFS);
                }
            }
            Some(_) => return Err(ENOTDIR),
            None => return Err(ENOENT),
        }
        let ino = self.alloc_inode();
        self.overlay.insert(
            AString::from_str_in(canonical, self.alloc),
            OverlaySlot::Present(VfsEntry {
                kind: VfsEntryKind::Symlink,
                inode: ino,
                mode: S_IFLNK | 0o777,
                bytes: AVec::new_in(self.alloc),
                symlink_target: AString::from_str_in(target, self.alloc),
                mtime_ns,
                readonly: false,
            }),
        );
        Ok(ino)
    }

    pub fn unlink(&mut self, canonical: &str, remove_dir: bool) -> Result<(), u16> {
        let Some(entry) = self.lookup_raw(canonical) else {
            return Err(ENOENT);
        };
        if entry.readonly {
            return Err(EROFS);
        }
        if remove_dir {
            if entry.kind != VfsEntryKind::Dir {
                return Err(ENOTDIR);
            }
            if !self.list_dir(canonical).is_empty() {
                return Err(ENOTEMPTY);
            }
        } else if entry.kind == VfsEntryKind::Dir {
            return Err(EISDIR);
        }
        self.overlay.insert(AString::from_str_in(canonical, self.alloc), OverlaySlot::Whiteout);
        Ok(())
    }

    pub fn rename(&mut self, old_path: &str, new_path: &str, mtime_ns: u64) -> Result<(), u16> {
        if old_path == new_path {
            return if self.lookup_raw(old_path).is_some() { Ok(()) } else { Err(ENOENT) };
        }
        let Some(mut entry) = self.lookup_raw(old_path).cloned() else {
            return Err(ENOENT);
        };
        if entry.readonly {
            return Err(EROFS);
        }
        let dst_parent = parent_dir(new_path);
        match self.lookup_raw(dst_parent) {
            Some(p) if p.kind == VfsEntryKind::Dir => {
                if p.readonly {
                    return Err(EROFS);
                }
            }
            Some(_) => return Err(ENOTDIR),
            None => return Err(ENOENT),
        }
        entry.mtime_ns = mtime_ns;
        self.overlay
            .insert(AString::from_str_in(new_path, self.alloc), OverlaySlot::Present(entry));
        self.overlay.insert(AString::from_str_in(old_path, self.alloc), OverlaySlot::Whiteout);
        Ok(())
    }

    pub fn chmod(&mut self, canonical: &str, mode: u32) -> Result<(), u16> {
        let Some(mut entry) = self.lookup_raw(canonical).cloned() else {
            return Err(ENOENT);
        };
        if entry.readonly {
            return Err(EROFS);
        }
        entry.mode = (entry.mode & 0o170000) | (mode & 0o7777);
        self.overlay
            .insert(AString::from_str_in(canonical, self.alloc), OverlaySlot::Present(entry));
        Ok(())
    }

    /// Lists direct children of `dir_path` in deterministic lexicographic order.
    pub fn list_dir(&self, dir_path: &str) -> AVec<'a, (AString<'a>, u64, VfsEntryKind)> {
        let mut merged: ABTreeMap<'a, AString<'a>, (u64, VfsEntryKind)> =
            ABTreeMap::new_in(self.alloc);
        for (path, entry) in self.base.iter() {
            if let Some(child) = direct_child(dir_path, path.as_str()) {
                merged.insert(AString::from_str_in(child, self.alloc), (entry.inode, entry.kind));
            }
        }
        for (path, slot) in self.overlay.iter() {
            if let Some(child) = direct_child(dir_path, path.as_str()) {
                match slot {
                    OverlaySlot::Present(entry) => {
                        merged.insert(
                            AString::from_str_in(child, self.alloc),
                            (entry.inode, entry.kind),
                        );
                    }
                    OverlaySlot::Whiteout => {
                        merged.remove(child);
                    }
                }
            }
        }
        let mut out = AVec::with_capacity_in(merged.len(), self.alloc);
        for (name, (ino, kind)) in merged.iter() {
            out.push((name.clone(), *ino, *kind));
        }
        out
    }

    /// Validates whether `flags` are permitted against `entry`.
    pub fn check_access(&self, canonical: &str, open_flags: u32) -> Result<(), u16> {
        let acc = open_flags & O_ACCMODE;
        let wants_write = acc == O_WRONLY || acc == 2;
        if let Some(entry) = self.lookup_raw(canonical) {
            if wants_write && entry.readonly {
                return Err(EACCES);
            }
            return Ok(());
        }
        Err(ENOENT)
    }
}

pub fn normalize_abs_path<'a>(raw: &str, alloc: Alloc<'a>) -> AString<'a> {
    let mut parts: AVec<'a, &str> = AVec::new_in(alloc);
    for seg in raw.split('/') {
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
        return AString::from_str_in("/", alloc);
    }
    let mut out = AString::new_in(alloc);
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
    match canonical.rfind('/') {
        Some(0) | None => "/",
        Some(idx) => &canonical[..idx],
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
    Bind { sock_id: SocketId, addr: AVec<'a, u8> },
    Listen { sock_id: SocketId, backlog: i32 },
    Accept { sock_id: SocketId, flags: u32 },
    Connect { sock_id: SocketId, addr: AVec<'a, u8> },
    SendTo { sock_id: SocketId, data: AVec<'a, u8>, flags: u32, dest_addr: Option<AVec<'a, u8>> },
    RecvFrom { sock_id: SocketId, max_len: usize, flags: u32 },
    Shutdown { sock_id: SocketId, how: u32 },
    SetSockOpt { sock_id: SocketId, level: i32, optname: i32, optval: AVec<'a, u8> },
    GetSockOpt { sock_id: SocketId, level: i32, optname: i32 },
    Close { sock_id: SocketId },
}

/// Reply injected back by the host egress proxy / `ix` actor bridge to complete a [`NetOp`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NetReply<'a> {
    Ok,
    Accepted { peer_sock_id: SocketId, peer_addr: AVec<'a, u8> },
    Sent { bytes: usize },
    Received { data: AVec<'a, u8>, src_addr: Option<AVec<'a, u8>> },
    SockOptValue { optval: AVec<'a, u8> },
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
    pub events: u32,
    pub data: u64,
    pub edge_triggered: bool,
    pub oneshot: bool,
    pub armed: bool,
}

#[derive(Clone, Debug)]
pub struct PipeState<'a> {
    pub buf: ADeque<'a, u8>,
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
    pub local_addr: AVec<'a, u8>,
    pub peer_addr: AVec<'a, u8>,
    pub rx_buf: ADeque<'a, u8>,
}

#[derive(Clone, Debug)]
pub enum OpenFileKind<'a> {
    RegularFile { path: AString<'a>, offset: u64 },
    Directory { path: AString<'a>, dir_index: usize },
    ProcFile { content: AVec<'a, u8>, offset: u64 },
    ProcFdDir { dir_index: usize },
    Stdio { kind: StdioKind, termios: LinuxTermios, winsize: LinuxWinsize },
    DevNull,
    DevZero,
    DevUrandom,
    DevTty { termios: LinuxTermios, winsize: LinuxWinsize },
    Pipe { pipe_id: PipeId, is_write_end: bool },
    EventFd { counter: u64, semaphore: bool },
    TimerFd { clock_id: u32, next_expiry_ns: u64, interval_ns: u64, expirations: u64 },
    Epoll { interests: AVec<'a, EpollInterest> },
    MemFd { name: AString<'a>, data: AVec<'a, u8>, offset: u64 },
    Socket(VirtualSocketState<'a>),
}

#[derive(Clone, Debug)]
pub struct OpenFileDesc<'a> {
    pub kind: OpenFileKind<'a>,
    pub flags: u32,
    pub refcount: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FdSlot {
    pub desc_id: FileDescId,
    pub cloexec: bool,
}
