use core::fmt;

use crate::Tag;
use crate::host::Overcommit;

/// Why memory could not be had. Each names the subsystem and the sizes involved: blaze stops
/// with it rather than taking memory from elsewhere (no-fallback).
#[derive(Debug)]
pub enum MemError {
    /// The operating system refused to reserve address space.
    Reserve { tag: Tag, bytes: usize, os: OsError },
    /// The operating system refused to back reserved pages with memory.
    Commit { tag: Tag, bytes: usize, os: OsError },
    /// A region's reservation is used up: the allocator would have to move to grow, which it
    /// never does.
    Exhausted { tag: Tag, reserved: usize, wanted: usize },
    /// A size or count that overflows the address space or a `u32` index.
    TooLarge { tag: Tag, what: &'static str, wanted: usize },
    /// The system cannot give a sparse region's pages back ([`crate::Region::evict`]): its
    /// kernel lacks the call, or the call did not drop them.
    Evict { tag: Tag, os: OsError },
}

impl MemError {
    pub fn tag(&self) -> Tag {
        match *self {
            MemError::Reserve { tag, .. }
            | MemError::Commit { tag, .. }
            | MemError::Exhausted { tag, .. }
            | MemError::TooLarge { tag, .. }
            | MemError::Evict { tag, .. } => tag,
        }
    }
}

impl fmt::Display for MemError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            MemError::Reserve { tag, bytes, os } => {
                write!(f, "{tag}: reserving {bytes} bytes of address space failed: {os}")
            }
            MemError::Commit { tag, bytes, os } => {
                write!(f, "{tag}: committing {bytes} bytes of reserved memory failed: {os}")
            }
            MemError::Exhausted { tag, reserved, wanted } => write!(
                f,
                "{tag}: its region of {reserved} reserved bytes is used up ({wanted} bytes wanted); \
                 regions never move, so reserve more for it"
            ),
            MemError::TooLarge { tag, what, wanted } => {
                write!(f, "{tag}: {what} of {wanted} is too large")
            }
            MemError::Evict { tag, os } => write!(
                f,
                "{tag}: this system cannot give the pages of a sparse region back, so none it \
                 loads would ever leave memory: {os}"
            ),
        }
    }
}

impl std::error::Error for MemError {
    // dyn: std's `Error::source`, on an error path.
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            MemError::Reserve { os, .. }
            | MemError::Commit { os, .. }
            | MemError::Evict { os, .. } => Some(os),
            MemError::Exhausted { .. } | MemError::TooLarge { .. } => None,
        }
    }
}

/// A kernel's error code as this target spells it: blaze-sys's [`Errno`](blaze_sys::Errno) on
/// Unix, `GetLastError`'s `WIN32_ERROR` on Windows, and nothing elsewhere (wasm has no kernel
/// call that fails with a code).
#[cfg(unix)]
pub type SysCode = blaze_sys::Errno;
#[cfg(windows)]
pub type SysCode = blaze_sys::windows::foundation::WIN32_ERROR;
#[cfg(not(any(unix, windows)))]
pub type SysCode = core::convert::Infallible;

/// The step of a commit on the reserved hugetlb pool that was refused (os.rs `commit_reserved`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HugetlbStep {
    /// Preparing the `MAP_HUGETLB` mapping before fixed installation.
    Map,
    /// `MADV_DONTFORK` over it.
    ExcludeFork,
    /// `MADV_POPULATE_WRITE`, which takes the pool's pages.
    Populate,
}

/// The first bytes of a setting's value an error names ([`OsError::HugeSetting`]): kept inline,
/// so the error allocates nothing; a longer value is shown cut, ending in `…`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SettingText {
    bytes: [u8; SettingText::KEPT],
    /// The value's whole length, which may be more than [`SettingText::KEPT`].
    len: usize,
}

impl SettingText {
    /// The bytes kept of a value.
    pub const KEPT: usize = 16;

    /// The first [`SettingText::KEPT`] bytes of `value`, and its length.
    pub fn of(value: &[u8]) -> SettingText {
        let mut bytes = [0u8; SettingText::KEPT];
        for (dst, src) in bytes.iter_mut().zip(value) {
            *dst = *src;
        }
        SettingText { bytes, len: value.len() }
    }
}

/// Visit valid text and its following invalid sequence without allocating.
/// A truncated final sequence is one invalid chunk, as in lossy UTF-8 decoding.
pub(crate) fn write_utf8_chunks(
    mut bytes: &[u8],
    mut write_chunk: impl FnMut(&str, &[u8]) -> fmt::Result,
) -> fmt::Result {
    while !bytes.is_empty() {
        match core::str::from_utf8(bytes) {
            Ok(text) => return write_chunk(text, &[]),
            Err(error) => {
                let (valid, rest) = bytes.split_at(error.valid_up_to());
                let (invalid, tail) = rest.split_at(error.error_len().unwrap_or(rest.len()));
                write_chunk(core::str::from_utf8(valid).map_err(|_| fmt::Error)?, invalid)?;
                bytes = tail;
            }
        }
    }
    Ok(())
}

impl fmt::Display for SettingText {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let kept = self.len.min(SettingText::KEPT);
        f.write_str("\"")?;
        write_utf8_chunks(self.bytes.get(..kept).ok_or(fmt::Error)?, |text, invalid| {
            write!(f, "{}", text.escape_debug())?;
            for byte in invalid {
                write!(f, "\\x{byte:02x}")?;
            }
            Ok(())
        })?;
        if self.len > SettingText::KEPT {
            f.write_str("…")?;
        }
        f.write_str("\"")
    }
}

/// Why the system did not give blaze-mem the memory or the setting it asked for: the typed cause
/// of a [`MemError`], over blaze-sys's error codes. Small and `Copy` (it rides in every
/// `Result` of a reservation), so it keeps numbers and static names, never text; [`fmt::Display`]
/// words it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OsError {
    /// A kernel call refused, with its code.
    Call { call: &'static str, code: SysCode },
    /// A refusal kept as its raw number alone (a [`Root`](crate::Root)'s last refusal, kept in
    /// an atomic); 0 when the kernel gave none.
    Kept { code: i32 },
    /// Reserving `bytes` overflows the address space.
    Overflow { bytes: usize },
    /// A call that hands out address space gave address 0.
    NullAddress { call: &'static str },
    /// Linux refused a writable reservation under the overcommit `mode` (`vm.overcommit_memory`):
    /// mode 2 charges every reservation whole, ignoring `MAP_NORESERVE`.
    Overcommit { bytes: usize, code: SysCode, mode: Overcommit },
    /// The backing allocator refused a reservation of `bytes` without an OS error code.
    WholeRefused { bytes: usize },
    /// NUMA node `node` is past the `most` nodes a mask names (Linux's `mbind`).
    NumaPastMask { node: u32, most: usize },
    /// Placing `bytes` on NUMA node `node` was refused (`mbind`, `VirtualAllocExNuma`).
    NumaPlace { call: &'static str, bytes: usize, node: u32, code: SysCode },
    /// Windows places memory on a NUMA node only when it is reserved, never after.
    NumaAfterReserve { node: u32 },
    /// This system has one memory node and no node `node`.
    OneNode { node: u32 },
    /// `BLAZE_HUGE_PAGES=reserved`, but the kernel reserves no 2 MiB pages.
    NoReservedPool,
    /// `BLAZE_HUGE_PAGES=reserved` on a system without hugetlb pages for anonymous memory.
    ReservedUnsupported,
    /// A step of a commit of `bytes` on reserved 2 MiB pages (`MAP_HUGETLB`) refused.
    Hugetlb { step: HugetlbStep, bytes: usize, code: SysCode },
    /// The kernel gave back `given` of `bytes` of the process's own sparse pages ([`crate::Region::evict`]'s
    /// check); the call reports no code past the bytes it did.
    EvictShort { given: usize, bytes: usize },
    /// The kernel said it gave `bytes` back, but the pages still hold what was written.
    EvictKept { bytes: usize, kept: [u8; 2] },
    /// Without virtual memory a reservation is the global allocator's, and none of its pages can
    /// be given back.
    EvictUnsupported,
    /// `BLAZE_HUGE_PAGES` names no pages.
    HugeSetting { value: SettingText },
    /// A sparse region of `reserved` bytes for `tag` is never decommitted: its owner reads past
    /// what it committed ([`crate::Region::decommit_after`]).
    SparseDecommit { tag: Tag, reserved: usize },
    /// Without virtual memory, page-level `PROT_NONE` / `PAGE_NOACCESS` guard protection is
    /// unavailable.
    ProtectUnsupported,
}

impl OsError {
    /// The kernel's error number in it, 0 when it holds none: what a [`Root`](crate::Root) keeps
    /// of a refusal in an atomic ([`OsError::Kept`] gives it back).
    pub fn code(&self) -> i32 {
        match *self {
            OsError::Call { code, .. }
            | OsError::Overcommit { code, .. }
            | OsError::NumaPlace { code, .. }
            | OsError::Hugetlb { code, .. } => raw(code),
            OsError::Kept { code } => code,
            OsError::Overflow { .. }
            | OsError::NullAddress { .. }
            | OsError::WholeRefused { .. }
            | OsError::NumaPastMask { .. }
            | OsError::NumaAfterReserve { .. }
            | OsError::OneNode { .. }
            | OsError::NoReservedPool
            | OsError::ReservedUnsupported
            | OsError::EvictShort { .. }
            | OsError::EvictKept { .. }
            | OsError::EvictUnsupported
            | OsError::HugeSetting { .. }
            | OsError::SparseDecommit { .. }
            | OsError::ProtectUnsupported => 0,
        }
    }
}

/// `code`'s number on this target.
#[cfg(unix)]
fn raw(code: SysCode) -> i32 {
    i32::from(code.raw())
}
#[cfg(windows)]
fn raw(code: SysCode) -> i32 {
    // Preserve every WIN32_ERROR bit in the signed cross-platform error slot.
    i32::from_ne_bytes(code.to_ne_bytes())
}
#[cfg(not(any(unix, windows)))]
fn raw(code: SysCode) -> i32 {
    match code {}
}

/// The system's name for an error's text: the value Rust's `env::consts::OS` has, from `cfg!`.
pub(crate) const SYSTEM: &str = if cfg!(target_os = "macos") {
    "macos"
} else if cfg!(target_os = "ios") {
    "ios"
} else if cfg!(windows) {
    "windows"
} else if cfg!(target_os = "freebsd") {
    "freebsd"
} else if cfg!(target_os = "openbsd") {
    "openbsd"
} else if cfg!(target_os = "netbsd") {
    "netbsd"
} else if cfg!(target_os = "android") {
    "android"
} else if cfg!(target_os = "linux") {
    "linux"
} else {
    "this system"
};

impl fmt::Display for OsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            OsError::Call { call, code } => write!(f, "{call}: {}", Code(code)),
            OsError::Kept { code } => {
                #[cfg(unix)]
                if let Ok(number) = u16::try_from(code) {
                    if number != 0 {
                        return write!(f, "{}", blaze_sys::Errno::from_raw(number));
                    }
                }
                write!(f, "the kernel's error {code}")
            }
            OsError::Overflow { bytes } => write!(f, "a reservation of {bytes} bytes overflows the address space"),
            OsError::NullAddress { call } => write!(f, "{call} gave pages at address 0"),
            OsError::Overcommit { bytes, code, mode } => write!(
                f,
                "reserving {bytes} bytes of address space readable and writable (mmap MAP_NORESERVE): {}; \
                 vm.overcommit_memory is {}, and blaze needs 0 or 1 (2 charges every reservation whole)",
                Code(code),
                mode.shown()
            ),
            OsError::WholeRefused { bytes } => {
                write!(f, "the reservation of {bytes} bytes is more than memory holds")
            }
            OsError::NumaPastMask { node, most } => {
                write!(f, "NUMA node {node} is past the {most} nodes a mask names")
            }
            OsError::NumaPlace { call, bytes, node, code } => {
                write!(f, "placing {bytes} bytes on NUMA node {node} ({call}): {}", Code(code))
            }
            OsError::NumaAfterReserve { node } => write!(
                f,
                "Windows places memory on a NUMA node only when it is reserved: reserve this range on \
                 node {node} (Region::reserve_on) rather than binding it after"
            ),
            OsError::OneNode { node } => write!(f, "{SYSTEM} has one memory node and no NUMA node {node}"),
            OsError::NoReservedPool => write!(
                f,
                "{}=reserved, but the kernel reserves no 2 MiB pages \
                 (/sys/kernel/mm/hugepages/hugepages-2048kB/nr_hugepages is 0 or missing): \
                 reserve them first (`sysctl vm.nr_hugepages=4096` holds 8 GiB), or unset it for \
                 transparent huge pages",
                crate::huge::VAR,
            ),
            OsError::ReservedUnsupported => write!(
                f,
                "{}=reserved: reserved huge pages (hugetlbfs) are Linux's, and {SYSTEM} has none for \
                 anonymous memory; unset it",
                crate::huge::VAR,
            ),
            OsError::Hugetlb { step, bytes, code } => {
                let doing = match step {
                    HugetlbStep::Map => "mapping",
                    HugetlbStep::ExcludeFork => "excluding from fork",
                    HugetlbStep::Populate => "making the pages of",
                };
                write!(
                    f,
                    "{doing} {bytes} bytes on reserved 2 MiB pages (MAP_HUGETLB): {}; {}",
                    Code(code),
                    hugetlb_hint(step, code)
                )
            }
            OsError::EvictShort { given, bytes } => write!(
                f,
                "{} gave back {given} of {bytes} bytes of this process's own sparse pages; {} (this is {})",
                crate::os::EVICT_CALL,
                crate::os::EVICT_NEEDS,
                crate::os::system_release()
            ),
            OsError::EvictKept { bytes, kept } => write!(
                f,
                "{} said it gave back {bytes} bytes of this process's own pages, but they still \
                 hold what was written ({kept:?}): the pages did not leave ({})",
                crate::os::EVICT_CALL,
                crate::os::system_release()
            ),
            OsError::EvictUnsupported => f.write_str(
                "without virtual memory a reservation is the global allocator's, and none of its pages can be given back",
            ),
            OsError::HugeSetting { value } => write!(
                f,
                "{}={value} names no pages: use `transparent` (the default), `reserved` \
                 (Linux's hugetlb pool) or `off`",
                crate::huge::VAR
            ),
            OsError::SparseDecommit { tag, reserved } => write!(
                f,
                "a sparse {tag:?} region of {reserved} bytes is never decommitted: its owner reads past what it committed"
            ),
            OsError::ProtectUnsupported => f.write_str(
                "without virtual memory, page-level guard protection (PROT_NONE / PAGE_NOACCESS) is unavailable",
            ),
        }
    }
}

impl std::error::Error for OsError {}

/// What to do about a refused hugetlb step.
#[cfg(unix)]
fn hugetlb_hint(step: HugetlbStep, code: SysCode) -> &'static str {
    if code == blaze_sys::Errno::Inval && step == HugetlbStep::Populate {
        "populating needs Linux 5.14 (`MADV_POPULATE_WRITE`)"
    } else if code == blaze_sys::Errno::NoMem || code == blaze_sys::Errno::Fault {
        "the pool has too few free 2 MiB pages: reserve more (`sysctl vm.nr_hugepages`)"
    } else {
        "unset BLAZE_HUGE_PAGES for transparent huge pages"
    }
}
#[cfg(not(unix))]
fn hugetlb_hint(_step: HugetlbStep, _code: SysCode) -> &'static str {
    "unset BLAZE_HUGE_PAGES for transparent huge pages"
}

/// A [`SysCode`] as an error's text says it.
struct Code(SysCode);

impl fmt::Display for Code {
    #[cfg(unix)]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.0, f)
    }
    #[cfg(windows)]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Windows error {}", self.0)
    }
    #[cfg(not(any(unix, windows)))]
    fn fmt(&self, _f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.0 {}
    }
}

/// Stops with `error`: what an infallible allocation does when memory cannot be had.
#[cold]
#[inline(never)]
#[track_caller]
pub(crate) fn fail(error: &MemError) -> ! {
    panic!("{error}")
}
