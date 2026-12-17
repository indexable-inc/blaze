//! Which pages a region that asks for huge pages ([`Region::reserve_huge`](crate::Region)) is
//! made of: chosen once per process by `BLAZE_HUGE_PAGES`, read at the first such reservation.
//!
//! | `BLAZE_HUGE_PAGES` | pages | what it costs |
//! |---|---|---|
//! | unset or `transparent` | [`Pages::Transparent`] where Linux has transparent huge pages on, else [`Pages::Base`] | nothing to set up; the kernel may give base pages when memory is fragmented |
//! | `reserved` | [`Pages::Reserved`]: Linux's hugetlb pool, `MAP_HUGETLB` | the pool reserved first (`sysctl vm.nr_hugepages`); a region's pages are made when committed, and a commit the pool cannot serve is an error |
//! | `off` | [`Pages::Base`] | base pages, to measure what huge pages save |
//!
//! Whatever the pages, a huge region is reserved aligned to [`HUGE_PAGE`] and commits base
//! pages while it is at most one huge page long, then whole huge pages: the many small tables
//! (a memo column per tracked function and struct) stay a few base pages each, and a table that
//! grows past 2 MiB is made of 2 MiB pages from there. Under [`Pages::Transparent`] the first
//! 2 MiB, made of base pages while the region was small, is collapsed into a huge page when the
//! region outgrows it (`MADV_COLLAPSE`, Linux 6.1; advice, so an older kernel leaves it to
//! khugepaged). Under [`Pages::Reserved`] the first 2 MiB stays base pages, so a small region
//! takes nothing from the pool.
//!
//! macOS has no huge pages for anonymous memory on Apple silicon: XNU takes superpages
//! (`VM_FLAGS_SUPERPAGE_SIZE_2MB`) on x86-64 alone and refuses them on arm64 with
//! `KERN_INVALID_ARGUMENT` (a test holds it to that, so a macOS that starts offering them
//! fails it). What the hardware gives instead is a 16 KiB base page, four times x86-64's TLB
//! reach per entry, and a large second-level TLB, so `transparent` is base pages there and
//! `reserved` is an error. Windows' large pages must be committed whole at reservation
//! (`MEM_LARGE_PAGES`), which commit-on-growth cannot do: base pages there too.
//!
//! [`HUGE_PAGE`]: crate::HUGE_PAGE

use crate::error::{OsError, SettingText};
use crate::host::{HostMemory, HugeChoice};
use crate::sync::{Once, once, once_value};

/// The variable that chooses the pages of every huge region of the process.
pub const VAR: &str = "BLAZE_HUGE_PAGES";

/// What a region's pages are.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum Pages {
    /// The machine's base pages (4 KiB on x86-64 and most arm64 Linux, 16 KiB on Apple
    /// silicon).
    Base = 1,
    /// Linux's transparent huge pages: the region is advised `MADV_HUGEPAGE`, and each 2 MiB
    /// of it committed whole is made one huge page when first touched, if the kernel has one.
    Transparent = 2,
    /// Linux's reserved hugetlb pool (`MAP_HUGETLB`, 2 MiB): pages made when committed, never
    /// split or swapped, and a commit the pool cannot serve is an error, never base pages.
    Reserved = 3,
}

impl Pages {
    /// Whether the region is made of huge pages past its first 2 MiB.
    pub fn is_huge(self) -> bool {
        self != Pages::Base
    }
}

/// Only the winning initializer changes the process policy. Publish its outcome
/// together with the page choice, leaving the cell empty on a configuration error.
static CHOSEN: Once<(Pages, Thp)> = once("huge page policy");

/// The pages of a region that asks for huge pages in this process: what `BLAZE_HUGE_PAGES`
/// names, checked against what the system has. An error names the variable, its value and
/// what to do.
// to remove: callers pass HostMemory (bstd move): blaze-core reads the variable and the
// files at boot and calls `chosen_in`; this reads them here.
pub fn chosen() -> Result<Pages, OsError> {
    if let Some(&(pages, _)) = CHOSEN.get() {
        return Ok(pages);
    }
    let huge_pages = choice(std::env::var_os(VAR).as_deref().map(std::ffi::OsStr::as_encoded_bytes))?;
    chosen_in(&crate::os::host_memory_here(huge_pages))
}

/// As [`chosen`], from the host's memory facts given (read once at boot by blaze-core): the
/// first call decides ([`pages_for`]), sets the process's transparent huge page policy and
/// keeps the choice; every later call, and every
/// [`Region::reserve_huge`](crate::Region::reserve_huge), takes the choice kept. An error is
/// not kept.
pub fn chosen_in(host: &HostMemory) -> Result<Pages, OsError> {
    let &(pages, _) = once_value(CHOSEN.get_or_try_init(|| {
        let pages = pages_for(host)?;
        Ok::<_, OsError>((pages, crate::os::opt_out_unadvised(pages)))
    }))?;
    Ok(pages)
}

/// The pages `host`'s huge-page choice gives on that host, nothing kept and nothing read:
/// transparent huge pages where Linux offers them (else base pages), the reserved pool when it
/// has pages (else an error naming the pool), base pages for `off`.
pub fn pages_for(host: &HostMemory) -> Result<Pages, OsError> {
    match host.huge_pages {
        HugeChoice::Transparent => {
            Ok(if host.transparent_offered() { Pages::Transparent } else { Pages::Base })
        }
        HugeChoice::Reserved => {
            crate::os::reserved_pool_in(host.huge_pool_2m)?;
            Ok(Pages::Reserved)
        }
        HugeChoice::Never => Ok(Pages::Base),
    }
}

/// What the process told Linux about transparent huge pages for memory no region of ours
/// advised, set once with the pages [`chosen`] (`PR_SET_THP_DISABLE`). Every region of ours is
/// advised one way or the other whatever this is: huge regions `MADV_HUGEPAGE`, base ones
/// `MADV_NOHUGEPAGE`, so the host's `transparent_hugepage/enabled` (`always` on an ix VM)
/// cannot put a sparsely touched reservation on 2 MiB pages.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum Thp {
    /// Not chosen yet ([`chosen`] not called).
    #[default]
    Unset = 0,
    /// Huge pages only where advised, as under the host setting `madvise` (Linux 6.18's
    /// `PR_THP_DISABLE_EXCEPT_ADVISED`): the pages chosen are [`Pages::Transparent`].
    AdvisedOnly = 1,
    /// No transparent huge pages in the process: the pages chosen are base or hugetlb ones.
    Off = 2,
    /// The kernel refused the setting (older than 6.18 for [`Thp::AdvisedOnly`]): unadvised
    /// memory follows the host setting; our regions are still advised one by one.
    Unavailable = 3,
    /// Not Linux: no transparent huge pages to opt out of.
    NotLinux = 4,
}

impl core::fmt::Display for Thp {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Thp::Unset => "unset",
            Thp::AdvisedOnly => "advised only",
            Thp::Off => "off",
            Thp::Unavailable => "host setting (kernel refused the opt-out)",
            Thp::NotLinux => "none (not Linux)",
        })
    }
}

/// What the process told Linux about transparent huge pages outside our regions.
pub fn thp() -> Thp {
    CHOSEN.get().map_or(Thp::Unset, |&(_, policy)| policy)
}

/// Keeps `[ptr, ptr + bytes)`, a mapping made outside any [`Region`](crate::Region) (a
/// fiber's stack, touched only at its top), on base pages whatever the host's transparent
/// huge page setting. Advice: nothing on a system without transparent huge pages.
///
/// # Safety
///
/// The range is a live mapping the caller owns.
pub unsafe fn keep_base_pages(ptr: core::ptr::NonNull<u8>, bytes: usize) {
    // SAFETY: the caller owns the live mapping and we forward its exact base and length.
    unsafe { crate::os::keep_base_pages(ptr, bytes) };
}

/// The pages `value` of `BLAZE_HUGE_PAGES` chooses on this system.
// to remove: callers pass HostMemory (bstd move): this reads the host's files here.
#[cfg(all(test, not(blaze_check)))]
#[cold]
pub(crate) fn choose(value: Option<&[u8]>) -> Result<Pages, OsError> {
    pages_for(&crate::os::host_memory_here(choice(value)?))
}

/// The choice `value` of `BLAZE_HUGE_PAGES` names (unset: [`HugeChoice::UNSET`]), the
/// variable's bytes as the host spells them. An error names the variable, its value and the
/// names it takes.
#[cold]
pub fn choice(value: Option<&[u8]>) -> Result<HugeChoice, OsError> {
    let Some(value) = value else { return Ok(HugeChoice::UNSET) };
    let invalid = || OsError::HugeSetting { value: SettingText::of(value) };
    let setting = core::str::from_utf8(value).map_err(|_invalid_utf8| invalid())?;
    HugeChoice::from_setting(setting).ok_or_else(invalid)
}
