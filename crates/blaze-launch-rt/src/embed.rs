//! Clean, typed, embeddable in-process JIT runtime facade (`EmbeddedRuntime`) over
//! `blaze-launch` + [`Driver`] + [`crate::bzex`].
//!
//! Embedders (game engines, plugin hosts, servers, and `blaze-cli`) load verified `BZEX01` /
//! `BZBA01` bundles or content-addressed `CodeRecord`s directly in-process in ~5 lines:
//!
//! - **Verify once on load (Rule 74):** full BLAKE3 content digest and structural bounds are
//!   verified before mapping or executing a single byte.
//! - **Zero ambient state (Rule 75):** allocator (`SharedAlloc<'static>`), external symbol
//!   resolution ([`OutsideResolver`]), and record storage ([`RecordStore`]) are passed explicitly.
//! - **Atomic live hot-swap & epoch retirement:** [`EmbeddedRuntime::reload_records`] stages,
//!   relocates, flushes icache, and commits through [`Driver::edit`] (with lock-free multi-slot
//!   gates under [`ReloadMode::AtomicTogether`]) and reclaims retired bodies via
//!   [`EmbeddedRuntime::collect_retired`].
//! - **Clean `Drop`:** deregisters unwind frames and releases data. Thread
//!   registrations pin the code mapping until the last shared table is dropped.
//!   The cache retains at most one authenticated immutable image.

use core::fmt;
use core::sync::atomic::Ordering;
use std::collections::BTreeMap;
use std::sync::Arc;

use blaze_code::record::Symbol as CodeSymbol;
use blaze_launch::bundle_archive::{BundleArchiveError, BundleArchiveView};
use blaze_launch::wire::{self, List, RecordId};
use blaze_launch::{CodeId, Slot, Tier, Txn};
use blaze_own::blaze_int::idx;
use blaze_own::{SharedAlloc, cap};
use crate::guarded::{Guarded, guard};
use crate::wide;

use crate::bzex::{
    self, BzexError, BzexView, FixKind, Geometry, Header, NONE_U32, REACH_BYTES, HOT_BYTES, Slab,
};
use crate::drive::{self, Config, Driver, DriverLayout, EditError, Place, Records};
#[cfg(unix)]
use crate::records::Loaded;
use crate::sys::{self, Data, SysError};
use crate::table::{Birth, Shared, SharedBuffer};

#[cfg(target_os = "linux")]
pub(crate) use bzex::SealedImage as CachedImage;
#[cfg(not(target_os = "linux"))]
pub(crate) use bzex::PinnedImage as CachedImage;

/// Retain one immutable backing between invocations. A new key evicts the
/// previous backing without disturbing concurrent installs. No cache lock
/// spans file I/O, verification, mapping, or guest code.
pub(crate) struct ImageCache(std::sync::Mutex<Option<Arc<CachedImage>>>);

pub(crate) static IMAGE_CACHE: ImageCache = ImageCache(std::sync::Mutex::new(None));

impl ImageCache {
    pub(crate) fn get_or_prepare<E>(
        &self,
        digest: [u8; 32],
        prepare: impl FnOnce() -> Result<CachedImage, E>,
        mismatch: impl FnOnce() -> E,
    ) -> Result<Arc<CachedImage>, E> {
        // The lock protects only replacement of a complete immutable Arc.
        let lock = || self.0.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
        if let Some(image) = lock().as_ref().filter(|image| image.digest() == digest) {
            return Ok(Arc::clone(image));
        }
        let image = Arc::new(prepare()?);
        if image.digest() != digest {
            return Err(mismatch());
        }
        let mut last = lock();
        if let Some(existing) = last.as_ref().filter(|existing| existing.digest() == digest) {
            return Ok(Arc::clone(existing));
        }
        let old = last.replace(Arc::clone(&image));
        drop(last);
        drop(old);
        Ok(image)
    }
}

/// Only a sealed object can replace reservation pages.
#[derive(Clone, Copy)]
pub(crate) enum BootImage<'a> {
    Bytes(BzexView<'a>),
    #[cfg(target_os = "linux")]
    Sealed(&'a bzex::SealedImage, BzexView<'a>),
}

impl<'a> BootImage<'a> {
    pub(crate) fn view(self) -> BzexView<'a> {
        match self {
            Self::Bytes(view) => view,
            #[cfg(target_os = "linux")]
            Self::Sealed(_, view) => view,
        }
    }

    /// # Safety
    /// The caller exclusively owns both unpublished destination reservations.
    /// Data is writable for the initialized length. No later patch may target
    /// mapped area pages (the dual write view still names the original pages).
    // SAFETY: the caller supplies exclusive destinations. Installation finishes
    // all copying and page replacement before the caller can publish them.
    pub(crate) unsafe fn install<'s>(
        self,
        code: &mut sys::Code,
        data: usize,
        alloc: blaze_own::Alloc<'s>,
    ) -> Result<Guarded<'s, cap::Vec<core::ops::Range<usize>>>, SysError> {
        let view = self.view();
        let start = idx(view.header.geometry.area_start);
        let invalid = |at, len| SysError {
            call: "install BZEX01 extent", errno: blaze_sys::Errno::Inval.raw().into(), at, len,
        };
        let exec_len = idx(view.header.code_exec_len);
        let exec_end = start.checked_add(exec_len).ok_or_else(|| invalid(start, exec_len))?;
        let area = view.area_bytes();
        let mut dirty = guard(cap::Vec::new(), alloc);
        let mut copy = |code: &mut sys::Code, lo: usize, hi: usize| -> Result<(), SysError> {
            if lo < hi {
                let len = hi - lo;
                let bytes = lo.checked_sub(start)
                    .and_then(|off| area.get(off..))
                    .and_then(|tail| tail.get(..len))
                    .ok_or_else(|| invalid(lo, len))?;
                code.copy_raw(lo, bytes)?;
                if lo < exec_end {
                    with alloc = alloc { dirty.get_mut().0.push(lo..hi.min(exec_end)); }
                }
            }
            Ok(())
        };
        let (area_tail, data_tail) = match self {
            Self::Bytes(_) => (start, 0),
            #[cfg(target_os = "linux")]
            Self::Sealed(image, _) => {
                let page = sys::page()?;
                // Keep all pages intersecting a fixup in the original dual mapping.
                let patches = image.patch_pages();
                let mut tail = start;
                let mut data_tail = 0;
                for extent in image.extents() {
                    if extent.len == 0 {
                        continue;
                    }
                    let mut lo = extent.target_offset;
                    let hi = lo.checked_add(extent.len).ok_or_else(|| invalid(lo, extent.len))?;
                    if matches!(extent.access, bzex::ExtentAccess::PrivateData) {
                        // SAFETY: only complete initialized pages in the exclusive data reservation.
                        unsafe { map_pages(image, &extent, data, view.data_bytes().len(), lo..hi)? };
                        data_tail = hi;
                        continue;
                    }
                    copy(code, tail, lo)?;
                    for &at in patches.iter().filter(|&&at| at >= extent.target_offset && at < hi) {
                        // SAFETY: only unpatched pages wholly inside the immutable area.
                        unsafe { map_pages(image, &extent, code.base(), code.len(), lo..at)? };
                        lo = at.checked_add(page).filter(|&end| end <= hi).ok_or_else(|| invalid(at, page))?;
                        copy(code, at, lo)?;
                    }
                    // SAFETY: as above, through the final complete page.
                    unsafe { map_pages(image, &extent, code.base(), code.len(), lo..hi)? };
                    tail = hi;
                }
                (tail, data_tail)
            }
        };
        let end = start.checked_add(area.len()).ok_or_else(|| invalid(start, area.len()))?;
        copy(code, area_tail, end)?;
        let tail = view.data_bytes().get(data_tail..)
            .ok_or_else(|| invalid(data_tail, view.data_bytes().len()))?;
        if !tail.is_empty() {
            let dest = data.checked_add(data_tail).ok_or_else(|| invalid(data, data_tail))?;
            let dest = core::ptr::with_exposed_provenance_mut(dest);
            // SAFETY: the caller owns the initialized data range and it is disjoint
            // from the image. No guest has observed the reservation yet.
            unsafe { core::ptr::copy_nonoverlapping(tail.as_ptr(), dest, tail.len()) };
        }
        Ok(dirty)
    }

    /// Apply the validated fixups before publishing any callable word.
    pub(crate) fn rebase(
        self,
        code: &mut sys::Code,
        data: usize,
        outside: &[u64],
        mut add_data: impl FnMut(usize, u64) -> Result<(), SysError>,
    ) -> Result<(), SysError> {
        let view = self.view();
        let start = idx(view.header.geometry.area_start);
        for index in 0..view.fix_count() {
            let invalid = SysError {
                call: "rebase BZEX01 fix row", errno: blaze_sys::Errno::Inval.raw().into(), at: index, len: 8,
            };
            let fix = view.fix_entry(index).map_err(|error| {
                if let BzexError::BadSection { what } = error {
                    SysError { call: what, ..invalid }
                } else {
                    invalid
                }
            })?;
            let delta = match fix.kind {
                FixKind::CodeBase => wide(code.base()),
                FixKind::DataBase => wide(data),
                FixKind::Outside => *outside.get(idx(fix.index)).ok_or(invalid)?,
            };
            let off = idx(fix.offset);
            match fix.slab {
                Slab::Area => code.add_u64_raw(start.checked_add(off).ok_or(invalid)?, delta)?,
                Slab::Data => add_data(off, delta)?,
            }
        }
        Ok(())
    }
}

/// # Safety
/// The destination range lies in an exclusive, unpublished reservation of len
/// bytes at base, and must never be written via a separate alias after mapping.
// SAFETY: MAP_FIXED may discard existing pages. Only the owner of a replaceable
// reservation can authorize this operation, even for a validated image extent.
#[cfg(target_os = "linux")]
pub(crate) unsafe fn map_pages(
    image: &bzex::SealedImage,
    extent: &bzex::PageMapping,
    base: usize,
    len: usize,
    range: core::ops::Range<usize>,
) -> Result<(), SysError> {
    use blaze_sys::linux::{MapFlags, Prot, mmap};
    use bzex::ExtentAccess;
    if range.is_empty() {
        return Ok(());
    }
    let failure = |errno: blaze_sys::Errno| SysError {
        call: "mmap(sealed BZEX01 extent)",
        errno: errno.raw().into(),
        at: range.start,
        len: range.len(),
    };
    let page = sys::page()?;
    if !image.contains(extent) || range.start < extent.target_offset
        || extent.target_offset.checked_add(extent.len).is_none_or(|end| range.end > end)
        || range.end > len || !range.start.is_multiple_of(page) || !range.end.is_multiple_of(page)
    {
        return Err(failure(blaze_sys::Errno::Inval));
    }
    let dest = base.checked_add(range.start)
        .and_then(|addr| core::ptr::NonNull::new(core::ptr::with_exposed_provenance_mut::<u8>(addr)))
        .ok_or_else(|| failure(blaze_sys::Errno::Inval))?;
    let prot = match extent.access {
        ExtentAccess::Execute => Prot::READ | Prot::EXEC,
        ExtentAccess::ReadOnly => Prot::READ,
        ExtentAccess::PrivateData => Prot::READ | Prot::WRITE,
    };
    let offset = extent.file_offset.checked_add(range.start - extent.target_offset)
        .ok_or_else(|| failure(blaze_sys::Errno::Inval))?;
    // SAFETY: range checked above, caller exclusively owns these pages. The sealed
    // file cannot shrink or change and PRIVATE keeps each launch's data isolated.
    unsafe {
        mmap(Some(dest), range.len(), prot, MapFlags::PRIVATE | MapFlags::FIXED, Some(image.fd()), wide(offset))
    }.map_err(failure)?;
    Ok(())
}

/// Default number of function slots reserved for compact (`from_store` / `CodeRecord`) runtimes.
pub const DEFAULT_EMBED_SLOTS: u32 = 256;
/// Default code area reservation (16 MiB, demand-paged) for compact (`from_store`) runtimes.
pub const DEFAULT_EMBED_AREA_BYTES: u64 = 16 << 20;
/// Default writable data slab reservation (16 MiB, demand-paged) for compact runtimes.
pub const DEFAULT_EMBED_DATA_BYTES: usize = 16 << 20;

/// Maximum positional `i64` arguments accepted by [`EmbeddedRuntime::call_i64`].
pub const MAX_CALL_I64_ARGS: usize = 6;

/// Explicit configuration and capabilities for constructing an [`EmbeddedRuntime`]
/// (Rule 75: zero ambient allocator or hidden defaults).
#[derive(Clone, Copy, Debug)]
pub struct EmbedOpts {
    /// Allocator for the runtime's event queue, slot state and staging buffers.
    pub alloc: SharedAlloc<'static>,
    /// Maximum function slots for compact (`CodeRecord`) runtimes (ignored for `BZEX01`, which
    /// uses the image's exact [`Geometry`]).
    pub slots: u32,
    /// Virtual code area size in bytes for compact runtimes (rounded up to OS page size).
    pub area_bytes: u64,
    /// Virtual writable data slab size in bytes for compact runtimes.
    pub data_bytes: usize,
    /// Optional expected extent ID (`bzex::record_id(bytes)`) verified on
    /// [`EmbeddedRuntime::from_bundle_bytes`].
    pub expected_digest: Option<[u8; 32]>,
}

impl EmbedOpts {
    /// Standard options with explicit `alloc` and compact default reservations.
    pub const fn new(alloc: SharedAlloc<'static>) -> Self {
        Self {
            alloc,
            slots: DEFAULT_EMBED_SLOTS,
            area_bytes: DEFAULT_EMBED_AREA_BYTES,
            data_bytes: DEFAULT_EMBED_DATA_BYTES,
            expected_digest: None,
        }
    }
}

/// Explicit capability for resolving external C / host symbols referenced by loaded code
/// (Rule 75: nothing ambient).
pub trait OutsideResolver {
    /// Returns the runtime address of external symbol `name`, or `None` if unresolved.
    fn resolve(&self, name: &str) -> Option<u64>;
}

/// Hermetic resolver that refuses every non-weak external symbol (zero host symbol exposure).
#[derive(Clone, Copy, Default, Debug)]
pub struct NoExternalResolver;

impl OutsideResolver for NoExternalResolver {
    fn resolve(&self, _name: &str) -> Option<u64> {
        None
    }
}

/// Explicit host-callback table resolver backed by a caller-supplied `(name, addr)` slice.
#[derive(Clone, Copy, Debug)]
pub struct SliceResolver<'a> {
    entries: &'a [(&'a str, u64)],
}

impl<'a> SliceResolver<'a> {
    pub const fn new(entries: &'a [(&'a str, u64)]) -> Self {
        Self { entries }
    }
}

impl OutsideResolver for SliceResolver<'_> {
    fn resolve(&self, name: &str) -> Option<u64> {
        self.entries.iter().find_map(|&(sym, addr)| (sym == name).then_some(addr))
    }
}

/// Explicit process-symbol resolver (`crate::signals::own` + `dlsym(RTLD_DEFAULT, ...)` on Unix).
#[cfg(unix)]
#[derive(Clone, Copy, Default, Debug)]
pub struct HostResolver;

#[cfg(unix)]
impl OutsideResolver for HostResolver {
    fn resolve(&self, name: &str) -> Option<u64> {
        if let Some(addr) = crate::signals::own(name, crate::signals::Path::Launcher) {
            return Some(addr);
        }
        let cname = std::ffi::CString::new(name).ok()?;
        #[cfg(all(target_os = "linux", target_env = "gnu"))]
        if let Some(jit) = crate::native_lib::jit_glibc_nonshared(name) {
            return Some(jit);
        }
        // SAFETY: `RTLD_DEFAULT` searches loaded process images and `cname` is a live NUL-terminated string.
        let at = unsafe {
            blaze_sys::posix::thread::dlsym(blaze_sys::posix::thread::RTLD_DEFAULT, cname.as_ptr())
        };
        crate::native_lib::dlsym_addr(at)
    }
}

/// Typed failure returned by [`RecordStore::read_record`].
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct StoreReadError {
    pub message: String,
}

impl StoreReadError {
    pub fn new(message: impl Into<String>) -> Self {
        Self { message: message.into() }
    }
}

impl fmt::Display for StoreReadError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl core::error::Error for StoreReadError {}

/// Content-addressed record store capability for [`EmbeddedRuntime::from_store`].
pub trait RecordStore {
    /// Appends the raw bytes for `id` into `out` and returns `Ok(true)`, or returns `Ok(false)`
    /// if `id` is absent.
    fn read_record(&self, id: RecordId, out: &mut blaze_own::cap::Vec<u8>) -> Result<bool, StoreReadError> using alloc: blaze_own::Alloc<'_>;
}

/// Stable handle to an exported function slot inside an [`EmbeddedRuntime`].
///
/// The `thunk_addr` points to the slot's immutable entry thunk, which loads the slot's atomic
/// target word on every call and therefore automatically tracks live hot-swaps.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct SymbolHandle {
    slot: Slot,
    symbol: [u8; 32],
    thunk_addr: usize,
}

impl SymbolHandle {
    pub const fn slot(self) -> Slot {
        self.slot
    }

    pub const fn symbol(self) -> [u8; 32] {
        self.symbol
    }

    pub const fn thunk_addr(self) -> usize {
        self.thunk_addr
    }
}

/// Verified metadata snapshot of a `BZEX01` bundle loaded inside [`EmbeddedRuntime`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LoadedBundle {
    pub header: Header,
    pub entry: SymbolHandle,
    pub slot_count: usize,
}

/// Atomicity policy for [`EmbeddedRuntime::reload_records`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ReloadMode {
    /// Each slot swaps independently (no multi-slot gate; suitable for tier-ups or single slots).
    Independent,
    /// All slots in the batch switch together behind one `blaze-launch` lock-free gate commit.
    AtomicTogether,
}

/// Verified executable payload for one slot in [`EmbeddedRuntime::reload_records`].
#[derive(Clone, Copy, Debug)]
pub enum ReloadPayload<'a> {
    /// Encoded `blaze_launch::record::Record` bytes with expected BLAKE3 `id` and numbered `refs`.
    LaunchRecord { id: RecordId, bytes: &'a [u8], refs: &'a [u32] },
    /// Self-contained position-independent native machine code with expected BLAKE3 `id` and
    /// power-of-two byte alignment (`>= 4` on AArch64, `>= 1` on x86-64).
    RawCode { id: RecordId, code: &'a [u8], align: u32 },
}

/// One replacement function record for [`EmbeddedRuntime::reload_records`].
#[derive(Clone, Copy, Debug)]
pub struct ReloadItem<'a> {
    /// Canonical 32-byte symbol digest (`CodeSymbol::of_name(name).0` or explicit digest).
    pub symbol: [u8; 32],
    /// Optional human-readable symbol name registered for [`EmbeddedRuntime::lookup_symbol`].
    pub name: Option<&'a str>,
    /// Verified executable payload.
    pub payload: ReloadPayload<'a>,
    /// Compilation tier metadata recorded in `blaze-launch`.
    pub tier: Tier,
}

impl<'a> ReloadItem<'a> {
    /// Convenience constructor for a named raw native-code replacement (hashes `code` with BLAKE3
    /// or takes an explicit expected `id`).
    pub fn raw_code(name: &'a str, id: RecordId, code: &'a [u8], align: u32, tier: Tier) -> Self {
        Self {
            symbol: CodeSymbol::of_name(name).0,
            name: Some(name),
            payload: ReloadPayload::RawCode { id, code, align },
            tier,
        }
    }

    /// Convenience constructor for a named `blaze_launch::record::Record` replacement.
    pub fn launch_record(
        name: &'a str,
        id: RecordId,
        bytes: &'a [u8],
        refs: &'a [u32],
        tier: Tier,
    ) -> Self {
        Self {
            symbol: CodeSymbol::of_name(name).0,
            name: Some(name),
            payload: ReloadPayload::LaunchRecord { id, bytes, refs },
            tier,
        }
    }
}

/// Causal outcome returned by [`EmbeddedRuntime::reload_records`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ReloadReport {
    pub txn: Txn,
    pub epoch: u64,
    pub unlinked: u32,
    pub slots_updated: usize,
}

/// Lossless typed errors for [`EmbeddedRuntime`] (Rule 19: every error names what and why).
#[derive(Debug)]
pub enum EmbedError {
    Bzex(BzexError),
    BundleArchive(BundleArchiveError),
    Driver(drive::Error),
    Edit(EditError),
    Sys(SysError),
    Store(StoreReadError),
    RecordNotFound { id: RecordId },
    DigestMismatch { what: &'static str, expected: [u8; 32], got: [u8; 32] },
    PageSizeMismatch { image: usize, host: usize },
    UnresolvedExternal { name: String },
    SymbolNotFound { name: String },
    SlotUnplaced { slot: Slot },
    TooManyArgs { count: usize, max: usize },
    GuestReturnedError { code: isize },
    OutputTruncated { wrote: usize, cap: usize },
    EmptyReload,
    InvalidCodePayload { what: &'static str },
    RecordDecode { why: String },
    UnsupportedFeature { what: &'static str },
}

impl fmt::Display for EmbedError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            EmbedError::Bzex(why) => write!(f, "embedded runtime BZEX01 error: {why}"),
            EmbedError::BundleArchive(why) => write!(f, "embedded runtime BZBA01 error: {why}"),
            EmbedError::Driver(why) => write!(f, "embedded runtime driver error: {why}"),
            EmbedError::Edit(why) => write!(f, "embedded runtime hot-swap error: {why}"),
            EmbedError::Sys(why) => write!(f, "embedded runtime OS mapping error: {why}"),
            EmbedError::Store(why) => write!(f, "embedded runtime store read error: {why}"),
            EmbedError::RecordNotFound { id } => {
                let prefix = id.0.first_chunk::<8>().ok_or(fmt::Error)?;
                write!(f, "embedded runtime record {} not found in store", blaze_hex::Hex(prefix))
            }
            EmbedError::DigestMismatch { what, expected, got } => write!(
                f,
                "embedded runtime {what} BLAKE3 digest mismatch (expected {}, got {})",
                blaze_hex::Hex(expected.first_chunk::<8>().ok_or(fmt::Error)?),
                blaze_hex::Hex(got.first_chunk::<8>().ok_or(fmt::Error)?),
            ),
            EmbedError::PageSizeMismatch { image, host } => write!(
                f,
                "embedded runtime BZEX01 page size {image} disagrees with host page size {host}",
            ),
            EmbedError::UnresolvedExternal { name } => {
                write!(f, "embedded runtime unresolved external symbol `{name}`")
            }
            EmbedError::SymbolNotFound { name } => {
                write!(f, "embedded runtime symbol `{name}` not found")
            }
            EmbedError::SlotUnplaced { slot } => {
                write!(f, "embedded runtime slot {} has no placed machine code", slot.0)
            }
            EmbedError::TooManyArgs { count, max } => {
                write!(f, "embedded runtime call_i64 received {count} args, max supported is {max}")
            }
            EmbedError::GuestReturnedError { code } => {
                write!(f, "embedded runtime call_bytes guest returned error code {code}")
            }
            EmbedError::OutputTruncated { wrote, cap } => {
                write!(f, "embedded runtime call_bytes guest reported {wrote} bytes past output cap {cap}")
            }
            EmbedError::EmptyReload => {
                f.write_str("embedded runtime reload_records requires at least one item")
            }
            EmbedError::InvalidCodePayload { what } => {
                write!(f, "embedded runtime invalid code payload: {what}")
            }
            EmbedError::RecordDecode { why } => {
                write!(f, "embedded runtime CodeRecord decode/place error: {why}")
            }
            EmbedError::UnsupportedFeature { what } => {
                write!(f, "embedded runtime unsupported feature: {what}")
            }
        }
    }
}

impl core::error::Error for EmbedError {}

/// Backing [`Records`] implementation combining verified `RawCode` blobs and full
/// `blaze_launch::record::Record` placement via `Loaded` on Unix.
struct EmbedRecords {
    raw_code: BTreeMap<[u8; 32], Box<[u8]>>,
    /// Includes this batch, excludes unused stubs left by a larger refused batch.
    logical_slots: u32,
    #[cfg(unix)]
    loaded: Option<Loaded>,
    #[cfg(unix)]
    data_bytes: usize,
}

impl EmbedRecords {
    fn new(data_bytes: usize) -> Self {
        #[cfg(not(unix))]
        let _ = data_bytes;
        Self {
            raw_code: BTreeMap::new(),
            logical_slots: 0,
            #[cfg(unix)]
            loaded: None,
            #[cfg(unix)]
            data_bytes,
        }
    }

    #[cfg(unix)]
    fn ensure_loaded(&mut self) -> Result<&mut Loaded, String> {
        if self.loaded.is_none() {
            let page = sys::page().map_err(|e| e.to_string())?;
            let len = self.data_bytes.max(page).checked_next_multiple_of(page)
                .ok_or_else(|| "embedded data reservation overflows page rounding".to_owned())?;
            self.loaded = Some(Loaded::new_with_data_bytes(len)?);
        }
        self.loaded.as_mut().ok_or_else(|| "embedded record storage unavailable".to_owned())
    }

    fn insert_raw(&mut self, id: RecordId, bytes: &[u8]) -> Result<(), EmbedError> {
        let got = blaze_blake3::hash(bytes);
        if got != id.0 {
            return Err(EmbedError::DigestMismatch {
                what: "raw code record",
                expected: id.0,
                got,
            });
        }
        self.raw_code.insert(id.0, Box::from(bytes));
        Ok(())
    }

    #[cfg(unix)]
    fn insert_extern(&mut self, name: &str, addr: Option<u64>) -> Result<(), EmbedError> {
        let loaded = self.ensure_loaded().map_err(|why| EmbedError::RecordDecode { why })?;
        loaded.insert_extern(name, addr);
        Ok(())
    }

    /// # Safety
    /// Stop all users of these records before release, including threads
    /// unwinding through registered frames. Keep the code mapped until this
    /// returns and discard all outstanding pointers into the released data.
    // SAFETY: consuming self transfers sole cleanup responsibility once the
    // caller has quiesced guest threads.
    unsafe fn release(mut self) {
        self.raw_code.clear();
        #[cfg(unix)]
        if let Some(loaded) = self.loaded.take() {
            // SAFETY: caller (`EmbeddedRuntime::drop`) guarantees zero threads can reference or
            // unwind through any code or data managed by `loaded`.
            unsafe { loaded.release() };
        }
    }
}

impl Records for EmbedRecords {
    fn record(&mut self, id: RecordId, bytes: &[u8]) -> Result<(), String> {
        #[cfg(unix)]
        {
            self.ensure_loaded()?.record(id, bytes)
        }
        #[cfg(not(unix))]
        {
            let _ = (id, bytes);
            Err("full CodeRecord placement is currently supported on Unix hosts".to_owned())
        }
    }

    fn statics(&mut self, defs: &[wire::StaticDef<'_>], place: Place) -> Result<(), String> {
        #[cfg(unix)]
        {
            self.ensure_loaded()?.statics(defs, place)
        }
        #[cfg(not(unix))]
        {
            let _ = (defs, place);
            Err("statics placement is currently supported on Unix hosts".to_owned())
        }
    }

    fn code(
        &mut self,
        bind: &wire::Bind<'_>,
        place: Place,
        into: &mut Vec<u8>,
    ) -> Result<(), String> {
        if let Some(raw) = self.raw_code.get(&bind.record.0) {
            into.clear();
            into.extend_from_slice(raw);
            return Ok(());
        }
        #[cfg(unix)]
        {
            let bounded = Place { slots: place.slots.min(self.logical_slots), ..place };
            self.ensure_loaded()?.code(bind, bounded, into)
        }
        #[cfg(not(unix))]
        {
            let _ = (bind, place, into);
            Err("record not present in raw code table".to_owned())
        }
    }

    fn placed(&mut self, at: u64, len: u64) -> Result<(), String> {
        #[cfg(unix)]
        if let Some(loaded) = self.loaded.as_mut() {
            // A return PC may be one past the previous body. Only an exact
            // start belongs to a record that needs placement notification.
            if loaded.named(at).is_some_and(|(start, _)| start == at) {
                return loaded.placed(at, len);
            }
        }
        let _ = (at, len);
        Ok(())
    }

    fn forget(&mut self, at: u64) {
        #[cfg(unix)]
        if let Some(loaded) = self.loaded.as_mut() {
            loaded.forget(at);
        }
        let _ = at;
    }

    fn release(&mut self) {
        self.raw_code.clear();
        #[cfg(unix)]
        if let Some(loaded) = self.loaded.as_mut() {
            loaded.release();
        }
    }

    fn static_at(&self, number: u32) -> Option<usize> {
        #[cfg(unix)]
        if let Some(loaded) = self.loaded.as_ref() {
            return loaded.static_at(number);
        }
        let _ = number;
        None
    }
}

/// Owned mappings and tables torn down deterministically on [`EmbeddedRuntime::drop`] (and on
/// any error path during initialization, ensuring zero leaked mappings or FDs).
struct RuntimeResources {
    driver: Option<Driver>,
    records: Option<EmbedRecords>,
    bzex_data: Option<Data>,
}

impl RuntimeResources {
    fn reserve_bzex_data(&mut self, map_len: usize, size: usize) -> Result<usize, SysError> {
        // Windows can fail to commit after the virtual reservation succeeded.
        // Transfer ownership to teardown before making that fallible call.
        if self.bzex_data.is_some() {
            return Err(SysError {
                call: "BZEX01 data already mapped", errno: blaze_sys::Errno::Inval.raw().into(), at: 0, len: size,
            });
        }
        self.bzex_data.insert(Data::map(map_len)?).reserve(size, 1)
    }

    fn teardown(&mut self) {
        if let (Some(driver), Some(records)) = (self.driver.as_mut(), self.records.as_mut()) {
            // Drain any pending thread events and retire/forget every finished epoch before unmap.
            // Drop cannot return a settle error. Even if a pending event prevents
            // collection, release below handles all epochs, including unfinished ones.
            let _ = driver.settle(records);
        }
        if let Some(records) = self.records.take() {
            // SAFETY: guest threads have quiesced. Deregister all remaining frames
            // while both their entry data and the driver's code are still mapped.
            unsafe { records.release() };
        }
        if let Some(driver) = self.driver.take() {
            // SAFETY: the native call contracts require guest execution to
            // have stopped before teardown. Outstanding thread registrations
            // can still read slot words through Shared, which pins the mapping.
            unsafe { driver.release() };
        }
        if let Some(data) = self.bzex_data.take() {
            // SAFETY: no guest is executing and Shared does not access BZEX data.
            unsafe { data.release() };
        }
    }
}

impl Drop for RuntimeResources {
    fn drop(&mut self) {
        self.teardown();
    }
}

/// Self-contained, embeddable in-process Blaze JIT runtime with atomic live hot-swap and
/// deterministic resource cleanup on [`Drop`].
pub struct EmbeddedRuntime {
    resources: RuntimeResources,
    shared: Arc<Shared>,
    by_symbol: BTreeMap<[u8; 32], Slot>,
    by_name: BTreeMap<String, Slot>,
    placed_slots: SharedBuffer<bool>,
    /// Fully initialized stub slots at the end of the table left by refused edits.
    spare_slots: u32,
    entry_slot: Option<Slot>,
    bzex_header: Option<Header>,
    next_txn: u64,
}

impl EmbeddedRuntime {
    /// Creates an empty compact embedded runtime ready to receive [`ReloadItem`]s via
    /// [`EmbeddedRuntime::reload_records`].
    pub fn empty(opts: EmbedOpts) -> Result<Self, EmbedError> {
        let page = wide(sys::page().map_err(EmbedError::Sys)?);
        let slots = opts.slots.max(1);
        let area = opts.area_bytes.max(page).checked_next_multiple_of(page)
            .filter(|&len| len <= drive::REACH)
            .ok_or(EmbedError::Driver(drive::Error::Core(blaze_launch::Error::Config {
                what: "embedded code reservation exceeds call reach", value: opts.area_bytes,
            })))?;
        let driver = Driver::new_in(Config { slots, area }, opts.alloc).map_err(EmbedError::Driver)?;
        let shared = driver.shared();
        let records = EmbedRecords::new(opts.data_bytes);
        Ok(Self {
            resources: RuntimeResources {
                driver: Some(driver),
                records: Some(records),
                bzex_data: None,
            },
            shared,
            by_symbol: BTreeMap::new(),
            by_name: BTreeMap::new(),
            placed_slots: SharedBuffer::new(opts.alloc),
            spare_slots: 0,
            entry_slot: None,
            bzex_header: None,
            next_txn: 1,
        })
    }

    /// Loads a `BZEX01` boot image (or `BZBA01` self-contained bundle archive) directly in-process:
    ///
    /// 1. Verifies the manifest root, extent identities and structural invariants ([`BzexView::verify`]).
    /// 2. Maps dual-view RX/RW executable memory via [`Driver`] and writable data slab via [`Data`].
    /// 3. Resolves external symbols explicitly through `resolver` and applies all rebase fixes in 1 pass.
    /// 4. Populates entry thunks & slot words and flushes icache in 1 [`crate::sys::CodePatchBatch`].
    pub fn from_bundle_bytes<R: OutsideResolver>(
        bytes: &[u8],
        resolver: &R,
        opts: EmbedOpts,
    ) -> Result<Self, EmbedError> {
        let boot_bytes = if bytes.starts_with(&blaze_launch::bundle_archive::MAGIC) {
            let archive = BundleArchiveView::decode(bytes).map_err(EmbedError::BundleArchive)?;
            if archive.native_count() > 0 {
                return Err(EmbedError::UnsupportedFeature {
                    what: "BZBA01 archives with embedded native libraries require bundle_native loading",
                });
            }
            archive.boot_image()
        } else {
            bytes
        };

        let verify_error = |why| match (why, opts.expected_digest) {
            (BzexError::DigestMismatch, Some(expected)) => {
                let got = bzex::record_id(boot_bytes);
                if got == expected {
                    EmbedError::Bzex(BzexError::DigestMismatch)
                } else {
                    EmbedError::DigestMismatch { what: "BZEX01 record", expected, got }
                }
            }
            (other, _) => EmbedError::Bzex(other),
        };
        if let Some(expected) = opts.expected_digest {
            let image = IMAGE_CACHE.get_or_prepare(
                expected,
                || CachedImage::new(boot_bytes, expected),
                || BzexError::DigestMismatch,
            ).map_err(verify_error)?;
            // The bytes API promises to check the caller's actual input, even
            // when an earlier launch already authenticated the requested id.
            let view = image.view().map_err(verify_error)?;
            if view.raw() != boot_bytes {
                return Err(verify_error(BzexError::DigestMismatch));
            }
            #[cfg(target_os = "linux")]
            return Self::from_image(BootImage::Sealed(&image, view), resolver, opts);
            #[cfg(not(target_os = "linux"))]
            return Self::from_image(BootImage::Bytes(view), resolver, opts);
        }
        let verified = bzex::VerifiedImage::verify(boot_bytes, opts.expected_digest)
            .map_err(verify_error)?;
        Self::from_image(BootImage::Bytes(verified.view()), resolver, opts)
    }

    /// Reuses authenticated sealed pages across independent runtimes.
    /// The caller can drop the handle once construction returns.
    #[cfg(target_os = "linux")]
    pub fn from_sealed_image<R: OutsideResolver>(
        image: &bzex::SealedImage,
        resolver: &R,
        opts: EmbedOpts,
    ) -> Result<Self, EmbedError> {
        if let Some(expected) = opts.expected_digest.filter(|&id| image.digest() != id) {
            return Err(EmbedError::DigestMismatch {
                what: "sealed BZEX01 record",
                expected,
                got: image.digest(),
            });
        }
        Self::from_image(BootImage::Sealed(image, image.view().map_err(EmbedError::Bzex)?), resolver, opts)
    }

    fn from_image<R: OutsideResolver>(
        image: BootImage<'_>,
        resolver: &R,
        opts: EmbedOpts,
    ) -> Result<Self, EmbedError> {
        let view = image.view();
        if (view.header.flags & bzex::FLAG_HAS_TLS) != 0 {
            return Err(EmbedError::UnsupportedFeature {
                what: "BZEX01 thread-locals require full RunMode",
            });
        }

        let page = sys::page().map_err(EmbedError::Sys)?;
        let img_page = idx(view.header.geometry.page_size);
        if img_page != page {
            return Err(EmbedError::PageSizeMismatch { image: img_page, host: page });
        }

        let geom: Geometry = view.header.geometry;
        let area_start = idx(geom.area_start);
        let area_reserved = idx(view.header.area_reserved_len);
        let dynamic_area = area_start
            .checked_add(area_reserved)
            .and_then(|end| end.checked_next_multiple_of(page))
            .ok_or(EmbedError::Bzex(BzexError::Overflow { what: "dynamic_area" }))?;
        let hot_limit = REACH_BYTES - HOT_BYTES;
        if dynamic_area >= hot_limit {
            return Err(EmbedError::Bzex(BzexError::BadSection {
                what: "BZEX01 area leaves no room for dynamic hot-swap area",
            }));
        }
        let dynamic_area_len = wide((hot_limit - dynamic_area) & !(page - 1));
        if dynamic_area_len == 0 {
            return Err(EmbedError::Bzex(BzexError::BadSection {
                what: "dynamic hot-swap area rounded to zero pages",
            }));
        }

        let layout = DriverLayout {
            slots: u32::try_from(bzex::MOST_SLOTS)
                .map_err(|_| EmbedError::Bzex(BzexError::Overflow { what: "slot capacity" }))?,
            stubs: idx(geom.stubs),
            thunks: idx(geom.thunks),
            area: dynamic_area,
            area_len: dynamic_area_len,
        };
        let driver = Driver::new_with_layout(layout, opts.alloc).map_err(EmbedError::Driver)?;
        let shared = driver.shared();

        // Guard ownership immediately so any subsequent error unmaps everything cleanly.
        let mut resources = RuntimeResources {
            driver: Some(driver),
            records: Some(EmbedRecords::new(opts.data_bytes)),
            bzex_data: None,
        };

        // Map and populate writable BZEX01 data slab if needed.
        let data_reserved = idx(view.header.data_reserved_len);
        let data_base = if data_reserved > 0 {
            let map_len = data_reserved.checked_next_multiple_of(page)
                .ok_or(EmbedError::Bzex(BzexError::Overflow { what: "data reservation page rounding" }))?;
            resources.reserve_bzex_data(map_len, data_reserved).map_err(EmbedError::Sys)?
        } else {
            0
        };

        let driver = resources.driver.as_mut()
            .ok_or(EmbedError::UnsupportedFeature { what: "runtime already torn down" })?;
        let code_base = wide(driver.code_base());
        let alloc = opts.alloc.local();

        // SAFETY: both reservations are fresh, private and unpublished. Dynamic
        // edits start past the image and install excludes all area rebase pages.
        let dirty = unsafe { image.install(driver.code_mut(), data_base, alloc) }
            .map_err(EmbedError::Sys)?;

        // 2. Resolve deduplicated external symbols explicitly via `resolver`.
        let outside_count = view.outside_count();
        let mut outside_addrs = guard(with alloc = alloc { cap::Vec::with_capacity(outside_count) }, alloc);
        for i in 0..outside_count {
            let entry = view.outside_entry(i).map_err(EmbedError::Bzex)?;
            let name = view
                .outside_name(entry)
                .ok_or(EmbedError::Bzex(BzexError::BadSection { what: "invalid outside name" }))?;
            let addr = match resolver.resolve(name) {
                Some(addr) => addr,
                None if entry.weak => 0,
                None => return Err(EmbedError::UnresolvedExternal { name: name.to_owned() }),
            };
            let index = u32::try_from(i)
                .map_err(|_| EmbedError::Bzex(BzexError::Overflow { what: "outside index" }))?;
            let word_off = usize::from_ne_bytes(geom.outside_word_off(index).to_ne_bytes());
            driver.code_mut().store(word_off, addr).map_err(EmbedError::Sys)?;
            with alloc = alloc { outside_addrs.get_mut().0.push(addr); }
        }

        image.rebase(driver.code_mut(), data_base, outside_addrs.as_slice(), |off, delta| {
            resources.bzex_data.as_mut().ok_or(SysError {
                call: "rebase BZEX01 without data", errno: blaze_sys::Errno::Inval.raw().into(), at: off, len: 8,
            })?.add_u64_le(off, delta)
        }).map_err(EmbedError::Sys)?;

        // Finish copied instructions after rebasing and before any slot can name a body.
        if !dirty.as_slice().is_empty() {
            let mut batch = driver.code_mut().begin_patch_batch();
            for span in dirty.as_slice() {
                batch.record_exec_range(span.start, span.len()).map_err(EmbedError::Sys)?;
            }
            batch.finish().map_err(EmbedError::Sys)?;
        }

        // 4. Populate static pointer words.
        for i in 0..view.static_count() {
            let st = view.static_entry(i).map_err(EmbedError::Bzex)?;
            let addr = match st.room {
                Slab::Area => code_base.checked_add(u64::from(geom.area_start))
                    .and_then(|base| base.checked_add(u64::from(st.off))),
                Slab::Data => wide(data_base).checked_add(u64::from(st.off)),
            }.ok_or(EmbedError::Bzex(BzexError::Overflow { what: "static address" }))?;
            let index = u32::try_from(i)
                .map_err(|_| EmbedError::Bzex(BzexError::Overflow { what: "static index" }))?;
            let word_off = usize::from_ne_bytes(geom.static_word_off(index).to_ne_bytes());
            driver.code_mut().store(word_off, addr).map_err(EmbedError::Sys)?;
        }

        // 5. Declare all slots via Driver (writes stubs & thunks at `geom.stubs` / `geom.thunks`).
        let slot_count = view.slot_count();
        let slot_count_u32 = u32::try_from(slot_count)
            .map_err(|_| EmbedError::Bzex(BzexError::Overflow { what: "slot_count" }))?;
        driver.declare(slot_count_u32).map_err(EmbedError::Driver)?;

        let mut by_symbol = BTreeMap::new();
        let mut placed_slots = SharedBuffer::new(opts.alloc);
        with alloc = alloc { placed_slots.get_mut().reserve(slot_count); }
        for i in 0..slot_count_u32 {
            let slot = Slot(i);
            let entry = view.slot(idx(i));
            let thunk_addr = wide(driver.thunk(slot).ok_or(EmbedError::SlotUnplaced { slot })?);
            let addr_word_off = usize::from_ne_bytes(geom.address_word_off(i).to_ne_bytes());
            driver.code_mut().store(addr_word_off, thunk_addr).map_err(EmbedError::Sys)?;

            if entry.code_off != NONE_U32 {
                let code_off = idx(entry.code_off);
                let body_addr = driver.code_base().checked_add(area_start)
                    .and_then(|base| base.checked_add(code_off))
                    .ok_or(EmbedError::Bzex(BzexError::Overflow { what: "body address" }))?;
                let slot_word_off = usize::from_ne_bytes(geom.slot_word_off(i).to_ne_bytes());
                driver.code_mut().store(slot_word_off, wide(body_addr)).map_err(EmbedError::Sys)?;
                driver.set_initial_target(slot, body_addr);
            }
            with alloc = alloc { placed_slots.get_mut().push(entry.code_off != NONE_U32); }
            by_symbol.insert(entry.symbol, slot);
        }

        Ok(Self {
            resources,
            shared,
            by_symbol,
            by_name: BTreeMap::new(),
            placed_slots,
            spare_slots: 0,
            entry_slot: Some(Slot(0)),
            bzex_header: Some(view.header),
            next_txn: 1,
        })
    }

    /// Loads an executable root (`BZEX01` boot image, `BZBA01` bundle archive, or a single
    /// `blaze_launch::record::Record` `CodeRecord`) from a content-addressed [`RecordStore`].
    ///
    /// Verifies the root blob's BLAKE3 digest against `root_id` once before decoding or mapping.
    pub fn from_store<S: RecordStore, R: OutsideResolver>(
        store: &S,
        root_id: RecordId,
        resolver: &R,
        mut opts: EmbedOpts,
    ) -> Result<Self, EmbedError> {
        let alloc = opts.alloc.local();
        let mut storage = crate::guarded::guard(blaze_own::cap::Vec::new(), alloc);
        let bytes = &mut storage.get_mut().0;
        let found = with alloc = alloc { store.read_record(root_id, bytes) }.map_err(EmbedError::Store)?;
        if !found {
            return Err(EmbedError::RecordNotFound { id: root_id });
        }

        if bytes.as_slice().starts_with(&blaze_ids::extent::MANIFEST_MAGIC) {
            use blaze_ids::extent::{ExtentManifestMode, ManifestHeader};
            if let Some(expected) = opts.expected_digest.filter(|&id| id != root_id.0) {
                return Err(EmbedError::DigestMismatch {
                    what: "store BZEX01 root", expected, got: root_id.0,
                });
            }
            let header = ManifestHeader::parse(bytes.as_slice())
                .map_err(|why| EmbedError::Bzex(BzexError::Manifest(why)))?;
            let expected = if header.mode == ExtentManifestMode::LocalStore {
                let (_, extent) = bzex::local_extent(bytes.as_slice(), root_id.0).map_err(EmbedError::Bzex)?;
                let id = RecordId(extent.id.0);
                bytes.clear();
                let found = with alloc = alloc { store.read_record(id, bytes) }.map_err(EmbedError::Store)?;
                if !found {
                    return Err(EmbedError::RecordNotFound { id });
                }
                if wide(bytes.len()) != extent.len {
                    return Err(EmbedError::Bzex(BzexError::BadSection { what: "local image length" }));
                }
                id.0
            } else {
                root_id.0
            };
            // Require a single inline boot image, including after a store lookup.
            bzex::image_header(bytes.as_slice()).map_err(EmbedError::Bzex)?;
            opts.expected_digest = Some(expected);
            return Self::from_bundle_bytes(bytes.as_slice(), resolver, opts);
        }
        let got = blaze_blake3::hash(bytes.as_slice());
        if got != root_id.0 {
            return Err(EmbedError::DigestMismatch {
                what: "store root",
                expected: root_id.0,
                got,
            });
        }
        if bytes.starts_with(&blaze_launch::bundle_archive::MAGIC) {
            return Self::from_bundle_bytes(bytes.as_slice(), resolver, opts);
        }
        let decoded = blaze_launch::record::Record::decode(bytes.as_slice())
            .map_err(|why| EmbedError::RecordDecode { why: why.to_string() })?;
        let name = decoded.name.to_owned();
        let mut rt = Self::empty(opts)?;

        // Pre-seed all external symbols referenced by this record via the explicit `resolver`.
        #[cfg(unix)]
        let records = rt.resources.records.as_mut()
            .ok_or(EmbedError::UnsupportedFeature { what: "runtime already torn down" })?;
        #[cfg(unix)]
        for place in decoded.places.iter() {
            match place {
                blaze_launch::record::Place::Extern(sym) => {
                    let Some(addr) = resolver.resolve(sym) else {
                        return Err(EmbedError::UnresolvedExternal { name: sym.to_owned() });
                    };
                    records.insert_extern(sym, Some(addr))?;
                }
                blaze_launch::record::Place::Weak(sym) => {
                    records.insert_extern(sym, resolver.resolve(sym))?;
                }
                blaze_launch::record::Place::Function | blaze_launch::record::Place::Static => {}
            }
        }

        let item = ReloadItem::launch_record(&name, root_id, bytes.as_slice(), &[], Tier::Zero);
        rt.reload_records(&[item], ReloadMode::Independent)?;
        rt.entry_slot = Some(Slot(0));
        Ok(rt)
    }

    /// Looks up an exported function by its human-readable name (checking both explicit registered
    /// names and `CodeSymbol::of_name(name)` digests).
    pub fn lookup_symbol(&self, name: &str) -> Option<SymbolHandle> {
        let slot = self
            .by_name
            .get(name)
            .copied()
            .or_else(|| self.by_symbol.get(&CodeSymbol::of_name(name).0).copied())?;
        let symbol = self
            .by_symbol
            .iter()
            .find_map(|(&sym, &s)| (s == slot).then_some(sym))
            .unwrap_or_else(|| CodeSymbol::of_name(name).0);
        let thunk_addr = self.shared.thunk(slot)?;
        Some(SymbolHandle { slot, symbol, thunk_addr })
    }

    /// Looks up an exported function by its exact 32-byte canonical symbol digest.
    pub fn lookup_symbol_id(&self, symbol: [u8; 32]) -> Option<SymbolHandle> {
        let slot = *self.by_symbol.get(&symbol)?;
        let thunk_addr = self.shared.thunk(slot)?;
        Some(SymbolHandle { slot, symbol, thunk_addr })
    }

    /// Returns the runtime's primary entry handle (slot 0), when loaded.
    pub fn entry(&self) -> Option<SymbolHandle> {
        let slot = self.entry_slot?;
        let symbol = self.by_symbol.iter().find_map(|(&sym, &s)| (s == slot).then_some(sym))?;
        let thunk_addr = self.shared.thunk(slot)?;
        Some(SymbolHandle { slot, symbol, thunk_addr })
    }

    /// Returns the verified [`LoadedBundle`] metadata if this runtime was loaded from a `BZEX01`
    /// bundle.
    pub fn loaded_bundle(&self) -> Option<LoadedBundle> {
        let header = self.bzex_header?;
        let entry = self.entry()?;
        Some(LoadedBundle { header, entry, slot_count: self.placed_slots.as_slice().len() })
    }

    /// Returns the number of registered symbol slots.
    pub fn symbol_count(&self) -> usize {
        self.by_symbol.len()
    }

    /// Returns the current published `blaze-launch` retirement epoch.
    pub fn epoch(&self) -> u64 {
        self.shared.epoch.load(Ordering::SeqCst)
    }

    /// Returns how many retired batches are still waiting for threads to pass a safepoint.
    pub fn waiting_batches(&self) -> usize {
        self.resources.driver.as_ref().map_or(0, Driver::waiting)
    }

    /// Returns total bytes of retired code area decommitted back to the OS so far.
    pub fn decommitted_bytes(&self) -> u64 {
        self.resources.driver.as_ref().map_or(0, Driver::decommitted)
    }

    /// Registers an embedder worker thread with `blaze-launch`'s epoch-retirement protocol before
    /// spawning it (`Birth::begin()` -> [`crate::Mutator::safepoint`]).
    pub fn register_thread(&self) -> Birth {
        self.shared.birth()
    }

    /// Drains ready thread safepoint reports and reclaims + decommits every cleared retirement
    /// batch, returning the number of freed batches.
    pub fn collect_retired(&mut self) -> Result<usize, EmbedError> {
        let RuntimeResources { driver: Some(driver), records: Some(records), .. } =
            &mut self.resources
        else {
            return Ok(0);
        };
        driver.settle(records).map_err(EmbedError::Driver)
    }

    /// Directly invokes an exported C-ABI integer function (`extern "C" fn(...) -> i64`) with
    /// 0..=6 `i64` arguments through the slot's live entry thunk.
    pub fn call_i64(&self, sym: &str, args: &[i64]) -> Result<i64, EmbedError> {
        let handle = self
            .lookup_symbol(sym)
            .ok_or_else(|| EmbedError::SymbolNotFound { name: sym.to_owned() })?;
        // SAFETY: requires a trusted integer export matching the given arity.
        unsafe { self.call_i64_handle(handle, args) }
    }

    /// Directly invokes the slot named by `handle` as `extern "C" fn(...) -> i64` with 0..=6 args.
    ///
    /// # Safety
    /// Every reachable implementation must match the host C ABI for exactly
    /// `args.len()` integer arguments. All transitive code, relocations and
    /// argument values must be trusted to preserve Rust's memory rules, return
    /// without unwinding and leave no runtime memory in use by guest threads.
    // SAFETY: the caller vouches for the native code, arguments and ABI.
    pub unsafe fn call_i64_handle(&self, handle: SymbolHandle, args: &[i64]) -> Result<i64, EmbedError> {
        self.ensure_placed(handle)?;
        let thunk = handle.thunk_addr;
        // SAFETY: `handle.thunk_addr` points to a flushed entry thunk in `self`'s live RX code
        // view whose slot word was verified placed (non-stub). This relies on the
        // export matching the selected C signature, including arity and i64 return,
        // across every replacement that may execute during the call.
        let out = unsafe {
            match args {
                [] => {
                    let f: extern "C" fn() -> i64 = core::mem::transmute(thunk);
                    f()
                }
                [a0] => {
                    let f: extern "C" fn(i64) -> i64 = core::mem::transmute(thunk);
                    f(*a0)
                }
                [a0, a1] => {
                    let f: extern "C" fn(i64, i64) -> i64 = core::mem::transmute(thunk);
                    f(*a0, *a1)
                }
                [a0, a1, a2] => {
                    let f: extern "C" fn(i64, i64, i64) -> i64 = core::mem::transmute(thunk);
                    f(*a0, *a1, *a2)
                }
                [a0, a1, a2, a3] => {
                    let f: extern "C" fn(i64, i64, i64, i64) -> i64 = core::mem::transmute(thunk);
                    f(*a0, *a1, *a2, *a3)
                }
                [a0, a1, a2, a3, a4] => {
                    let f: extern "C" fn(i64, i64, i64, i64, i64) -> i64 =
                        core::mem::transmute(thunk);
                    f(*a0, *a1, *a2, *a3, *a4)
                }
                [a0, a1, a2, a3, a4, a5] => {
                    let f: extern "C" fn(i64, i64, i64, i64, i64, i64) -> i64 =
                        core::mem::transmute(thunk);
                    f(*a0, *a1, *a2, *a3, *a4, *a5)
                }
                _ => return Err(EmbedError::TooManyArgs { count: args.len(), max: MAX_CALL_I64_ARGS }),
            }
        };
        Ok(out)
    }

    /// Directly invokes an exported byte-buffer function with signature
    /// `extern "C" fn(in_ptr: *const u8, in_len: usize, out_ptr: *mut u8, out_cap: usize) -> isize`
    /// through the slot's live entry thunk.
    ///
    /// Negative returns map to [`EmbedError::GuestReturnedError`]; returns exceeding `out.len()`
    /// map to [`EmbedError::OutputTruncated`].
    ///
    /// # Safety
    /// The selected export must satisfy [`Self::call_bytes_handle`]'s contract.
    // SAFETY: the caller vouches for the named guest and its dependencies.
    pub unsafe fn call_bytes(
        &self,
        sym: &str,
        input: &[u8],
        out: &mut [u8],
    ) -> Result<usize, EmbedError> {
        let handle = self
            .lookup_symbol(sym)
            .ok_or_else(|| EmbedError::SymbolNotFound { name: sym.to_owned() })?;
        // SAFETY: lookup selected precisely the export covered by the caller.
        unsafe { self.call_bytes_handle(handle, input, out) }
    }

    /// Directly invokes `handle` as a C-ABI byte-buffer transform function.
    ///
    /// # Safety
    /// Every reachable implementation must match the byte-buffer ABI, read
    /// only within the input, write only within the output, and retain neither
    /// pointer. All transitive code and relocations must be trusted, respect
    /// Rust's memory rules, return without unwinding and leave no guest users
    /// of runtime memory running after this call.
    // SAFETY: the caller supplies the native execution and buffer guarantees.
    pub unsafe fn call_bytes_handle(
        &self,
        handle: SymbolHandle,
        input: &[u8],
        out: &mut [u8],
    ) -> Result<usize, EmbedError> {
        self.ensure_placed(handle)?;
        // SAFETY: `handle.thunk_addr` points to a flushed entry thunk for a placed slot in `self`'s
        // live RX view. Each guest implementation must match the byte-buffer ABI,
        // respect both slice bounds, and retain neither pointer. The slice borrows
        // keep the input and exclusive output valid and disjoint during the call.
        let func: unsafe extern "C" fn(*const u8, usize, *mut u8, usize) -> isize =
            unsafe { core::mem::transmute(handle.thunk_addr) };
        // SAFETY: the borrows span the call and the caller guarantees the
        // export honors these lengths and does not retain the pointers.
        let rc = unsafe { func(input.as_ptr(), input.len(), out.as_mut_ptr(), out.len()) };
        let wrote = usize::try_from(rc).map_err(|_| EmbedError::GuestReturnedError { code: rc })?;
        if wrote > out.len() {
            return Err(EmbedError::OutputTruncated { wrote, cap: out.len() });
        }
        Ok(wrote)
    }

    /// Reinterprets `handle`'s live entry thunk as a typed function pointer `F`.
    ///
    /// # Safety
    /// - `F` must be a function pointer type (`extern "C" fn(...) -> ...`) matching the placed
    ///   symbol's ABI, with pointer size and alignment.
    /// - Invoke the pointer only while this runtime owns the thunk and every
    ///   reachable replacement still matches `F`. Finish all calls before teardown.
    // SAFETY: the caller supplies the signature and lifetime guarantees that
    // the representation assertions and placement lookup cannot establish.
    pub unsafe fn call_raw<F: Copy>(&self, handle: SymbolHandle) -> Result<F, EmbedError> {
        const {
            assert!(
                core::mem::size_of::<F>() == core::mem::size_of::<usize>(),
                "call_raw target must have pointer size"
            );
            assert!(
                core::mem::align_of::<F>() == core::mem::align_of::<usize>(),
                "call_raw target must have pointer alignment"
            );
        }
        self.ensure_placed(handle)?;
        let ptr = handle.thunk_addr;
        // SAFETY: `F` has pointer size & alignment (asserted above) and caller guarantees ABI match.
        Ok(unsafe { core::ptr::read((&raw const ptr).cast::<F>()) })
    }

    /// Atomically hot-swaps (or newly binds) one or more function records through [`Driver::edit`],
    /// using `blaze-launch` epoch retirement (and lock-free multi-slot gates when
    /// `mode == ReloadMode::AtomicTogether`).
    ///
    /// Every payload's BLAKE3 digest is verified before staging; if any item fails verification or
    /// placement, the transaction aborts and nothing live changes.
    pub fn reload_records(
        &mut self,
        items: &[ReloadItem<'_>],
        mode: ReloadMode,
    ) -> Result<ReloadReport, EmbedError> {
        if items.is_empty() {
            return Err(EmbedError::EmptyReload);
        }

        // Phase 1: Validate every payload digest, alignment, and decoded length BEFORE mutating
        // any slots or staging anything.
        struct Prepared {
            symbol: [u8; 32],
            name: Option<String>,
            id: RecordId,
            len: u64,
            align: u32,
            tier: Tier,
        }
        let alloc = self.placed_slots.alloc();
        let mut prepared = guard(with alloc = alloc { cap::Vec::with_capacity(items.len()) }, alloc);
        for item in items {
            let row = match item.payload {
                ReloadPayload::RawCode { id, code, align } => {
                    if code.is_empty() {
                        return Err(EmbedError::InvalidCodePayload {
                            what: "raw code payload must be non-empty",
                        });
                    }
                    if !align.is_power_of_two() {
                        return Err(EmbedError::InvalidCodePayload {
                            what: "raw code alignment must be a power of two",
                        });
                    }
                    #[cfg(target_arch = "aarch64")]
                    if align < 4 || !code.len().is_multiple_of(4) {
                        return Err(EmbedError::InvalidCodePayload {
                            what: "AArch64 raw code alignment and length must be multiples of 4 bytes",
                        });
                    }
                    let got = blaze_blake3::hash(code);
                    if got != id.0 {
                        return Err(EmbedError::DigestMismatch {
                            what: "raw code payload",
                            expected: id.0,
                            got,
                        });
                    }
                    Prepared {
                        symbol: item.symbol,
                        name: item.name.map(ToOwned::to_owned),
                        id,
                        len: wide(code.len()),
                        align,
                        tier: item.tier,
                    }
                }
                ReloadPayload::LaunchRecord { id, bytes, .. } => {
                    let got = blaze_blake3::hash(bytes);
                    if got != id.0 {
                        return Err(EmbedError::DigestMismatch {
                            what: "CodeRecord payload",
                            expected: id.0,
                            got,
                        });
                    }
                    let rec = blaze_launch::record::Record::decode(bytes)
                        .map_err(|why| EmbedError::RecordDecode { why: why.to_string() })?;
                    let pool = blaze_launch::place::pool(&rec, blaze_launch::KEPT)
                        .map_err(|why| EmbedError::RecordDecode { why: why.to_string() })?;
                    let name = item.name.map(ToOwned::to_owned).or_else(|| Some(rec.name.to_owned()));
                    Prepared {
                        symbol: item.symbol,
                        name,
                        id,
                        len: pool.len,
                        align: rec.align,
                        tier: item.tier,
                    }
                }
            };
            with alloc = alloc { prepared.get_mut().0.push(row); }
        }

        // Assign one slot per symbol before declaring any. A failed edit leaves
        // fully initialized, unpublished stubs that the next batch can reuse.
        let RuntimeResources { driver: Some(driver), records: Some(records), .. } =
            &mut self.resources
        else {
            return Err(EmbedError::UnsupportedFeature { what: "runtime already torn down" });
        };
        let mut next = driver.declared_slots() - self.spare_slots;
        let prepared = prepared.as_slice();
        let mut target_slots = guard(with alloc = alloc { cap::Vec::with_capacity(prepared.len()) }, alloc);
        let mut newly_declared = BTreeMap::new();
        for p in prepared {
            let slot = if let Some(&existing) = self.by_symbol.get(&p.symbol) {
                existing
            } else {
                let slot = Slot(next);
                if newly_declared.insert(p.symbol, slot).is_some() {
                    return Err(EmbedError::InvalidCodePayload { what: "duplicate new symbol in reload" });
                }
                next = next.checked_add(1).ok_or(EmbedError::InvalidCodePayload {
                    what: "reload exceeds slot numbering",
                })?;
                slot
            };
            with alloc = alloc { target_slots.get_mut().0.push(slot); }
        }
        let declared = driver.declared_slots();
        if next > declared {
            if let Err(why) = driver.declare(next - declared) {
                // Only a capacity refusal leaves the previous tail intact.
                if driver.declared_slots() != declared {
                    self.spare_slots = 0;
                }
                return Err(EmbedError::Driver(why));
            }
            self.spare_slots += next - declared;
        }

        // Populate verified payloads into `EmbedRecords`.
        {
            let staged = items.iter().try_for_each(|item| {
                match item.payload {
                    ReloadPayload::RawCode { id, code, .. } => records.insert_raw(id, code),
                    ReloadPayload::LaunchRecord { id, bytes, .. } => {
                        records
                            .record(id, bytes)
                            .map_err(|why| EmbedError::RecordDecode { why })
                    }
                }
            });
            if let Err(why) = staged {
                records.release();
                return Err(why);
            }
        }

        // Preparation and slot assignment each preserve input order.
        let target_slots = target_slots.as_slice();
        let mut binds = guard(with alloc = alloc { cap::Vec::with_capacity(prepared.len()) }, alloc);
        for ((p, &slot), item) in prepared.iter().zip(target_slots).zip(items) {
            let refs = match item.payload {
                ReloadPayload::RawCode { .. } => List::of(&[]),
                ReloadPayload::LaunchRecord { refs, .. } => List::of(refs),
            };
            let bind = wire::Bind {
                slot,
                record: p.id,
                code: CodeId(p.id.0),
                tier: p.tier,
                len: p.len,
                align: p.align,
                refs,
            };
            with alloc = alloc { binds.get_mut().0.push(bind); }
        }

        let txn = Txn(self.next_txn);
        self.next_txn = self.next_txn.wrapping_add(1);
        let together = mode == ReloadMode::AtomicTogether;

        let committed = {
            records.logical_slots = next;
            let res = driver.edit(txn, binds.as_slice(), together, records);
            records.release();
            // A broken commit may already have published some of these slots.
            if !matches!(&res, Err(EditError::Failed(_))) {
                self.spare_slots = driver.declared_slots() - next;
            }
            res.map_err(EmbedError::Edit)?
        };

        // Commit succeeded: publish newly declared symbols & mark slots placed.
        for (sym, slot) in newly_declared {
            self.by_symbol.insert(sym, slot);
        }
        for (p, &slot) in prepared.iter().zip(target_slots) {
            let idx = idx(slot.0);
            let slots = self.placed_slots.get_mut();
            if let Some(placed) = slots.get_mut_at(idx) {
                *placed = true;
            } else {
                with alloc = alloc {
                    slots.resize(idx, false);
                    slots.push(true);
                }
            }
            if let Some(ref name) = p.name {
                self.by_name.insert(name.clone(), slot);
            }
            if self.entry_slot.is_none() {
                self.entry_slot = Some(slot);
            }
        }

        Ok(ReloadReport {
            txn,
            epoch: committed.epoch,
            unlinked: committed.unlinked,
            slots_updated: prepared.len(),
        })
    }

    fn ensure_placed(&self, handle: SymbolHandle) -> Result<(), EmbedError> {
        let slot = handle.slot;
        // A copied handle can outlive its mapping. Slot numbers alone repeat across runtimes.
        if self.lookup_symbol_id(handle.symbol) != Some(handle) {
            return Err(EmbedError::SlotUnplaced { slot });
        }
        if !self.placed_slots.as_slice().get(idx(slot.0)).copied().unwrap_or(false) {
            return Err(EmbedError::SlotUnplaced { slot });
        }
        let target = self.shared.target(slot).unwrap_or(0);
        if target == 0 || target == self.shared.stub(slot) {
            return Err(EmbedError::SlotUnplaced { slot });
        }
        Ok(())
    }

    #[cfg(test)]
    fn records_mut(&mut self) -> &mut EmbedRecords {
        self.resources.records.as_mut().expect("records live")
    }
}

#[cfg(test)]
mod tests {
    #[cfg(unix)]
    use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
    #[cfg(unix)]
    use std::time::{Duration, Instant};

    use blaze_launch::record::{Record, What};
    use blaze_launch::wire::Arch;

    use blaze_run::guarded::GuardedVec;
    use super::*;

    /// Native `extern "C" fn() -> i64 { n }` machine code.
    #[cfg(target_arch = "aarch64")]
    fn emit_ret_const(n: u16) -> [u8; 8] {
        let mov = 0xd280_0000u32 | (u32::from(n) << 5); // mov x0, #n
        let ret = 0xd65f_03c0u32; // ret
        [mov.to_le_bytes(), ret.to_le_bytes()].as_flattened().try_into().expect("two instructions")
    }

    #[cfg(target_arch = "x86_64")]
    fn emit_ret_const(n: u16) -> [u8; 6] {
        let [lo, hi] = n.to_le_bytes();
        [0xb8, lo, hi, 0, 0, 0xc3] // mov eax, imm32; ret
    }

    /// Native `extern "C" fn(a: i64, b: i64) -> i64 { a + b + bias }`.
    #[cfg(target_arch = "aarch64")]
    fn emit_add_bias(bias: u16) -> [u8; 12] {
        // add x0, x0, x1; add x0, x0, #bias; ret
        let add_regs = 0x8b01_0000u32;
        let add_imm = 0x9100_0000u32 | (u32::from(bias & 0x0fff) << 10);
        let ret = 0xd65f_03c0u32;
        [add_regs.to_le_bytes(), add_imm.to_le_bytes(), ret.to_le_bytes()].as_flattened().try_into().expect("three instructions")
    }

    #[cfg(target_arch = "x86_64")]
    fn emit_add_bias(bias: u16) -> [u8; 9] {
        // lea rax, [arg0 + arg1 + bias]; ret
        let sib = if cfg!(windows) { 0x11 } else { 0x37 }; // rcx + rdx or rdi + rsi
        let [lo, hi] = bias.to_le_bytes();
        [0x48, 0x8d, 0x84, sib, lo, hi, 0, 0, 0xc3]
    }

    /// Native `extern "C" fn(in_ptr, in_len, out_ptr, out_cap) -> isize`:
    /// copies `min(in_len, out_cap)` bytes adding +1 to each byte and returns bytes written
    /// (or `-1` if `in_len > out_cap`).
    #[cfg(target_arch = "aarch64")]
    fn emit_shift_bytes_plus_one() -> [u8; 56] {
        // x0 = in_ptr, x1 = in_len, x2 = out_ptr, x3 = out_cap
        let prog: [u32; 14] = [
            0xeb03_003f, // 0: cmp x1, x3
            0x5400_0168, // 1: b.hi +44 (inst 12: err)
            0xd280_0004, // 2: mov x4, #0
            0xeb01_009f, // 3: cmp x4, x1
            0x5400_00c2, // 4: b.hs +24 (inst 10: done)
            0x3864_6805, // 5: ldrb w5, [x0, x4]
            0x1100_04a5, // 6: add w5, w5, #1
            0x3824_6845, // 7: strb w5, [x2, x4]
            0x9100_0484, // 8: add x4, x4, #1
            0x17ff_fffa, // 9: b -24 (inst 3: loop)
            0xaa01_03e0, // 10: mov x0, x1
            0xd65f_03c0, // 11: ret
            0x9280_0000, // 12: movn x0, #0 (-1)
            0xd65f_03c0, // 13: ret
        ];
        prog.map(u32::to_le_bytes).as_flattened().try_into().expect("fourteen instructions")
    }

    #[cfg(all(target_arch = "x86_64", windows))]
    fn emit_shift_bytes_plus_one() -> [u8; 39] {
        // Win64 passes input, length, output and capacity in rcx, rdx, r8, r9.
        [
            0x4c, 0x39, 0xca, // cmp rdx, r9
            0x77, 0x1a, // ja err
            0x48, 0x31, 0xc0, // xor rax, rax
            0x48, 0x39, 0xd0, // loop: cmp rax, rdx
            0x73, 0x11, // jae done
            0x44, 0x0f, 0xb6, 0x14, 0x01, // movzx r10d, byte ptr [rcx + rax]
            0x41, 0xff, 0xc2, // inc r10d
            0x45, 0x88, 0x14, 0x00, // mov byte ptr [r8 + rax], r10b
            0x48, 0xff, 0xc0, // inc rax
            0xeb, 0xea, // jmp loop
            0xc3, // done: ret
            0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff, // err: mov rax, -1
            0xc3,
        ]
    }

    #[cfg(all(target_arch = "x86_64", unix))]
    fn emit_shift_bytes_plus_one() -> [u8; 39] {
        // rdi = in_ptr, rsi = in_len, rdx = out_ptr, rcx = out_cap
        [
            0x48, 0x39, 0xce, // cmp rsi, rcx
            0x77, 0x1a, // ja err (+26)
            0x48, 0x31, 0xc0, // xor rax, rax
            // loop:
            0x48, 0x39, 0xf0, // cmp rax, rsi
            0x73, 0x11, // jae done (+17)
            0x44, 0x0f, 0xb6, 0x04, 0x07, // movzx r8d, byte ptr [rdi + rax]
            0x41, 0xff, 0xc0, // inc r8d
            0x44, 0x88, 0x04, 0x02, // mov byte ptr [rdx + rax], r8b
            0x48, 0xff, 0xc0, // inc rax
            0xeb, 0xea, // jmp loop (-22)
            // done:
            0xc3, // ret (rax == rsi)
            // err:
            0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff, // mov rax, -1
            0xc3, // ret
        ]
    }

    /// Builds a valid, BLAKE3-verified `BZEX01` image containing multiple exported functions and
    /// one external symbol (`host_bias`) rebased into `relro`.
    fn build_test_bzex(funcs: &[(&str, &[u8])], outside_name: &str) -> GuardedVec<'static, u8> {
        let alloc = blaze_own::testing::heap().alloc();
        let page = crate::sys::page().expect("host page size");
        let geom = Geometry::for_page_size(page).expect("host geometry");
        let to_u32 = |v: usize| u32::try_from(v).expect("u32");

        let mut area_bytes = GuardedVec::new_in(alloc);
        let mut slot_ranges = GuardedVec::with_capacity_in(funcs.len(), alloc);
        for (_, code) in funcs {
            let off = area_bytes.as_slice().len().next_multiple_of(16);
            area_bytes.resize(off, 0);
            area_bytes.extend_from_slice(code);
            slot_ranges.push((off, code.len()));
        }
        let code_exec_len = area_bytes.as_slice().len().next_multiple_of(16);
        area_bytes.resize(code_exec_len, 0);
        // Append 8-byte relro word at `code_exec_len` to receive `Outside(0)` rebase.
        let relro_off = area_bytes.as_slice().len();
        area_bytes.extend_from_slice(&0u64.to_le_bytes());

        let entry_sym = CodeSymbol::of_name(funcs[0].0).0;
        let outside_sym = CodeSymbol::of_name(outside_name).0;
        let outside_bytes = outside_name.as_bytes();

        let mut buf = GuardedVec::with_capacity_in(1024, alloc);
        buf.resize(blaze_ids::extent::MANIFEST_HEADER_LEN, 0);
        buf.extend_from_slice(&0u32.to_le_bytes()); // flags
        buf.extend_from_slice(&entry_sym);
        buf.extend_from_slice(&geom.page_size.to_le_bytes());
        buf.extend_from_slice(&geom.area_start.to_le_bytes());
        buf.extend_from_slice(&NONE_U32.to_le_bytes()); // personality_slot
        buf.extend_from_slice(&NONE_U32.to_le_bytes()); // tls_ender_slot
        buf.extend_from_slice(&NONE_U32.to_le_bytes()); // tls_desc_static_index
        buf.extend_from_slice(&0u32.to_le_bytes()); // tls_desc_area_off
        buf.extend_from_slice(&to_u32(code_exec_len).to_le_bytes());
        buf.extend_from_slice(&to_u32(area_bytes.as_slice().len()).to_le_bytes());
        buf.extend_from_slice(&to_u32(area_bytes.as_slice().len()).to_le_bytes());
        buf.extend_from_slice(&0u32.to_le_bytes()); // data_bytes_len
        buf.extend_from_slice(&0u32.to_le_bytes()); // data_reserved_len
        buf.extend_from_slice(&to_u32(funcs.len()).to_le_bytes()); // slot_count
        buf.extend_from_slice(&0u32.to_le_bytes()); // static_count
        buf.extend_from_slice(&1u32.to_le_bytes()); // outside_count
        buf.extend_from_slice(&to_u32(outside_bytes.len()).to_le_bytes());
        buf.extend_from_slice(&0u32.to_le_bytes()); // tls_var_count
        buf.extend_from_slice(&1u32.to_le_bytes()); // fix_count
        buf.extend_from_slice(&0u32.to_le_bytes()); // unwind_count
        buf.extend_from_slice(&geom.words.to_le_bytes());
        buf.extend_from_slice(&geom.address_words.to_le_bytes());
        buf.extend_from_slice(&geom.outside.to_le_bytes());
        buf.extend_from_slice(&geom.statics.to_le_bytes());
        buf.extend_from_slice(&geom.stubs.to_le_bytes());
        buf.extend_from_slice(&geom.thunks.to_le_bytes());
        buf.extend_from_slice(&0u32.to_le_bytes()); // opt_slot_count
        buf.extend_from_slice(&0u32.to_le_bytes()); // reserved
        buf.extend_from_slice(&[0u8; 32]); // opt_digest
        buf.extend_from_slice(&[0u8; 8]); // reserved2
        assert_eq!(buf.as_slice().len(), crate::bzex::TABLE_START);
        buf.resize(crate::bzex::HEADER_LEN, 0);

        let pad8 = |out: &mut GuardedVec<'_, u8>| {
            let padded = out.as_slice().len().next_multiple_of(8);
            out.resize(padded, 0);
        };

        // 1. area_bytes
        buf.extend_from_slice(area_bytes.as_slice());
        pad8(&mut buf);
        // 2. data_bytes (empty)
        // 3. slots
        for (idx, ((name, code), &(code_off, code_len))) in
            funcs.iter().zip(slot_ranges.as_slice()).enumerate()
        {
            let sym = CodeSymbol::of_name(name).0;
            let rec_id = blaze_blake3::hash(code);
            buf.extend_from_slice(&sym);
            buf.extend_from_slice(&rec_id);
            buf.extend_from_slice(&to_u32(code_off).to_le_bytes());
            buf.extend_from_slice(&to_u32(code_len).to_le_bytes());
            if idx == 0 {
                buf.extend_from_slice(&to_u32(relro_off).to_le_bytes());
                buf.extend_from_slice(&8u32.to_le_bytes());
            } else {
                buf.extend_from_slice(&0u32.to_le_bytes());
                buf.extend_from_slice(&0u32.to_le_bytes());
            }
            buf.extend_from_slice(&0u32.to_le_bytes()); // flags
            buf.extend_from_slice(&0u32.to_le_bytes()); // pad
        }
        pad8(&mut buf);
        // 4. statics (empty)
        // 5. outside (1 row)
        buf.extend_from_slice(&outside_sym);
        buf.extend_from_slice(&0u32.to_le_bytes()); // name_off
        buf.extend_from_slice(&to_u32(outside_bytes.len()).to_le_bytes());
        buf.push(0); // strong
        buf.extend_from_slice(&[0u8; 3]);
        pad8(&mut buf);
        // 6. outside_text
        buf.extend_from_slice(outside_bytes);
        pad8(&mut buf);
        // 7. tls_vars (empty)
        // 8. fixes (1 row: relro word += Outside(0))
        buf.extend_from_slice(&to_u32(relro_off).to_le_bytes());
        buf.extend_from_slice(&0u32.to_le_bytes());
        buf.push(0); // Slab::Area
        buf.push(2); // FixKind::Outside
        buf.extend_from_slice(&[0u8; 2]);
        pad8(&mut buf);
        // 9. unwind_spans (empty)

        crate::bzex::seal_image(buf.as_mut_slice()).expect("seal test image");
        buf
    }

    #[test]
    fn image_cache_reuses_concurrent_publication_and_keeps_live_readers() {
        let cache = ImageCache(std::sync::Mutex::new(None));
        let bytes = build_test_bzex(&[("answer", &emit_ret_const(42))], "host_sym");
        let id = bzex::record_id(bytes.as_slice());
        let mut winner = None;
        let mismatch = || BzexError::DigestMismatch;
        let image = cache.get_or_prepare(id, || {
            // Simulate a second miss publishing while the first is preparing.
            winner = Some(cache.get_or_prepare(id, || CachedImage::new(bytes.as_slice(), id), mismatch)?);
            CachedImage::new(bytes.as_slice(), id)
        }, mismatch).expect("race");
        assert!(Arc::ptr_eq(&image, &winner.expect("winner")));
        let hit = cache.get_or_prepare(id, || Err(()), || ()).expect("no new read");
        assert!(Arc::ptr_eq(&image, &hit));
        let next = build_test_bzex(&[("answer", &emit_ret_const(43))], "host_sym");
        let next_id = bzex::record_id(next.as_slice());
        cache.get_or_prepare(next_id, || CachedImage::new(next.as_slice(), next_id), mismatch).expect("replace");
        assert_eq!(image.view().expect("cached sections").raw(), bytes.as_slice());
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn sealed_extents_survive_source_drop_and_keep_data_private() {
        let page = sys::page().expect("host page");
        let alloc = blaze_own::testing::heap().alloc();
        let mut body = GuardedVec::from_slice_in(&emit_ret_const(42), alloc);
        body.resize(2 * page, 0);
        let mut bytes = build_test_bzex(&[("answer", body.as_slice())], "host_sym");
        // Extend the relro word to two pages. Only the first needs rebasing.
        // Add initialized data aligned to the same page phase as the reservation.
        let old_end = bzex::HEADER_LEN + 2 * page + 8;
        let rows = GuardedVec::from_slice_in(&bytes.as_slice()[old_end..], alloc);
        bytes.truncate(old_end);
        bytes.resize(bzex::HEADER_LEN + 4 * page, 0);
        bytes.resize(bzex::HEADER_LEN + 5 * page, 0x31);
        bytes.extend_from_slice(rows.as_slice());
        for (off, len) in [(64, 4 * page), (68, 4 * page), (72, page), (76, page)] {
            let off = blaze_ids::extent::MANIFEST_HEADER_LEN + off;
            bytes.as_mut_slice()[off..off + 4].copy_from_slice(&u32::try_from(len).expect("test image length").to_le_bytes());
        }
        bzex::seal_image(bytes.as_mut_slice()).expect("seal larger test image");
        let id = bzex::record_id(bytes.as_slice());
        let sealed = bzex::SealedImage::new(bytes.as_slice(), id).expect("seal");
        for extent in sealed.extents() {
            assert!(extent.len >= page);
            assert_eq!(extent.file_offset % page, 0);
            assert_eq!(extent.target_offset % page, 0);
        }
        bytes.as_mut_slice()[bzex::HEADER_LEN] ^= 1;
        assert!(matches!(bzex::SealedImage::new(bytes.as_slice(), id), Err(BzexError::DigestMismatch)));
        drop(bytes);

        let resolver = SliceResolver::new(&[("host_sym", 0x1000)]);
        let mut opts = EmbedOpts::new(blaze_own::testing::heap().shared());
        opts.expected_digest = Some([0xff; 32]);
        assert!(matches!(
            EmbeddedRuntime::from_sealed_image(&sealed, &resolver, opts),
            Err(EmbedError::DigestMismatch { .. })
        ));
        opts.expected_digest = Some(id);
        let mut first = EmbeddedRuntime::from_sealed_image(&sealed, &resolver, opts).expect("first");
        let second = EmbeddedRuntime::from_sealed_image(&sealed, &resolver, opts).expect("second");
        drop(sealed);
        let data = first.resources.bzex_data.as_mut().expect("first data");
        data.fill(data.base(), &[0x42]).expect("private write");
        let other = second.resources.bzex_data.as_ref().expect("second data");
        // SAFETY: both runtimes still own live initialized pages with no guest executing.
        unsafe {
            assert_eq!(*core::ptr::with_exposed_provenance::<u8>(data.base()), 0x42);
            assert_eq!(*core::ptr::with_exposed_provenance::<u8>(other.base()), 0x31);
        }
        let foreign = first.lookup_symbol("answer").expect("first thunk");
        assert!(matches!(second.ensure_placed(foreign), Err(EmbedError::SlotUnplaced { .. })));
        assert_eq!(first.call_i64("answer", &[]).expect("mapped body"), 42);
        assert_eq!(second.call_i64("answer", &[]).expect("reused body"), 42);
    }

    struct MemStore<'a> {
        entries: BTreeMap<[u8; 32], &'a [u8]>,
    }

    impl RecordStore for MemStore<'_> {
        fn read_record(&self, id: RecordId, out: &mut blaze_own::cap::Vec<u8>) -> Result<bool, StoreReadError> using alloc: blaze_own::Alloc<'_> {
            match self.entries.get(&id.0) {
                Some(bytes) => {
                    out.extend_from_slice(bytes);
                    Ok(true)
                }
                None => Ok(false),
            }
        }
    }

    extern "C" fn test_host_bias() -> i64 {
        7
    }

    #[test]
    fn failed_data_reservation_stays_owned_until_teardown() {
        let page = sys::page().expect("page");
        let mut resources = RuntimeResources { driver: None, records: None, bzex_data: None };
        assert!(resources.reserve_bzex_data(page, page + 1).is_err());
        assert_eq!(resources.bzex_data.as_ref().expect("mapping retained").used(), 0);
        resources.teardown();
        assert!(resources.bzex_data.is_none());
    }

    #[test]
    fn compact_reservations_reject_page_overflow() {
        let mut opts = EmbedOpts::new(blaze_own::testing::heap().shared());
        opts.area_bytes = u64::MAX;
        assert!(matches!(EmbeddedRuntime::empty(opts), Err(EmbedError::Driver(_))));
        opts.area_bytes = u64::MAX - (wide(sys::page().expect("page")) - 1);
        assert!(matches!(EmbeddedRuntime::empty(opts), Err(EmbedError::Driver(_))));
        #[cfg(unix)]
        assert!(EmbedRecords::new(usize::MAX).ensure_loaded().is_err());
    }

    #[test]
    fn refused_reloads_preserve_slot_capacity() {
        let mut opts = EmbedOpts::new(blaze_own::testing::heap().shared());
        opts.slots = 2;
        opts.area_bytes = wide(sys::page().expect("page"));
        let mut rt = EmbeddedRuntime::empty(opts).expect("empty");
        let code = emit_ret_const(42);
        let id = RecordId(blaze_blake3::hash(&code));
        let a = ReloadItem::raw_code("a", id, &code, 16, Tier::Zero);
        let b = ReloadItem::raw_code("b", id, &code, 16, Tier::Zero);
        let c = ReloadItem::raw_code("c", id, &code, 16, Tier::Zero);
        assert!(matches!(
            rt.reload_records(&[a, a], ReloadMode::Independent),
            Err(EmbedError::InvalidCodePayload { .. })
        ));
        assert!(matches!(
            rt.reload_records(&[a, b, c], ReloadMode::Independent),
            Err(EmbedError::Driver(_))
        ));
        let alloc = blaze_own::testing::heap().alloc();
        let large = with alloc = alloc { GuardedVec::from_elem(0u8, usize::from_ne_bytes(opts.area_bytes.to_ne_bytes())) };
        let large_id = RecordId(blaze_blake3::hash(large.as_slice()));
        let too_big = ReloadItem::raw_code("large", large_id, large.as_slice(), 16, Tier::Zero);
        assert!(matches!(
            rt.reload_records(&[a, too_big], ReloadMode::Independent),
            Err(EmbedError::Edit(EditError::Failed(_)))
        ));
        assert_eq!(rt.symbol_count(), 0);
        assert!(rt.records_mut().raw_code.is_empty());
        #[cfg(unix)]
        {
            let record = Record {
                #[cfg(target_arch = "aarch64")]
                arch: Arch::Aarch64,
                #[cfg(target_arch = "x86_64")]
                arch: Arch::X86_64,
                name: "caller",
                what: What::Code,
                bytes: &code,
                size: wide(code.len()),
                align: 16,
                places: List::of(&[blaze_launch::record::Place::Function]),
                data: List::of(&[]),
                fixups: List::of(&[]),
                unwind: None,
            };
            let mut bytes = crate::guarded::guard(blaze_own::cap::Vec::new(), alloc);
            record.encode(&mut (&mut bytes.get_mut().0, alloc));
            let id = RecordId(blaze_blake3::hash(bytes.as_slice()));
            let caller = ReloadItem::launch_record("caller", id, bytes.as_slice(), &[1], Tier::Zero);
            rt.records_mut().data_bytes = usize::MAX;
            assert!(matches!(
                rt.reload_records(&[a, caller], ReloadMode::Independent),
                Err(EmbedError::RecordDecode { .. })
            ));
            assert!(rt.records_mut().raw_code.is_empty());
            rt.records_mut().data_bytes = opts.data_bytes;
            assert!(matches!(
                rt.reload_records(&[caller], ReloadMode::Independent),
                Err(EmbedError::Edit(EditError::Failed(drive::Error::Record { why, .. })))
                    if why.contains("names slot 1")
            ));
        }
        #[cfg(target_arch = "aarch64")]
        assert!(matches!(
            rt.reload_records(&[ReloadItem::raw_code("a", id, &code, 2, Tier::Zero)], ReloadMode::Independent),
            Err(EmbedError::InvalidCodePayload { .. })
        ));
        rt.reload_records(&[b], ReloadMode::Independent).expect("reuse first stub");
        rt.reload_records(&[c], ReloadMode::Independent).expect("reuse remaining stub");
        assert_eq!(rt.lookup_symbol("b").expect("b").slot(), Slot(0));
        assert_eq!(rt.lookup_symbol("c").expect("c").slot(), Slot(1));
    }

    #[test]
    fn bzex_load_call_i64_call_bytes_atomic_hotswap_and_clean_drop() {
        let host_bias_fn: extern "C" fn() -> i64 = test_host_bias;
        // SAFETY: host_bias_fn is a thin C function pointer.
        let host_entries = [("host_bias", unsafe { crate::fn_address(host_bias_fn) })];
        let resolver = SliceResolver::new(&host_entries);
        let bzex = build_test_bzex(
            &[
                ("add", &emit_add_bias(0)),
                ("shift_bytes", &emit_shift_bytes_plus_one()),
            ],
            "host_bias",
        );

        let mut opts = EmbedOpts::new(blaze_own::testing::heap().shared());
        opts.expected_digest = Some(bzex::record_id(bzex.as_slice()));

        let mut rt =
            EmbeddedRuntime::from_bundle_bytes(bzex.as_slice(), &resolver, opts).expect("load BZEX01");
        let bundle = rt.loaded_bundle().expect("bundle metadata");
        assert_eq!(bundle.slot_count, 2);
        assert_eq!(rt.symbol_count(), 2);

        // Direct in-process call_i64 & call_bytes against the loaded BZEX01 machine code.
        assert_eq!(rt.call_i64("add", &[19, 23]).expect("call add v1"), 42);
        let mut out = [0u8; 8];
        // SAFETY: emit_shift_bytes_plus_one checks capacity and retains no pointers.
        let n = unsafe { rt.call_bytes("shift_bytes", b"abc", &mut out) }.expect("call shift_bytes");
        assert_eq!(n, 3);
        assert_eq!(&out[..3], b"bcd");

        // Error path: guest returns -1 when output buffer is smaller than input.
        let mut tiny = [0u8; 2];
        assert!(matches!(
            // SAFETY: the same transform returns -1 before any overflowing write.
            unsafe { rt.call_bytes("shift_bytes", b"abcd", &mut tiny) },
            Err(EmbedError::GuestReturnedError { code: -1 })
        ));

        // Live atomic hot-swap V1 (BZEX01) -> V2 (+100 bias) via `Driver::edit`.
        let v2_code = emit_add_bias(100);
        let v2_id = RecordId(blaze_blake3::hash(&v2_code));
        let r1 = rt
            .reload_records(
                &[ReloadItem::raw_code("add", v2_id, &v2_code, 16, Tier::Optimized)],
                ReloadMode::AtomicTogether,
            )
            .expect("hot-swap add -> v2");
        assert_eq!(r1.slots_updated, 1);
        assert_eq!(r1.epoch, 1);
        assert_eq!(rt.call_i64("add", &[19, 23]).expect("call add v2"), 142);

        // Second hot-swap V2 -> V3 (+500 bias) retires V2 into an epoch batch.
        let v3_code = emit_add_bias(500);
        let v3_id = RecordId(blaze_blake3::hash(&v3_code));
        let r2 = rt
            .reload_records(
                &[ReloadItem::raw_code("add", v3_id, &v3_code, 16, Tier::Optimized)],
                ReloadMode::Independent,
            )
            .expect("hot-swap add -> v3");
        assert_eq!(r2.epoch, 2);
        assert_eq!(r2.unlinked, 1);
        assert_eq!(rt.call_i64("add", &[19, 23]).expect("call add v3"), 542);

        // No live mutator threads: epoch retirement collects and frees V2 immediately.
        let freed = rt.collect_retired().expect("collect retired");
        assert_eq!(freed, 1);
        assert_eq!(rt.waiting_batches(), 0);

        drop(rt);
    }

    #[test]
    fn from_store_loads_bzex_and_code_record_and_rejects_tampering() {
        use blaze_ids::extent::{ExtentEntry, ExtentManifestMode, ManifestHeader, ManifestRole, UnifiedExtentManifest};
        let bzex = build_test_bzex(&[("answer", &emit_ret_const(42))], "host_sym");
        let bzex_id = RecordId(bzex::record_id(bzex.as_slice()));
        let table = ExtentEntry { extent: bzex::image_extent(bzex.as_slice()), startup: true }.encode();
        let key = [9; 32];
        let header = UnifiedExtentManifest::encode(
            ExtentManifestMode::LocalStore, ManifestRole::BootImage, &key, &table,
        ).expect("local boot manifest");
        let local_id = RecordId(ManifestHeader::parse(&header).expect("header").root);
        let alloc = blaze_own::testing::heap().alloc();
        let mut local = GuardedVec::from_slice_in(&header, alloc);
        local.extend_from_slice(&key);
        local.extend_from_slice(&table);

        // Build a real encoded `blaze_launch::record::Record` (`CodeRecord`).
        #[cfg(target_arch = "aarch64")]
        let arch = Arch::Aarch64;
        #[cfg(target_arch = "x86_64")]
        let arch = Arch::X86_64;
        let code_bytes = emit_ret_const(77);
        // End the record exactly at the next 8-byte boundary on both architectures.
        #[cfg(target_arch = "x86_64")]
        let code_bytes = {
            let [a, b, c, d, e, f] = code_bytes;
            [a, b, c, d, e, f, 0x90, 0x90]
        };
        let rec = Record {
            arch,
            name: "store_fn",
            what: What::Code,
            bytes: &code_bytes,
            size: wide(code_bytes.len()),
            align: 16,
            places: List::of(&[]),
            data: List::of(&[]),
            fixups: List::of(&[]),
            unwind: None,
        };
        let mut encoded_rec = crate::guarded::guard(blaze_own::cap::Vec::new(), alloc);
        rec.encode(&mut (&mut encoded_rec.get_mut().0, alloc));
        let rec_id = RecordId(blaze_blake3::hash(encoded_rec.as_slice()));

        // Tampered BZEX01 stored under the untampered digest.
        let mut tampered_bzex = bzex.clone();
        tampered_bzex.as_mut_slice()[bzex::HEADER_LEN] ^= 0xff;
        let tampered_id = RecordId([0xee; 32]);

        let mut entries = BTreeMap::new();
        entries.insert(bzex_id.0, bzex.as_slice());
        entries.insert(local_id.0, local.as_slice());
        entries.insert(rec_id.0, encoded_rec.as_slice());
        entries.insert(tampered_id.0, tampered_bzex.as_slice());
        let store = MemStore { entries };

        let resolver = SliceResolver::new(&[("host_sym", 0x1000)]);
        let opts = EmbedOpts::new(blaze_own::testing::heap().shared());

        // 1. Load BZEX01 from store & invoke.
        let rt_bzex = EmbeddedRuntime::from_store(&store, bzex_id, &resolver, opts)
            .expect("from_store BZEX01");
        assert_eq!(rt_bzex.call_i64("answer", &[]).expect("call answer"), 42);
        drop(rt_bzex);
        let local = EmbeddedRuntime::from_store(&store, local_id, &resolver, opts).expect("local manifest");
        assert_eq!(local.call_i64("answer", &[]).expect("local call"), 42);
        drop(local);

        // Reusing an authenticated id must still check fresh input on the bytes API.
        let mut pinned = opts;
        pinned.expected_digest = Some(bzex_id.0);
        assert!(matches!(
            EmbeddedRuntime::from_bundle_bytes(store.entries[&tampered_id.0], &resolver, pinned),
            Err(EmbedError::DigestMismatch { .. })
        ));

        // 2. Load raw `CodeRecord` from store & invoke.
        #[cfg(unix)]
        {
            let mut rt_rec = EmbeddedRuntime::from_store(&store, rec_id, &NoExternalResolver, opts)
                .expect("from_store CodeRecord");
            assert_eq!(rt_rec.call_i64("store_fn", &[]).expect("call store_fn"), 77);
            let raw = emit_ret_const(88);
            let raw_id = RecordId(blaze_blake3::hash(&raw));
            let item = ReloadItem::raw_code("adjacent", raw_id, &raw, 8, Tier::Zero);
            rt_rec.reload_records(&[item], ReloadMode::Independent).expect("adjacent raw body");
            let start = rt_rec.shared.target(Slot(0)).expect("record body");
            assert_eq!(rt_rec.shared.target(Slot(1)), Some(start + code_bytes.len()));
            assert_eq!(rt_rec.call_i64("adjacent", &[]).expect("call adjacent"), 88);
            drop(rt_rec);
        }

        // 3. Tampered digest is refused BEFORE mapping.
        let err = EmbeddedRuntime::from_store(&store, tampered_id, &resolver, opts)
            .err()
            .expect("tampered must fail");
        assert!(matches!(err, EmbedError::DigestMismatch { .. }), "unexpected err: {err}");

        // 4. Missing record returns `RecordNotFound`.
        let missing = EmbeddedRuntime::from_store(&store, RecordId([0xaa; 32]), &resolver, opts)
            .err()
            .expect("missing must fail");
        assert!(matches!(missing, EmbedError::RecordNotFound { .. }));
    }

    #[cfg(unix)]
    struct GateWorker {
        stop: Arc<AtomicBool>,
        worker: Option<std::thread::JoinHandle<Result<(), String>>>,
    }

    #[cfg(unix)]
    impl Drop for GateWorker {
        fn drop(&mut self) {
            // Join even if a reload or assertion panics. This guard is declared
            // after the runtime, so its thunks stay mapped until the last call.
            self.stop.store(true, Ordering::Release);
            if let Some(worker) = self.worker.take() {
                let result = worker.join();
                if !std::thread::panicking() {
                    result.expect("gate worker panicked").expect("atomic gate consistency");
                }
            }
        }
    }

    #[cfg(unix)]
    fn gate_worker_main(
        birth: Birth,
        fa: extern "C" fn() -> i64,
        fb: extern "C" fn() -> i64,
        stop: Arc<AtomicBool>,
        rounds: Arc<AtomicU64>,
    ) -> Result<(), String> {
        let mutator = birth.begin();
        let mut min_version = 1u8;
        let mut outcome: Result<(), String> = Ok(());
        while !stop.load(Ordering::Acquire) {
            let (a, b) = (fa(), fb());
            // A gate commit between calling `fa()` and `fb()` may advance `b` to a newer version
            // (`va <= vb`), NEVER `va > vb` (new `a`, old `b`), and `min_version` never decreases.
            let va = match a {
                1 => 1u8,
                10 => 2u8,
                100 => 3u8,
                _ => {
                    outcome = Err(format!("unexpected fn_a return {a}"));
                    break;
                }
            };
            let vb = match b {
                2 => 1u8,
                20 => 2u8,
                200 => 3u8,
                _ => {
                    outcome = Err(format!("unexpected fn_b return {b}"));
                    break;
                }
            };
            if va < min_version || vb < va {
                outcome = Err(format!(
                    "observed torn or regressed atomic swap pair ({a}, {b}) (min_version={min_version})"
                ));
                break;
            }
            min_version = vb;
            rounds.fetch_add(1, Ordering::Relaxed);
            mutator.safepoint();
        }
        drop(mutator);
        outcome
    }

    #[cfg(unix)]
    #[test]
    fn concurrent_atomic_hotswap_uses_gate_and_epoch_retirement() {
        let bzex = build_test_bzex(
            &[("fn_a", &emit_ret_const(1)), ("fn_b", &emit_ret_const(2))],
            "unused_sym",
        );
        let resolver = SliceResolver::new(&[("unused_sym", 0x1000)]);
        let opts = EmbedOpts::new(blaze_own::testing::heap().shared());
        let mut rt = EmbeddedRuntime::from_bundle_bytes(bzex.as_slice(), &resolver, opts).expect("load");

        let h_a = rt.lookup_symbol("fn_a").expect("fn_a");
        let h_b = rt.lookup_symbol("fn_b").expect("fn_b");
        let stop = Arc::new(AtomicBool::new(false));
        let rounds = Arc::new(AtomicU64::new(0));
        let birth = rt.register_thread();
        let worker_stop = Arc::clone(&stop);
        let worker_rounds = Arc::clone(&rounds);
        // SAFETY: both slots and every replacement use emit_ret_const's
        // zero-argument ABI. GateWorker joins before the runtime is dropped.
        let (fa, fb) = unsafe {
            (rt.call_raw(h_a).expect("fn_a thunk"), rt.call_raw(h_b).expect("fn_b thunk"))
        };
        let worker = GateWorker {
            stop,
            worker: Some(std::thread::spawn(move || {
                gate_worker_main(birth, fa, fb, worker_stop, worker_rounds)
            })),
        };

        let deadline = Instant::now() + Duration::from_secs(10);
        while rounds.load(Ordering::Relaxed) == 0 {
            assert!(Instant::now() < deadline, "worker did not start");
            let _ = blaze_sys::posix::proc::sched_yield();
        }

        let a_v2 = emit_ret_const(10);
        let b_v2 = emit_ret_const(20);
        let rep = rt
            .reload_records(
                &[
                    ReloadItem::raw_code(
                        "fn_a",
                        RecordId(blaze_blake3::hash(&a_v2)),
                        &a_v2,
                        16,
                        Tier::Optimized,
                    ),
                    ReloadItem::raw_code(
                        "fn_b",
                        RecordId(blaze_blake3::hash(&b_v2)),
                        &b_v2,
                        16,
                        Tier::Optimized,
                    ),
                ],
                ReloadMode::AtomicTogether,
            )
            .expect("atomic swap");
        assert_eq!(rep.slots_updated, 2);
        assert_eq!((rt.call_i64("fn_a", &[]).unwrap(), rt.call_i64("fn_b", &[]).unwrap()), (10, 20));

        // Second swap retires V2's bodies + gate into an epoch batch held until the worker ends.
        let a_v3 = emit_ret_const(100);
        let b_v3 = emit_ret_const(200);
        let rep2 = rt
            .reload_records(
                &[
                    ReloadItem::raw_code(
                        "fn_a",
                        RecordId(blaze_blake3::hash(&a_v3)),
                        &a_v3,
                        16,
                        Tier::Optimized,
                    ),
                    ReloadItem::raw_code(
                        "fn_b",
                        RecordId(blaze_blake3::hash(&b_v3)),
                        &b_v3,
                        16,
                        Tier::Optimized,
                    ),
                ],
                ReloadMode::AtomicTogether,
            )
            .expect("atomic swap v3");
        assert!(rep2.unlinked >= 2);

        drop(worker);

        // Once the worker thread dropped its Mutator and ended, every retired batch settles cleanly.
        let mut settled = 0;
        let deadline = Instant::now() + Duration::from_secs(10);
        while rt.waiting_batches() > 0 {
            settled += rt.collect_retired().expect("collect");
            assert!(Instant::now() < deadline, "batches failed to settle");
            let _ = blaze_sys::posix::proc::sched_yield();
        }
        assert!(settled >= 1);
        assert_eq!((rt.call_i64("fn_a", &[]).unwrap(), rt.call_i64("fn_b", &[]).unwrap()), (100, 200));
        drop(rt);
    }

    #[cfg(unix)]
    fn count_open_fds() -> usize {
        let mut count = 0usize;
        for fd in 0..512 {
            if blaze_sys::posix::proc::stat_fd(blaze_sys::Fd::new(fd)).is_ok() {
                count += 1;
            }
        }
        count
    }

    #[test]
    fn repeated_create_hotswap_and_drop_leaks_zero_fds() {
        let bzex = build_test_bzex(&[("ping", &emit_ret_const(11))], "noop");
        let resolver = SliceResolver::new(&[("noop", 0x1000)]);
        let v2 = emit_ret_const(22);
        let v2_id = RecordId(blaze_blake3::hash(&v2));
        let opts = EmbedOpts::new(blaze_own::testing::heap().shared());

        #[cfg(unix)]
        let before_fds = count_open_fds();

        for _ in 0..8 {
            let mut rt = EmbeddedRuntime::from_bundle_bytes(bzex.as_slice(), &resolver, opts).expect("load");
            assert_eq!(rt.call_i64("ping", &[]).expect("v1"), 11);
            rt.reload_records(
                &[ReloadItem::raw_code("ping", v2_id, &v2, 16, Tier::Zero)],
                ReloadMode::Independent,
            )
            .expect("swap");
            assert_eq!(rt.call_i64("ping", &[]).expect("v2"), 22);
            drop(rt);
        }

        #[cfg(unix)]
        {
            let after_fds = count_open_fds();
            assert_eq!(before_fds, after_fds, "EmbeddedRuntime::drop leaked open file descriptors");
        }
    }
}
