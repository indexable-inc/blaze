//! Clean, typed, embeddable in-process JIT runtime facade (`EmbeddedRuntime`) over
//! `blaze-launch` + [`Driver`] + [`crate::bzbi`].
//!
//! Embedders (game engines, plugin hosts, servers, and `blaze-cli`) load verified `BZBI01` /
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
//! - **Clean `Drop`:** settles pending epochs, deregisters unwind frames, unmaps both RX/RW
//!   dual-mapped code views and writable data slabs, closes backing descriptors (`memfd`/section),
//!   and reclaims the stub context `Arc` with zero leaked mappings or FDs.

use core::fmt;
use core::sync::atomic::Ordering;
use std::collections::BTreeMap;
use std::sync::Arc;

use blaze_code::record::Symbol as CodeSymbol;
use blaze_launch::bundle_archive::{BundleArchiveError, BundleArchiveView};
use blaze_launch::wire::{self, List, RecordId};
use blaze_launch::{CodeId, Slot, Tier, Txn};
use blaze_own::SharedAlloc;

use crate::bzbi::{
    self, BzbiError, BzbiView, FixKind, Geometry, Header, NONE_U32, REACH_BYTES, HOT_BYTES, Slab,
};
use crate::drive::{self, Config, Driver, DriverLayout, EditError, Place, Records};
#[cfg(unix)]
use crate::records::Loaded;
use crate::sys::{self, Data, SysError};
use crate::table::{Birth, Shared};

/// Default number of function slots reserved for compact (`from_store` / `CodeRecord`) runtimes.
pub const DEFAULT_EMBED_SLOTS: u32 = 256;
/// Default code area reservation (16 MiB, demand-paged) for compact (`from_store`) runtimes.
pub const DEFAULT_EMBED_AREA_BYTES: u64 = 16 << 20;
/// Default writable data slab reservation (16 MiB, demand-paged) for compact runtimes.
pub const DEFAULT_EMBED_DATA_BYTES: usize = 16 << 20;

/// Maximum positional `i64` arguments accepted by [`EmbeddedRuntime::call_i64`].
pub const MAX_CALL_I64_ARGS: usize = 6;

/// How [`EmbeddedRuntime::from_store`] authenticates a `BZBI01` root record against `root_id`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RootDigestMode {
    /// Authenticate `BZBI01` roots using Blaze's canonical keyed CAS domain
    /// ([`bzbi::record_id`]), and `BZBA01` / `CodeRecord` roots using raw BLAKE3.
    Canonical,
    /// Authenticate all root blobs using raw `blaze_blake3::hash(bytes) == root_id.0`.
    RawBlake3,
}

/// Explicit configuration and capabilities for constructing an [`EmbeddedRuntime`]
/// (Rule 75: zero ambient allocator or hidden defaults).
#[derive(Clone, Copy, Debug)]
pub struct EmbedOpts {
    /// Allocator for the runtime's shared thread event queue (`table::Shared`).
    pub alloc: SharedAlloc<'static>,
    /// Maximum function slots for compact (`CodeRecord`) runtimes (ignored for `BZBI01`, which
    /// uses the image's exact [`Geometry`]).
    pub slots: u32,
    /// Virtual code area size in bytes for compact runtimes (rounded up to OS page size).
    pub area_bytes: u64,
    /// Virtual writable data slab size in bytes for compact runtimes.
    pub data_bytes: usize,
    /// Optional expected keyed CAS digest (`bzbi::record_id(bytes)`) verified on
    /// [`EmbeddedRuntime::from_bundle_bytes`].
    pub expected_digest: Option<[u8; 32]>,
    /// Digest rule used by [`EmbeddedRuntime::from_store`] for `BZBI01` roots.
    pub root_digest: RootDigestMode,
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
            root_digest: RootDigestMode::Canonical,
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
    fn read_record(&self, id: RecordId, out: &mut Vec<u8>) -> Result<bool, StoreReadError>;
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

/// Verified metadata snapshot of a `BZBI01` bundle loaded inside [`EmbeddedRuntime`].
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
    Bzbi(BzbiError),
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
            EmbedError::Bzbi(why) => write!(f, "embedded runtime BZBI01 error: {why}"),
            EmbedError::BundleArchive(why) => write!(f, "embedded runtime BZBA01 error: {why}"),
            EmbedError::Driver(why) => write!(f, "embedded runtime driver error: {why}"),
            EmbedError::Edit(why) => write!(f, "embedded runtime hot-swap error: {why}"),
            EmbedError::Sys(why) => write!(f, "embedded runtime OS mapping error: {why}"),
            EmbedError::Store(why) => write!(f, "embedded runtime store read error: {why}"),
            EmbedError::RecordNotFound { id } => {
                write!(f, "embedded runtime record {} not found in store", blaze_hex::Hex(&id.0[..8]))
            }
            EmbedError::DigestMismatch { what, expected, got } => write!(
                f,
                "embedded runtime {what} BLAKE3 digest mismatch (expected {}, got {})",
                blaze_hex::Hex(&expected[..8]),
                blaze_hex::Hex(&got[..8]),
            ),
            EmbedError::PageSizeMismatch { image, host } => write!(
                f,
                "embedded runtime BZBI01 page size {image} disagrees with host page size {host}",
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
/// `blaze_launch::record::Record` placement via [`Loaded`].
struct EmbedRecords {
    raw_code: BTreeMap<[u8; 32], Vec<u8>>,
    #[cfg(unix)]
    loaded: Option<Loaded>,
    data_bytes: usize,
}

impl EmbedRecords {
    fn new(data_bytes: usize) -> Self {
        Self {
            raw_code: BTreeMap::new(),
            #[cfg(unix)]
            loaded: None,
            data_bytes,
        }
    }

    #[cfg(unix)]
    fn ensure_loaded(&mut self) -> Result<&mut Loaded, String> {
        if self.loaded.is_none() {
            let page = sys::page().map_err(|e| e.to_string())?;
            let len = self.data_bytes.max(page).next_multiple_of(page);
            self.loaded = Some(Loaded::new_with_data_bytes(len)?);
        }
        Ok(self.loaded.as_mut().expect("loaded initialized above"))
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
        self.raw_code.insert(id.0, bytes.to_vec());
        Ok(())
    }

    #[cfg(unix)]
    fn insert_extern(&mut self, name: &str, addr: Option<u64>) -> Result<(), EmbedError> {
        let loaded = self.ensure_loaded().map_err(|why| EmbedError::RecordDecode { why })?;
        loaded.insert_extern(name, addr);
        Ok(())
    }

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
            self.ensure_loaded()?.code(bind, place, into)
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
            if loaded.named(at).is_some() {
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
    bzbi_data: Option<Data>,
}

impl RuntimeResources {
    fn teardown(&mut self) {
        if let (Some(driver), Some(records)) = (self.driver.as_mut(), self.records.as_mut()) {
            // Drain any pending thread events and retire/forget every finished epoch before unmap.
            let _ = driver.settle(records);
        }
        if let Some(driver) = self.driver.take() {
            // SAFETY: `EmbeddedRuntime::drop` holds `&mut self`, no public method hands out
            // unbounded borrowed slices, and embedders must join any `register_thread` callers
            // before dropping the runtime.
            unsafe { driver.release() };
        }
        if let Some(records) = self.records.take() {
            // SAFETY: `driver` is already unmapped above; zero threads can execute or unwind.
            unsafe { records.release() };
        }
        if let Some(data) = self.bzbi_data.take() {
            // SAFETY: `driver` is already unmapped above; zero threads can reference `bzbi_data`.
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
    placed_slots: Vec<bool>,
    entry_slot: Option<Slot>,
    bzbi_header: Option<Header>,
    next_txn: u64,
}

impl EmbeddedRuntime {
    /// Creates an empty compact embedded runtime ready to receive [`ReloadItem`]s via
    /// [`EmbeddedRuntime::reload_records`].
    pub fn empty(opts: EmbedOpts) -> Result<Self, EmbedError> {
        let page = sys::page().map_err(EmbedError::Sys)? as u64;
        let slots = opts.slots.max(1);
        let area = opts.area_bytes.max(page).next_multiple_of(page);
        let driver = Driver::new_in(Config { slots, area }, opts.alloc).map_err(EmbedError::Driver)?;
        let shared = driver.shared();
        let records = EmbedRecords::new(opts.data_bytes);
        Ok(Self {
            resources: RuntimeResources {
                driver: Some(driver),
                records: Some(records),
                bzbi_data: None,
            },
            shared,
            by_symbol: BTreeMap::new(),
            by_name: BTreeMap::new(),
            placed_slots: Vec::new(),
            entry_slot: None,
            bzbi_header: None,
            next_txn: 1,
        })
    }

    /// Loads a `BZBI01` boot image (or `BZBA01` self-contained bundle archive) directly in-process:
    ///
    /// 1. Verifies the full BLAKE3 content digest and structural invariants once ([`BzbiView::verify`]).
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

        if let Some(expected) = opts.expected_digest {
            let got = bzbi::record_id(boot_bytes);
            if got != expected {
                return Err(EmbedError::DigestMismatch {
                    what: "BZBI01 record",
                    expected,
                    got,
                });
            }
        }

        let view = BzbiView::verify(boot_bytes).map_err(EmbedError::Bzbi)?;
        if (view.header.flags & bzbi::FLAG_HAS_TLS) != 0 {
            return Err(EmbedError::UnsupportedFeature {
                what: "BZBI01 thread-locals require full RunMode",
            });
        }

        let page = sys::page().map_err(EmbedError::Sys)?;
        let img_page = usize::try_from(view.header.geometry.page_size)
            .map_err(|_| EmbedError::Bzbi(BzbiError::Overflow { what: "page_size" }))?;
        if img_page != page {
            return Err(EmbedError::PageSizeMismatch { image: img_page, host: page });
        }

        let geom: Geometry = view.header.geometry;
        let area_start = usize::try_from(geom.area_start)
            .map_err(|_| EmbedError::Bzbi(BzbiError::Overflow { what: "area_start" }))?;
        let area_reserved = usize::try_from(view.header.area_reserved_len)
            .map_err(|_| EmbedError::Bzbi(BzbiError::Overflow { what: "area_reserved_len" }))?;
        let dynamic_area = area_start
            .checked_add(area_reserved)
            .and_then(|end| end.checked_next_multiple_of(page))
            .ok_or(EmbedError::Bzbi(BzbiError::Overflow { what: "dynamic_area" }))?;
        let hot_limit = REACH_BYTES - HOT_BYTES;
        if dynamic_area >= hot_limit {
            return Err(EmbedError::Bzbi(BzbiError::BadSection {
                what: "BZBI01 area leaves no room for dynamic hot-swap area",
            }));
        }
        let dynamic_area_len = ((hot_limit - dynamic_area) & !(page - 1)) as u64;
        if dynamic_area_len == 0 {
            return Err(EmbedError::Bzbi(BzbiError::BadSection {
                what: "dynamic hot-swap area rounded to zero pages",
            }));
        }

        let layout = DriverLayout {
            slots: bzbi::MOST_SLOTS as u32,
            stubs: usize::try_from(geom.stubs)
                .map_err(|_| EmbedError::Bzbi(BzbiError::Overflow { what: "stubs" }))?,
            thunks: usize::try_from(geom.thunks)
                .map_err(|_| EmbedError::Bzbi(BzbiError::Overflow { what: "thunks" }))?,
            area: dynamic_area,
            area_len: dynamic_area_len,
        };
        let driver = Driver::new_with_layout(layout, opts.alloc).map_err(EmbedError::Driver)?;
        let shared = driver.shared();

        // Guard ownership immediately so any subsequent error unmaps everything cleanly.
        let mut resources = RuntimeResources {
            driver: Some(driver),
            records: Some(EmbedRecords::new(opts.data_bytes)),
            bzbi_data: None,
        };

        // Map and populate writable BZBI01 data slab if needed.
        let data_reserved = usize::try_from(view.header.data_reserved_len)
            .map_err(|_| EmbedError::Bzbi(BzbiError::Overflow { what: "data_reserved_len" }))?;
        let data_base: u64 = if data_reserved > 0 {
            let map_len = data_reserved.next_multiple_of(page);
            let mut data = Data::map(map_len).map_err(EmbedError::Sys)?;
            let addr = data.reserve(data_reserved, 1).map_err(EmbedError::Sys)?;
            if !view.data_bytes().is_empty() {
                data.fill(addr, view.data_bytes()).map_err(EmbedError::Sys)?;
            }
            let base = data.base() as u64;
            resources.bzbi_data = Some(data);
            base
        } else {
            0
        };

        let driver = resources.driver.as_mut().expect("driver live");
        let code_base = driver.code_base() as u64;

        // 1. Copy the pre-placed BZBI01 area slab (executable code + RO statics + relro + .eh_frame).
        if !view.area_bytes().is_empty() {
            driver
                .code_mut()
                .copy_raw(area_start, view.area_bytes())
                .map_err(EmbedError::Sys)?;
        }

        // 2. Resolve deduplicated external symbols explicitly via `resolver`.
        let outside_count = view.outside_count();
        let mut outside_addrs = Vec::with_capacity(outside_count);
        for i in 0..outside_count {
            let entry = view.outside_entry(i).map_err(EmbedError::Bzbi)?;
            let name = view
                .outside_name(entry)
                .ok_or(EmbedError::Bzbi(BzbiError::BadSection { what: "invalid outside name" }))?;
            let addr = match resolver.resolve(name) {
                Some(addr) => addr,
                None if entry.weak => 0,
                None => return Err(EmbedError::UnresolvedExternal { name: name.to_owned() }),
            };
            let word_off = usize::try_from(geom.outside_word_off(i as u32))
                .map_err(|_| EmbedError::Bzbi(BzbiError::Overflow { what: "outside_word_off" }))?;
            driver.code_mut().store(word_off, addr).map_err(EmbedError::Sys)?;
            outside_addrs.push(addr);
        }

        // 3. Apply all rebase fixes in one linear pass.
        for i in 0..view.fix_count() {
            let fix = view.fix_entry(i).map_err(EmbedError::Bzbi)?;
            let delta = match fix.kind {
                FixKind::CodeBase => code_base,
                FixKind::DataBase => data_base,
                FixKind::Outside => {
                    let idx = usize::try_from(fix.index)
                        .map_err(|_| EmbedError::Bzbi(BzbiError::Overflow { what: "fix index" }))?;
                    *outside_addrs.get(idx).ok_or(EmbedError::Bzbi(BzbiError::BadSection {
                        what: "outside fix index out of range",
                    }))?
                }
            };
            let off = usize::try_from(fix.offset)
                .map_err(|_| EmbedError::Bzbi(BzbiError::Overflow { what: "fix offset" }))?;
            match fix.slab {
                Slab::Area => {
                    driver
                        .code_mut()
                        .add_u64_raw(area_start + off, delta)
                        .map_err(EmbedError::Sys)?;
                }
                Slab::Data => {
                    let data = resources.bzbi_data.as_mut().ok_or(EmbedError::Bzbi(
                        BzbiError::BadSection { what: "data fix with empty data slab" },
                    ))?;
                    data.add_u64_le(off, delta).map_err(EmbedError::Sys)?;
                }
            }
        }

        // 4. Populate static pointer words.
        for i in 0..view.static_count() {
            let st = view.static_entry(i).map_err(EmbedError::Bzbi)?;
            let addr = match st.room {
                Slab::Area => code_base + area_start as u64 + u64::from(st.off),
                Slab::Data => data_base + u64::from(st.off),
            };
            let word_off = usize::try_from(geom.static_word_off(i as u32))
                .map_err(|_| EmbedError::Bzbi(BzbiError::Overflow { what: "static_word_off" }))?;
            driver.code_mut().store(word_off, addr).map_err(EmbedError::Sys)?;
        }

        // 5. Declare all slots via Driver (writes stubs & thunks at `geom.stubs` / `geom.thunks`).
        let slot_count = view.slot_count();
        let slot_count_u32 = u32::try_from(slot_count)
            .map_err(|_| EmbedError::Bzbi(BzbiError::Overflow { what: "slot_count" }))?;
        driver.declare(slot_count_u32).map_err(EmbedError::Driver)?;

        let mut by_symbol = BTreeMap::new();
        let mut placed_slots = Vec::with_capacity(slot_count);
        for i in 0..slot_count {
            let slot = Slot(i as u32);
            let entry = view.slot(i);
            let thunk_addr = driver.thunk(slot).ok_or(EmbedError::SlotUnplaced { slot })? as u64;
            let addr_word_off = usize::try_from(geom.address_word_off(i as u32))
                .map_err(|_| EmbedError::Bzbi(BzbiError::Overflow { what: "address_word_off" }))?;
            driver.code_mut().store(addr_word_off, thunk_addr).map_err(EmbedError::Sys)?;

            if entry.code_off != NONE_U32 {
                let code_off = usize::try_from(entry.code_off)
                    .map_err(|_| EmbedError::Bzbi(BzbiError::Overflow { what: "code_off" }))?;
                let body_addr = driver.code_base() + area_start + code_off;
                let slot_word_off = usize::try_from(geom.slot_word_off(i as u32))
                    .map_err(|_| EmbedError::Bzbi(BzbiError::Overflow { what: "slot_word_off" }))?;
                driver.code_mut().store(slot_word_off, body_addr as u64).map_err(EmbedError::Sys)?;
                driver.set_initial_target(slot, body_addr);
                placed_slots.push(true);
            } else {
                placed_slots.push(false);
            }
            by_symbol.insert(entry.symbol, slot);
        }

        // 6. Single coalesced icache flush + core settle for the BZBI01 executable code prefix.
        let code_exec_len = usize::try_from(view.header.code_exec_len)
            .map_err(|_| EmbedError::Bzbi(BzbiError::Overflow { what: "code_exec_len" }))?;
        if code_exec_len > 0 {
            let mut batch = driver.code_mut().begin_patch_batch();
            batch.record_exec_range(area_start, code_exec_len).map_err(EmbedError::Sys)?;
            let _ = batch.finish().map_err(EmbedError::Sys)?;
        }

        Ok(Self {
            resources,
            shared,
            by_symbol,
            by_name: BTreeMap::new(),
            placed_slots,
            entry_slot: Some(Slot(0)),
            bzbi_header: Some(view.header),
            next_txn: 1,
        })
    }

    /// Loads an executable root (`BZBI01` boot image, `BZBA01` bundle archive, or a single
    /// `blaze_launch::record::Record` `CodeRecord`) from a content-addressed [`RecordStore`].
    ///
    /// Verifies the root blob's BLAKE3 digest against `root_id` once before decoding or mapping.
    pub fn from_store<S: RecordStore, R: OutsideResolver>(
        store: &S,
        root_id: RecordId,
        resolver: &R,
        mut opts: EmbedOpts,
    ) -> Result<Self, EmbedError> {
        let mut bytes = Vec::new();
        let found = store.read_record(root_id, &mut bytes).map_err(EmbedError::Store)?;
        if !found {
            return Err(EmbedError::RecordNotFound { id: root_id });
        }

        if bytes.starts_with(&bzbi::MAGIC) {
            let got = match opts.root_digest {
                RootDigestMode::Canonical => bzbi::record_id(&bytes),
                RootDigestMode::RawBlake3 => blaze_blake3::hash(&bytes),
            };
            if got != root_id.0 {
                return Err(EmbedError::DigestMismatch {
                    what: "store BZBI01 root",
                    expected: root_id.0,
                    got,
                });
            }
            // Already authenticated against `root_id` above; clear duplicate check.
            opts.expected_digest = None;
            return Self::from_bundle_bytes(&bytes, resolver, opts);
        }

        if bytes.starts_with(&blaze_launch::bundle_archive::MAGIC) {
            let got = blaze_blake3::hash(&bytes);
            if got != root_id.0 {
                return Err(EmbedError::DigestMismatch {
                    what: "store BZBA01 root",
                    expected: root_id.0,
                    got,
                });
            }
            return Self::from_bundle_bytes(&bytes, resolver, opts);
        }

        // Single content-addressed `blaze_launch::record::Record` (`CodeRecord`).
        let got = blaze_blake3::hash(&bytes);
        if got != root_id.0 {
            return Err(EmbedError::DigestMismatch {
                what: "store CodeRecord root",
                expected: root_id.0,
                got,
            });
        }
        let decoded = blaze_launch::record::Record::decode(&bytes)
            .map_err(|why| EmbedError::RecordDecode { why: why.to_string() })?;
        let name = decoded.name.to_owned();
        let mut rt = Self::empty(opts)?;

        // Pre-seed all external symbols referenced by this record via the explicit `resolver`.
        #[cfg(unix)]
        for place in decoded.places.iter() {
            match place {
                blaze_launch::record::Place::Extern(sym) => {
                    let Some(addr) = resolver.resolve(sym) else {
                        return Err(EmbedError::UnresolvedExternal { name: sym.to_owned() });
                    };
                    rt.records_mut().insert_extern(sym, Some(addr))?;
                }
                blaze_launch::record::Place::Weak(sym) => {
                    rt.records_mut().insert_extern(sym, resolver.resolve(sym))?;
                }
                blaze_launch::record::Place::Function | blaze_launch::record::Place::Static => {}
            }
        }

        let item = ReloadItem::launch_record(&name, root_id, &bytes, &[], Tier::Zero);
        let _ = rt.reload_records(&[item], ReloadMode::Independent)?;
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

    /// Returns the verified [`LoadedBundle`] metadata if this runtime was loaded from a `BZBI01`
    /// bundle.
    pub fn loaded_bundle(&self) -> Option<LoadedBundle> {
        let header = self.bzbi_header?;
        let entry = self.entry()?;
        Some(LoadedBundle { header, entry, slot_count: self.placed_slots.len() })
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
        self.call_i64_handle(handle, args)
    }

    /// Directly invokes the slot named by `handle` as `extern "C" fn(...) -> i64` with 0..=6 args.
    pub fn call_i64_handle(&self, handle: SymbolHandle, args: &[i64]) -> Result<i64, EmbedError> {
        self.ensure_placed(handle.slot)?;
        if args.len() > MAX_CALL_I64_ARGS {
            return Err(EmbedError::TooManyArgs { count: args.len(), max: MAX_CALL_I64_ARGS });
        }
        let thunk = handle.thunk_addr;
        // SAFETY: `handle.thunk_addr` points to a flushed entry thunk in `self`'s live RX code
        // view whose slot word was verified placed (non-stub); the C ABI passes up to 6 `i64`
        // arguments in GPRs and returns `i64` in x0/rax.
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
                _ => unreachable!("args.len() <= MAX_CALL_I64_ARGS checked above"),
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
    pub fn call_bytes(
        &self,
        sym: &str,
        input: &[u8],
        out: &mut [u8],
    ) -> Result<usize, EmbedError> {
        let handle = self
            .lookup_symbol(sym)
            .ok_or_else(|| EmbedError::SymbolNotFound { name: sym.to_owned() })?;
        self.call_bytes_handle(handle, input, out)
    }

    /// Directly invokes `handle` as a C-ABI byte-buffer transform function.
    pub fn call_bytes_handle(
        &self,
        handle: SymbolHandle,
        input: &[u8],
        out: &mut [u8],
    ) -> Result<usize, EmbedError> {
        self.ensure_placed(handle.slot)?;
        // SAFETY: `handle.thunk_addr` points to a flushed entry thunk for a placed slot in `self`'s
        // live RX view; `input` and `out` are valid non-overlapping slices for the call duration.
        let func: extern "C" fn(*const u8, usize, *mut u8, usize) -> isize =
            unsafe { core::mem::transmute(handle.thunk_addr) };
        let rc = func(input.as_ptr(), input.len(), out.as_mut_ptr(), out.len());
        if rc < 0 {
            return Err(EmbedError::GuestReturnedError { code: rc });
        }
        let wrote = rc as usize;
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
    /// - The returned pointer must not be invoked after `self` is dropped.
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
        self.ensure_placed(handle.slot)?;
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
            is_raw: bool,
            item_index: usize,
        }
        let mut prepared = Vec::with_capacity(items.len());
        for (idx, item) in items.iter().enumerate() {
            match item.payload {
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
                    if !code.len().is_multiple_of(4) {
                        return Err(EmbedError::InvalidCodePayload {
                            what: "AArch64 raw code length must be a multiple of 4 bytes",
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
                    prepared.push(Prepared {
                        symbol: item.symbol,
                        name: item.name.map(ToOwned::to_owned),
                        id,
                        len: code.len() as u64,
                        align,
                        tier: item.tier,
                        is_raw: true,
                        item_index: idx,
                    });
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
                    prepared.push(Prepared {
                        symbol: item.symbol,
                        name,
                        id,
                        len: pool.len,
                        align: rec.align,
                        tier: item.tier,
                        is_raw: false,
                        item_index: idx,
                    });
                }
            }
        }

        // Phase 2: Resolve existing slots or declare new ones, load verified bytes into records.
        let mut target_slots = Vec::with_capacity(prepared.len());
        let mut newly_declared = Vec::new();
        for p in &prepared {
            let slot = if let Some(&existing) = self.by_symbol.get(&p.symbol) {
                existing
            } else {
                let driver = self.resources.driver.as_mut().expect("driver live");
                let slot = driver.declare(1).map_err(EmbedError::Driver)?;
                newly_declared.push((p.symbol, slot));
                slot
            };
            target_slots.push(slot);
        }

        // Populate verified payloads into `EmbedRecords`.
        {
            let records = self.records_mut();
            for p in &prepared {
                match items[p.item_index].payload {
                    ReloadPayload::RawCode { id, code, .. } => {
                        records.insert_raw(id, code)?;
                    }
                    ReloadPayload::LaunchRecord { id, bytes, .. } => {
                        records
                            .record(id, bytes)
                            .map_err(|why| EmbedError::RecordDecode { why })?;
                    }
                }
            }
        }

        // Build `wire::Bind` slice referencing `items[idx]`'s `refs`.
        let mut binds = Vec::with_capacity(prepared.len());
        for (p, &slot) in prepared.iter().zip(&target_slots) {
            let refs = match items[p.item_index].payload {
                ReloadPayload::RawCode { .. } => List::of(&[]),
                ReloadPayload::LaunchRecord { refs, .. } => List::of(refs),
            };
            binds.push(wire::Bind {
                slot,
                record: p.id,
                code: CodeId(p.id.0),
                tier: p.tier,
                len: p.len,
                align: p.align,
                refs,
            });
        }

        let txn = Txn(self.next_txn);
        self.next_txn = self.next_txn.wrapping_add(1);
        let together = mode == ReloadMode::AtomicTogether;

        let committed = {
            let RuntimeResources { driver: Some(driver), records: Some(records), .. } =
                &mut self.resources
            else {
                return Err(EmbedError::UnsupportedFeature { what: "runtime already torn down" });
            };
            let res = driver.edit(txn, &binds, together, records);
            records.release();
            res.map_err(EmbedError::Edit)?
        };

        // Commit succeeded: publish newly declared symbols & mark slots placed.
        for (sym, slot) in newly_declared {
            self.by_symbol.insert(sym, slot);
        }
        for (p, &slot) in prepared.iter().zip(&target_slots) {
            let idx = slot.0 as usize;
            if self.placed_slots.len() <= idx {
                self.placed_slots.resize(idx + 1, false);
            }
            self.placed_slots[idx] = true;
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

    fn ensure_placed(&self, slot: Slot) -> Result<(), EmbedError> {
        if !self.placed_slots.get(slot.0 as usize).copied().unwrap_or(false) {
            return Err(EmbedError::SlotUnplaced { slot });
        }
        let target = self.shared.target(slot).unwrap_or(0);
        if target == 0 || target == self.shared.stub(slot) {
            return Err(EmbedError::SlotUnplaced { slot });
        }
        Ok(())
    }

    fn records_mut(&mut self) -> &mut EmbedRecords {
        self.resources.records.as_mut().expect("records live")
    }
}

#[cfg(test)]
mod tests {
    use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
    use std::time::{Duration, Instant};

    use blaze_launch::record::{Record, What};
    use blaze_launch::wire::Arch;

    use super::*;

    /// Native `extern "C" fn() -> i64 { n }` machine code.
    #[cfg(target_arch = "aarch64")]
    fn emit_ret_const(n: u16) -> Vec<u8> {
        let mov = 0xd280_0000u32 | (u32::from(n) << 5); // mov x0, #n
        let ret = 0xd65f_03c0u32; // ret
        [mov.to_le_bytes(), ret.to_le_bytes()].concat()
    }

    #[cfg(target_arch = "x86_64")]
    fn emit_ret_const(n: u16) -> Vec<u8> {
        let mut code = vec![0xb8]; // mov eax, imm32
        code.extend_from_slice(&u32::from(n).to_le_bytes());
        code.push(0xc3); // ret
        code
    }

    /// Native `extern "C" fn(a: i64, b: i64) -> i64 { a + b + bias }`.
    #[cfg(target_arch = "aarch64")]
    fn emit_add_bias(bias: u16) -> Vec<u8> {
        // add x0, x0, x1; add x0, x0, #bias; ret
        let add_regs = 0x8b01_0000u32;
        let add_imm = 0x9100_0000u32 | (u32::from(bias & 0x0fff) << 10);
        let ret = 0xd65f_03c0u32;
        [add_regs.to_le_bytes(), add_imm.to_le_bytes(), ret.to_le_bytes()].concat()
    }

    #[cfg(target_arch = "x86_64")]
    fn emit_add_bias(bias: u16) -> Vec<u8> {
        // lea rax, [rdi + rsi + bias]; ret
        let mut code = vec![0x48, 0x8d, 0x84, 0x37];
        code.extend_from_slice(&u32::from(bias).to_le_bytes());
        code.push(0xc3);
        code
    }

    /// Native `extern "C" fn(in_ptr, in_len, out_ptr, out_cap) -> isize`:
    /// copies `min(in_len, out_cap)` bytes adding +1 to each byte and returns bytes written
    /// (or `-1` if `in_len > out_cap`).
    #[cfg(target_arch = "aarch64")]
    fn emit_shift_bytes_plus_one() -> Vec<u8> {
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
        let mut out = Vec::with_capacity(prog.len() * 4);
        for w in prog {
            out.extend_from_slice(&w.to_le_bytes());
        }
        out
    }

    #[cfg(target_arch = "x86_64")]
    fn emit_shift_bytes_plus_one() -> Vec<u8> {
        // rdi = in_ptr, rsi = in_len, rdx = out_ptr, rcx = out_cap
        vec![
            0x48, 0x39, 0xce, // cmp rsi, rcx
            0x77, 0x16, // ja err (+22)
            0x48, 0x31, 0xc0, // xor rax, rax
            // loop:
            0x48, 0x39, 0xf0, // cmp rax, rsi
            0x73, 0x0d, // jae done (+13)
            0x44, 0x0f, 0xb6, 0x04, 0x07, // movzx r8d, byte ptr [rdi + rax]
            0x41, 0xff, 0xc0, // inc r8d
            0x44, 0x88, 0x04, 0x02, // mov byte ptr [rdx + rax], r8b
            0x48, 0xff, 0xc0, // inc rax
            0xeb, 0xe9, // jmp loop (-23)
            // done:
            0xc3, // ret (rax == rsi)
            // err:
            0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff, // mov rax, -1
            0xc3, // ret
        ]
    }

    /// Builds a valid, BLAKE3-verified `BZBI01` image containing multiple exported functions and
    /// one external symbol (`host_bias`) rebased into `relro`.
    fn build_test_bzbi(funcs: &[(&str, Vec<u8>)], outside_name: &str) -> Vec<u8> {
        let page = bzbi::host_page_size();
        let geom = Geometry::for_page_size(page).expect("host geometry");
        let to_u32 = |v: usize| u32::try_from(v).expect("u32");

        let mut area_bytes = Vec::new();
        let mut slot_ranges = Vec::with_capacity(funcs.len());
        for (_, code) in funcs {
            let off = area_bytes.len().next_multiple_of(16);
            area_bytes.resize(off, 0);
            area_bytes.extend_from_slice(code);
            slot_ranges.push((off, code.len()));
        }
        let code_exec_len = area_bytes.len().next_multiple_of(16);
        area_bytes.resize(code_exec_len, 0);
        // Append 8-byte relro word at `code_exec_len` to receive `Outside(0)` rebase.
        let relro_off = area_bytes.len();
        area_bytes.extend_from_slice(&0u64.to_le_bytes());

        let entry_sym = CodeSymbol::of_name(funcs[0].0).0;
        let outside_sym = CodeSymbol::of_name(outside_name).0;
        let outside_bytes = outside_name.as_bytes();

        let mut buf = Vec::with_capacity(1024);
        // Header (224 bytes).
        buf.extend_from_slice(&bzbi::MAGIC);
        buf.extend_from_slice(&bzbi::VERSION.to_le_bytes());
        buf.extend_from_slice(&0u32.to_le_bytes()); // flags
        buf.extend_from_slice(&[0u8; 32]); // content_digest filled below
        buf.extend_from_slice(&entry_sym);
        buf.extend_from_slice(&geom.page_size.to_le_bytes());
        buf.extend_from_slice(&geom.area_start.to_le_bytes());
        buf.extend_from_slice(&NONE_U32.to_le_bytes()); // personality_slot
        buf.extend_from_slice(&NONE_U32.to_le_bytes()); // tls_ender_slot
        buf.extend_from_slice(&NONE_U32.to_le_bytes()); // tls_desc_static_index
        buf.extend_from_slice(&0u32.to_le_bytes()); // tls_desc_area_off
        buf.extend_from_slice(&to_u32(code_exec_len).to_le_bytes());
        buf.extend_from_slice(&to_u32(area_bytes.len()).to_le_bytes());
        buf.extend_from_slice(&to_u32(area_bytes.len()).to_le_bytes());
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
        assert_eq!(buf.len(), bzbi::HEADER_LEN);

        let pad8 = |out: &mut Vec<u8>| {
            let padded = out.len().next_multiple_of(8);
            out.resize(padded, 0);
        };

        // 1. area_bytes
        buf.extend_from_slice(&area_bytes);
        pad8(&mut buf);
        // 2. data_bytes (empty)
        // 3. slots
        for (idx, ((name, code), &(code_off, code_len))) in
            funcs.iter().zip(&slot_ranges).enumerate()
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
        buf.push(Slab::Area as u8);
        buf.push(FixKind::Outside as u8);
        buf.extend_from_slice(&[0u8; 2]);
        pad8(&mut buf);
        // 9. unwind_spans (empty)

        // Seal canonical BLAKE3 content digest over `buf[48..]`.
        let digest = blaze_blake3::hash(&buf[48..]);
        buf[16..48].copy_from_slice(&digest);
        buf
    }

    struct MemStore {
        entries: BTreeMap<[u8; 32], Vec<u8>>,
    }

    impl RecordStore for MemStore {
        fn read_record(&self, id: RecordId, out: &mut Vec<u8>) -> Result<bool, StoreReadError> {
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
    fn bzbi_load_call_i64_call_bytes_atomic_hotswap_and_clean_drop() {
        let host_bias_fn: extern "C" fn() -> i64 = test_host_bias;
        let host_entries = [("host_bias", host_bias_fn as usize as u64)];
        let resolver = SliceResolver::new(&host_entries);
        let bzbi = build_test_bzbi(
            &[
                ("add", emit_add_bias(0)),
                ("shift_bytes", emit_shift_bytes_plus_one()),
            ],
            "host_bias",
        );

        let mut opts = EmbedOpts::new(blaze_own::testing::heap().shared());
        opts.expected_digest = Some(bzbi::record_id(&bzbi));

        let mut rt =
            EmbeddedRuntime::from_bundle_bytes(&bzbi, &resolver, opts).expect("load BZBI01");
        let bundle = rt.loaded_bundle().expect("bundle metadata");
        assert_eq!(bundle.slot_count, 2);
        assert_eq!(rt.symbol_count(), 2);

        // Direct in-process call_i64 & call_bytes against the loaded BZBI01 machine code.
        assert_eq!(rt.call_i64("add", &[19, 23]).expect("call add v1"), 42);
        let mut out = [0u8; 8];
        let n = rt.call_bytes("shift_bytes", b"abc", &mut out).expect("call shift_bytes");
        assert_eq!(n, 3);
        assert_eq!(&out[..3], b"bcd");

        // Error path: guest returns -1 when output buffer is smaller than input.
        let mut tiny = [0u8; 2];
        assert!(matches!(
            rt.call_bytes("shift_bytes", b"abcd", &mut tiny),
            Err(EmbedError::GuestReturnedError { code: -1 })
        ));

        // Live atomic hot-swap V1 (BZBI01) -> V2 (+100 bias) via `Driver::edit`.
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
    fn from_store_loads_bzbi_and_code_record_and_rejects_tampering() {
        let bzbi = build_test_bzbi(&[("answer", emit_ret_const(42))], "host_sym");
        let bzbi_id = RecordId(bzbi::record_id(&bzbi));

        // Build a real encoded `blaze_launch::record::Record` (`CodeRecord`).
        #[cfg(target_arch = "aarch64")]
        let arch = Arch::Aarch64;
        #[cfg(target_arch = "x86_64")]
        let arch = Arch::X86_64;
        let code_bytes = emit_ret_const(77);
        let rec = Record {
            arch,
            name: "store_fn",
            what: What::Code,
            bytes: &code_bytes,
            size: code_bytes.len() as u64,
            align: 16,
            places: List::of(&[]),
            data: List::of(&[]),
            fixups: List::of(&[]),
            unwind: None,
        };
        let mut encoded_rec = Vec::new();
        rec.encode(&mut encoded_rec);
        let rec_id = RecordId(blaze_blake3::hash(&encoded_rec));

        // Tampered BZBI01 stored under the untampered digest.
        let mut tampered_bzbi = bzbi.clone();
        tampered_bzbi[bzbi::HEADER_LEN] ^= 0xff;
        let tampered_id = RecordId([0xee; 32]);

        let mut entries = BTreeMap::new();
        entries.insert(bzbi_id.0, bzbi);
        entries.insert(rec_id.0, encoded_rec);
        entries.insert(tampered_id.0, tampered_bzbi);
        let store = MemStore { entries };

        let resolver = SliceResolver::new(&[("host_sym", 0x1000)]);
        let opts = EmbedOpts::new(blaze_own::testing::heap().shared());

        // 1. Load BZBI01 from store & invoke.
        let rt_bzbi = EmbeddedRuntime::from_store(&store, bzbi_id, &resolver, opts)
            .expect("from_store BZBI01");
        assert_eq!(rt_bzbi.call_i64("answer", &[]).expect("call answer"), 42);
        drop(rt_bzbi);

        // 2. Load raw `CodeRecord` from store & invoke.
        #[cfg(unix)]
        {
            let rt_rec = EmbeddedRuntime::from_store(&store, rec_id, &NoExternalResolver, opts)
                .expect("from_store CodeRecord");
            assert_eq!(rt_rec.call_i64("store_fn", &[]).expect("call store_fn"), 77);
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
    struct GateWorkerArg {
        birth: Option<Birth>,
        fa_addr: usize,
        fb_addr: usize,
        stop: Arc<AtomicBool>,
        rounds: Arc<AtomicU64>,
        done: Arc<crate::sys::Handoff<Result<(), String>>>,
    }

    #[cfg(unix)]
    extern "C" fn gate_worker_main(raw: *mut core::ffi::c_void) -> *mut core::ffi::c_void {
        // SAFETY: `raw` was boxed by `concurrent_atomic_hotswap_uses_gate_and_epoch_retirement`
        // and ownership transferred exclusively to this thread.
        let mut arg = unsafe { Box::from_raw(raw.cast::<GateWorkerArg>()) };
        let mutator = arg.birth.take().expect("birth").begin();
        let mut min_version = 1u8;
        // SAFETY: `fa_addr`/`fb_addr` point to live entry thunks until `done.put` signals completion.
        let fa: extern "C" fn() -> i64 = unsafe { core::mem::transmute(arg.fa_addr) };
        let fb: extern "C" fn() -> i64 = unsafe { core::mem::transmute(arg.fb_addr) };
        let mut outcome: Result<(), String> = Ok(());
        while !arg.stop.load(Ordering::Relaxed) {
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
            arg.rounds.fetch_add(1, Ordering::Relaxed);
            mutator.safepoint();
        }
        drop(mutator);
        arg.done.put(outcome);
        core::ptr::null_mut()
    }

    #[cfg(unix)]
    #[test]
    fn concurrent_atomic_hotswap_uses_gate_and_epoch_retirement() {
        let bzbi = build_test_bzbi(
            &[("fn_a", emit_ret_const(1)), ("fn_b", emit_ret_const(2))],
            "unused_sym",
        );
        let resolver = SliceResolver::new(&[("unused_sym", 0x1000)]);
        let opts = EmbedOpts::new(blaze_own::testing::heap().shared());
        let mut rt = EmbeddedRuntime::from_bundle_bytes(&bzbi, &resolver, opts).expect("load");

        let h_a = rt.lookup_symbol("fn_a").expect("fn_a");
        let h_b = rt.lookup_symbol("fn_b").expect("fn_b");
        let stop = Arc::new(AtomicBool::new(false));
        let rounds = Arc::new(AtomicU64::new(0));
        let done = Arc::new(crate::sys::Handoff::new());
        let birth = rt.register_thread();
        let arg = Box::into_raw(Box::new(GateWorkerArg {
            birth: Some(birth),
            fa_addr: h_a.thunk_addr(),
            fb_addr: h_b.thunk_addr(),
            stop: Arc::clone(&stop),
            rounds: Arc::clone(&rounds),
            done: Arc::clone(&done),
        }));

        let mut tid: blaze_sys::posix::thread::pthread_t = unsafe { core::mem::zeroed() };
        // SAFETY: `gate_worker_main` takes ownership of `arg` and signals `done` before exit.
        let rc = unsafe {
            blaze_sys::posix::thread::pthread_create(
                &raw mut tid,
                core::ptr::null(),
                gate_worker_main,
                arg.cast(),
            )
        };
        assert_eq!(rc, 0, "pthread_create failed with {rc}");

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

        stop.store(true, Ordering::Relaxed);
        done.take().expect("atomic consistency across V1 -> V2 -> V3 gate swaps");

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
        let bzbi = build_test_bzbi(&[("ping", emit_ret_const(11))], "noop");
        let resolver = SliceResolver::new(&[("noop", 0x1000)]);
        let v2 = emit_ret_const(22);
        let v2_id = RecordId(blaze_blake3::hash(&v2));
        let opts = EmbedOpts::new(blaze_own::testing::heap().shared());

        #[cfg(unix)]
        let before_fds = count_open_fds();

        for _ in 0..8 {
            let mut rt = EmbeddedRuntime::from_bundle_bytes(&bzbi, &resolver, opts).expect("load");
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
