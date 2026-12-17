//! [`Driver`]: blaze-launch's core with real memory under it. It carries out each
//! `blaze_launch::Write` the core hands back, in order, and gives the core what threads say.
//!
//! One thread owns a `Driver` (every method that changes anything takes `&mut self`): the
//! control thread. That is the whole of the write side's synchronisation, and what
//! `sys::Code`'s invariant rests on. What each write is here:
//!
//! | `Write` | what the driver does |
//! |---|---|
//! | `Place` | asks [`Records`] for the bind's code as it must be at its address, checks its length, copies it into the area (`sys::Code::write`, which makes it runnable) |
//! | `Gate`, `GateEntry` | writes the flag, clear, and each entry's code (`arch::gate_entry`) |
//! | `Slot` | one atomic store of an address to the slot's word (and, for a slot being declared, its stub's code first) |
//! | `Commit` | one atomic store of 1 to the gate's flag |
//! | `Epoch` | one atomic store to the published epoch |
//! | `Forget` | tells [`Records::forget`], which takes back the range's unwind entry and name |
//! | `Decommit` | gives the pages' memory back (`sys::Code::decommit`) |
//!
//! An edit is the core's transaction ([`Driver::edit`]): staged, filled, committed; a failure
//! while filling aborts it and nothing the program can reach has changed.
//!
//! # One mapping
//!
//! ```text
//! | slot words, 8 bytes each | stub head, stubs | entry thunks | (to a page) | the code area ...
//! 0                          stubs               thunks                       area
//! ```
//!
//! A call loads its word relative to itself (`call [rip + word]`; `adrp`, `ldr`), so every
//! body must be within reach of the table: 2 GiB on x86-64, 4 GiB on AArch64. The table is
//! therefore in the mapping the code is in, before it, and the whole is at most [`REACH`]:
//! any body reaches any word, with no second copy of the table. The words are data that
//! happen to lie in the code's mapping, with the writable data region (the counter table, the
//! mark bitmaps, the wait table) beyond the code; a store to one goes through
//! `sys::Code::store`, as a gate's flag does.

use core::mem::ManuallyDrop;
use core::sync::atomic::Ordering;
use std::sync::Arc;

use blaze_own::{Alloc, blaze_int::idx, cap::Vec as CapVec};
use crate::wide;
use blaze_launch::image::Image;
use blaze_launch::wire;
use blaze_launch::{
    Committed, Edit, Frame, KEPT, Kept, Launch, Placed, Slot, Target, Txn, Write,
};

use crate::arch::{self, GATE_ALIGN, GATE_ENTRY, GATE_HEAD, OutOfReach, STUB, STUB_HEAD, THUNK};
use crate::sys::{self, Code, SysError};
use crate::stub_wait::{self, Waiters};
use crate::table::{Event, Shared, SharedBuffer, Told};

/// Where a bind's code comes from: the daemon's records, to the launcher.
/// [`crate::records::Loaded`] is the one a program runs on: it keeps the records the daemon
/// sends, checks each against its id, places a record's data and statics in memory of its
/// own and writes the code against them (`blaze_launch::place`). A test of the stores alone
/// has its bytes in a table.
pub trait Records {
    /// The daemon's [`wire::Tell::Record`]: the bytes of the record `id`, kept until the
    /// next edit or definition of statics was carried out. A refusal says why.
    fn record(&mut self, id: wire::RecordId, bytes: &[u8]) -> Result<(), String>;

    /// The daemon's [`wire::Tell::Statics`]: gives each static its memory, then its initial
    /// value. `place` has no `at`: a static's value holds only absolute addresses.
    fn statics(&mut self, defs: &[wire::StaticDef<'_>], place: Place) -> Result<(), String>;

    /// Clears `into` and fills it with the code of `bind` as it must be at `place`: exactly
    /// `bind.len` bytes, its fixups applied, checked against `bind.record`. A refusal says
    /// which record and why.
    fn code(
        &mut self,
        bind: &wire::Bind<'_>,
        place: Place,
        into: &mut Vec<u8>,
    ) -> Result<(), String>;

    /// The code [`Records::code`] gave for the range that begins at address `at` is where a
    /// thread can run it: its unwind entry and its name are told to whoever asks for them.
    fn placed(&mut self, at: u64, len: u64) -> Result<(), String>;

    /// The range that begins at address `at` is freed: no thread is or will be in it. What
    /// [`Records::placed`] told of it is taken back.
    fn forget(&mut self, at: u64);

    /// The message that named the records given so far was carried out, or failed: they are
    /// let go. The daemon gives a record again before each message that names it.
    fn release(&mut self);

    /// The address of static `number`, when it is defined and is no thread-local.
    fn static_at(&self, number: u32) -> Option<usize>;

    /// The daemon's [`wire::Tell::Image`], for records that hold nothing yet: takes the
    /// image's data, statics, thread-locals and outside symbols as its own, moves the
    /// image's addresses to this process's ([`Image::rebase`]: `place` gives the code
    /// mapping's, `area` the address of the code area's first byte) and keeps what it knows
    /// of each body, as [`Records::code`] does of one. The image's code is then what the
    /// driver copies into the area. Refused by records that are a test's table.
    fn image(&mut self, image: &mut Image, place: Place, area: u64) -> Result<(), String> {
        let _ = (image, place, area);
        Err("these records take no image of placed code".to_owned()) // alloc: an error
    }
}

/// Where a bind's code goes, and the addresses its fixups name.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Place {
    /// The address of the code's first byte.
    pub at: u64,
    /// The address of slot 0's word.
    pub words: u64,
    /// The address of slot 0's entry thunk.
    pub thunks: u64,
    /// How many slots are declared: a word and a thunk exist for each below it.
    pub slots: u32,
}

impl Place {
    /// The address of `slot`'s word: what a call of the function loads. `None` for a slot
    /// that is not declared or whose address overflows.
    pub fn word(&self, slot: Slot) -> Option<u64> {
        if slot.0 >= self.slots {
            return None;
        }
        self.words.checked_add(u64::from(slot.0) * 8)
    }

    /// The address of `slot`'s entry thunk: what the function's address is. `None` for a
    /// slot that is not declared or whose address overflows.
    pub fn thunk(&self, slot: Slot) -> Option<u64> {
        if slot.0 >= self.slots {
            return None;
        }
        self.thunks.checked_add(u64::from(slot.0) * wide(THUNK))
    }
}

/// What a launcher is made for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Config {
    /// The most slots the table holds.
    pub slots: u32,
    /// The code area's length: a whole number of pages. Address space only, until written.
    pub area: u64,
}

impl Config {
    /// What the launcher of a program uses: a million slots (24 to 40 bytes each of word,
    /// stub and thunk, touched when the slot is declared) and the rest of [`REACH`] as area.
    pub const PROGRAM: Config = Config { slots: 1 << 20, area: REACH - (64 << 20) };
}

/// The most bytes a launcher's mapping has: what a call on x86-64 reaches from its end to
/// the first word (a signed 32-bit displacement). AArch64 reaches twice as far; one bound
/// for both keeps a program's limits the same on every target.
pub const REACH: u64 = 2 << 30;

/// Why the driver could not do what it was asked.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Error {
    /// The core refused; its state is as it was.
    Core(blaze_launch::Error),
    Sys(SysError),
    Reach(OutOfReach),
    /// [`Records`] refused the code of a bind.
    Record { txn: Txn, slot: Slot, why: String },
    /// [`Records`] gave code of another length than the bind says.
    Length { txn: Txn, slot: Slot, said: u64, got: u64 },
    /// The core handed back a write that the call it answered never makes.
    Write { during: &'static str, write: Write },
    /// An event only a control thread serves arrived where there is none.
    Unserved { what: &'static str },
    /// An image of placed code this launcher cannot take, and why.
    Image { why: String },
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Error::Core(why) => write!(f, "{why}"),
            Error::Sys(why) => write!(f, "the launcher's memory: {why}"),
            Error::Reach(why) => write!(f, "the launcher's code: {why}"),
            Error::Record { txn, slot, why } => {
                write!(f, "edit {}, slot {}: {why}", txn.0, slot.0)
            }
            Error::Length { txn, slot, said, got } => write!(
                f,
                "edit {}, slot {}: the bind says {said} bytes of code and its record gave {got}",
                txn.0, slot.0
            ),
            Error::Write { during, write } => {
                write!(f, "the launcher's core handed back {write:?} during {during}")
            }
            Error::Unserved { what } => {
                write!(f, "{what} arrived and no control thread is running to serve it")
            }
            Error::Image { why } => write!(f, "the daemon's image of placed code: {why}"),
        }
    }
}

impl core::error::Error for Error {}

impl From<blaze_launch::Error> for Error {
    fn from(why: blaze_launch::Error) -> Error {
        Error::Core(why)
    }
}

impl From<SysError> for Error {
    fn from(why: SysError) -> Error {
        Error::Sys(why)
    }
}

/// How an edit ended when it was not committed.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum EditError {
    /// Nothing of the edit is reachable and the table is as it was: the daemon is told
    /// `Failed` and the program runs on.
    Failed(Error),
    /// A store of the commit itself could not be made. The core cannot make this happen (it
    /// names only words and gates it handed out); if it does, the table is in no state the
    /// core knows and the launcher must stop.
    Broken(Error),
}

impl core::fmt::Display for EditError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            EditError::Failed(why) => write!(f, "{why}"),
            EditError::Broken(why) => write!(f, "the commit was cut short: {why}"),
        }
    }
}

impl core::error::Error for EditError {}

/// A registration can still read slot words after the embedded driver shuts down.
/// Keep both views mapped until the last owner of the table goes away.
pub(crate) struct DeferredCode(blaze_own::LinearGuard<Code, fn(Code)>);

impl DeferredCode {
    fn retiring(code: Code) -> Self {
        fn release(code: Code) {
            // SAFETY: either construction failed before publication or
            // Driver::release required quiescence and Shared has no readers.
            unsafe { code.release() };
        }
        Self(blaze_own::LinearGuard::new(code, release))
    }

    /// Keep both views under rollback until construction succeeds.
    pub(crate) fn unpublished(len: usize, data: usize) -> Result<Self, crate::sys::SysError> {
        Code::map_with_data(len, data).map(Self::retiring)
    }

    #[cfg(all(windows, target_arch = "aarch64"))]
    pub(crate) fn unpublished_run(len: usize, words_end: usize) -> Result<Self, crate::sys::SysError> {
        Code::map_run(len, words_end).map(Self::retiring)
    }

    pub(crate) fn code(&mut self) -> &mut Code {
        &mut self.0
    }

    pub(crate) fn publish(self) -> Code {
        blaze_own::LinearGuard::dismiss(self.0)
    }
}

/// Explicit reservation offsets for [`Driver::new_with_layout`] (e.g., matching a `BZEX01`
/// image's [`crate::bzex::Geometry`] while keeping `Driver`'s slot words, thunks, gates, and
/// epoch-retired area).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct DriverLayout {
    pub(crate) slots: u32,
    pub(crate) stubs: usize,
    pub(crate) thunks: usize,
    pub(crate) area: usize,
    pub(crate) area_len: u64,
}

/// The launcher's core and its memory. See the module's documentation.
///
/// Dropping a `Driver` frees its tables and unmaps nothing (`sys::Code` is never unmapped):
/// code a thread is in, and the words it loads, outlive it. Embedders that own the full
/// lifecycle call [`Driver::release`] after settling all epochs.
pub struct Driver {
    core: Launch<Kept>,
    /// The one mapping: words, stubs, area.
    code: Code,
    /// The offset in the mapping of the stub region's head.
    stubs: usize,
    /// The offset in the mapping of slot 0's entry thunk.
    thunks: usize,
    /// The offset in the mapping of the code area's offset 0.
    area: usize,
    shared: Arc<Shared>,
    /// Pins the stub context even on ordinary Driver drop, which leaves stubs live.
    stub_context: ManuallyDrop<Arc<Shared>>,
    /// Optional pre-placed initial body addresses (e.g. from `BZEX01`) for slots not yet bound
    /// through `Launch::commit`, so a first atomic gate edit uses the initial body as `old`.
    initial_targets: SharedBuffer<Option<usize>>,
    /// The writes of the core's last call.
    out: SharedBuffer<Write>,
    /// The staged edit's binds, as the core takes them.
    binds: SharedBuffer<blaze_launch::Bind>,
    /// One bind's code on its way into the area.
    scratch: Vec<u8>,
    /// The bytes given back to the system so far.
    decommitted: u64,
}

impl blaze_launch::sink::Items<Write> for SharedBuffer<Write> {
    fn push(&mut self, write: Write) {
        with alloc = self.alloc() { self.get_mut().push(write); }
    }
}

impl Driver {
    /// Maps the words, the stubs and the code area, and writes the stubs' head. No slot is
    /// declared: every word is zero, and nothing may call through one until it is.
    ///
    /// The old form, kept until its callers outside this crate (blaze-launcher main.rs,
    /// blaze-ladder place.rs) hand an allocator: [`Driver::new_in`] over the process heap.
    pub fn new(config: Config) -> Result<Driver, Error> {
        Driver::new_in(config, crate::PROCESS_ALLOC.shared())
    }

    /// [`Driver::new`], the threads' queue (`table::Shared`) made in `alloc`: one that crosses
    /// threads and lives for the process, as the queue does (the stubs keep a count of it).
    pub fn new_in(config: Config, alloc: blaze_own::SharedAlloc<'static>) -> Result<Driver, Error> {
        let page = sys::page()?;
        let slots = idx(config.slots);
        let stubs = (slots * 8).next_multiple_of(16);
        let thunks = stubs + STUB_HEAD + slots * STUB;
        let end = thunks + slots * THUNK;
        let area = end.div_ceil(page).checked_mul(page).ok_or(Error::Reach(OutOfReach {
            what: "the launcher's slot table cannot be page aligned",
            from: wide(end),
            to: REACH,
        }))?;
        Driver::new_with_layout(
            DriverLayout {
                slots: config.slots,
                stubs,
                thunks,
                area,
                area_len: config.area,
            },
            alloc,
        )
    }

    /// Creates a `Driver` with explicit reservation offsets (`stubs`, `thunks`, `area`,
    /// `area_len`) — used by [`crate::embed::EmbeddedRuntime`] when hosting a `BZEX01` slab
    /// directly inside `Code` before `Launch`'s bump-allocated hot-swap area.
    pub(crate) fn new_with_layout(
        layout: DriverLayout,
        alloc: blaze_own::SharedAlloc<'static>,
    ) -> Result<Driver, Error> {
        let page = sys::page()?;
        let core = Launch::new(
            blaze_launch::Config {
                slots: layout.slots,
                area: layout.area_len,
                page: wide(page),
                gate_head: GATE_HEAD,
                gate_entry: GATE_ENTRY,
                gate_align: GATE_ALIGN,
            },
            KEPT,
        )?;
        let whole = wide(layout.area).checked_add(layout.area_len).ok_or(
            Error::Reach(OutOfReach {
                what: "the launcher's area is longer than the remaining mapping",
                from: layout.area_len,
                to: REACH.saturating_sub(wide(layout.area)),
            }),
        )?;
        if whole > REACH {
            return Err(Error::Reach(OutOfReach {
                what: "the launcher's mapping is longer than a call reaches its slot's word",
                from: whole,
                to: REACH,
            }));
        }
        // Shared::target can read even undeclared slots. No instruction write
        // or retired page may ever overlap any word in the advertised table.
        let words_end = u64::from(layout.slots) * 8;
        let first_code = wide(layout.stubs.min(layout.thunks).min(layout.area));
        if words_end > first_code {
            return Err(Error::Reach(OutOfReach {
                what: "the launcher's slot words overlap code",
                from: words_end,
                to: first_code,
            }));
        }
        // Waiters unmap on drop. Code requires explicit release on every later error.
        let waiters = Waiters::reserve(stub_wait::MOST_WAITERS)?;
        let whole = usize::from_ne_bytes(whole.to_ne_bytes());
        let mut mapping = DeferredCode::unpublished(whole, 0)?;
        let code = mapping.code();
        let base = code.base();
        let shared = Arc::new(Shared::new(
            layout.slots,
            base,
            base + layout.stubs,
            base + layout.thunks,
            base + layout.area..base + whole,
            waiters,
            alloc,
        ));
        // The stubs hand this pointer to `table::resolve` for as long as the mapping is live:
        // one count of the `Arc` is held until explicit shutdown after guest execution ends.
        let context = wide(Arc::as_ptr(&shared).expose_provenance());
        let resolver: unsafe extern "C" fn() = arch::resolver;
        // SAFETY: resolver is typed as a thin C function pointer above.
        let entry = unsafe { crate::fn_address(resolver) };
        code.write(layout.stubs, &arch::stub_head(context, entry))?;
        let stub_context = ManuallyDrop::new(Arc::clone(&shared));
        Ok(Driver {
            core,
            code: mapping.publish(),
            stubs: layout.stubs,
            thunks: layout.thunks,
            area: layout.area,
            shared,
            stub_context,
            initial_targets: SharedBuffer::new(alloc),
            out: SharedBuffer::new(alloc),
            binds: SharedBuffer::new(alloc),
            scratch: Vec::new(),
            decommitted: 0,
        })
    }

    /// Mutable access to the underlying dual-mapped `Code` region (used by `EmbeddedRuntime`
    /// during initial `BZEX01` slab placement before guest execution starts).
    pub(crate) fn code_mut(&mut self) -> &mut Code {
        &mut self.code
    }

    /// Base virtual address of the code mapping (`offset 0`, where slot 0's word lives).
    pub(crate) fn code_base(&self) -> usize {
        self.code.base()
    }

    /// Number of declared slots in the core table.
    pub(crate) fn declared_slots(&self) -> u32 {
        self.core.declared()
    }

    /// Records an initial pre-placed body address (e.g. from `BZEX01`) for `slot` so a first
    /// atomic gate edit transitions cleanly from `body_addr` to the newly compiled body.
    pub(crate) fn set_initial_target(&mut self, slot: Slot, body_addr: usize) {
        let idx = idx(slot.0);
        if let Some(entry) = self.initial_targets.get_mut().as_mut_slice().get_mut(idx) {
            *entry = Some(body_addr);
        } else {
            with alloc = self.initial_targets.alloc() {
                self.initial_targets.get_mut().resize(idx, None);
                self.initial_targets.get_mut().push(Some(body_addr));
            }
        }
    }

    /// Reclaims the stub reference and retires the mapping with the last table reader.
    ///
    /// # Safety
    /// SAFETY: The caller must prevent new entries and wait for every thread to finish
    /// executing or unwinding through this driver. Only readers holding `Shared` may
    /// continue accessing slot words, and they cannot execute the returned addresses.
    pub(crate) unsafe fn release(self) {
        let Driver { code, stub_context, shared, .. } = self;
        // Only this consuming method can write the deferred mapping.
        let mut deferred = shared.deferred_code.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
        *deferred = Some(DeferredCode::retiring(code));
        drop(deferred);
        drop(ManuallyDrop::into_inner(stub_context));
    }

    /// What program threads hold.
    pub fn shared(&self) -> Arc<Shared> {
        Arc::clone(&self.shared)
    }

    /// The rows stubs wait in: what the control thread answers through.
    pub(crate) fn waiters(&self) -> &Waiters {
        &self.shared.waiters
    }

    /// The address of the code area's offset 0.
    pub fn base(&self) -> usize {
        self.code.base() + self.area
    }

    /// How many batches wait for a thread to clear them.
    pub fn waiting(&self) -> usize {
        self.core.waiting()
    }

    /// The bytes of the area given back to the system so far.
    pub fn decommitted(&self) -> u64 {
        self.decommitted
    }

    /// What `slot`'s word names.
    pub fn target(&self, slot: Slot) -> Result<Target, blaze_launch::Error> {
        self.core.target(slot)
    }

    /// The body a frame at an offset of the area is in, when a thread can be in it.
    pub fn placed(&self, frame: Frame) -> Option<Placed> {
        self.core.placed(frame)
    }

    /// The address a word holds for `to`. `slot` is the word's slot: a stub is its slot's
    /// (or its initial pre-placed `BZEX01` body if one was registered before the first edit).
    fn address(&self, slot: Slot, to: Target) -> usize {
        match to {
            Target::Stub => self
                .initial_targets.as_slice()
                .get(idx(slot.0))
                .copied()
                .flatten()
                .unwrap_or_else(|| self.shared.stub(slot)),
            Target::Body(body) => self.base() + usize::from_ne_bytes(body.at.to_ne_bytes()),
            Target::Gate { gate, entry } => {
                let offset = gate.at + GATE_HEAD + u64::from(entry) * GATE_ENTRY;
                self.base() + usize::from_ne_bytes(offset.to_ne_bytes())
            }
        }
    }

    /// Declares `count` more slots, each on its stub: writes the stubs' and the entry
    /// thunks' code, then stores each word.
    pub fn declare(&mut self, count: u32) -> Result<Slot, Error> {
        self.out.get_mut().clear();
        let first = self.core.declare(count, &mut self.out)?;
        // The stubs of the new slots, which nothing names until the words below are stored.
        self.scratch.clear();
        for slot in first.0..first.0 + count {
            self.scratch.extend_from_slice(&arch::stub(slot).map_err(Error::Reach)?);
        }
        let at = self.stubs + STUB_HEAD + idx(first.0) * STUB;
        self.code.write(at, &self.scratch)?;
        // Their entry thunks, which no code names until a record that takes the function's
        // address is placed; that is after this.
        self.scratch.clear();
        let base = self.code.base();
        for slot in first.0..first.0 + count {
            let at = wide(base + self.thunks + idx(slot) * THUNK);
            let word = wide(base + idx(slot) * 8);
            self.scratch.extend_from_slice(&arch::thunk(at, word).map_err(Error::Reach)?);
        }
        let at = self.thunks + idx(first.0) * THUNK;
        self.code.write(at, &self.scratch)?;
        self.switch("declare", &mut Nothing)?;
        Ok(first)
    }

    /// One edit, as one transaction: stages `binds`, fills their ranges from `records`,
    /// commits. `together` as `blaze_launch::Edit::together`.
    pub fn edit(
        &mut self,
        txn: Txn,
        binds: &[wire::Bind<'_>],
        together: bool,
        records: &mut dyn Records,
    ) -> Result<Committed, EditError> {
        self.binds.get_mut().clear();
        with alloc = self.binds.alloc() {
            self.binds.get_mut().extend_from_iter(binds.iter().map(|bind| blaze_launch::Bind {
                slot: bind.slot,
                len: bind.len,
                align: u64::from(bind.align),
                tier: bind.tier,
                code: bind.code,
            }));
        }
        self.out.get_mut().clear();
        self.core
            .stage(&Edit { txn, binds: self.binds.as_slice(), together }, &mut self.out)
            .map_err(|why| EditError::Failed(Error::Core(why)))?;
        if let Err(why) = self.fill(txn, binds, records) {
            // Nothing names what was staged: give it up, and free what was handed out.
            self.out.get_mut().clear();
            let undone = match self.core.abort(txn, &mut self.out) {
                Ok(()) => self.switch("abort", records),
                Err(core) => Err(Error::Core(core)),
            };
            return Err(match undone {
                Ok(()) => EditError::Failed(why),
                Err(broken) => EditError::Broken(broken),
            });
        }
        self.out.get_mut().clear();
        let committed = match self.core.commit(txn, &mut self.out) {
            Ok(committed) => committed,
            Err(core) => return Err(EditError::Broken(Error::Core(core))),
        };
        self.switch("commit", records).map_err(EditError::Broken)?;
        Ok(committed)
    }

    /// A launcher's whole start from an image of placed code (`blaze_launch::image`), for a
    /// driver that has declared and placed nothing: declares the image's slots, has
    /// `records` take its data and move its addresses to this process's, checks that the
    /// core hands each body the range the image has it at, copies the code in with one
    /// write, and commits as an edit of every body does. Gives the address of the entry's
    /// thunk and of each initializer static. Release the returned addresses with the
    /// same allocator capability that was supplied here.
    ///
    /// What is checked before a byte is used: the image is for this instruction set, system
    /// and page size; the table's and the area's offsets in the mapping are this driver's;
    /// every range is the core's. A failure leaves the process with no program to run, and
    /// says why (rule `no-fallback`): the daemon made the image for this launcher.
    #[cfg_attr(target_os = "windows", expect(unused_mut, unused_variables, reason = "Windows rejects pre-placed launcher images before mutating `image` or calling `records`"))]
    pub fn image(
        &mut self,
        mut image: Image,
        records: &mut dyn Records,
    ) -> Result<(usize, CapVec<usize>), Error> using alloc: Alloc<'_> {
        #[cfg(target_os = "windows")]
        {
            return Err(Error::Image {
                why: format!(
                    "made for {:?} on {:?} in pages of {}, and pre-placed launcher images are not yet \
                     supported on Windows (`blaze_launch::wire::Os` covers Linux/macOS; track #1389)",
                    image.arch, image.os, image.page
                ),
            });
        }
        #[cfg(not(target_os = "windows"))]
        {
            let refuse = |why: String| Error::Image { why };
            let page = sys::page()?;
            if self.core.declared() != 0 {
                return Err(refuse(format!("{} slots are declared already: an image is a launcher's start", self.core.declared())));
            }
            #[cfg(target_arch = "aarch64")]
            let arch = wire::Arch::Aarch64;
            #[cfg(target_arch = "x86_64")]
            let arch = wire::Arch::X86_64;
            #[cfg(target_os = "macos")]
        let os = wire::Os::Macos;
        #[cfg(target_os = "linux")]
        let os = wire::Os::Linux;
        if (image.arch, image.os, image.page) != (arch, os, wide(page)) {
            return Err(refuse(format!(
                "made for {:?} on {:?} in pages of {}, and this launcher is {arch:?} on {os:?} in pages of {page}",
                image.arch, image.os, image.page
            )));
        }
        let geometry = image.geometry;
        if (geometry.thunks, geometry.thunk, geometry.area) != (wide(self.thunks), wide(THUNK), wide(self.area)) {
            return Err(refuse(format!(
                "made for a mapping whose thunks are at {} ({} bytes each) and whose area is at \
                 {}, and this launcher's are at {} ({THUNK} bytes each) and {}",
                geometry.thunks, geometry.thunk, geometry.area, self.thunks, self.area
            )));
        }
        self.declare(image.slots)?;
        let base = wide(self.base());
        records.image(&mut image, self.place(), base).map_err(refuse)?;
        if !image.bodies.is_empty() {
            // The image's own transaction: the daemon numbers its edits from 1.
            let txn = Txn(0);
            self.binds.get_mut().clear();
            with alloc = self.binds.alloc() {
                self.binds.get_mut().extend_from_iter(image.bodies.iter().map(|body| blaze_launch::Bind {
                    slot: body.slot,
                    len: body.len,
                    align: u64::from(body.align),
                    tier: body.tier,
                    code: body.code,
                }));
            }
            self.out.get_mut().clear();
            self.core.stage(&Edit { txn, binds: self.binds.as_slice(), together: false }, &mut self.out)?;
            for write in self.out.as_slice().iter() {
                let Write::Place { bind, range } = *write else {
                    return Err(Error::Write { during: "stage of an image", write: *write });
                };
                let body = image.bodies.get(idx(bind))
                    .ok_or(Error::Write { during: "stage of an image", write: *write })?;
                if (range.at, range.len) != (body.at, body.len) {
                    return Err(refuse(format!(
                        "`{}` is at {} of the area in the image ({} bytes), and this launcher's \
                         core puts it at {} ({} bytes)",
                        body.name, body.at, body.len, range.at, range.len
                    )));
                }
            }
            // One write of every body, none of which a word names yet, and one barrier.
            self.code.copy(self.area, &image.area)?;
            self.code.settle()?;
            for body in &image.bodies {
                records.placed(base + body.at, body.len).map_err(refuse)?;
            }
            self.out.get_mut().clear();
            self.core.commit(txn, &mut self.out)?;
            self.switch("commit of an image", records)?;
        }
        let Some(entry) = self.thunk(image.entry) else {
            return Err(refuse(format!("its entry is slot {}, which is not declared", image.entry.0)));
        };
        // alloc: the addresses of the program's initializer statics, once a process
        let addresses = CapVec::try_with_capacity(image.inits.len())
            .map_err(|why| refuse(format!("initializer addresses: {why}")))?;
        let mut inits = crate::guarded::guard(addresses, alloc);
        for number in &image.inits {
            match records.static_at(*number) {
                Some(address) => inits.get_mut().0.push(address),
                None => return Err(refuse(format!("static {number} is an initializer and has no address here"))),
            }
        }
        Ok((entry, inits.dismiss().0))
        }
    }

    /// Carries out the writes of a `stage`: code and gates into ranges nothing names.
    fn fill(
        &mut self,
        txn: Txn,
        binds: &[wire::Bind<'_>],
        records: &mut dyn Records,
    ) -> Result<(), Error> {
        let base = wide(self.base());
        let words = wide(self.code.base());
        let thunks = wide(self.code.base() + self.thunks);
        let slots = self.core.declared();
        for &write in self.out.as_slice().iter() {
            match write {
                Write::Place { bind, range } => {
                    let bind = binds.get(idx(bind))
                        .ok_or(Error::Write { during: "stage", write })?;
                    let slot = bind.slot;
                    let place = Place { at: base + range.at, words, thunks, slots };
                    self.scratch.clear();
                    records
                        .code(bind, place, &mut self.scratch)
                        .map_err(|why| Error::Record { txn, slot, why })?;
                    let got = wide(self.scratch.len());
                    if got != range.len {
                        return Err(Error::Length { txn, slot, said: range.len, got });
                    }
                    self.code.copy(self.area + usize::from_ne_bytes(range.at.to_ne_bytes()), &self.scratch)?;
                    records
                        .placed(base + range.at, range.len)
                        .map_err(|why| Error::Record { txn, slot, why })?;
                }
                // The flag, clear. The area's offsets are never used twice, so the bytes are
                // the zeroes the mapping began with; they are written all the same, so the
                // gate does not rest on that.
                Write::Gate { range, .. } => {
                    self.code.copy(self.area + usize::from_ne_bytes(range.at.to_ne_bytes()), &[0; 8])?;
                }
                Write::GateEntry { gate, entry, old, new } => {
                    let offset = gate.at + GATE_HEAD + u64::from(entry) * GATE_ENTRY;
                    let slot = binds.get(idx(entry))
                        .ok_or(Error::Write { during: "stage", write })?.slot;
                    let old = wide(self.address(slot, old));
                    let code = arch::gate_entry(base + offset, base + gate.at, old, base + new.at)
                        .map_err(Error::Reach)?;
                    self.code.copy(self.area + usize::from_ne_bytes(offset.to_ne_bytes()), &code)?;
                }
                write @ (Write::Slot { .. }
                | Write::Commit { .. }
                | Write::Epoch { .. }
                | Write::Forget { .. }
                | Write::Decommit { .. }) => {
                    return Err(Error::Write { during: "stage", write });
                }
            }
        }
        // Once for the whole edit, before the commit stores a word that names any of it.
        self.code.settle()?;
        Ok(())
    }

    /// Carries out the writes of a `declare`, a `commit`, an `abort` or a `collect`, in the
    /// order given: the stores a running thread can see, and what is freed.
    fn switch(&mut self, during: &'static str, records: &mut dyn Records) -> Result<(), Error> {
        for &write in self.out.as_slice().iter() {
            match write {
                // The word is 8 bytes times the slot into the mapping; a slot past the table
                // is past the words, which `store` cannot tell from the stubs after them.
                Write::Slot { slot, to } => {
                    if self.shared.word(slot).is_none() {
                        return Err(Error::Write { during, write });
                    }
                    let address = wide(self.address(slot, to));
                    self.code.store(idx(slot.0) * 8, address)?;
                    if matches!(to, Target::Body(_)) {
                        if let Some(entry) = self.initial_targets.get_mut().as_mut_slice().get_mut(idx(slot.0)) {
                            *entry = None;
                        }
                    }
                }
                Write::Commit { gate } => self.code.store(self.area + usize::from_ne_bytes(gate.at.to_ne_bytes()), 1)?,
                Write::Epoch { epoch } => self.shared.epoch.store(epoch, Ordering::SeqCst),
                // Its unwind entry and its name go: no thread is in it, so no unwinder or
                // backtrace can ask for them any more.
                Write::Forget { range } => records.forget(wide(self.base()) + range.at),
                Write::Decommit { range } => {
                    self.code.decommit(
                        self.area + usize::from_ne_bytes(range.at.to_ne_bytes()),
                        usize::from_ne_bytes(range.len.to_ne_bytes()),
                    )?;
                    self.decommitted += range.len;
                }
                write @ (Write::Place { .. } | Write::Gate { .. } | Write::GateEntry { .. }) => {
                    return Err(Error::Write { during, write });
                }
            }
        }
        self.out.get_mut().clear();
        self.shared.waiting.store(wide(self.core.waiting()), Ordering::SeqCst);
        Ok(())
    }

    /// Gives the core what a thread said.
    pub fn told(&mut self, told: Told) -> Result<(), Error> {
        match told {
            Told::Began { thread, epoch } => self.core.thread_began(thread, epoch)?,
            Told::Ended { thread } => self.core.thread_ended(thread)?,
            Told::Report { thread, epoch, frames, complete } => {
                self.core.report(thread, epoch, frames.as_slice(), complete)?;
            }
        }
        Ok(())
    }

    /// The next event, when one is there.
    pub fn ready(&self) -> Option<Event> {
        self.shared.next()
    }

    /// The next event: the control thread's one wait while it has nothing to do
    /// (`Shared::wait`).
    pub fn wait(&self) -> Event {
        self.shared.wait()
    }

    /// Frees every batch every thread cleared, and gives how many. Every birth announced
    /// before this call must have been given to [`Driver::told`] first: [`Driver::settle`]
    /// and the control thread's loop both drain the queue before they collect.
    pub fn collect(&mut self, records: &mut dyn Records) -> Result<usize, Error> {
        self.out.get_mut().clear();
        let freed = self.core.collect(&mut self.out);
        self.switch("collect", records)?;
        Ok(freed)
    }

    /// The addresses a record's fixups name, for what is placed outside the code area (a
    /// static's value): the words and the thunks, and no address of its own.
    pub fn place(&self) -> Place {
        let base = self.code.base();
        let slots = self.core.declared();
        Place { at: 0, words: wide(base), thunks: wide(base + self.thunks), slots }
    }

    /// The address of `slot`'s entry thunk: the function's address.
    pub fn thunk(&self, slot: Slot) -> Option<usize> {
        self.shared.thunk(slot)
    }

    /// For a driver with no control thread (a test that is its own): gives the core every
    /// thread event that is ready, then collects. Any other event is refused by name.
    pub fn settle(&mut self, records: &mut dyn Records) -> Result<usize, Error> {
        while let Some(event) = self.ready() {
            match event {
                Event::Thread(told) => self.told(told)?,
                Event::Need { .. } => return Err(Error::Unserved { what: "a stub's need" }),
                Event::Frame(_) => return Err(Error::Unserved { what: "a frame of the daemon's" }),
                Event::Closed(_) => return Err(Error::Unserved { what: "the socket's end" }),
                Event::Flush => {}
                Event::Stop => return Err(Error::Unserved { what: "the word to stop" }),
            }
        }
        self.collect(records)
    }
}

/// The records of a call that places and frees no code (a declaration): every method is a
/// refusal, since the core hands such a call no write that would reach one.
struct Nothing;

impl Records for Nothing {
    fn record(&mut self, _: wire::RecordId, _: &[u8]) -> Result<(), String> {
        Err("a record given where no code is placed".to_owned()) // alloc: an error
    }

    fn statics(&mut self, _: &[wire::StaticDef<'_>], _: Place) -> Result<(), String> {
        Err("statics defined where no code is placed".to_owned()) // alloc: an error
    }

    fn code(&mut self, _: &wire::Bind<'_>, _: Place, _: &mut Vec<u8>) -> Result<(), String> {
        Err("code asked for where none is placed".to_owned()) // alloc: an error
    }

    fn placed(&mut self, _: u64, _: u64) -> Result<(), String> {
        Err("code placed by a declaration".to_owned()) // alloc: an error
    }

    fn forget(&mut self, _: u64) {}

    fn release(&mut self) {}

    fn static_at(&self, _: u32) -> Option<usize> {
        None
    }
}
