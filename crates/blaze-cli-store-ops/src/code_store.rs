//! Code records kept across commands in the CLI’s plain store. A later run can reuse a
//! committed record by key and read its bytes in place.
//!
//! `get(key)` is one probe of the store's lent records (this command's
//! own puts, then the committed segments, each mapped at its first probe); the bytes borrow the
//! [`Lent`], never this handle. `put(key, entry)` copies the entry once into the `Lent`'s arena;
//! it reaches the disk in the ONE commit after the answer is printed
//! (store/plain_place.rs `after_answer`), or earlier between instances when the arena passes
//! `COMMIT_BYTES`, as a drive record's put does. Equal bytes under a held key are no write
//! (rule 25); other bytes are the store's `TwoValues`, answered as
//! `StoreError::TwoValues`: the alarm that the key missed an input (rule 21), never overwritten.
//!
//! Code entries use [`ReservedTag::Code`]. Program code stays in [`Namespace::LOCAL`].
//! A trusted builder can write toolchain LIR payloads to [`Namespace::PUBLIC`].
//!
//! The key holds the code builder's identity, the edition and the emitting tier, and an
//! instance's entry carries its read list (blaze-ladder code_reads.rs), checked when the entry is
//! found. An entry is put under its CONTENT key, and its code key is a POINTER to it
//! (`Lent::point`, the plain store's `ReservedTag::Pointer` record: the newest commit's value wins, a
//! stale entry's rebuild replaces it), committed with the entry it names.

use core::cell::RefCell;

use blaze_cas::Key as CasKey;
use blaze_cas::plain::{CommittedLend, INDEX_KEYS_MOST, Lent, LentError, Namespace};
use blaze_cli_core::single_flight::{
    FlightError, FlightKey, FlightRunError, OsSingleFlight, SingleFlightLimits,
};
use blaze_cli_core::store_consts::{COMMIT_BYTES, StoreAlloc};
use blaze_core::Driver;
use blaze_hash::{BuildKeyHasher, Map, MapOpts};
use blaze_ids::ContentId;
use blaze_keyed::kind::ReservedTag;
use blaze_keyed::store::Put;
use blaze_ladder::body_ids::{EntryForm, Form, LIR_STUB_MAGIC};
use blaze_ladder::code_records::{CodeClass, CodeKey, CodeStore, EntryError, EntryView, StoreError};
use blaze_ladder::run::make_one::export_lto::BuiltLirView;
use blaze_run::guarded::GuardedVec;
use blaze_tool_rt::home::HomeRoot;

/// A cold record may carry the LIR that must be staged before its walk stub is published.
pub struct CodeHandoff {
    pub entry: std::vec::Vec<u8>,
    pub lir: Option<std::vec::Vec<u8>>,
}

impl CodeHandoff {
    pub fn from_record(entry: &[u8], lir: Option<&[u8]>, lir_only: bool) -> Option<Self> {
        if entry.starts_with(LIR_STUB_MAGIC) != lir_only {
            return None;
        }
        let lir = if lir_only { Some(lir?.to_vec()) } else { None };
        Some(Self { entry: entry.to_vec(), lir })
    }

    fn decode(mut bytes: std::vec::Vec<u8>, lir_only: bool) -> Option<Self> {
        if !lir_only {
            return Some(Self { entry: bytes, lir: None });
        }
        let len_at = bytes.len().checked_sub(4)?;
        let lir_len = usize::try_from(u32::from_le_bytes(bytes.get(len_at..)?.try_into().ok()?)).ok()?;
        let lir_at = len_at.checked_sub(lir_len)?;
        bytes.truncate(len_at);
        let lir = bytes.split_off(lir_at);
        BuiltLirView::open(&lir).ok()?;
        Some(Self { entry: bytes, lir: Some(lir) })
    }

    fn publish(mut self, driver: &OsSingleFlight, key: FlightKey) -> std::io::Result<()> {
        if let Some(lir) = self.lir {
            let len = u32::try_from(lir.len()).map_err(|_| std::io::ErrorKind::InvalidInput)?;
            self.entry.extend_from_slice(&lir);
            self.entry.extend_from_slice(&len.to_le_bytes());
        }
        driver.store_handoff_bytes(key, &self.entry)
    }
}

pub fn single_flight_code_entry<E>(
    store_root: &std::path::Path,
    key: CodeKey,
    lir_only: bool,
    mut verify: impl FnMut(&[u8]) -> Result<bool, E>,
    compile: impl FnOnce() -> Result<Option<CodeHandoff>, E>,
) -> Result<Option<CodeHandoff>, FlightRunError<E>> {
    let flight = OsSingleFlight::new(store_root.to_path_buf(), SingleFlightLimits::default());
    let key = FlightKey::code(key.0.0);
    let io =
        |source| FlightRunError::Flight(FlightError::Io { path: flight.handoff_path(key), source });
    flight.execute_or_wait(
        key,
        || {
            let Some(entry) = flight
                .load_handoff_bytes(key)
                .map_err(&io)?
                .and_then(|bytes| CodeHandoff::decode(bytes, lir_only))
            else {
                return Ok(None);
            };
            if entry.entry.starts_with(LIR_STUB_MAGIC) != lir_only {
                return Ok(None);
            }
            let rows = EntryForm.reads(&entry.entry).map_err(|why| {
                io(std::io::Error::new(std::io::ErrorKind::InvalidData, why.to_string()))
            })?;
            if rows == 0 || verify(&entry.entry).map_err(FlightRunError::Compile)? {
                Ok(Some(Some(entry)))
            } else {
                Ok(None)
            }
        },
        || {
            if let Some(entry) = compile().map_err(FlightRunError::Compile)? {
                entry.publish(&flight, key).map_err(&io)?;
            }
            Ok(None)
        },
    )
}

// Every code entry is filed under [`ReservedTag::Code`] in the plain store's index (blaze-keyed's
// registry of reserved tags). A record under a code key with another tag is refused by name,
// never read as code.

struct PinnedEntry<'m> {
    bytes: &'m [u8],
    record: Option<blaze_tier::record::VerifiedRecordBytes<'m>>,
}

/// The code index over the command's store (the module doc). `'m` is the borrow of the
/// command's [`Lent`]; every byte a get returns lives as long.
pub struct HomeCodeStore<'m, D: Driver> {
    lent: &'m Lent<D, StoreAlloc>,
    flight_root: Option<std::path::PathBuf>,
    /// Every key this run's code came from or went to: each entry found or put, each pointer
    /// found or pointed and its target. The program's root names exactly these and the start
    /// list's (store/roots.rs `keep_program`): code reaches the store through this handle
    /// alone, so what a later run reads is named by construction, never by remembering. A
    /// toolchain-class write goes to `toolchain` instead (store/roots.rs `keep_toolchain`); a
    /// hit of either class is the program's too (a get does not know its class, and naming a
    /// toolchain record from the program root as well only keeps it longer).
    reached: RefCell<GuardedVec<'static, CasKey>>,
    /// The toolchain-class keys this run wrote: entries and pointers with their targets.
    toolchain: GuardedVec<'static, CasKey>,
    /// Generation of `lent` when this handle was opened: if no mid-walk commit or external flip
    /// moved past it, `ensure_persisted` takes an O(1) fast path.
    opened_gen: u64,
    /// Code entries already read from `lent` (or confirmed present via committed `Put::Same`)
    /// during this command, borrowing `lent`'s immutable segment mmaps / kept arenas directly
    /// with zero payload copies. Prevents a mid-command `lent.commit()` that adopts a newer
    /// manifest (after concurrent `blaze gc` swept an unrooted pre-existing segment) from making
    /// an already-stepped entry disappear (`MissingEntry`) before the command finishes reading it,
    /// and enables [`HomeCodeStore::ensure_persisted`] to rewrite any swept entry before rooting.
    lent_entries: RefCell<Map<[u8; 32], PinnedEntry<'m>, BuildKeyHasher, StoreAlloc>>,
    /// Pointer associations (`code_key -> content_key`) observed or written during this command so
    /// [`HomeCodeStore::ensure_persisted`] can rewrite any swept pointer before `keep_program`
    /// roots it.
    lent_pointers: RefCell<Map<[u8; 32], CasKey, BuildKeyHasher, StoreAlloc>>,
    /// Newly put `ReservedTag::Code` content keys sitting in `lent`'s uncommitted arena; pinned
    /// into `lent_entries` (borrowing the newly committed segment mmap) on every mid-command
    /// commit so concurrent background GC cannot leave a `lent_pointers` target missing before
    /// `ensure_persisted` runs.
    pending_puts: GuardedVec<'static, CasKey>,
    /// Test-only switch for the DST planted-bug control (`SkipLentEntries`).
    #[cfg(test)]
    use_lent_entries: bool,
    /// Test-only switch for the DST planted-bug control (`SkipLirPinning`): skips pinning
    /// `BLZLIR02` payloads in `put_lir_payload` / `has_and_reach_code`, reproducing the
    /// mid-walk concurrent-GC `MissingBuiltLir` bug.
    #[cfg(any(test, feature = "test-support"))]
    pin_lir_payloads: bool,
}

/// The most keys one run's code may reach: one index's (blaze-cas `INDEX_KEYS_MOST`); one more
/// is refused by name, never dropped from the root.
const REACHED_MOST: usize = INDEX_KEYS_MOST;

const MANIFEST_KEY: CodeKey = CodeKey(ContentId([0; 32]));

/// Reopen the store before rooting code when the held manifest cannot catch up.
pub const STALE_MANIFEST: StoreError = StoreError::Failed {
    key: MANIFEST_KEY,
    what: "stale code store manifest after a concurrent commit; reopen the store before rooting code",
};

/// A full index is always sorted and distinct. On overflow, count only distinct new keys
/// and leave the existing set intact if the whole batch cannot fit.
fn extend_root_keys(
    held: &mut GuardedVec<'_, CasKey>,
    keys: &[CasKey],
    key: CodeKey,
    what: &'static str,
) -> Result<(), StoreError> {
    if held.len() == REACHED_MOST {
        if keys.iter().any(|candidate| held.binary_search(candidate).is_err()) {
            return Err(StoreError::Failed { key, what });
        }
        return Ok(());
    }
    if keys.len() <= REACHED_MOST.saturating_sub(held.len()) {
        held.extend_from_slice(keys);
        if held.len() == REACHED_MOST {
            held.sort_unstable();
            held.dedup();
        }
        return Ok(());
    }
    held.sort_unstable();
    held.dedup();
    let mut new = GuardedVec::from_slice_in(keys, held.alloc());
    new.sort_unstable();
    new.dedup();
    new.retain(|candidate| held.binary_search(candidate).is_err());
    if new.len() > REACHED_MOST.saturating_sub(held.len()) {
        return Err(StoreError::Failed { key, what });
    }
    if !new.is_empty() {
        held.extend_from_slice(new.as_slice());
        held.sort_unstable();
    }
    Ok(())
}

impl<'m, D: Driver> HomeCodeStore<'m, D> {
    /// Copy only the immutable proof to parallel decoders. The pin index
    /// stays on the command thread and a cold entry is checked by its worker.
    pub fn pinned_record(
        &self, under: CodeKey, bytes: &[u8],
    ) -> Option<blaze_tier::record::VerifiedRecordBytes<'m>> {
        let pins = self.lent_entries.borrow();
        let pin = pins.get(&under.0.0)?;
        if core::ptr::eq(pin.bytes, bytes) { pin.record } else { None }
    }

    pub fn new(lent: &'m Lent<D, StoreAlloc>) -> HomeCodeStore<'m, D> {
        let alloc = *lent.alloc();
        let opened_gen = lent.generation();
        let lent_entries = RefCell::new(Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc, capacity: None }));
        let lent_pointers = RefCell::new(Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc, capacity: None }));
        HomeCodeStore {
            lent,
            flight_root: None,
            opened_gen,
            reached: RefCell::new(GuardedVec::new_in(alloc)),
            toolchain: GuardedVec::new_in(alloc),
            lent_entries,
            lent_pointers,
            pending_puts: GuardedVec::new_in(alloc),
            #[cfg(test)]
            use_lent_entries: true,
            #[cfg(any(test, feature = "test-support"))]
            pin_lir_payloads: true,
        }
    }

    pub fn with_flight_home(
        mut self,
        cx: &bstd::Cx,
        home: Option<HomeRoot<'_>>,
    ) -> Self {
        if !cx.is_simulated() && cfg!(any(target_os = "linux", target_os = "macos", windows)) {
            self.flight_root = home.map(HomeRoot::store_dir);
        }
        self
    }

    pub fn flight_root(&self) -> Option<&std::path::Path> {
        self.flight_root.as_deref()
    }

    fn pin_committed(&self, key: CodeKey, cas: CasKey) -> Result<bool, StoreError> {
        if self.lent_entries.borrow().contains_key(&cas.0.0) {
            return Ok(true);
        }
        match self.lent.get_committed(&cas).map_err(|error| refused(key, error))? {
            CommittedLend::Found(lend) if ReservedTag::Code.is(lend.tag) => {
                self.lent_entries.borrow_mut().insert(cas.0.0, PinnedEntry { bytes: lend.bytes, record: None });
            }
            CommittedLend::Found(_) => return Err(StoreError::Failed {
                key, what: "cannot pin a code payload filed under another tag",
            }),
            CommittedLend::Absent => return Err(StoreError::Failed {
                key, what: "a code payload disappeared before it could be pinned",
            }),
            // A point can precede the commit of its target. The pending put
            // will be pinned from its mapping as soon as the commit completes.
            CommittedLend::InArena => return Ok(false),
        }
        Ok(true)
    }

    /// Commits `self.lent` and pins every key in `self.pending_puts` (both `BLZLRS01` / `BZCE`
    /// entries and `BLZLIR02` pre-LTO payloads) into `self.lent_entries` so concurrent GC
    /// sweeping an unrooted mid-walk segment can always be restored by [`Self::ensure_persisted`].
    pub fn commit_and_pin(&mut self, key: CodeKey) -> Result<(), StoreError> {
        self.lent.commit().map_err(|error| refused(key, error))?;
        self.pin_pending()
    }

    fn pin_pending(&mut self) -> Result<(), StoreError> {
        for &cas in self.pending_puts.iter() {
            let key = CodeKey(cas.0);
            if !self.pin_committed(key, cas)? {
                return Err(StoreError::Failed { key, what: "a committed code payload is still in the arena" });
            }
        }
        self.pending_puts.clear();
        Ok(())
    }

    /// Pin pending payloads even if another publisher already committed them.
    pub fn commit_and_pin_if_needed(&mut self, key: CodeKey) -> Result<bool, StoreError> {
        if !self.lent.needs_commit() {
            // The shard barrier can have flushed these payloads already.
            self.pin_pending()?;
            return Ok(false);
        }
        self.commit_and_pin(key)?;
        Ok(true)
    }

    /// Test-only control (rule 23): disables `lent_entries` lookup so the DST oracle proves
    /// mid-walk manifest adoption after concurrent GC causes `MissingEntry` without it.
    #[cfg(test)]
    fn disable_lent_entries_for_test(&mut self) {
        self.use_lent_entries = false;
    }

    /// Test-only control (rule 23): disables pinning `BLZLIR02` payloads in `put_lir_payload` and
    /// `has_and_reach_code`, reproducing mid-walk concurrent-GC `MissingBuiltLir` without it.
    #[cfg(any(test, feature = "test-support"))]
    pub fn disable_lir_pinning_for_test(&mut self) {
        self.pin_lir_payloads = false;
    }

    /// Whether this handle has observed or written any code record or pointer since creation.
    pub fn has_activity(&self) -> bool {
        !self.lent_entries.borrow().is_empty()
            || !self.lent_pointers.borrow().is_empty()
            || !self.pending_puts.is_empty()
            || !self.reached.borrow().is_empty()
            || !self.toolchain.is_empty()
    }

    /// Ensures every cached content entry and pointer observed by this handle is still present in
    /// `lent`'s current manifest (or uncommitted arena under the active lease) before the caller
    /// persists closing roots (`keep_program` / `keep_toolchain`).
    ///
    /// Fast path: when nothing was read or written through this handle, returns `Ok(0)` with zero
    /// disk syscalls. Otherwise, when neither this process nor any concurrent writer flipped since
    /// `HomeCodeStore::new`, returns `Ok(0)` after a single 64-byte `head` generation check. When
    /// a concurrent GC swept a pre-existing unrooted segment and a mid-walk or sync commit adopted
    /// that manifest, rewrites every swept content record (from `lent`'s immutable mmaps in
    /// `lent_entries`) and its pointer association (`lent_pointers`) in deterministic key order
    /// under the active lease so the closing root never has holes.
    pub fn ensure_persisted(&mut self) -> Result<usize, StoreError> {
        if self.lent_entries.borrow().is_empty()
            && self.lent_pointers.borrow().is_empty()
            && self.pending_puts.is_empty()
        {
            return Ok(0);
        }
        let disk_gen = self.lent.head_generation_on_disk().map_err(|error| refused(MANIFEST_KEY, error))?;
        if self.lent.generation() != disk_gen {
            // An empty commit does not adopt a concurrent manifest. Never probe pins
            // against the old view if GC could have swept their segments.
            if !self.lent.needs_commit() {
                return Err(STALE_MANIFEST);
            }
            self.lent.commit().map_err(|error| refused(MANIFEST_KEY, error))?;
            let current = self.lent.head_generation_on_disk().map_err(|error| refused(MANIFEST_KEY, error))?;
            if self.lent.generation() != current {
                return Err(STALE_MANIFEST);
            }
            self.pin_pending()?;
        } else if disk_gen == self.opened_gen {
            return Ok(0);
        }
        let alloc = *self.lent.alloc();
        let mut entries = GuardedVec::with_capacity_in(self.lent_entries.borrow().len(), alloc);
        for (&raw, pin) in self.lent_entries.borrow().iter() {
            entries.push((raw, pin.bytes));
        }
        entries.sort_unstable_by(|a, b| a.0.cmp(&b.0));
        let mut restored = 0usize;
        for &(raw, bytes) in entries.iter() {
            let cas = CasKey(ContentId(raw));
            let code = CodeKey(ContentId(raw));
            match self.lent.tag_of(&cas).map_err(|error| refused(code, error))? {
                Some(tag) if ReservedTag::Code.is(tag) => {}
                Some(_) => return Err(StoreError::Failed { key: code, what: "a record under a code key is filed under another tag than ReservedTag::Code: not a code entry" }),
                None => {
                    if self.lent.uncommitted_bytes() > COMMIT_BYTES {
                        self.commit_and_pin(code)?;
                    }
                    self.lent.put(&cas, Namespace::LOCAL, ReservedTag::Code.tag(), bytes).map_err(|error| refused(code, error))?;
                    restored += 1;
                }
            }
        }
        let mut pointers = GuardedVec::with_capacity_in(self.lent_pointers.borrow().len(), alloc);
        for (&raw, &target) in self.lent_pointers.borrow().iter() {
            pointers.push((raw, target));
        }
        pointers.sort_unstable_by(|a, b| a.0.cmp(&b.0));
        for &(raw, target) in pointers.iter() {
            let cas = CasKey(ContentId(raw));
            let code = CodeKey(ContentId(raw));
            let needs_point = match self.lent.pointed(ReservedTag::Code.tag(), &cas) {
                Ok(Some(cur)) if cur == target => false,
                Ok(Some(_)) | Ok(None) | Err(LentError::TargetGone { .. }) => true,
                Err(error) => return Err(refused(code, error)),
            };
            if needs_point {
                if self.lent.uncommitted_bytes() > COMMIT_BYTES {
                    self.commit_and_pin(code)?;
                }
                self.lent.point(ReservedTag::Code.tag(), &cas, &target).map_err(|error| refused(code, error))?;
                restored += 1;
            }
        }
        Ok(restored)
    }

    /// The toolchain-class keys this run wrote, sorted, each once (the toolchain root's new
    /// index, store/roots.rs `keep_toolchain`).
    pub fn toolchain_made(&self) -> std::vec::Vec<CasKey, StoreAlloc> {
        let mut keys = std::vec::Vec::new_in(*self.lent.alloc());
        keys.extend_from_slice(self.toolchain.as_slice());
        keys.sort_unstable();
        keys.dedup();
        keys
    }

    /// `keys` written as `class` by `key`'s write: the toolchain's set or the program's.
    fn wrote(&mut self, class: CodeClass, key: CodeKey, keys: &[CasKey]) -> Result<(), StoreError> {
        match class {
            CodeClass::Program => self.reach(key, keys),
            CodeClass::Toolchain => extend_root_keys(
                &mut self.toolchain, keys, key,
                "this run made more toolchain records than one index of the toolchain's root holds (blaze-cas INDEX_KEYS_MOST)",
            ),
        }
    }

    /// The keys this run's code reached, sorted, each once (the program root's walk half).
    pub fn reached(&self) -> std::vec::Vec<CasKey, StoreAlloc> {
        let mut keys = std::vec::Vec::new_in(*self.lent.alloc());
        keys.extend_from_slice(self.reached.borrow().as_slice());
        keys.sort_unstable();
        keys.dedup();
        keys
    }

    /// `keys` recorded as reached by `key`'s ask; past [`REACHED_MOST`] (after folding
    /// repeats) refused, naming the key.
    fn reach(&self, key: CodeKey, keys: &[CasKey]) -> Result<(), StoreError> {
        extend_root_keys(
            &mut self.reached.borrow_mut(), keys, key,
            "this run's code reached more records than one index of the program's root holds (blaze-cas INDEX_KEYS_MOST)",
        )
    }

    /// Persists a `BLZLIR02` pre-LTO payload under [`ReservedTag::Code`] (`Namespace::PUBLIC` iff
    /// `class == CodeClass::Toolchain && TRUSTED_BUILDER`, else `Namespace::LOCAL`), committing
    /// via [`Self::commit_and_pin`] if the arena passed `COMMIT_BYTES`, pinning the payload into
    /// `lent_entries` / `pending_puts` so concurrent GC cannot sweep it before closing roots land,
    /// and rooting it under `class` (`keep_program` or `keep_toolchain`) matching `Walk::end`'s
    /// exact classification (Rules 21, 51).
    pub fn put_lir_payload(&mut self, class: CodeClass, key: CodeKey, bytes: &[u8]) -> Result<(), StoreError> {
        #[cfg(any(test, feature = "test-support"))]
        let pin = self.pin_lir_payloads;
        #[cfg(not(any(test, feature = "test-support")))]
        let pin = true;
        if self.lent.uncommitted_bytes() > COMMIT_BYTES {
            if pin {
                self.commit_and_pin(key)?;
            } else {
                self.lent.commit().map_err(|error| refused(key, error))?;
            }
        }
        let cas = CasKey(key.0);
        let ns = if class == CodeClass::Toolchain && crate::TRUSTED_BUILDER {
            Namespace::PUBLIC
        } else {
            Namespace::LOCAL
        };
        let wrote = self.lent.put(&cas, ns, ReservedTag::Code.tag(), bytes).map_err(|error| refused(key, error))?;
        if pin {
            if wrote == Put::Same {
                self.pin_committed(key, cas)?;
            } else {
                self.pending_puts.push(cas);
            }
        }
        self.wrote(class, key, &[cas])
    }

    /// O(1) index-only check whether `key` exists under [`ReservedTag::Code`]: when present,
    /// records `key` as reached so closing GC roots keep the payload alive, pins its committed
    /// mmap slice in `lent_entries` so concurrent GC sweeping an unrooted segment before
    /// `checkpoint_export_roots` can be restored by [`Self::ensure_persisted`], and returns
    /// `Ok(true)`. Returns `Ok(false)` when absent or filed under another tag.
    pub fn has_and_reach_code(&self, key: CodeKey) -> Result<bool, StoreError> {
        #[cfg(any(test, feature = "test-support"))]
        let pin = self.pin_lir_payloads;
        #[cfg(not(any(test, feature = "test-support")))]
        let pin = true;
        let cas = CasKey(key.0);
        match self.lent.tag_of(&cas).map_err(|error| refused(key, error))? {
            Some(tag) if ReservedTag::Code.is(tag) => {
                self.reach(key, &[cas])?;
                if pin {
                    self.pin_committed(key, cas)?;
                }
                Ok(true)
            }
            Some(_) | None => Ok(false),
        }
    }
}

/// The store's refusal for `key` as the ladder's typed error: two values stay `TwoValues`
/// (rule 21); every other stop is `Failed`, naming what the store was doing. Taken by value
/// and matched by variant: the refusal is handled here, never dropped unread by a caller.
fn refused(key: CodeKey, error: LentError) -> StoreError {
    match error {
        LentError::TwoValues { .. } => StoreError::TwoValues { key },
        LentError::Store { doing, .. } => StoreError::Failed { key, what: doing },
        LentError::Arena { .. } => StoreError::Failed { key, what: "the store's arena could not take the entry: its allocator refused" },
        LentError::ArenaReserve { .. } => StoreError::Failed { key, what: "the store's shared arena could not take the entry: its reservation was used up" },
        LentError::NotWritable { .. } => StoreError::Failed { key, what: "the local namespace is not writable by this store" },
        LentError::PointerTag { .. } => StoreError::Failed { key, what: "a code key holds a record where a pointer was asked, or a pointer where an entry was" },
        LentError::PointsAtNothing { .. } => StoreError::Failed { key, what: "a code key was pointed at an entry the store does not hold" },
        LentError::TargetGone { .. } => StoreError::Failed { key, what: "a code key's pointer names an entry the store no longer holds" },
        LentError::TargetTag { .. } => StoreError::Failed { key, what: "a code key's pointer names a record filed under another tag than ReservedTag::Code" },
        LentError::PointerForm { .. } => StoreError::Failed { key, what: "a code key's pointer record does not hold one key" },
    }
}

impl<D: Driver> CodeStore for HomeCodeStore<'_, D> {
    fn get(&self, key: CodeKey) -> Result<Option<&[u8]>, StoreError> {
        #[cfg(test)]
        let use_cache = self.use_lent_entries;
        #[cfg(not(test))]
        let use_cache = true;
        if use_cache {
            if let Some(pin) = self.lent_entries.borrow().get(&key.0.0) {
                return Ok(Some(pin.bytes));
            }
        }
        match self.lent.get(&CasKey(key.0)) {
            Ok(None) => Ok(None),
            Ok(Some(lend)) if ReservedTag::Code.is(lend.tag) => {
                self.reach(key, &[CasKey(key.0)])?;
                self.lent_entries.borrow_mut().insert(key.0.0, PinnedEntry { bytes: lend.bytes, record: None });
                Ok(Some(lend.bytes))
            }
            Ok(Some(_)) => Err(StoreError::Failed { key, what: "a record under a code key is filed under another tag than ReservedTag::Code: not a code entry" }),
            // A code key held as a pointer has no entry under it: its entry is the pointer's
            // target, read through `pointed` (`entry_of` asks it first).
            Err(LentError::PointerTag { .. }) => Ok(None),
            Err(error) => Err(refused(key, error)),
        }
    }

    fn read_entry<'a>(&'a self, under: CodeKey, bytes: &'a [u8]) -> Result<EntryView<'a>, EntryError> {
        let mut pins = self.lent_entries.borrow_mut();
        let Some(pin) = pins.get_mut(&under.0.0).filter(|pin| core::ptr::eq(pin.bytes, bytes)) else {
            // A maker's scratch or a copied entry carries no store proof.
            return EntryView::read(bytes);
        };
        let view = EntryView::read_pinned(pin.bytes, pin.record)?;
        pin.record = Some(view.record.verified_bytes());
        Ok(view)
    }

    fn put(&mut self, class: CodeClass, key: CodeKey, bytes: &[u8]) -> Result<(), StoreError> {
        if self.lent.uncommitted_bytes() > COMMIT_BYTES {
            self.commit_and_pin(key)?;
        }
        let cas = CasKey(key.0);
        let wrote = self.lent.put(&cas, Namespace::LOCAL, ReservedTag::Code.tag(), bytes).map_err(|error| refused(key, error))?;
        if wrote == Put::Same {
            // The store refusing the committed read of the entry it just answered `Same` for is
            // its fault, named with the key (rule 3), never read as "not kept in place".
            self.pin_committed(key, cas)?;
        } else {
            self.pending_puts.push(cas);
        }
        self.wrote(class, key, &[cas])
    }

    /// The content key the code key `key` points at (`Lent::pointed`, the newest commit's
    /// value), its target an entry under [`ReservedTag::Code`]. A target compaction let go of (a
    /// program root that expired, store/roots.rs) is the cache's miss: the instance is built again, put, and `key` pointed anew; that is the
    /// path every miss takes, not another route.
    fn pointed(&self, key: CodeKey) -> Result<Option<CodeKey>, StoreError> {
        #[cfg(test)]
        let use_cache = self.use_lent_entries;
        #[cfg(not(test))]
        let use_cache = true;
        if use_cache && self.lent_entries.borrow().contains_key(&key.0.0) {
            return Ok(None);
        }
        match self.lent.pointed(ReservedTag::Code.tag(),&CasKey(key.0)) {
            // A pointer is kept by naming its name AND its target (blaze-keyed `ReservedTag::Pointer`: reach
            // does not follow a pointer), so both are this run's.
            Ok(Some(target)) => {
                self.reach(key, &[CasKey(key.0), target])?;
                self.pin_committed(key, target)?;
                self.lent_pointers.borrow_mut().insert(key.0.0, target);
                Ok(Some(CodeKey(target.0)))
            }
            Ok(None) => Ok(None),
            Err(LentError::TargetGone { .. }) => Ok(None),
            // A code key that holds a plain entry, no pointer (the thread-local getter's and
            // ender's, put under their code keys by `RecordRun::getter`/`ender`): no target, as
            // `MemoryStore::pointed` answers; `entry_of` then reads the entry under the key.
            Err(LentError::PointerTag { .. }) => Ok(None),
            Err(error) => Err(refused(key, error)),
        }
    }

    /// `key` pointed at the entry put under `content` (`Lent::point`): in the same commit as
    /// that entry, unless a commit came between the two (then the entry is durable first).
    fn point(&mut self, class: CodeClass, key: CodeKey, content: CodeKey) -> Result<(), StoreError> {
        if self.lent.uncommitted_bytes() > COMMIT_BYTES {
            self.commit_and_pin(key)?;
        }
        let target = CasKey(content.0);
        self.lent.point(ReservedTag::Code.tag(),&CasKey(key.0), &target).map_err(|error| refused(key, error))?;
        self.pin_committed(key, target)?;
        self.lent_pointers.borrow_mut().insert(key.0.0, target);
        self.wrote(class, key, &[CasKey(key.0), target])
    }
}

/// Entries kept across processes, keys that move with every input they cover, and the planted
/// keys the store's refusal catches.
#[cfg(test)]
#[path = "code_store_tests.rs"]
mod tests;
