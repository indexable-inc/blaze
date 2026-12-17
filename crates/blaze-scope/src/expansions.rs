//! One crate's expansions kept between solves ([`crate::crate_scope::Kept::expansions`]): the
//! earlier solve's set read in place, and what this solve found again or expanded.
//!
//! A crate solved again after an edit expands only the calls the edit moved: a call's key is
//! the ONE key of an expansion, [`blaze_expand::call_key`] (the expander's code, the
//! definition's content and site, the call's tokens as shaped: the lowering keys a body's call
//! by the same function, so one call is one key in both layers), made once the call is lexed
//! and shaped and before it is expanded, found in the earlier set by a binary search, and its
//! read list (the cfg atoms the item walk asked, the expansion's own reads) asked again before
//! the kept expansion is taken. What is
//! taken is the [`blaze_expand::Expansion`]'s record read back: the same value a fresh
//! expansion gives, so everything after it (the render, the outline, the lowering) does not
//! know which it got.
//!
//! The driver's duty is three lines around one crate's solve: [`KeptExpansions::open`] with
//! what [`crate::crate_scope::Kept::expansions`] gave, the value handed to the solve (it
//! reaches `expand_decls` as a field of its `Base`), and [`KeptExpansions::record`] given to
//! [`crate::crate_scope::Kept::expansions_made`] after a solve that finished.
//!
//! Not kept, each counted in [`KeptCounts::unkept`]: a function-like builtin's call (its work
//! IS its reads: files, the environment, the calls nested in its input), and an expansion
//! with a read that cannot be asked again by its subject ([`blaze_expand::Reads::askable`]: a
//! proc macro's sandbox reads). They are expanded again each solve, as before.

use core::sync::atomic::{AtomicUsize, Ordering};

use crate::sync_shim::Lock;
use blaze_expand::{Call, CallKey, Expansion, MacroDefinition, SourceIndexes};
use blaze_expand::kept::{KeptError, KeptSet, SetEntry, SetSource, write_set};
use blaze_id::ContentId;
use blaze_ids::producer::{Expander, ProducerId};
use blaze_own::{Alloc, Arena, Bump};
use crate::guarded::GuardedVec;

/// One of this solve's expansions: found in the earlier set (its index there), or made now
/// (its entry's bytes, [`blaze_expand::kept::write_entry`]'s).
#[derive(Clone, Copy)]
enum Now<'a> {
    Found(usize),
    Made(&'a [u8]),
}

/// A read-only answer from the previous solve.
pub(crate) enum Lookup<'a> {
    Missing,
    Moved,
    Found { earlier_idx: usize, expansion: Expansion<'a> },
    Serial,
}

/// A worker's pending contribution to the crate's kept set and counters.
#[derive(Clone, Copy)]
pub(crate) enum KeptPar<'a> {
    None,
    Moved,
    Found { key: CallKey, earlier_idx: usize },
    Made { key: CallKey, entry_bytes: &'a [u8], moved: bool },
    Unkept { moved: bool },
}

pub(crate) fn encode<'a>(
    key: Option<CallKey>,
    moved: bool,
    asked: &blaze_expand::kept::Asked<'_>,
    asked_fits: bool,
    expansion: &Expansion<'_>,
    def: &MacroDefinition<'_>,
    call: &Call<'_>,
    scratch: Arena<'_>,
    home: Bump<'a>,
) -> KeptPar<'a> {
    if let Some(key) = key {
        if !asked_fits || expansion.reads.askable().is_err() {
            return KeptPar::Unkept { moved };
        }
        let sources = SourceIndexes::of(def, call, scratch.alloc());
        if let Ok(entry) = blaze_expand::kept::write_entry(scratch, asked, expansion, &sources.maps()) {
            return KeptPar::Made { key, entry_bytes: home.alloc_slice_copy(&entry), moved };
        }
    }
    KeptPar::Unkept { moved }
}

/// What one solve did with its kept expansions.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct KeptCounts {
    /// Calls answered from the earlier set: nothing lexed, nothing run.
    pub found: usize,
    /// Calls expanded and kept.
    pub made: usize,
    /// Calls whose key was in the earlier set but whose read list is answered otherwise today.
    pub moved: usize,
    /// Calls expanded and not kept (the module docs say which).
    pub unkept: usize,
}

/// The planted bug of the tests: a key made without the definition's content (so two derives
/// of one item share a key).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Planted {
    None,
    KeyWithoutTheDefinition,
}

/// One crate's kept expansions for one solve. Shared by the fill's threads: the lock is held
/// for a push, never across an expansion.
pub struct KeptExpansions<'k, 'a> {
    /// The expander whose expansions this set holds (decision D105): every key it files or
    /// finds is `kept_key(expander, call)`. `None` exactly when nothing is kept.
    expander: Option<ProducerId<Expander>>,
    earlier: Option<KeptSet<'k>>,
    // A damaged lazy entry invalidates the whole pending set. Resolve the call
    // afresh, but surface the first error at record() before publishing anything.
    now: Lock<Result<GuardedVec<'a, (CallKey, Now<'a>)>, KeptError>>,
    found: AtomicUsize,
    made: AtomicUsize,
    moved: AtomicUsize,
    unkept: AtomicUsize,
    planted: Planted,
}

impl<'k, 'a> KeptExpansions<'k, 'a> {
    /// Nothing kept and nothing collected: a solve with no [`crate::crate_scope::Kept`], or one
    /// that keeps no expansions. No key is made for any call.
    pub fn none(alloc: Alloc<'a>) -> KeptExpansions<'k, 'a> {
        KeptExpansions {
            expander: None,
            earlier: None,
            now: Lock::new("names.kept_expansions.now", Ok(GuardedVec::new_in(alloc))),
            found: AtomicUsize::new(0),
            made: AtomicUsize::new(0),
            moved: AtomicUsize::new(0),
            unkept: AtomicUsize::new(0),
            planted: Planted::None,
        }
    }

    /// A solve that keeps the expansions `expander` makes, with the crate's `earlier` set when
    /// one was kept (aligned to [`blaze_expand::kept::ALIGN`] bytes; its table is checked here,
    /// once). An earlier set made by another expander finds nothing: its keys hold that one.
    pub fn open(expander: ProducerId<Expander>, earlier: Option<&'k [u8]>, alloc: Alloc<'a>) -> Result<KeptExpansions<'k, 'a>, KeptError> {
        // A set of an earlier layout is detected by its magic and rebuilt by this solve (an old
        // home after an upgrade), never read as this one.
        let earlier = match earlier.map(KeptSet::open) {
            Some(Ok(set)) => Some(set),
            Some(Err(KeptError::OldForm)) | None => None,
            Some(Err(error)) => return Err(error),
        };
        Ok(KeptExpansions { expander: Some(expander), earlier, ..KeptExpansions::none(alloc) })
    }

    /// [`KeptExpansions::open`] with a planted bug, for the test that must catch it.
    pub fn open_planted(
        expander: ProducerId<Expander>,
        earlier: Option<&'k [u8]>,
        planted: Planted,
        alloc: Alloc<'a>,
    ) -> Result<KeptExpansions<'k, 'a>, KeptError> {
        Ok(KeptExpansions { planted, ..KeptExpansions::open(expander, earlier, alloc)? })
    }

    /// The key `call`'s expansion is kept under: the call's key and this set's expander.
    fn kept(&self, call: CallKey) -> Result<CallKey, KeptError> {
        let expander = self.expander.ok_or(KeptError::Table { what: "a key without an expander", index: 0 })?;
        Ok(blaze_expand::kept_key(expander, call))
    }

    /// Whether this solve keeps expansions at all: when not, no call's key is made.
    pub fn keeps(&self) -> bool {
        self.expander.is_some()
    }

    pub(crate) fn planted(&self) -> Planted {
        self.planted
    }

    /// What this solve found, made, found moved and did not keep, so far.
    pub fn counts(&self) -> KeptCounts {
        KeptCounts {
            found: self.found.load(Ordering::Relaxed),
            made: self.made.load(Ordering::Relaxed),
            moved: self.moved.load(Ordering::Relaxed),
            unkept: self.unkept.load(Ordering::Relaxed),
        }
    }

    fn push(&self, key: CallKey, now: Now<'a>) {
        let keyed = self.kept(key);
        let mut pending = self.now.lock();
        if let Ok(list) = &mut *pending {
            match keyed {
                Ok(key) => list.push((key, now)),
                Err(error) => *pending = Err(error),
            }
        }
    }

    /// The earlier solve's entry under `key`, opened, with its index for [`Self::found`].
    pub(crate) fn find(&self, key: &CallKey) -> Result<Option<(usize, SetEntry<'k>)>, KeptError> {
        let Some(set) = self.earlier else { return Ok(None) };
        match set.position(&self.kept(*key)?) {
            Some(index) => Ok(Some((index, set.entry(index)?))),
            None => Ok(None),
        }
    }

    /// Validate an earlier entry without counting a hit. A malformed entry
    /// invalidates publication even when this worker retries the call serially.
    pub(crate) fn lookup<'b>(
        &self,
        key: CallKey,
        _name: &str,
        cfg_atom: impl Fn(&str, Option<&str>) -> bool,
        hold: impl FnOnce(&Expansion<'_>) -> Option<bool>,
        alloc: Alloc<'b>,
    ) -> Lookup<'b> {
        let invalid = |error| {
            let mut pending = self.now.lock();
            if pending.is_ok() {
                *pending = Err(error);
            }
            Lookup::Moved
        };
        let (earlier_idx, entry) = match self.find(&key) {
            Ok(Some(found)) => found,
            Ok(None) => return Lookup::Missing,
            Err(error) => return invalid(error),
        };
        if !entry.asked().all(|asked| cfg_atom(asked.name, asked.value) == asked.answer) {
            return Lookup::Moved;
        }
        let expansion = match entry.expansion(alloc) {
            Ok(expansion) => expansion,
            Err(_) => return invalid(KeptError::Unreadable { key }),
        };
        let held = if expansion.reads.list().is_empty() { Some(true) } else { hold(&expansion) };
        match held {
            Some(true) => Lookup::Found { earlier_idx, expansion },
            Some(false) => Lookup::Moved,
            None => Lookup::Serial,
        }
    }

    pub(crate) fn commit(&self, pending: KeptPar<'a>) {
        match pending {
            KeptPar::None => {}
            KeptPar::Moved => self.moved(),
            KeptPar::Found { key, earlier_idx } => self.found(key, earlier_idx),
            KeptPar::Made { key, entry_bytes, moved } => {
                if moved {
                    self.moved();
                }
                self.made(key, entry_bytes);
            }
            KeptPar::Unkept { moved } => {
                if moved {
                    self.moved();
                }
                self.unkept();
            }
        }
    }

    /// The entry at `index` of the earlier set answered the call of `key`: it is this solve's
    /// too.
    pub(crate) fn found(&self, key: CallKey, index: usize) {
        self.found.fetch_add(1, Ordering::Relaxed);
        self.push(key, Now::Found(index));
    }

    /// The call of `key` was expanded: `entry` is its bytes.
    pub(crate) fn made(&self, key: CallKey, entry: &'a [u8]) {
        self.made.fetch_add(1, Ordering::Relaxed);
        self.push(key, Now::Made(entry));
    }

    /// An entry under a call's key was not taken: its read list is answered otherwise today.
    pub(crate) fn moved(&self) {
        self.moved.fetch_add(1, Ordering::Relaxed);
    }

    /// A call was expanded and is not kept.
    pub(crate) fn unkept(&self) {
        self.unkept.fetch_add(1, Ordering::Relaxed);
    }

    /// This solve's set, in `alloc`: every expansion it found again or made, sorted by key, so
    /// the bytes are the same whatever order the fill's threads expanded in (rule 25). Two
    /// expansions under one key with different bytes are refused ([`KeptError::TwoValues`]).
    pub fn record<'b>(&self, alloc: Alloc<'b>) -> Result<blaze_expand::GuardedVec<'b, u8>, KeptError> {
        let pending = self.now.lock();
        let list = pending.as_ref().map_err(|error| *error)?;
        let mut entries: GuardedVec<'b, (CallKey, SetSource<'_>)> = GuardedVec::with_capacity_in(list.len(), alloc);
        for &(key, now) in list.iter() {
            let source = match (now, self.earlier) {
                (Now::Made(bytes), _) => SetSource::Entry(bytes),
                (Now::Found(index), Some(set)) if index < set.len() => SetSource::Kept(set.entry(index)?),
                (Now::Found(index), Some(_) | None) => return Err(KeptError::EntryEnd { index }),
            };
            entries.push((key, source));
        }
        write_set(&mut entries, alloc)
    }
}

/// The digest domain of an expansion's text (a file's is its `SourceFile::id`).
const EXPANSION_DOMAIN: &str = "blaze-scope expansion text 1";

/// The content id of an expansion's text, as an expansion row holds it.
pub fn expansion_id(text: &str) -> ContentId {
    ContentId::of(EXPANSION_DOMAIN, text.as_bytes())
}

#[cfg(test)]
#[test]
fn a_missing_expander_refuses_the_whole_pending_set() {
    let alloc = Alloc::global();
    let kept = KeptExpansions::none(alloc);
    kept.made(CallKey(ContentId::default()), &[]);
    assert!(matches!(kept.record(alloc), Err(KeptError::Table { .. })));
}

#[cfg(all(feature = "records", feature = "parallel"))]
pub mod verification {
    use super::{ContentId, Lock};
    use blaze_hash::shared::InsertCapped;
    use blaze_lock::ReadLock;
    use blaze_own::{Arc, SharedAlloc, String};

    type Heap = SharedAlloc<'static>;
    type Proofs = blaze_lock::SharedMap<ContentId, Lock<Option<String<Heap>>>, Heap>;

    // Consecutive builds can overlap indefinitely. Bound both metadata (including
    // unsuccessful checks) and retained text (at most 64 MiB across all shards).
    const MAX_PROOFS: usize = 8192;
    const MAX_TEXT_BYTES: usize = 8192;

    // Items readers are created independently of the head importer and can ask for
    // text before the first import. Overlapping requests can share exact byte proofs.
    // The last request detaches the table, even if a reader is finishing a lookup.
    static ACTIVE: ReadLock<Option<(usize, Arc<Proofs, Heap>)>> =
        ReadLock::new("scope.active expansion proofs", None);

    /// Keep expansion proofs available across the request's independent stretches.
    #[must_use]
    pub struct Request {
        _private: (),
    }

    impl Request {
        pub fn new(alloc: Heap) -> Self {
            let mut active = ACTIVE.write();
            let entry = active.get_or_insert_with(|| {
                let proofs = Proofs::new_in("scope.verified expansion texts", alloc);
                (0, Arc::new_in(proofs, alloc))
            });
            entry.0 += 1;
            Self { _private: () }
        }
    }

    impl Drop for Request {
        fn drop(&mut self) {
            let mut active = ACTIVE.write();
            // Only the final request detaches the table. Retire it outside the lock.
            if let Some((count, _)) = active.as_mut() {
                if *count > 1 {
                    *count -= 1;
                    return;
                }
                let retired = active.take();
                drop(active);
                drop(retired);
            }
        }
    }

    pub(crate) fn check(saw: ContentId, text: &str, on_hash: impl FnOnce()) -> ContentId {
        let hash = || {
            on_hash();
            super::expansion_id(text)
        };
        if text.len() > MAX_TEXT_BYTES {
            return hash();
        }
        let current = ACTIVE.read().as_ref().map(|(_, proofs)| Arc::clone(proofs));
        let Some(proofs) = current else { return hash() };
        let entries = proofs.pin();
        let slot = match entries.insert_if_under_cap(saw, Lock::new("scope.expansion proof", None), MAX_PROOFS) {
            Ok(slot) => slot,
            Err(InsertCapped::Occupied(entry)) => entry.current,
            Err(InsertCapped::Full(_)) => return hash(),
        };
        let mut held = slot.lock();
        // Neither the directory id nor a recycled loader address proves these bytes.
        if held.as_ref().map_or(false, |old| old.as_str() == text) {
            return saw;
        }
        let found = hash();
        if found == saw {
            *held = Some(String::from_str_in(text, *Arc::allocator(&proofs)));
        }
        found
    }
}
