//! A RECORDER WITH OWNERS (lane RH6, "one table of frozen heads a request"): ONE recorder a
//! job, through which many cells are frozen by one shared source ([`super::head::SeededHeads`]),
//! each read kept under the cell whose making read it, so one source can serve many head tasks
//! and each task's read list is still exactly its own.
//!
//! WHO OWNS A READ: a stack of owners. A head task enters its own cell before it asks the source
//! (its own lookups: the item's text, `cell_of`); the source enters each cell it freezes for the
//! length of that freeze's attempt (head.rs `SeededHeads::drive`, innermost last) and leaves it
//! after. A read belongs to the innermost owner when it is offered: the lookups made to FIND
//! another head (its `cell_of`, its members' texts, seeding it from its frozen bytes) belong to
//! the asker; that head's own inner lookups, made while it is frozen, belong to it. A cell
//! frozen once and asked again later reads nothing again: what it read is already its own.
//!
//! BOUNDS (rule 18): each owner keeps at most [`MOST_READS`] distinct reads (as one task's
//! recorder does), at most [`MOST_OWNERS`] owners, the stack at most [`MOST_DEPTH`] deep; past
//! any, every later answer is the typed [`OwnedError`]. A read offered with no owner entered is
//! no one's, so it is refused too ([`OwnedError::Unowned`]): never a read dropped.
//!
//! COST: as [`super::recorder::Recorder`]: a repeat is one compare against the last read or one
//! probe of `seen`; a distinct read one push into its owner's list (one list an owner, amortized).
//!
//! THE PLANT (rule 23, [`Owning::Outermost`]): every read to the OUTERMOST owner on the stack,
//! as one recorder a head task kept before (all of a freeze's needs' reads in the asker's list).
//! owned_reads_tests.rs shows a cell's reads from a shared source equal its reads from a source
//! that froze it alone, and that the plant breaks the equality.

use core::cell::{Cell, RefCell};

use blaze_id::ItemKey;
use blaze_hash::cap::{Map, Set};
use blaze_own::{Alloc, cap::Vec};
use crate::guarded::Covariant;
use blaze_scope::cell_key::BindingKeys;
use blaze_scope::names_cells::{CellSink, NameCell};
use blaze_surface::Namespace;

use super::head::{MOST_MAKING, WANT_BYTES, want_bytes};
use super::recorder::{MOST_READS, ReadSink, ReadsFull, TableRead};
use crate::front2::heads::Want;

/// Who the reads offered now belong to: what a [`super::head::SeededHeads`] tells while it
/// freezes (head.rs `SeededHeadsOpts::owners`).
pub trait ReadOwners {
    /// Discard a provisional cycle member's observations before freezing it again
    /// against completed peers. Neither the owner stack nor refusals change.
    fn restart(&self, cell: Want);
    /// Cell `cell`'s stretch begins (its freeze, or its asker's own lookups): every read offered
    /// until the matching [`ReadOwners::leave`] is its, unless a cell entered inside owns it.
    fn enter(&self, cell: Want);
    /// The innermost stretch ends.
    fn leave(&self);
}

/// The most owners one recorder keeps (rule 18): a job's distinct cells.
pub const MOST_OWNERS: usize = 1 << 20;
/// The deepest owner stack: a head task's own cell, then a source's whole making stack.
pub const MOST_DEPTH: usize = MOST_MAKING + 1;

/// Who a read is kept under: the rule, or the planted bug of the tests.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Owning {
    /// The innermost owner (module docs).
    Each,
    /// PLANTED BUG, for tests only: the outermost owner on the stack takes every read.
    Outermost,
}

/// Why an [`OwnedRecorder`] cannot say an owner's reads (each typed, rule 19).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum OwnedError {
    /// The owner read more than one task's recorder keeps.
    Reads(ReadsFull),
    /// More owners than [`MOST_OWNERS`].
    Owners { most: usize },
    /// An owner entered deeper than [`MOST_DEPTH`].
    Depth { most: usize },
    /// A read offered while no owner was entered, or a leave with none entered: a read that is
    /// no cell's, so every answer after it is refused.
    Unowned,
}

impl core::fmt::Display for OwnedError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            OwnedError::Reads(full) => write!(f, "one cell's freeze: {full}"),
            OwnedError::Owners { most } => write!(f, "the job froze more than {most} cells through one recorder (front2 tables/owned_reads.rs `MOST_OWNERS`)"),
            OwnedError::Depth { most } => write!(f, "the owners of reads were entered more than {most} deep (front2 tables/owned_reads.rs `MOST_DEPTH`)"),
            OwnedError::Unowned => f.write_str("a read was offered while no cell owned it (front2 tables/owned_reads.rs `OwnedError::Unowned`)"),
        }
    }
}

/// What an [`OwnedRecorder`] is made from.
pub struct OwnedRecorderOpts<'a> {
    /// The job's allocator: the lists live there for the job's length.
    pub alloc: Alloc<'a>,
    /// The rule, or the tests' plant.
    pub owning: Owning,
}

/// One owner's reads: distinct, in the order first offered; sorted when asked
/// ([`OwnedRecorder::reads_of`]). Also accumulates per-module 128-bit `ModBloom` masks on
/// [`ReadSink::binding`] so heads/signatures can attach exact reader blooms.
struct Slot<'a> {
    reads: Covariant<'a, Vec<TableRead>>,
    mod_blooms: Covariant<'a, Vec<(ItemKey, u128)>>,
    full: bool,
}

/// A recorder whose reads are kept by owner (module docs).
pub struct OwnedRecorder<'a> {
    alloc: Alloc<'a>,
    owning: Owning,
    /// Each owner's slot, by its want's bytes.
    by_owner: RefCell<Covariant<'a, Map<[u8; WANT_BYTES], u32>>>,
    slots: RefCell<Covariant<'a, Vec<Slot<'a>>>>,
    /// Every (slot, read) kept, for the repeat's O(1) answer.
    seen: RefCell<Covariant<'a, Set<(u32, TableRead)>>>,
    /// The owners entered, innermost last, by slot.
    stack: RefCell<Covariant<'a, Vec<u32>>>,
    /// The (slot, read) offered last: a run of one cell answered by this compare alone.
    last: Cell<Option<(u32, TableRead)>>,
    /// Reads offered, repeats too.
    offered: Cell<u64>,
    /// The recorder's own refusal ([`OwnedError::Owners`], `Depth`, `Unowned`): every answer
    /// after it is refused.
    broken: Cell<Option<OwnedError>>,
    /// The binding reads' cell keys, each derived once whoever owns the read (a key is a
    /// function of the read alone): a names lookup hashes nothing here on a repeat.
    binding_keys: RefCell<BindingKeys<'a>>,
    /// Reusable scratch buffer for sorting one owner's reads in [`OwnedRecorder::reads_of`].
    sort_buf: RefCell<Covariant<'a, Vec<TableRead>>>,
    /// Reusable scratch buffer for delivering one owner's blooms in [`OwnedRecorder::mod_blooms_of`].
    bloom_buf: RefCell<Covariant<'a, Vec<(ItemKey, u128)>>>,
}

impl<'a> OwnedRecorder<'a> {
    pub fn new(o: OwnedRecorderOpts<'a>) -> OwnedRecorder<'a> {
        OwnedRecorder {
            alloc: o.alloc,
            owning: o.owning,
            by_owner: RefCell::new(Covariant::new(Map::new(), o.alloc)),
            slots: RefCell::new(Covariant::new(Vec::new(), o.alloc)),
            seen: RefCell::new(Covariant::new(Set::new(), o.alloc)),
            stack: RefCell::new(Covariant::new(Vec::new(), o.alloc)),
            last: Cell::new(None),
            offered: Cell::new(0),
            broken: Cell::new(None),
            binding_keys: RefCell::new(BindingKeys::new_in(o.alloc)),
            sort_buf: RefCell::new(Covariant::new(Vec::new(), o.alloc)),
            bloom_buf: RefCell::new(Covariant::new(Vec::new(), o.alloc)),
        }
    }

    /// How many binding cell keys it derived: one per distinct binding read.
    pub fn binding_keys_derived(&self) -> u64 {
        self.binding_keys.borrow().derived()
    }

    /// Reads offered so far, repeats too.
    pub fn offered(&self) -> u64 {
        self.offered.get()
    }

    /// How many owners it keeps.
    pub fn owners(&self) -> usize {
        self.slots.borrow().len()
    }

    /// Whether `cell` owns a read (was entered and read something, or was entered at all).
    pub fn has(&self, cell: Want) -> bool {
        self.by_owner.borrow().contains_key(&want_bytes(cell))
    }

    /// The recorder's own refusal, if any ([`OwnedError`]).
    pub fn broken(&self) -> Option<OwnedError> {
        self.broken.get()
    }

    /// Cell `cell`'s reads, each once, sorted (rule 25), given to `each`; none for an owner never
    /// entered. Refused when the recorder broke or the owner's list is past its cap.
    pub fn reads_of(&self, cell: Want, each: &mut dyn FnMut(TableRead)) -> Result<(), OwnedError> {
        if let Some(why) = self.broken.get() {
            return Err(why);
        }
        let Some(at) = self.by_owner.borrow().get().0.get(&want_bytes(cell)).copied() else { return Ok(()) };
        let mut sorted = core::mem::replace(&mut *self.sort_buf.borrow_mut(), Covariant::new(Vec::new(), self.alloc));
        {
            let slots = self.slots.borrow();
            let Some(slot) = usize::try_from(at).ok().and_then(|i| slots.as_slice().get(i)) else {
                *self.sort_buf.borrow_mut() = sorted;
                return Err(OwnedError::Unowned);
            };
            if slot.full {
                *self.sort_buf.borrow_mut() = sorted;
                return Err(OwnedError::Reads(ReadsFull { most: MOST_READS }));
            }
            sorted.clear();
            with alloc = self.alloc {
                sorted.extend_from_slice(&slot.reads);
            }
        }
        sorted.sort_unstable();
        for one in sorted.iter() {
            each(*one);
        }
        sorted.clear();
        if sorted.capacity() <= 4096 {
            *self.sort_buf.borrow_mut() = sorted;
        }
        Ok(())
    }

    /// Cell `cell`'s accumulated per-module 128-bit `ModBloom` masks (from [`ReadSink::binding`]),
    /// sorted by module [`ItemKey`], delivered to `each`; none for an owner never entered.
    pub fn mod_blooms_of(&self, cell: Want, each: &mut dyn FnMut(ItemKey, u128)) -> Result<(), OwnedError> {
        if let Some(why) = self.broken.get() {
            return Err(why);
        }
        let Some(at) = self.by_owner.borrow().get().0.get(&want_bytes(cell)).copied() else { return Ok(()) };
        let mut buf = core::mem::replace(&mut *self.bloom_buf.borrow_mut(), Covariant::new(Vec::new(), self.alloc));
        {
            let slots = self.slots.borrow();
            let Some(slot) = usize::try_from(at).ok().and_then(|i| slots.as_slice().get(i)) else {
                *self.bloom_buf.borrow_mut() = buf;
                return Err(OwnedError::Unowned);
            };
            if slot.full {
                *self.bloom_buf.borrow_mut() = buf;
                return Err(OwnedError::Reads(ReadsFull { most: MOST_READS }));
            }
            buf.clear();
            with alloc = self.alloc {
                buf.extend_from_slice(&slot.mod_blooms);
            }
        }
        for &(module, bits) in buf.iter() {
            each(module, bits);
        }
        buf.clear();
        if buf.capacity() <= 1024 {
            *self.bloom_buf.borrow_mut() = buf;
        }
        Ok(())
    }

    /// The slot of `cell`, made on its first entry.
    fn slot(&self, cell: Want) -> Option<u32> {
        let key = want_bytes(cell);
        if let Some(at) = self.by_owner.borrow().get().0.get(&key).copied() {
            return Some(at);
        }
        let mut slots = self.slots.borrow_mut();
        if slots.len() >= MOST_OWNERS {
            self.broken.set(Some(OwnedError::Owners { most: MOST_OWNERS }));
            return None;
        }
        let Ok(at) = u32::try_from(slots.len()) else {
            self.broken.set(Some(OwnedError::Owners { most: MOST_OWNERS }));
            return None;
        };
        with alloc = self.alloc {
            slots.push(Slot { reads: Covariant::new(Vec::new(), alloc), mod_blooms: Covariant::new(Vec::new(), alloc), full: false });
            self.by_owner.borrow_mut().insert(key, at);
        }
        Some(at)
    }

    /// The slot the read offered now goes to: the innermost owner, or (the plant) the outermost.
    fn owner_now(&self) -> Option<u32> {
        let stack = self.stack.borrow();
        match self.owning {
            Owning::Each => stack.last().copied(),
            Owning::Outermost => stack.first().copied(),
        }
    }
}

impl ReadOwners for OwnedRecorder<'_> {
    fn restart(&self, cell: Want) {
        let Some(owner) = self.by_owner.borrow().get().0.get(&want_bytes(cell)).copied() else { return };
        self.last.set(None);
        let mut slots = self.slots.borrow_mut();
        let Some(slot) = usize::try_from(owner).ok().and_then(|i| slots.as_mut_slice().get_mut(i)) else {
            self.broken.set(Some(OwnedError::Unowned));
            return;
        };
        let mut seen = self.seen.borrow_mut();
        for &read in slot.reads.iter() {
            seen.remove(&(owner, read));
        }
        slot.reads.clear();
        slot.mod_blooms.clear();
        // An overflow still invalidates the proof, even on a discarded pass.
    }

    fn enter(&self, cell: Want) {
        if self.stack.borrow().len() >= MOST_DEPTH {
            self.broken.set(Some(OwnedError::Depth { most: MOST_DEPTH }));
            return;
        }
        // Past a refusal nothing is answered, so nothing need be entered.
        let Some(at) = self.slot(cell) else { return };
        with alloc = self.alloc {
            self.stack.borrow_mut().push(at);
        }
        self.last.set(None);
    }

    fn leave(&self) {
        if self.broken.get().is_some() {
            // A refused enter pushed nothing: the stack stays as it was.
            self.stack.borrow_mut().pop();
            return;
        }
        if self.stack.borrow_mut().pop().is_none() {
            self.broken.set(Some(OwnedError::Unowned));
        }
        self.last.set(None);
    }
}

impl OwnedRecorder<'_> {
    fn record_read<const LIMIT: usize>(&self, read: TableRead, bloom: Option<(ItemKey, u128)>) using alloc: Alloc<'_> {
        self.offered.set(self.offered.get().saturating_add(1));
        if self.broken.get().is_some() {
            return;
        }
        let Some(owner) = self.owner_now() else {
            self.broken.set(Some(OwnedError::Unowned));
            return;
        };
        let one = (owner, read);
        let repeated = self.last.get() == Some(one);
        if repeated && bloom.is_none() {
            return;
        }
        let mut slots = self.slots.borrow_mut();
        let Some(slot) = usize::try_from(owner).ok().and_then(|i| slots.as_mut_slice().get_mut(i)) else {
            self.broken.set(Some(OwnedError::Unowned));
            return;
        };
        if !repeated {
            self.last.set(Some(one));
            let mut seen = self.seen.borrow_mut();
            if slot.reads.len() == LIMIT {
                if !seen.contains(&one) {
                    slot.full = true;
                    return;
                }
            } else if seen.insert(one) {
                slot.reads.push(read);
            }
        }
        // The cap limits distinct reads. A repeat can still widen an exact binding
        // mask when replayed without its spelling, even after another owner's turn.
        if let Some((module, bits)) = bloom {
            match slot.mod_blooms.binary_search_by_key(&module, |&(m, _)| m) {
                Ok(at) => match slot.mod_blooms.as_mut_slice().get_mut(at) {
                    Some(entry) => entry.1 |= bits,
                    None => self.broken.set(Some(OwnedError::Unowned)),
                },
                Err(at) => slot.mod_blooms.insert_shift(at, (module, bits)),
            }
        }
    }
}

impl ReadSink for OwnedRecorder<'_> {
    fn read(&self, read: TableRead) {
        let bloom = match read {
            TableRead::Names(NameCell::Module { module } | NameCell::Binding { module, .. }) => Some((module, u128::MAX)),
            TableRead::Signature { .. }
            | TableRead::Text { .. }
            | TableRead::File { .. }
            | TableRead::Head { .. }
            | TableRead::Impls { .. }
            | TableRead::Names(
                NameCell::Textual { .. }
                | NameCell::Item { .. }
                | NameCell::Expansion { .. }
                | NameCell::Members { .. }
                | NameCell::Variants { .. }
                | NameCell::MemberOf { .. }
                | NameCell::VariantOf { .. }
                | NameCell::Beginning { .. }
                | NameCell::Root { .. }
                | NameCell::Lang { .. }
                | NameCell::Incoherent { .. }
                | NameCell::InternalSymbols { .. }
                | NameCell::Links { .. }
                | NameCell::Exports { .. }
                | NameCell::ImplRows { .. }
                | NameCell::Files { .. }
                | NameCell::Extensions { .. }
                | NameCell::CfgAtoms { .. }
                | NameCell::Whole { .. },
            ) => None,
        };
        with alloc = self.alloc {
            self.record_read::<MOST_READS>(read, bloom);
        }
    }

    fn binding(&self, module: ItemKey, ns: Namespace, name: &str) {
        let key = self.binding_keys.borrow_mut().key(module, ns, name).key;
        let bits = blaze_scope::names_cells::name_bloom_bits(ns, name);
        with alloc = self.alloc {
            self.record_read::<MOST_READS>(TableRead::Names(NameCell::Binding { module, name: key }), Some((module, bits)));
        }
    }
}

impl CellSink for OwnedRecorder<'_> {
    fn put(&self, cell: NameCell) {
        self.read(TableRead::Names(cell));
    }

    fn put_binding(&self, module: ItemKey, ns: Namespace, name: &str) {
        ReadSink::binding(self, module, ns, name);
    }
}

/// Two recorders entered and left as one (a freeze's names reads and its constants'
/// evaluation's, kept apart as blaze-cli engine_head_consts.rs keeps them).
pub struct BothOwners<'r, 'a> {
    pub names: &'r OwnedRecorder<'a>,
    pub evals: &'r OwnedRecorder<'a>,
}

impl ReadOwners for BothOwners<'_, '_> {
    fn restart(&self, cell: Want) {
        self.names.restart(cell);
        self.evals.restart(cell);
    }

    fn enter(&self, cell: Want) {
        self.names.enter(cell);
        self.evals.enter(cell);
    }

    fn leave(&self) {
        self.names.leave();
        self.evals.leave();
    }
}

#[cfg(test)]
mod mod_bloom_tests {
    use super::{
        BothOwners, Covariant, ItemKey, NameCell, Namespace, OwnedError, OwnedRecorder,
        OwnedRecorderOpts, Owning, ReadOwners, ReadSink, TableRead, Vec, Want,
    };
    use blaze_id::ContentId;
    use blaze_scope::names_cells::name_bloom_bits;

    fn key(id: u8) -> ItemKey {
        let mut bytes = [0u8; 32];
        bytes[0] = 0x11;
        bytes[16] = id;
        ItemKey(ContentId(bytes))
    }

    #[test]
    fn restarting_a_cycle_member_replaces_only_its_own_observations() {
        let alloc = blaze_own::testing::heap().alloc();
        let recorder = || OwnedRecorder::new(OwnedRecorderOpts { alloc, owning: Owning::Each });
        let names = recorder();
        let evals = recorder();
        let both = BothOwners { names: &names, evals: &evals };
        let owner = Want::Adt(key(1));
        let peer = Want::Adt(key(2));
        let shared = TableRead::Text { key: key(3) };
        let module = key(4);
        both.enter(peer);
        names.read(shared);
        evals.binding(module, Namespace::Types, "Peer");
        both.enter(owner);
        names.read(TableRead::Text { key: key(5) });
        names.read(shared);
        evals.read(TableRead::Names(NameCell::Module { module }));
        both.restart(owner);
        names.read(shared);
        evals.binding(module, Namespace::Types, "Final");
        both.leave();
        both.leave();

        for (cell, spelling) in [(owner, "Final"), (peer, "Peer")] {
            let mut count = 0;
            crate::must_ok(names.reads_of(cell, &mut |read| {
                assert_eq!(read, shared);
                count += 1;
            }), "names");
            assert_eq!(count, 1);
            let mut bloom = None;
            crate::must_ok(evals.mod_blooms_of(cell, &mut |m, bits| bloom = Some((m, bits))), "evals");
            assert_eq!(bloom, Some((module, name_bloom_bits(Namespace::Types, spelling))));
        }
    }

    #[test]
    fn replay_at_read_limit_widens_bloom_across_owner_switches() {
        let alloc = blaze_own::testing::heap().alloc();
        let rec = OwnedRecorder::new(OwnedRecorderOpts { alloc, owning: Owning::Each });
        let module = key(10);
        let name = rec.binding_keys.borrow_mut().key(module, Namespace::Types, "Foo").key;
        let read = TableRead::Names(NameCell::Binding { module, name });
        for (owner, switch) in [(Want::Adt(key(1)), false), (Want::Adt(key(2)), true)] {
            rec.enter(owner);
            rec.binding(module, Namespace::Types, "Foo");
            if switch {
                rec.enter(Want::Fn(key(3)));
                rec.binding(module, Namespace::Types, "Foo");
                rec.leave();
            }
            with alloc = alloc {
                rec.record_read::<1>(read, Some((module, u128::MAX)));
            }
            let mut bloom = None;
            crate::must_ok(rec.mod_blooms_of(owner, &mut |m, bits| bloom = Some((m, bits))), "repeat fits");
            assert_eq!(bloom, Some((module, u128::MAX)));
            with alloc = alloc {
                rec.record_read::<1>(TableRead::Text { key: module }, None);
            }
            rec.restart(owner);
            assert!(matches!(rec.reads_of(owner, &mut |_| {}), Err(OwnedError::Reads(_))));
            rec.leave();
        }
    }

    #[test]
    fn owned_recorder_accumulates_isolated_per_owner_mod_blooms() {
        let alloc = blaze_own::testing::heap().alloc();
        let rec = OwnedRecorder::new(OwnedRecorderOpts { alloc, owning: Owning::Each });
        let outer = Want::Fn(key(1));
        let inner = Want::Adt(key(2));
        let m1 = key(10);
        let m2 = key(20);

        rec.enter(outer);
        rec.binding(m2, Namespace::Types, "Foo");
        rec.enter(inner);
        rec.binding(m1, Namespace::Values, "bar");
        rec.binding(m1, Namespace::Types, "Baz");
        rec.leave();
        rec.binding(m1, Namespace::Types, "OuterOnly");
        rec.leave();

        let mut outer_blooms = Covariant::new(Vec::new(), alloc);
        crate::must_ok(rec.mod_blooms_of(outer, &mut |m, b| with alloc = alloc { outer_blooms.push((m, b)) }), "outer blooms");
        assert_eq!(outer_blooms.len(), 2);
        assert_eq!(outer_blooms[0], (m1, name_bloom_bits(Namespace::Types, "OuterOnly")));
        assert_eq!(outer_blooms[1], (m2, name_bloom_bits(Namespace::Types, "Foo")));

        let mut inner_blooms = Covariant::new(Vec::new(), alloc);
        crate::must_ok(rec.mod_blooms_of(inner, &mut |m, b| with alloc = alloc { inner_blooms.push((m, b)) }), "inner blooms");
        assert_eq!(inner_blooms.len(), 1);
        assert_eq!(
            inner_blooms[0],
            (m1, name_bloom_bits(Namespace::Values, "bar") | name_bloom_bits(Namespace::Types, "Baz"))
        );

        // Planted control: `Owning::Outermost` collapses inner blooms onto `outer`.
        let planted = OwnedRecorder::new(OwnedRecorderOpts { alloc, owning: Owning::Outermost });
        planted.enter(outer);
        planted.enter(inner);
        planted.binding(m1, Namespace::Values, "bar");
        planted.leave();
        planted.leave();
        let mut p_outer = Covariant::new(Vec::new(), alloc);
        let mut p_inner = Covariant::new(Vec::new(), alloc);
        crate::must_ok(planted.mod_blooms_of(outer, &mut |m, b| with alloc = alloc { p_outer.push((m, b)) }), "planted outer");
        crate::must_ok(planted.mod_blooms_of(inner, &mut |m, b| with alloc = alloc { p_inner.push((m, b)) }), "planted inner");
        assert_eq!(p_outer.as_slice(), &[(m1, name_bloom_bits(Namespace::Values, "bar"))]);
        assert!(p_inner.is_empty());
    }
}
