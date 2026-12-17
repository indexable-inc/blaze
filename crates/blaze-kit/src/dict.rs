//! [`Dict<C, K, A>`]: a dictionary column builder: each row's value is given a dense code `C` (a
//! typed 32-bit id) in order of first sight, the distinct values kept once in code order. What
//! a dictionary page and its keys are made from (blaze-parquet writes them; blaze-columns'
//! `Column::dict` takes the keys and values), and what an interner of names is.
//!
//! The lookup is the crate's own open-addressing table of `(hash, code)` slots, linear probing,
//! on blaze-hash's fixed hasher: blaze-hash's `IndexSet` has no fallible insert, and here every
//! insert has a `try_` form that leaves the dictionary as it was.
//!
//! # Floor
//!
//! A row is its code: 4 bytes. A distinct value is itself once plus one 8-byte slot at a load
//! of at most 3/4 (between 10.7 and 21.3 bytes of slots a value, by where the power of two
//! falls). A push hashes once and reads one slot line, plus the value compared on a hash match
//! (a second line); a probe past one slot is rare at that load. Growth rehashes from the kept
//! hashes, reading no value.
//!
//! # Measured
//!
//! `examples/codec.rs` compares a push against `blaze_hash::HashMap` (the same FixedState hash,
//! hashbrown's layout) and std's SipHash map, each building the codes and values too. Against
//! blaze-hash's map: not yet measured.

#![forbid(unsafe_code)]

use core::alloc::Allocator;
use core::{
    any::type_name,
    hash::{BuildHasher, Hash},
    marker::PhantomData,
};

use blaze_hash::FixedState;
use blaze_int::Int;
use blaze_own::{AllocFailure, Erased, Refused, Vec, cap};

use crate::{
    error::{fail, overflow},
    id::Id,
    plant::{self, Plant},
    table::{MOST, TableWords},
};

/// An empty slot.
const EMPTY: u64 = u64::MAX;

/// The fewest slots a table has once it has any.
const MIN_SLOTS: usize = 8;

/// A dictionary of `K` with codes `C`, in `A` (see the module).
pub struct Dict<C: Id, K: Hash + Eq, A: Allocator + Clone> {
    values: Vec<K, A>,
    codes: Vec<C, A>,
    /// `hash32 << 32 | code`, or [`EMPTY`]; a power of two long.
    slots: TableWords<A>,
    _code: PhantomData<fn(C) -> C>,
}

#[inline]
fn hash32<K: Hash + ?Sized>(value: &K) -> u32 {
    // The low half: the slot index is its low bits.
    FixedState.hash_one(value).truncate_to::<u32>()
}

/// Visit each slot at most once, including when the table has no empty slot.
#[inline]
fn probes(hash: u32, slots: usize) -> impl Iterator<Item = usize> {
    let start = blaze_int::idx(hash) & slots.saturating_sub(1);
    (start..slots).chain(0..start)
}

impl<C: Id, K: Hash + Eq, A: Allocator + Clone> Dict<C, K, A> {
    /// An empty dictionary; allocates nothing until a row comes.
    pub fn new_in(alloc: A) -> Dict<C, K, A> {
        Dict {
            values: Vec::new_in(alloc.clone()),
            codes: Vec::new_in(alloc.clone()),
            slots: TableWords { words: cap::Vec::new(), alloc },
            _code: PhantomData,
        }
    }

    /// Rows pushed.
    pub fn len(&self) -> usize {
        self.codes.len()
    }

    pub fn is_empty(&self) -> bool {
        self.codes.is_empty()
    }

    /// Distinct values.
    pub fn distinct(&self) -> usize {
        self.values.len()
    }

    /// Each row's code.
    pub fn codes(&self) -> &[C] {
        &self.codes
    }

    /// The distinct values, in code order.
    pub fn values(&self) -> &[K] {
        &self.values
    }

    /// The value of `code`, if it is in this dictionary's domain.
    pub fn value(&self, code: C) -> Option<&K> {
        self.values.get(code.index())
    }

    /// The code of `value`, when it was pushed.
    pub fn code_of(&self, value: &K) -> Option<C> {
        match self.find(hash32(value), value) {
            Ok(code) => Some(code),
            Err(_) => None,
        }
    }

    /// On a miss, return the empty slot, or None if there is no room.
    #[inline]
    fn find<Q: Eq + ?Sized>(&self, hash: u32, value: &Q) -> Result<C, Option<usize>>
    where
        K: core::borrow::Borrow<Q>,
    {
        for at in probes(hash, self.slots.words.len()) {
            let Some(&slot) = self.slots.words.get(at) else { return Err(None) };
            if slot == EMPTY {
                return Err(Some(at));
            }
            if (slot >> 32).truncate_to::<u32>() == hash {
                let raw = slot.truncate_to::<u32>();
                if let Some(stored) = self.values.get(blaze_int::idx(raw)) {
                    if stored.borrow() == value {
                        return Ok(C::from_u32(raw));
                    }
                }
            }
        }
        Err(None)
    }

    /// Double the table using the stored hashes, publishing only after all codes fit.
    fn try_rehash(&mut self) -> Result<(), AllocFailure> {
        let old = self.slots.words.len();
        let slots = old.checked_mul(2).ok_or_else(|| overflow(type_name::<Self>(), old, old))?.max(MIN_SLOTS);
        let alloc = self.slots.alloc.clone();
        let erased = Erased::new(&alloc);
        let words = with alloc = erased.handle() { cap::Vec::try_from_elem(EMPTY, slots) }?;
        let mut table = TableWords { words, alloc };
        for &slot in self.slots.words.iter().filter(|&&slot| slot != EMPTY) {
            let hash = (slot >> 32).truncate_to::<u32>();
            let at = probes(hash, slots)
                .find(|&at| table.words.get(at) == Some(&EMPTY))
                .ok_or_else(|| overflow(type_name::<Self>(), slots, 1))?;
            *table.words.get_mut(at).ok_or_else(|| overflow(type_name::<Self>(), at, 1))? = slot;
        }
        self.slots = table;
        Ok(())
    }

    /// Pushes a row of `value`; its code, new when the value is. Refused with the value back
    /// and nothing changed.
    pub fn try_push(&mut self, value: K) -> Result<C, Refused<K>> {
        let hash = hash32(&value);
        if let Err(why) = self.codes.try_reserve(1) {
            return Err(Refused { value, why });
        }
        if let Ok(code) = self.find(hash, &value) {
            self.codes.push(code);
            return Ok(code);
        }
        let len = self.values.len();
        let raw = match len.narrow::<u32>() {
            Ok(raw) if raw < MOST => raw,
            Ok(_) | Err(_) => return Err(Refused { value, why: overflow(type_name::<Self>(), len, 1) }),
        };
        if let Err(why) = self.values.try_reserve(1) {
            return Err(Refused { value, why });
        }
        // Grow past a load of 3/4.
        if len >= self.slots.words.len() / 4 * 3 {
            if let Err(why) = self.try_rehash() {
                return Err(Refused { value, why });
            }
        }
        let at = match self.find(hash, &value) {
            Err(Some(at)) => at,
            Err(None) => return Err(Refused { value, why: overflow(type_name::<Self>(), self.slots.words.len(), 1) }),
            Ok(code) => {
                // Equality can change between probes for keys with interior mutability.
                self.codes.push(code);
                return Ok(code);
            }
        };
        let raw = if plant::on(Plant::DictReusesCode) && raw > 0 { raw - 1 } else { raw };
        let code = C::from_u32(raw);
        let Some(slot) = self.slots.words.get_mut(at) else {
            return Err(Refused { value, why: overflow(type_name::<Self>(), at, 1) });
        };
        *slot = (u64::from(hash) << 32) | u64::from(raw);
        if blaze_int::idx(raw) == len {
            self.values.push(value);
        }
        self.codes.push(code);
        Ok(code)
    }

    /// Pushes a row of the value `key` names, made by `own` only when it is new: a text
    /// column's `&str` against `String` values, with nothing made for a row already seen. `K`'s
    /// hash and equality are `Q`'s (what `Borrow` promises). Refused with nothing changed.
    /// If `own` returns a different key, the row uses that value and its own hash.
    pub fn try_push_by<Q: Hash + Eq + ?Sized>(
        &mut self,
        key: &Q,
        own: impl FnOnce(&Q) -> Result<K, AllocFailure>,
    ) -> Result<C, AllocFailure>
    where
        K: core::borrow::Borrow<Q>,
    {
        let hash = hash32(key);
        self.codes.try_reserve(1)?;
        if let Ok(code) = self.find(hash, key) {
            self.codes.push(code);
            return Ok(code);
        }
        let len = self.values.len();
        let raw = match len.narrow::<u32>() {
            Ok(raw) if raw < MOST => raw,
            Ok(_) | Err(_) => return Err(overflow(type_name::<Self>(), len, 1)),
        };
        self.values.try_reserve(1)?;
        if len >= self.slots.words.len() / 4 * 3 {
            self.try_rehash()?;
        }
        let value = own(key)?;
        if <K as core::borrow::Borrow<Q>>::borrow(&value) != key {
            return self.try_push(value).map_err(|refused| refused.why);
        }
        let code = C::from_u32(raw);
        let at = match self.find(hash, key) {
            Err(Some(at)) => at,
            Err(None) => return Err(overflow(type_name::<Self>(), self.slots.words.len(), 1)),
            Ok(existing) => {
                self.codes.push(existing);
                return Ok(existing);
            }
        };
        let slot = self.slots.words.get_mut(at).ok_or_else(|| overflow(type_name::<Self>(), at, 1))?;
        *slot = (u64::from(hash) << 32) | u64::from(raw);
        self.values.push(value);
        self.codes.push(code);
        Ok(code)
    }

    /// [`Dict::try_push`], panicking with the refusal.
    pub fn push(&mut self, value: K) -> C {
        match self.try_push(value) {
            Ok(code) => code,
            Err(refused) => fail(refused.why),
        }
    }

    /// Empties the dictionary, keeping its room.
    pub fn clear(&mut self) {
        self.codes.clear();
        self.slots.words.iter_mut().for_each(|slot| *slot = EMPTY);
        // Even a panicking destructor must not leave a slot pointing into cleared storage.
        self.values.clear();
    }
}

#[cfg(test)]
#[test]
fn colliding_keys_survive_a_full_probe_and_growth() {
    #[derive(PartialEq, Eq)]
    struct Key(u32);

    impl Hash for Key {
        fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
            state.write_u32(0);
        }
    }

    // Construct a full table directly since normal pushes grow at 3/4 load.
    let mut dict: Dict<u32, Key, _> = Dict::new_in(&blaze_own::testing::TestHeap);
    let hash = hash32(&Key(0));
    for raw in 0..8u32 {
        dict.values.push(Key(raw));
        dict.codes.push(raw);
        let erased = Erased::new(&dict.slots.alloc);
        with alloc = erased.handle() { dict.slots.words.push((u64::from(hash) << 32) | u64::from(raw)) };
    }
    assert_eq!(dict.code_of(&Key(8)), None);
    assert_eq!(dict.push(Key(8)), 8);
    for raw in 0..9u32 {
        assert_eq!(dict.code_of(&Key(raw)), Some(raw));
    }
    assert_eq!(dict.try_push_by(&Key(3), |_| panic!("unexpected new key")), Ok(3));
}
