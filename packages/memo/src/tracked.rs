use blaze_own::{Alloc, AllocFailure, DropWith, cap::Vec};
use blaze_reflect::{CodeDigest, ReflectFn};

/// Implement one function per family of questions. Use an enum to select
/// the operation. The descriptor covers the whole function and its callees.
/// The callback row is checked at Store::ask, including nested calls and Eq.
/// A stored fn pointer loses the row, so keep dispatch statically typed.
pub trait Question<K, V>: Copy + Eq + ReflectFn {
    fn compute(self, h: &mut Handle<'_, K, V, Self>, key: K) -> Result<V, AskError<K, Self>>;
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AskError<K, Q> {
    Cycle { question: Q, code: CodeDigest, key: K },
    Full,
    InvalidSlot,
}

#[derive(Clone, Copy)]
enum Source<K, Q> {
    Input(K),
    Answer(Q, K),
}

#[derive(Clone, Copy)]
enum Slot<K, V, Q> {
    Empty,
    Input(K, V),
    Active(Q, CodeDigest, K),
    Answer(Q, CodeDigest, K, V, Option<usize>, bool),
    Read(Source<K, Q>, Option<V>, Option<usize>),
}

/// The bound counts inputs, answers (including active calls) and direct reads.
/// Choose a bound that also fits the call stack for the deepest question chain.
/// Keys and values must be immutable data with equality covering every observable bit.
#[blaze::linear]
pub struct Store<'a, K, V, Q> {
    alloc: Alloc<'a>,
    slots: Vec<Slot<K, V, Q>>,
    computations: u64,
}

impl<'a, K: Copy + Eq, V: Copy + Eq, Q: Question<K, V>> Store<'a, K, V, Q> {
    pub fn new(alloc: Alloc<'a>, bound: usize) -> Result<Self, AllocFailure> {
        let mut slots = Vec::new();
        if let Err(error) = (with alloc = alloc { slots.try_resize(bound, Slot::Empty) }) {
            slots.drop_with(alloc);
            return Err(error);
        }
        Ok(Self { alloc, slots, computations: 0 })
    }

    #[blaze::consumes]
    pub fn free(self) {
        self.slots.drop_with(self.alloc);
    }

    pub fn recomputations(&self) -> u64 {
        self.computations
    }

    pub fn set_input(&mut self, key: K, value: V) -> Result<bool, AskError<K, Q>> {
        let slots = self.slots.as_mut_slice();
        let mut vacant = None;
        for slot in slots.iter_mut() {
            match slot {
                Slot::Input(k, old) if memo_row::evaluate(|| *k == key) => {
                    if memo_row::evaluate(|| *old == value) {
                        return Ok(false);
                    }
                    vacant = Some(slot);
                    break;
                }
                Slot::Empty => vacant = Some(slot),
                Slot::Input(..) | Slot::Answer(..) | Slot::Active(..) | Slot::Read(..) => {}
            }
        }
        *vacant.ok_or(AskError::Full)? = Slot::Input(key, value);
        for slot in slots {
            if let Slot::Answer(_, _, _, _, _, current) = slot {
                *current = false;
            }
        }
        Ok(true)
    }

    pub fn ask(&mut self, question: Q, key: K) -> Result<V, AskError<K, Q>> {
        let slots = self.slots.as_mut_slice();
        let count = &mut self.computations;
        memo_row::evaluate(|| evaluate(slots, count, question, key))
    }
}

/// The only view a question receives. Keep failures sticky so ignoring a
/// refused read cannot turn an incomplete trace into a successful answer.
pub struct Handle<'a, K, V, Q> {
    slots: &'a mut [Slot<K, V, Q>],
    computations: &'a mut u64,
    head: Option<usize>,
    failure: Option<AskError<K, Q>>,
}

impl<K: Copy + Eq, V: Copy + Eq, Q: Question<K, V>> Handle<'_, K, V, Q> {
    pub fn input(&mut self, key: K) -> Result<Option<V>, AskError<K, Q>> {
        let value = input(self.slots, key);
        self.record(Source::Input(key), value)?;
        Ok(value)
    }

    pub fn ask(&mut self, question: Q, key: K) -> Result<V, AskError<K, Q>> {
        if let Some(error) = self.failure {
            return Err(error);
        }
        match evaluate(self.slots, self.computations, question, key) {
            Ok(value) => {
                self.record(Source::Answer(question, key), Some(value))?;
                Ok(value)
            }
            Err(error) => {
                self.failure = Some(error);
                Err(error)
            }
        }
    }

    // Slice and range iterators currently infer state. Checked indexing keeps
    // that effect out of the callback without trusting an annotation.
    fn record(&mut self, source: Source<K, Q>, value: Option<V>) -> Result<(), AskError<K, Q>> {
        if let Some(error) = self.failure {
            return Err(error);
        }
        let mut index = 0;
        while index < self.slots.len() {
            let slot = self.slots.get_mut(index).ok_or(AskError::InvalidSlot)?;
            if matches!(slot, Slot::Empty) {
                *slot = Slot::Read(source, value, self.head);
                self.head = Some(index);
                return Ok(());
            }
            index = index.saturating_add(1);
        }
        self.failure = Some(AskError::Full);
        Err(AskError::Full)
    }
}

fn input<K: Copy + Eq, V: Copy, Q>(slots: &[Slot<K, V, Q>], key: K) -> Option<V> {
    let mut i = 0;
    while i < slots.len() {
        let slot = slots.get(i)?;
        if let Slot::Input(k, value) = slot {
            if *k == key {
                return Some(*value);
            }
        }
        i = i.saturating_add(1);
    }
    None
}

// Replay in evaluation order. Once a branch condition changes its old
// children may no longer be reachable and could even form a cycle.
fn valid<K: Copy + Eq, V: Copy + Eq, Q: Question<K, V>>(
    slots: &mut [Slot<K, V, Q>], count: &mut u64, mut head: Option<usize>,
) -> Result<bool, AskError<K, Q>> {
    while let Some(i) = head {
        let Some(&Slot::Read(source, old, next)) = slots.get(i) else {
            return Err(AskError::InvalidSlot);
        };
        let now = match source {
            Source::Input(key) => input(slots, key),
            Source::Answer(q, key) => Some(evaluate(slots, count, q, key)?),
        };
        if old != now {
            return Ok(false);
        }
        head = next;
    }
    Ok(true)
}

// Reads are prepended during computation. Reverse on publication or free
// the entire list when abandoning a trace.
fn finish<K: Copy, V: Copy, Q: Copy>(
    slots: &mut [Slot<K, V, Q>], mut head: Option<usize>, keep: bool,
) -> Result<Option<usize>, AskError<K, Q>> {
    let mut first = None;
    while let Some(i) = head {
        let slot = slots.get_mut(i).ok_or(AskError::InvalidSlot)?;
        let Slot::Read(source, value, next) = *slot else {
            return Err(AskError::InvalidSlot);
        };
        *slot = if keep { Slot::Read(source, value, first) } else { Slot::Empty };
        first = Some(i);
        head = next;
    }
    Ok(first)
}

fn evaluate<K: Copy + Eq, V: Copy + Eq, Q: Question<K, V>>(
    slots: &mut [Slot<K, V, Q>], count: &mut u64, q: Q, key: K,
) -> Result<V, AskError<K, Q>> {
    let mut vacant = None;
    let mut i = 0;
    while i < slots.len() {
        let slot = slots.get(i).ok_or(AskError::InvalidSlot)?;
        match *slot {
            Slot::Active(old, code, k) if old == q && code == Q::INFO.code_digest && k == key => {
                return Err(AskError::Cycle { question: q, code, key });
            }
            Slot::Answer(old, code, k, value, reads, current)
                if old == q && code == Q::INFO.code_digest && k == key => {
                if current {
                    return Ok(value);
                }
                let saved = *slot;
                *slots.get_mut(i).ok_or(AskError::InvalidSlot)? = Slot::Active(q, code, key);
                let checked = valid(slots, count, reads);
                *slots.get_mut(i).ok_or(AskError::InvalidSlot)? = saved;
                if checked? {
                    *slots.get_mut(i).ok_or(AskError::InvalidSlot)? =
                        Slot::Answer(q, code, key, value, reads, true);
                    return Ok(value);
                }
                finish(slots, reads, false)?;
                vacant = Some(i);
                break;
            }
            Slot::Empty => vacant = Some(i),
            Slot::Input(..) | Slot::Read(..) | Slot::Active(..) | Slot::Answer(..) => {}
        }
        i = i.saturating_add(1);
    }
    let i = vacant.ok_or(AskError::Full)?;
    *slots.get_mut(i).ok_or(AskError::InvalidSlot)? = Slot::Active(q, Q::INFO.code_digest, key);
    *count = count.saturating_add(1);
    let mut handle = Handle { slots, computations: count, head: None, failure: None };
    let result = q.compute(&mut handle, key);
    let result = match handle.failure {
        Some(error) => Err(error),
        None => result,
    };
    let reads = finish(handle.slots, handle.head, result.is_ok())?;
    *handle.slots.get_mut(i).ok_or(AskError::InvalidSlot)? = match result {
        Ok(value) => Slot::Answer(q, Q::INFO.code_digest, key, value, reads, true),
        Err(_) => Slot::Empty,
    };
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_reflect::FnInfo;

    #[derive(Clone, Copy, Debug, Eq, PartialEq)]
    enum Test { Parity, Parent, Cycle, Select }

    impl ReflectFn for Test {
        const INFO: FnInfo = FnInfo {
            name: "compute",
            params: &[],
            return_ty: "Result<u32, AskError<u32, Test>>",
            is_pure: true,
            code_digest: CodeDigest::from_bytes([1; 32]),
        };
    }

    impl Question<u32, u32> for Test {
        fn compute(self, h: &mut Handle<'_, u32, u32, Self>, k: u32) -> Result<u32, AskError<u32, Self>> {
            match self {
                Self::Cycle => {
                    let _ = h.ask(Self::Cycle, k);
                    Ok(123)
                }
                Self::Select => {
                    let other = h.input(k)?.unwrap_or(0) & 1;
                    h.ask(Self::Parent, other)
                }
                Self::Parity => Ok(h.input(k)?.unwrap_or(0) & 1),
                Self::Parent => Ok(h.ask(Test::Parity, k)?.wrapping_mul(10)),
            }
        }
    }

    #[test]
    fn tracks_absence_and_stops_at_equal_answers() {
        let scratch = blaze_own::Inline::<4096>::new();
        let erased = blaze_own::Erased::new(&scratch);
        let mut store = Store::new(erased.handle(), 8).expect("store");
        assert_eq!(store.ask(Test::Parent, 1), Ok(0));
        assert_eq!(store.recomputations(), 2);
        assert_eq!(store.set_input(2, 1), Ok(true));
        assert_eq!(store.ask(Test::Parent, 1), Ok(0));
        assert_eq!(store.recomputations(), 2);
        assert_eq!(store.set_input(1, 2), Ok(true));
        assert_eq!(store.ask(Test::Parent, 1), Ok(0));
        assert_eq!(store.recomputations(), 3);
        assert_eq!(store.set_input(1, 2), Ok(false));
        assert_eq!(store.ask(Test::Parent, 1), Ok(0));
        assert_eq!(store.recomputations(), 3);
        assert_eq!(store.set_input(1, 4), Ok(true));
        assert_eq!(store.ask(Test::Parent, 1), Ok(0));
        assert_eq!(store.recomputations(), 4);
        assert_eq!(store.set_input(1, 5), Ok(true));
        assert_eq!(store.ask(Test::Parent, 1), Ok(10));
        assert_eq!(store.recomputations(), 6);
        store.free();
    }

    #[test]
    fn cycle_and_full_trace_do_not_publish_or_leak_slots() {
        let scratch = blaze_own::Inline::<4096>::new();
        let erased = blaze_own::Erased::new(&scratch);
        let mut store = Store::new(erased.handle(), 2).expect("store");
        assert_eq!(store.ask(Test::Cycle, 7),
            Err(AskError::Cycle { question: Test::Cycle, code: Test::INFO.code_digest, key: 7 }));
        assert_eq!(store.ask(Test::Parent, 7), Err(AskError::Full));
        assert_eq!(store.ask(Test::Parity, 7), Ok(0));
        assert_eq!(store.set_input(7, 5), Err(AskError::Full));
        assert_eq!(store.ask(Test::Parity, 7), Ok(0));
        store.free();
    }

    #[test]
    fn fixed_seed_edits_match_empty_stores() {
        let scratch = blaze_own::Inline::<8192>::new();
        let erased = blaze_own::Erased::new(&scratch);
        let mut store = Store::new(erased.handle(), 32).expect("store");
        let mut seed = 0x52e1_u32;
        let mut inputs = [None; 3];
        for _ in 0..128 {
            seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
            let key = (seed >> 16) % 3;
            let value = seed >> 29;
            inputs[key as usize] = Some(value);
            assert!(store.set_input(key, value).is_ok());
            let fresh_space = blaze_own::Inline::<8192>::new();
            let fresh_alloc = blaze_own::Erased::new(&fresh_space);
            let mut fresh = Store::new(fresh_alloc.handle(), 32).expect("fresh");
            for k in 0..3_u32 {
                if let Some(v) = inputs[k as usize] {
                    assert_eq!(fresh.set_input(k, v), Ok(true));
                }
            }
            for q in [Test::Select, Test::Parent, Test::Parity] {
                for k in 0..3_u32 {
                    let expected = fresh.ask(q, k).expect("fresh answer");
                    assert_eq!(store.ask(q, k), Ok(expected));
                }
            }
            fresh.free();
        }
        store.free();
    }
}
