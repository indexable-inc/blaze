//! `AnyIn` takes the choices `Any` takes: one tape gives one value either way, so a drawn
//! parameter of `#[bstd::test]` shrinks and replays as `blaze_sim::check`'s values do.

use blaze_own::testing::TestHeap;
use blaze_rng::SplitMix64;

use crate::any_in::AnyIn;
use crate::draw::Any;
use crate::tape::{Record, Tail, Tape};

/// Over 300 seeded tapes, a `Vec<Vec<u32>>`, an `Option<(u8, bool)>` and a `[i16; 3]` drawn
/// with `AnyIn<TestHeap>` equal the ones drawn with `Any`, and the two records' choices are equal.
/// Prints `any_in: 300 tapes, equal values and choices`.
#[test]
fn any_in_takes_the_choices_any_takes() {
    let tape = Tape::new(&[], Tail::Calm, Tape::MOST_CHOICES);
    let (mut by_any, mut by_any_in) = (Record::new(), Record::new());
    for seed in 0..300u64 {
        tape.reset(&[], Tail::Seeded(SplitMix64::new(seed)));
        let a: (Vec<Vec<u32>>, Option<(u8, bool)>, [i16; 3]) = Any::any(&tape, "x");
        tape.finish(&mut by_any);
        tape.reset(&[], Tail::Seeded(SplitMix64::new(seed)));
        let b: (Vec<Vec<u32, TestHeap>, TestHeap>, Option<(u8, bool)>, [i16; 3]) =
            AnyIn::any_in(&tape, "x", TestHeap);
        tape.finish(&mut by_any_in);
        // A tuple compares only with its own type; `Vec`s compare across allocators.
        assert_eq!(a.0, b.0, "seed {seed}: the lists differ");
        assert_eq!((a.1, a.2), (b.1, b.2), "seed {seed}: the values differ");
        let values = |record: &Record| record.choices.iter().map(|choice| choice.value).collect::<Vec<u64>>();
        assert_eq!(values(&by_any), values(&by_any_in), "seed {seed}: the choices differ");
    }
    println!("any_in: 300 tapes, equal values and choices");
}

/// A text drawn in an allocator holds what its choices say: replayed from the record of a first
/// draw, it is the same text, and the calm tape gives the empty text. Prints
/// `any_in: text replays from its record`.
#[test]
fn a_text_replays_from_its_record() {
    let tape = Tape::new(&[], Tail::Calm, Tape::MOST_CHOICES);
    let mut record = Record::new();
    let mut values = crate::tests::scratch_values();
    for seed in 0..100u64 {
        tape.reset(&[], Tail::Seeded(SplitMix64::new(seed)));
        let first: blaze_own::String<TestHeap> = AnyIn::any_in(&tape, "s", TestHeap);
        tape.finish(&mut record);
        with alloc = blaze_own::testing::heap().alloc() {
            record.values_cap(&mut values);
        }
        tape.reset(&values, Tail::Calm);
        let again: blaze_own::String<TestHeap> = AnyIn::any_in(&tape, "s", TestHeap);
        assert_eq!(first.as_str(), again.as_str(), "seed {seed}");
    }
    tape.reset(&[], Tail::Calm);
    let calm: blaze_own::String<TestHeap> = AnyIn::any_in(&tape, "s", TestHeap);
    assert_eq!(calm.as_str(), "");
    println!("any_in: text replays from its record");
}
