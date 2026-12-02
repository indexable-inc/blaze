//! The arena-lived containers that do not carry their allocator (`UNMANAGED-RULES.md`):
//! [`Arena`] and its `put` family, and `FrameVec`'s added methods,
//! `FrameString` and `FrameDeque`, each against its std model with `Token`s counting the drops,
//! over a [`CountingBump`] that counts every `deallocate`, `grow` and `shrink` an arena
//! container must never make (`Arena`'s point 1), and each with one planted bug its oracle
//! must catch (rule 53):
//!
//! | container | plant | the line whose removal makes the control fail |
//! |---|---|---|
//! | `FrameVec` | `Plant::FrameRemoveSwaps` | frame_vec.rs, `FrameVec::remove`: `return self.raw.swap_remove(index);` |
//! | `FrameVec` | `Plant::FrameReplaceRangeAppends` | frame_vec.rs, `try_replace_range`'s guard: `return;` under the plant |
//! | `FrameString` | `Plant::FrameStringTruncateKeepsLen` | frame_string.rs, `FrameString::truncate`: `return;` under the plant |
//! | `FrameString` | `Plant::FrameStringExtendTrustsHint` | frame_string.rs, `FrameString::try_extend`: the `items.take(..)` under the plant |
//! | `FrameDeque` | `Plant::FrameDequeGrowKeepsWrap` | frame_deque.rs, `try_grow_to`: the `let (head, first) = ..` under the plant, and `grow_in_place`'s early return |
//! | `FrameDeque` | `Plant::FrameDequeExtendWrapsToFront` | frame_deque.rs, `FrameDeque::try_extend`: the write before the head under the plant |
//! | in-place growth | `Plant::ExtendIgnoresTop` | fixed.rs, `Inline`'s `extend_top`: `start + old.size() == top` (the plant takes any block below the top) |
//! | `FrameSortedMap` | `Plant::FrameSortedInsertAppends` | frame_sorted.rs, `FrameSortedMap::put`: the `at` the search gave (the plant puts a new key at the end) |
//! | `FrameLists` | `Plant::FrameListsPopKeepsItems` | frame_flat.rs, `FrameLists::pop_row`: `self.items.truncate(start)` |
//!
//! Growth asks the arena first to grow the block where it lies ([`crate::ExtendTop`]), which
//! only its newest block may: `two_arenas_case` holds that over two vectors and two arenas of
//! one lifetime, and `a_lone_growing_vector_takes_its_final_size_once` that a lone vector (a
//! string, a ring) takes about 1x its final size of the arena, not 2x.
//!
//! That the brand keeps a container inside its arena's borrow is a compile-time fact: the
//! `compile_fail` examples on [`Arena`] (a vector outliving its arena, a slice frozen out of
//! one), beside the passing one.

use core::fmt::Write as _;
use std::{
    collections::VecDeque as StdDeque,
    format,
    panic::{AssertUnwindSafe, catch_unwind},
    string::String as StdString,
    vec::Vec as StdVec,
};

use blaze_sim::{Broke, Tape};

use super::{Token, bounds, cases, panics, same, tokens};
use crate::{
    AllocFailure, Arena, Erased, FrameBox, FrameDeque, FrameLists, FrameSortedMap, FrameSortedSet, FrameString, FrameTexts,
    FrameVec, Inline,
    plant::{self, Plant},
    testing::{self, CountingBump, TestArena, TestArenaOpts},
};

/// Room enough for a case's growth: a growth that is not of the arena's newest block is a fresh
/// block (never a `grow`), so a case's blocks add up, at most a few times its largest, and
/// `frame_vec_case`'s copies
/// (`clone_in`, `split_off`, a rebuilt vector) add one block of its length a step: its
/// length grows at most six a step over 48 steps, some 115 KiB of `Token`s at the most.
const ROOM: usize = 1 << 18;

/// Runs `case` over an arena of an `Inline` buffer whose frees, grows and shrinks are counted,
/// then requires that none was made.
fn in_arena(case: impl for<'a> FnOnce(Arena<'a>) -> Result<(), Broke>) -> Result<(), Broke> {
    let inline = Inline::<ROOM>::new();
    let counted = Erased::new(CountingBump::new(&inline));
    case(Arena::of_frame(&counted))?;
    let bump = counted.inner();
    let (frees, grows, shrinks) = (bump.frees(), bump.grows(), bump.shrinks());
    if frees + grows + shrinks > 0 {
        return Err(Broke::Oracle(format!(
            "an arena container called the arena back: {frees} deallocate, {grows} grow, {shrinks} shrink"
        )));
    }
    Ok(())
}

// ---------------------------------------------------------------------------------------------
// The handle, its flag and `put`.

#[test]
fn arena_handles_are_small_and_keep_their_niches() {
    use core::mem::size_of;
    assert_eq!(size_of::<Arena<'_>>(), size_of::<usize>());
    assert_eq!(size_of::<FrameString<'_>>(), 16);
    assert_eq!(size_of::<Option<FrameString<'_>>>(), 16);
    assert_eq!(size_of::<crate::FrameSink<'_, '_>>(), 16);
    assert_eq!(size_of::<FrameDeque<'_, u64>>(), 24);
    assert_eq!(size_of::<Option<FrameDeque<'_, u64>>>(), 24);
}

#[test]
fn put_moves_and_copies_into_the_arena() -> Result<(), Broke> {
    in_arena(|arena| {
        let one = arena.put(41u64);
        *one += 1;
        let slice = arena.put_slice(&[1u32, 2, 3]);
        slice[0] = 9;
        let text = arena.put_str("héllo");
        let unit = arena.put(());
        let empty = arena.put_slice::<u64>(&[]);
        same("put", [*one].into_iter(), [42].into_iter())?;
        same("put_slice", slice.iter().copied(), [9, 2, 3].into_iter())?;
        same("put_str", text.chars(), "héllo".chars())?;
        same("put of a unit and an empty slice", [*unit == (), empty.is_empty()].into_iter(), [true, true].into_iter())
    })
}

/// A value that is `Clone` but not `Copy`, with no drop to lose.
#[derive(Clone, Debug, PartialEq)]
struct Plain(u64);

#[test]
fn put_clones_and_collects_into_the_arena() -> Result<(), Broke> {
    in_arena(|arena| {
        let cloned = arena.put_slice_clone(&[Plain(1), Plain(2)]);
        cloned[0].0 = 9;
        // An array's iterator: `put_iter` needs an exact length, which `Range<u64>` does not
        // promise (std implements `ExactSizeIterator` for ranges of at most 32-bit integers).
        let collected = arena.put_iter([0, 1, 2].into_iter().map(Plain));
        let none = arena.put_iter(core::iter::empty::<Plain>());
        let units = arena.put_iter([(), (), ()]);
        same("put_slice_clone", cloned.iter().cloned(), [Plain(9), Plain(2)].into_iter())?;
        same("put_iter", collected.iter().cloned(), (0..3).map(Plain))?;
        same("put_iter of none and of units", [none.len(), units.len()].into_iter(), [0, 3].into_iter())
    })
}

#[test]
fn put_refuses_whole_when_the_arena_is_full() {
    let inline = Inline::<16>::new();
    let erased = Erased::new(&inline);
    let arena = Arena::of_frame(&erased);
    let _first = arena.put([0u64; 2]);
    let refused = arena.try_put(5u64).expect_err("the buffer is full");
    assert_eq!(refused.value, 5, "the value comes back");
    assert!(matches!(refused.why, AllocFailure::Refused { .. }));
    assert!(matches!(arena.try_put_slice(&[1u8]), Err(AllocFailure::Refused { .. })));
    assert!(matches!(arena.try_put_str("x"), Err(AllocFailure::Refused { .. })));
}

// ---------------------------------------------------------------------------------------------
// FrameVec's added methods.

fn frame_vec_case(tape: &Tape) -> Result<(), Broke> {
    tokens::fresh();
    in_arena(|arena| {
        {
            let mut ours: FrameVec<'_, Token> = FrameVec::new();
            let mut model: StdVec<u64> = StdVec::new();
            for _ in 0..tape.index(48, "steps") {
                let len = model.len();
                let v = tape.below(6, "value");
                match tape.below(21, "op") {
                    0 | 1 => {
                        ours.push(&arena, Token::new(v));
                        model.push(v);
                    }
                    2 => {
                        let at = tape.index(len + 1, "at");
                        ours.insert_shift(&arena, at, Token::new(v));
                        model.insert(at, v);
                    }
                    3 if len > 0 => {
                        let at = tape.index(len, "at");
                        same("remove", [ours.remove_shift(at).value].into_iter(), [model.remove(at)].into_iter())?;
                    }
                    4 => {
                        let m = tape.below(3, "m") + 2;
                        ours.retain(|t| t.value % m != 0);
                        model.retain(|x| x % m != 0);
                    }
                    5 => {
                        ours.dedup();
                        model.dedup();
                    }
                    6 => {
                        let k = tape.index(6, "k");
                        ours.extend(&arena, (0..k).map(|i| Token::new(v * i as u64)));
                        model.extend((0..k).map(|i| v * i as u64));
                    }
                    7 => {
                        let (a, b) = bounds(tape, len);
                        let k = tape.index(b - a + 1, "taken");
                        let mut drain = ours.drain(a..b);
                        let taken: StdVec<u64> = drain.by_ref().take(k).map(|t| t.value).collect();
                        drop(drain);
                        let model_taken: StdVec<u64> = model.drain(a..b).take(k).collect();
                        same("a partly taken drain", taken.into_iter(), model_taken.into_iter())?;
                    }
                    8 => {
                        // Sorted first, then a sorted insert lands where the model's does.
                        ours.as_mut_slice().sort_by_key(|t| t.value);
                        model.sort_unstable();
                        let at = ours.sorted_insert_by_key(&arena, Token::new(v), |t| t.value);
                        let model_at = model.partition_point(|x| *x <= v);
                        model.insert(model_at, v);
                        same("sorted_insert's index", [at].into_iter(), [model_at].into_iter())?;
                    }
                    9 => {
                        ours.truncate(tape.index(len + 1, "len"));
                        model.truncate(ours.len());
                    }
                    10 => {
                        same("pop", ours.pop().map(|t| t.value).into_iter(), model.pop().into_iter())?;
                    }
                    12 => {
                        let n = tape.index(len + 6, "n");
                        ours.resize(&arena, n, Token::new(v));
                        model.resize(n, v);
                    }
                    13 => {
                        let n = tape.index(len + 6, "n");
                        let mut made = 0;
                        ours.resize_with(&arena, n, || {
                            made += 1;
                            Token::new(v + made)
                        });
                        let mut made = 0;
                        model.resize_with(n, || {
                            made += 1;
                            v + made
                        });
                    }
                    14 => {
                        // Taken by value: some from the front, some from the back, the rest
                        // dropped with the iterator; the front ones become the vector.
                        let k = tape.index(len + 1, "front");
                        let j = tape.index(len - k + 1, "back");
                        let mut it = core::mem::take(&mut ours).into_iter();
                        let front: StdVec<Token> = it.by_ref().take(k).collect();
                        let back: StdVec<u64> = it.by_ref().rev().take(j).map(|t| t.value).collect();
                        same("into_iter's rest", it.as_slice().iter().map(|t| t.value), model[k..len - j].iter().copied())?;
                        same("into_iter's back", back.into_iter(), model[len - j..].iter().rev().copied())?;
                        same("into_iter's length", [it.len()].into_iter(), [len - k - j].into_iter())?;
                        drop(it);
                        ours = FrameVec::from_iter_in(&arena, front);
                        model.truncate(k);
                    }
                    15 => {
                        let copy = ours.clone_in(&arena);
                        same("clone_in", copy.iter().map(|t| t.value), model.iter().copied())?;
                        tokens::check(2 * len)?;
                    }
                    16 => {
                        let k = tape.index(6, "k");
                        let mut other = FrameVec::from_iter_in(&arena, (0..k).map(|i| Token::new(v + i as u64)));
                        ours.append(&arena, &mut other);
                        same("append's emptied source", [other.len()].into_iter(), [0].into_iter())?;
                        model.extend((0..k).map(|i| v + i as u64));
                    }
                    17 => {
                        let at = tape.index(len + 1, "at");
                        let tail = ours.split_off(&arena, at);
                        let model_tail = model.split_off(at);
                        same("split_off's tail", tail.iter().map(|t| t.value), model_tail.iter().copied())?;
                        if tape.below(2, "rejoin") == 1 {
                            // Back through the owning iterator.
                            ours.extend(&arena, tail);
                            model.extend(model_tail);
                        }
                    }
                    18 => {
                        let (a, b) = bounds(tape, len);
                        let k = tape.index(6, "k") as u64;
                        // A known count, or a hint of none (room made as the items come).
                        if tape.below(2, "hinted") == 1 {
                            ours.replace_range(&arena, a..b, (0..k).map(|i| Token::new(v + i)));
                        } else {
                            ours.replace_range(&arena, a..b, (0..2 * k).filter(|i| i % 2 == 0).map(|i| Token::new(v + i / 2)));
                        }
                        drop(model.splice(a..b, (0..k).map(|i| v + i)));
                    }
                    19 => {
                        let k = tape.index(6, "k");
                        ours.reserve(&arena, k);
                        let spare = ours.spare_capacity_mut();
                        if spare.len() < k {
                            return Err(Broke::Oracle(format!("{} spare slots after reserving {k}", spare.len())));
                        }
                        for (i, slot) in spare[..k].iter_mut().enumerate() {
                            slot.write(Token::new(v + i as u64));
                        }
                        // SAFETY: the `k` slots past the length were just written, within the
                        // capacity the reserve made.
                        unsafe { ours.set_len(len + k) };
                        model.extend((0..k).map(|i| v + i as u64));
                    }
                    20 => {
                        // At most six cloned, so a case's length grows by a bounded step.
                        let a = tape.index(len + 1, "from");
                        let b = a + tape.index((len - a).min(6) + 1, "count");
                        ours.extend_from_within(&arena, a..b);
                        model.extend_from_within(a..b);
                    }
                    _ => {
                        ours.clear();
                        model.clear();
                    }
                }
                same("the vector", ours.iter().map(|t| t.value), model.iter().copied())?;
                tokens::check(model.len())?;
            }
            let rebuilt = FrameVec::<'_, u64>::from_iter_in(&arena, model.iter().copied());
            same("from_iter_in", rebuilt.iter().copied(), model.iter().copied())?;
            let frozen: &[u64] = rebuilt.into_slice();
            same("into_slice", frozen.iter().copied(), model.iter().copied())?;
        }
        tokens::check(0)
    })
}

/// The refinement: `FrameVec`'s insert, remove, retain, dedup, extend, drain, sorted insert,
/// resize, owning iterator, clone, append, split, replace_range, spare capacity,
/// extend_from_within and freeze match std's `Vec`, run every drop once, and never call the
/// arena back.
#[test]
fn frame_vec_matches_std() {
    blaze_sim::check(cases(300), frame_vec_case);
}

#[test]
#[cfg_attr(miri, ignore = "a planted bug: tests the oracle, not unsafe code; its clean half is `frame_vec_matches_std`")]
fn the_oracle_catches_a_remove_that_swaps() {
    let run = |tape: &Tape, p: Plant| plant::with(p, || frame_vec_case(tape));
    blaze_sim::control(cases(300), Plant::Clean, Plant::FrameRemoveSwaps, "differs from the model", run);
}

#[test]
#[cfg_attr(miri, ignore = "a planted bug: tests the oracle, not unsafe code; its clean half is `frame_vec_matches_std`")]
fn the_oracle_catches_a_replace_range_that_appends() {
    let run = |tape: &Tape, p: Plant| plant::with(p, || frame_vec_case(tape));
    blaze_sim::control(cases(300), Plant::Clean, Plant::FrameReplaceRangeAppends, "differs from the model", run);
}

/// Ten tokens `0..10` in `arena`.
fn ten<'a>(arena: &Arena<'a>) -> FrameVec<'a, Token> {
    FrameVec::from_iter_in(arena, (0..10).map(Token::new))
}

#[test]
fn frame_vec_stays_whole_when_user_code_panics() -> Result<(), Broke> {
    tokens::fresh();
    in_arena(|arena| {
        // A predicate that panics: what was seen and kept, then what was not yet seen.
        let mut v = ten(&arena);
        panics(|| {
            v.retain(|t| {
                assert!(t.value != 6, "in the predicate");
                t.value % 2 == 0
            })
        })?;
        same("after a panicking retain", v.iter().map(|t| t.value), [0, 2, 4, 6, 7, 8, 9].into_iter())?;
        tokens::check(7)?;
        drop(v);

        // A drop that panics in a dedup: the rest still moves down.
        let mut v = FrameVec::from_iter_in(&arena, [1, 1, 2, 3, 3, 4].into_iter().map(Token::new));
        tokens::panic_on_drop(3);
        panics(|| v.dedup())?;
        same("after a panicking dedup", v.iter().map(|t| t.value), [1, 2, 3, 4].into_iter())?;
        tokens::check(4)?;
        drop(v);

        // A drop that panics in a drain's drop: the tail moves down.
        let mut v = ten(&arena);
        tokens::panic_on_drop(4);
        panics(|| drop(v.drain(2..6)))?;
        same("after a panicking drain", v.iter().map(|t| t.value), [0, 1, 6, 7, 8, 9].into_iter())?;
        tokens::check(6)?;

        // A leaked drain: the vector is cut to the range's start, nothing exposed twice.
        core::mem::forget(v.drain(1..3));
        same("after a leaked drain", v.iter().map(|t| t.value), [0].into_iter())?;
        drop(v);
        // The leaked drain's range and the tail behind it are lost, never dropped.
        tokens::check(5)?;

        // An iterator that panics in an extend: what it gave before stays.
        tokens::fresh();
        let mut v: FrameVec<'_, Token> = FrameVec::new();
        panics(|| v.extend(&arena, (0..10).map(|i| if i == 5 { panic!("in the iterator") } else { Token::new(i) })))?;
        same("after a panicking extend", v.iter().map(|t| t.value), 0..5)?;
        drop(v);
        tokens::check(0)
    })
}

/// A `FrameBox` drops what it owns, once, and frees nothing: one value, a slice of clones, a
/// collected slice, a vector's elements, a value moved out (not dropped by the box), and a
/// value behind `dyn` (the vtable's drop); `put`'s owning twin. The sizes are const asserts in
/// frame_box.rs.
#[test]
fn a_frame_box_drops_what_it_owns_once() -> Result<(), Broke> {
    tokens::fresh();
    in_arena(|arena| {
        let one = FrameBox::new_in(&arena, Token::new(7));
        tokens::check(1)?;
        same("a box's value", [one.value].into_iter(), [7].into_iter())?;
        drop(one);
        tokens::check(0)?;

        let items: StdVec<Token> = (0..4).map(Token::new).collect();
        let mut cloned = FrameBox::from_slice_clone_in(&arena, &items);
        cloned[1] = Token::new(40);
        tokens::check(8)?;
        drop(items);
        same("a box of clones", cloned.iter().map(|t| t.value), [0, 40, 2, 3].into_iter())?;
        drop(cloned);
        tokens::check(0)?;

        // An array's iterator: an exact length, which `Range<u64>` does not promise.
        let collected = FrameBox::from_iter_in(&arena, [0, 1, 2].into_iter().map(Token::new));
        let none = FrameBox::from_iter_in(&arena, core::iter::empty::<Token>());
        same("a collected box", collected.iter().map(|t| t.value), 0..3)?;
        same("an empty box", [none.len()].into_iter(), [0].into_iter())?;
        drop((collected, none));
        tokens::check(0)?;

        let boxed = ten(&arena).into_boxed_slice();
        tokens::check(10)?;
        same("a vector's box", boxed.iter().map(|t| t.value), 0..10)?;
        drop(boxed);
        tokens::check(0)?;

        let out = FrameBox::into_inner(FrameBox::new_in(&arena, Token::new(3)));
        tokens::check(1)?;
        drop(out);
        tokens::check(0)?;

        let shown: FrameBox<'_, dyn core::fmt::Debug> = FrameBox::new_in(&arena, Token::new(5));
        let array: FrameBox<'_, [Token]> = FrameBox::new_in(&arena, [Token::new(1), Token::new(2)]);
        tokens::check(3)?;
        same("an unsized array box", [array.len()].into_iter(), [2].into_iter())?;
        drop((shown, array));
        tokens::check(0)
    })
}

/// `frame_format!` writes what `format!` does and takes, for a text with no arguments, its
/// exact bytes; `FrameVec::from_slice_in` clones each item once into an exact block.
#[test]
fn frame_format_and_from_slice_match_std() -> Result<(), Broke> {
    tokens::fresh();
    let mut test_arena = TestArena::new(TestArenaOpts { chunk: 16 << 10 });
    {
        let arena = test_arena.arena();
        let (name, n) = ("naïve", 42_u64);
        let by_value = crate::frame_format!(arena, "{name}-{n}:{:>4}", n * 2);
        let by_ref = crate::frame_format!(&arena, "{name}-{n}:{:>4}", n * 2);
        let want = format!("{name}-{n}:{:>4}", n * 2);
        same("frame_format! of an arena", by_value.chars(), want.chars())?;
        same("frame_format! of a borrowed arena", by_ref.chars(), want.chars())?;
    }
    test_arena.reset();
    {
        let arena = test_arena.arena();
        let literal = crate::frame_format!(arena, "no arguments");
        same("a literal's capacity", [literal.capacity(), test_arena.used()].into_iter(), [12, 12].into_iter())?;
    }
    test_arena.reset();
    in_arena(|arena| {
        let items: StdVec<Token> = (0..5).map(Token::new).collect();
        let copied = FrameVec::from_slice_in(&arena, &items);
        tokens::check(10)?;
        same("from_slice_in", copied.iter().map(|t| t.value), 0..5)?;
        same("from_slice_in's capacity", [copied.capacity()].into_iter(), [5].into_iter())?;
        drop((copied, items));
        tokens::check(0)
    })
}

/// An iterator whose `len()` is `said` and which gives `gives` tokens.
struct Liar {
    said: usize,
    gives: u64,
    given: u64,
}

impl Iterator for Liar {
    type Item = Token;

    fn next(&mut self) -> Option<Token> {
        (self.given < self.gives).then(|| {
            self.given += 1;
            Token::new(self.given)
        })
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.said, Some(self.said))
    }
}

impl ExactSizeIterator for Liar {}

#[test]
fn frame_vec_additions_stay_whole_when_user_code_panics() -> Result<(), Broke> {
    tokens::fresh();
    in_arena(|arena| {
        // A clone that panics in a resize: none added, the value dropped.
        let mut v = ten(&arena);
        tokens::panic_on_clone(77);
        panics(|| v.resize(&arena, 14, Token::new(77)))?;
        same("after a panicking resize", v.iter().map(|t| t.value), 0..10)?;
        tokens::check(10)?;

        // A clone that panics in an extend_from_within: the clones before it stay.
        tokens::panic_on_clone(3);
        panics(|| v.extend_from_within(&arena, 1..6))?;
        same("after a panicking extend_from_within", v.iter().map(|t| t.value), (0..10).chain(1..3))?;
        tokens::check(12)?;
        drop(v);

        // A clone that panics in a clone_in: the clones before it dropped, the source whole.
        let v = ten(&arena);
        tokens::panic_on_clone(5);
        panics(|| drop(v.clone_in(&arena)))?;
        same("after a panicking clone_in", v.iter().map(|t| t.value), 0..10)?;
        tokens::check(10)?;
        drop(v);

        // A maker that panics in a resize_with: what it made before stays.
        let mut v = ten(&arena);
        let mut made = 0;
        panics(|| {
            v.resize_with(&arena, 15, || {
                assert!(made != 3, "in the maker");
                made += 1;
                Token::new(99 + made)
            })
        })?;
        same("after a panicking resize_with", v.iter().map(|t| t.value), (0..10).chain(100..103))?;
        tokens::check(13)?;
        drop(v);

        // An iterator that panics in a replace_range: the range gone, what it gave in its place.
        let mut v = ten(&arena);
        panics(|| v.replace_range(&arena, 2..5, (0..5).map(|i| if i == 3 { panic!("in the iterator") } else { Token::new(50 + i) })))?;
        same("after a panicking replace_range", v.iter().map(|t| t.value), [0, 1, 50, 51, 52, 5, 6, 7, 8, 9].into_iter())?;
        tokens::check(10)?;
        drop(v);

        // A drop that panics in an owning iterator's drop: the rest are still dropped.
        let mut it = ten(&arena).into_iter();
        drop(it.next());
        tokens::panic_on_drop(4);
        panics(|| drop(it))?;
        tokens::check(0)?;

        // A clone that panics in `FrameBox::from_slice_clone_in` (the one path of
        // `put_slice_clone`): the clones before it dropped.
        let items: StdVec<Token> = (0..5).map(Token::new).collect();
        tokens::panic_on_clone(3);
        panics(|| drop(FrameBox::from_slice_clone_in(&arena, &items)))?;
        tokens::check(5)?;
        drop(items);

        // An iterator that lies about its length to `FrameBox::from_iter_in` (the one path of
        // `put_iter`), short or long: a panic, and every item it gave dropped.
        panics(|| drop(FrameBox::from_iter_in(&arena, Liar { said: 5, gives: 3, given: 0 })))?;
        tokens::check(0)?;
        panics(|| drop(FrameBox::from_iter_in(&arena, Liar { said: 2, gives: 3, given: 0 })))?;
        tokens::check(0)
    })
}

/// Every refused growth leaves the vector as it was: the `try_` forms of the added methods over
/// a buffer that holds four `u64`s.
#[test]
fn frame_vec_refusals_keep_the_contents() {
    let inline = Inline::<32>::new();
    let counted = Erased::new(CountingBump::new(&inline));
    let arena = Arena::of_frame(&counted);
    let mut v = FrameVec::<u64>::try_from_iter_in(&arena, [10, 20, 30, 40]).expect("four fit");
    let refused = v.try_insert_shift(&arena, 1, 15).expect_err("a fifth does not");
    assert_eq!(refused.value, 15);
    assert!(matches!(refused.why, AllocFailure::Refused { .. }));
    assert_eq!(v.as_slice(), [10, 20, 30, 40]);
    assert!(matches!(v.try_extend(&arena, [50, 60]), Err(AllocFailure::Refused { .. })));
    assert_eq!(v.as_slice(), [10, 20, 30, 40], "nothing pushed past the room");
    let refused = v.try_sorted_insert(&arena, 25).expect_err("no room");
    assert_eq!(refused.value, 25);
    assert_eq!(v.as_slice(), [10, 20, 30, 40]);
    assert!(FrameVec::<u64>::try_from_iter_in(&arena, [1]).is_err(), "a second vector gets no room");
    // The added methods' refusals.
    assert!(matches!(v.try_resize(&arena, 6, 0), Err(AllocFailure::Refused { .. })));
    assert!(matches!(v.try_resize_with(&arena, 6, || 0), Err(AllocFailure::Refused { .. })));
    assert!(matches!(v.try_extend_from_within(&arena, 0..2), Err(AllocFailure::Refused { .. })));
    assert!(matches!(v.try_replace_range(&arena, 1..2, [1, 2, 3]), Err(AllocFailure::Refused { .. })));
    assert!(v.try_clone_in(&arena).is_err(), "no room for a copy");
    assert!(v.try_split_off(&arena, 2).is_err(), "no room for the tail");
    let elsewhere = testing::arena();
    let mut other = FrameVec::<u64>::from_iter_in(&elsewhere, [50]);
    assert!(matches!(v.try_append(&arena, &mut other), Err(AllocFailure::Refused { .. })));
    assert_eq!(other.as_slice(), [50], "a refused append leaves the source");
    assert!(arena.try_put_slice_clone(&[1u64]).is_err());
    assert!(arena.try_put_iter([1u64]).is_err());
    assert_eq!(v.as_slice(), [10, 20, 30, 40], "every refusal left the vector");
    // Those that need no room: a shrinking resize, an empty split, a replace no longer than its
    // range.
    v.try_resize(&arena, 4, 0).expect("the same length needs no room");
    assert!(v.try_split_off(&arena, 4).expect("an empty tail needs no block").is_empty());
    v.try_replace_range(&arena, 1..3, [21, 31]).expect("two for two needs no room");
    assert_eq!(v.as_slice(), [10, 21, 31, 40]);
    v.try_replace_range(&arena, 1..3, [20, 30]).expect("two for two needs no room");
    // The ones that need no room still work.
    assert_eq!(v.remove_shift(0), 10);
    v.try_insert_shift(&arena, 0, 5).expect("the room `remove_shift` left");
    assert_eq!(v.as_slice(), [5, 20, 30, 40]);
    counted.inner().assert_never_freed();
}

#[test]
fn into_slice_outlives_the_vector() {
    let arena = testing::arena();
    let frozen: &'static mut [u32] = {
        let mut v = FrameVec::<u32>::new();
        v.extend(&arena, 0..5);
        v.into_slice()
    };
    let later = FrameVec::<u32>::from_iter_in(&arena, 100..200);
    frozen[0] = 9;
    assert_eq!(frozen, [9, 1, 2, 3, 4]);
    assert_eq!(later.len(), 100);
}

// ---------------------------------------------------------------------------------------------
// Growing the newest block in place.

/// Two vectors and two arenas of one lifetime; each step pushes onto one vector through either
/// arena, one value at a time. The model knows which vector's block is each arena's newest (a
/// vector's block becomes the newest of the arena it was grown through, and stops being any
/// arena's when it moves), and holds that a growth is in place exactly when the vector's block
/// was the newest of the arena it was grown through: never another arena's block, never an
/// older block of the same arena. The contents hold too (an in-place growth over another
/// vector's block would overwrite it).
fn two_arenas_case(tape: &Tape) -> Result<(), Broke> {
    // At most 576 values a vector, so capacities up to 1024 `u64`s: both vectors' blocks in one
    // arena come to 32 KiB at the most, so no growth is refused for want of room.
    let (first, second) = (Inline::<{ 1 << 16 }>::new(), Inline::<{ 1 << 16 }>::new());
    let (first, second) = (Erased::new(CountingBump::new(&first)), Erased::new(CountingBump::new(&second)));
    let arenas = [Arena::of_frame(&first), Arena::of_frame(&second)];
    let counted = [first.inner(), second.inner()];
    let mut ours: [FrameVec<'_, u64>; 2] = [FrameVec::new(), FrameVec::new()];
    let mut model: [StdVec<u64>; 2] = [StdVec::new(), StdVec::new()];
    // The vector whose block is each arena's newest, if one's is.
    let mut newest: [Option<usize>; 2] = [None, None];
    for step in 0..tape.index(64, "steps") {
        let (v, k) = (tape.index(2, "vector"), tape.index(2, "arena"));
        for i in 0..tape.index(9, "pushes") as u64 + 1 {
            let (ptr, cap, extends) = (ours[v].as_ptr(), ours[v].capacity(), counted[k].extends());
            let value = step as u64 * 16 + i;
            ours[v].push(&arenas[k], value);
            model[v].push(value);
            if ours[v].capacity() == cap {
                continue;
            }
            let expected = cap > 0 && newest[k] == Some(v);
            let in_place = cap > 0 && ours[v].as_ptr() == ptr;
            if in_place != (counted[k].extends() > extends) {
                return Err(Broke::Harness(format!("vector {v}: the pointer and arena {k}'s count disagree")));
            }
            if in_place && !expected {
                return Err(Broke::Oracle(format!(
                    "vector {v} grew in place a block that was not its arena's newest (arena {k}, newest {:?})",
                    newest[k]
                )));
            }
            if !in_place && expected {
                return Err(Broke::Oracle(format!("vector {v}, the newest block of arena {k}, moved instead of growing")));
            }
            // Its block is now the newest of `k`, and no longer any block of the other arena's.
            for (at, slot) in newest.iter_mut().enumerate() {
                if at != k && *slot == Some(v) && !in_place {
                    *slot = None;
                }
            }
            newest[k] = Some(v);
        }
        for at in 0..2 {
            same("a vector over two arenas", ours[at].iter().copied(), model[at].iter().copied())?;
        }
    }
    for bump in counted {
        let (frees, grows, shrinks) = (bump.frees(), bump.grows(), bump.shrinks());
        if frees + grows + shrinks > 0 {
            return Err(Broke::Oracle(format!("called the arena back: {frees} deallocate, {grows} grow, {shrinks} shrink")));
        }
    }
    Ok(())
}

/// The refinement: growth is in place exactly for the newest block of the arena grown through.
#[test]
fn two_vectors_in_two_arenas_grow_in_place_only_at_the_top() {
    blaze_sim::check(cases(300), two_arenas_case);
}

#[test]
#[cfg_attr(miri, ignore = "a planted bug: two vectors overlap on purpose; its clean half is `two_vectors_in_two_arenas_grow_in_place_only_at_the_top`")]
fn the_oracle_catches_an_extension_without_the_top_check() {
    let run = |tape: &Tape, p: Plant| plant::with(p, || two_arenas_case(tape));
    blaze_sim::control(cases(300), Plant::Clean, Plant::ExtendIgnoresTop, "was not its arena's newest", run);
}

/// The footprint: a vector grown alone takes one block of its final capacity of the arena (1x),
/// where one that is never the newest block leaves every old block behind (about 2x). The same
/// for a string and a ring.
#[test]
fn a_lone_growing_vector_takes_its_final_size_once() {
    const N: u64 = 10_000;
    let opts = || TestArenaOpts { chunk: 1 << 20 };

    let lone = TestArena::new(opts());
    let arena = lone.arena();
    let mut v = FrameVec::<u64>::new();
    for i in 0..N {
        v.push(&arena, i);
    }
    let block = v.capacity() * 8;
    assert_eq!(v.capacity(), 16_384, "doubling from 4");
    assert_eq!(lone.used(), block, "1x: every growth in place, nothing left behind");
    assert!(v.iter().copied().eq(0..N));

    // Another block after each growth: the vector is never the newest, so each growth moves.
    let crowded = TestArena::new(opts());
    let arena = crowded.arena();
    let mut w = FrameVec::<u64>::new();
    let mut fences = 0;
    for i in 0..N {
        let cap = w.capacity();
        w.push(&arena, i);
        if w.capacity() != cap {
            arena.put(0u64);
            fences += 1;
        }
    }
    // Capacities 4, 8, .., 16_384 are all left in the arena: 2 * 16_384 - 4 of them.
    assert_eq!(crowded.used(), (2 * 16_384 - 4) * 8 + fences * 8, "about 2x: every old block left behind");
    assert!(w.iter().copied().eq(0..N));

    let text = TestArena::new(opts());
    let arena = text.arena();
    let mut s = FrameString::new();
    for _ in 0..N {
        s.push(&arena, 'x');
    }
    assert_eq!(text.used(), s.capacity(), "a string: 1x");

    let ring = TestArena::new(opts());
    let arena = ring.arena();
    let mut q = FrameDeque::<u64>::new();
    for i in 0..N {
        // Both ends, so the ring wraps when it grows and the wrapped part moves within the block.
        if i % 3 == 0 { q.push_front(&arena, i) } else { q.push_back(&arena, i) }
    }
    assert_eq!(ring.used(), q.capacity() * 8, "a ring: 1x");
    let mut model = StdDeque::new();
    for i in 0..N {
        if i % 3 == 0 { model.push_front(i) } else { model.push_back(i) }
    }
    assert!(q.iter().copied().eq(model.iter().copied()), "the wrapped values moved in place, in order");
}

/// A test arena takes chunks as it needs them, gives all but the first back on `reset`, and
/// `with_arena` makes and frees one per call.
#[test]
fn a_test_arena_resets_and_frees() {
    let mut test = TestArena::new(TestArenaOpts { chunk: 1 << 10 });
    {
        let arena = test.arena();
        // The first chunk, of the size asked for; then one for what it cannot hold.
        arena.put(1u64);
        assert_eq!(test.held(), 1 << 10);
        let big = FrameVec::<u8>::from_iter_in(&arena, (0..5000u32).map(|i| i as u8));
        assert!(test.held() > 1 << 10, "a second chunk for what the first could not hold");
        assert!(big.iter().copied().eq((0..5000u32).map(|i| i as u8)));
    }
    test.reset();
    assert_eq!((test.used(), test.held()), (0, 1 << 10), "all but the first chunk given back");
    let arena = test.arena();
    let small = arena.put_slice(&[1u32, 2, 3]);
    assert_eq!(small, [1, 2, 3]);
    let total = testing::with_arena(|arena| {
        let v = FrameVec::<u64>::from_iter_in(&arena, 1..=100);
        v.iter().sum::<u64>()
    });
    assert_eq!(total, 5050);
}

// ---------------------------------------------------------------------------------------------
// FrameString.

const PIECES: [&str; 6] = ["", "a", "é", "日本", "🦀", "xyz"];

fn frame_string_case(tape: &Tape) -> Result<(), Broke> {
    in_arena(|arena| {
        let mut ours = FrameString::new();
        let mut model = StdString::new();
        for _ in 0..tape.index(40, "steps") {
            let piece = *tape.pick(&PIECES, "piece").unwrap_or(&"");
            match tape.below(11, "op") {
                0 | 1 => {
                    ours.push_str(&arena, piece);
                    model.push_str(piece);
                }
                6 => {
                    // `chars()` promises a quarter of its bytes, so most of these chars are past
                    // the size hint.
                    let text = piece.repeat(tape.index(4, "times"));
                    ours.extend(&arena, text.chars());
                    model.extend(text.chars());
                }
                7 => {
                    let chars: StdVec<char> = piece.repeat(tape.index(4, "times")).chars().collect();
                    ours.try_extend(&arena, chars.iter())
                        .map_err(|failure| Broke::Oracle(format!("try_extend of {chars:?} refused: {failure:?}")))?;
                    model.extend(chars.iter());
                }
                8 => {
                    // A filter promises nothing: every piece is past the size hint.
                    let longest = tape.index(5, "longest");
                    ours.extend(&arena, PIECES.iter().copied().filter(|p| p.len() <= longest));
                    model.extend(PIECES.iter().copied().filter(|p| p.len() <= longest));
                }
                9 => {
                    let elsewhere = testing::with_arena(|other| StdString::from(ours.clone_in(&other).as_str()));
                    same("clone_in another arena", elsewhere.chars(), model.chars())?;
                    let copy = ours.try_clone_in(&arena).map_err(|failure| Broke::Oracle(format!("try_clone_in refused: {failure:?}")))?;
                    // The steps after go on with the copy.
                    ours = copy;
                }
                2 => {
                    let ch = piece.chars().next().unwrap_or('z');
                    ours.push(&arena, ch);
                    model.push(ch);
                }
                3 => same("pop", ours.pop().into_iter(), model.pop().into_iter())?,
                4 => {
                    let cuts: StdVec<usize> = model.char_indices().map(|(at, _)| at).chain([model.len()]).collect();
                    let at = *tape.pick(&cuts, "cut").unwrap_or(&0);
                    ours.truncate(at);
                    model.truncate(at);
                }
                5 => {
                    let n = tape.below(100, "n");
                    write!(ours.sink(&arena), "{n}-").map_err(|_| Broke::Oracle(StdString::from("write! failed")))?;
                    model.push_str(&format!("{n}-"));
                }
                _ => {
                    ours.clear();
                    model.clear();
                }
            }
            same("the string", ours.as_str().chars(), model.chars())?;
            same("the length", [ours.len()].into_iter(), [model.len()].into_iter())?;
        }
        let frozen: &str = ours.into_str();
        same("into_str", frozen.chars(), model.chars())
    })
}

/// The refinement: `FrameString` matches std's `String` (multibyte text, cuts at boundaries, a
/// `sink`'s writes, `extend` of chars, `&char`s and `&str`s past their size hints, a clone into
/// this arena and another) and never calls the arena back.
#[test]
fn frame_string_matches_std() {
    blaze_sim::check(cases(300), frame_string_case);
}

#[test]
#[cfg_attr(miri, ignore = "a planted bug: tests the oracle, not unsafe code; its clean half is `frame_string_matches_std`")]
fn the_oracle_catches_a_truncate_that_cuts_nothing() {
    let run = |tape: &Tape, p: Plant| plant::with(p, || frame_string_case(tape));
    blaze_sim::control(cases(300), Plant::Clean, Plant::FrameStringTruncateKeepsLen, "differs from the model", run);
}

#[test]
#[cfg_attr(miri, ignore = "a planted bug: tests the oracle, not unsafe code; its clean half is `frame_string_matches_std`")]
fn the_oracle_catches_a_string_extend_that_trusts_the_hint() {
    let run = |tape: &Tape, p: Plant| plant::with(p, || frame_string_case(tape));
    blaze_sim::control(cases(300), Plant::Clean, Plant::FrameStringExtendTrustsHint, "differs from the model", run);
}

#[test]
fn frame_string_refuses_a_piece_whole_and_compares_as_str() {
    let inline = Inline::<8>::new();
    let erased = Erased::new(&inline);
    let arena = Arena::of_frame(&erased);
    let mut s = FrameString::with_capacity_in(&arena, 8);
    s.push_str(&arena, "abcdef");
    assert!(matches!(s.try_push_str(&arena, "ghi"), Err(AllocFailure::Refused { .. })), "9 bytes do not fit 8");
    assert_eq!(s, "abcdef", "the refused piece wrote nothing");
    s.push(&arena, 'g');
    assert_eq!(s.as_str(), "abcdefg");
    // A `'static` bump narrowed to this arena's lifetime (`Bump` is covariant; the brand is not).
    let other = Arena::of(testing::bump());
    assert!(s < FrameString::from_str_in(&other, "b"));
    let caught = catch_unwind(AssertUnwindSafe(|| {
        let mut t = FrameString::from_str_in(&testing::arena(), "日本");
        t.truncate(1);
    }));
    assert!(caught.is_err(), "a cut inside a character panics");
}

// ---------------------------------------------------------------------------------------------
// FrameDeque.

fn frame_deque_case(tape: &Tape) -> Result<(), Broke> {
    tokens::fresh();
    in_arena(|arena| {
        {
            let mut ours: FrameDeque<'_, Token> = FrameDeque::new();
            let mut model: StdDeque<u64> = StdDeque::new();
            for _ in 0..tape.index(64, "steps") {
                let v = tape.below(1000, "value");
                match tape.below(9, "op") {
                    0 | 1 => {
                        ours.push_back(&arena, Token::new(v));
                        model.push_back(v);
                    }
                    6 => {
                        // An exact hint: one reserve, then the items run across the block's end
                        // when the ring wraps.
                        let k = tape.index(9, "k") as u64;
                        ours.extend(&arena, (0..k).map(|i| Token::new(v + i)));
                        model.extend((0..k).map(|i| v + i));
                    }
                    7 => {
                        // A filter promises nothing: the ring grows part way through.
                        let k = tape.index(9, "k") as u64;
                        ours.try_extend(&arena, (0..k).filter(|i| i % 3 != 2).map(|i| Token::new(v + i)))
                            .map_err(|failure| Broke::Oracle(format!("try_extend of {k} refused: {failure:?}")))?;
                        model.extend((0..k).filter(|i| i % 3 != 2).map(|i| v + i));
                    }
                    2 | 3 => {
                        ours.push_front(&arena, Token::new(v));
                        model.push_front(v);
                    }
                    4 => same("pop_front", ours.pop_front().map(|t| t.value).into_iter(), model.pop_front().into_iter())?,
                    5 => same("pop_back", ours.pop_back().map(|t| t.value).into_iter(), model.pop_back().into_iter())?,
                    _ if tape.coin("clear") => {
                        ours.clear();
                        model.clear();
                    }
                    _ => {
                        let at = tape.index(model.len() + 1, "at");
                        same("get", ours.get(at).map(|t| t.value).into_iter(), model.get(at).copied().into_iter())?;
                    }
                }
                same("the ring", ours.iter().map(|t| t.value), model.iter().copied())?;
                same("the ring backwards", ours.iter().rev().map(|t| t.value), model.iter().rev().copied())?;
                same("front", ours.front().map(|t| t.value).into_iter(), model.front().copied().into_iter())?;
                same("back", ours.back().map(|t| t.value).into_iter(), model.back().copied().into_iter())?;
                tokens::check(model.len())?;
            }
        }
        tokens::check(0)
    })
}

/// The refinement: `FrameDeque` matches std's `VecDeque` through wraps and growth (an `extend`
/// across the wrap, and one that grows part way), runs every drop once, and never calls the
/// arena back.
#[test]
fn frame_deque_matches_std() {
    blaze_sim::check(cases(300), frame_deque_case);
}

#[test]
#[cfg_attr(miri, ignore = "a planted bug: tests the oracle, not unsafe code; its clean half is `frame_deque_matches_std`")]
fn the_oracle_catches_a_deque_growth_that_keeps_the_wrap() {
    let run = |tape: &Tape, p: Plant| plant::with(p, || frame_deque_case(tape));
    blaze_sim::control(cases(300), Plant::Clean, Plant::FrameDequeGrowKeepsWrap, "differs from the model", run);
}

#[test]
#[cfg_attr(miri, ignore = "a planted bug: tests the oracle, not unsafe code; its clean half is `frame_deque_matches_std`")]
fn the_oracle_catches_a_deque_extend_that_wraps_to_the_front() {
    let run = |tape: &Tape, p: Plant| plant::with(p, || frame_deque_case(tape));
    blaze_sim::control(cases(300), Plant::Clean, Plant::FrameDequeExtendWrapsToFront, "differs from the model", run);
}

#[test]
fn frame_deque_refusals_keep_the_ring() {
    let inline = Inline::<32>::new();
    let counted = Erased::new(CountingBump::new(&inline));
    let arena = Arena::of_frame(&counted);
    let mut q = FrameDeque::<u64>::new();
    q.push_back(&arena, 2);
    q.push_front(&arena, 1);
    q.push_back(&arena, 3);
    q.push_front(&arena, 0);
    let refused = q.try_push_back(&arena, 4).expect_err("four `u64`s fill 32 bytes");
    assert_eq!(refused.value, 4);
    let refused = q.try_push_front(&arena, 9).expect_err("still full");
    assert_eq!(refused.value, 9);
    assert!(q.iter().copied().eq([0, 1, 2, 3]));
    assert_eq!(q.pop_front(), Some(0));
    q.push_back(&arena, 4);
    assert!(q.iter().copied().eq([1, 2, 3, 4]), "the room a pop left wraps");
    counted.inner().assert_never_freed();
}

// ---------------------------------------------------------------------------------------------
// `FrameSortedMap` and `FrameSortedSet`.

/// A sorted map of `u16` to `Token` against a `BTreeMap` of the values, and a sorted set of the
/// keys against a `BTreeSet`: insert, get-or-insert, entry, remove, pop, retain, range, every
/// key looked up and the walk compared in order after every step; no arena call-back.
fn frame_sorted_case(tape: &Tape) -> Result<(), Broke> {
    tokens::fresh();
    in_arena(|arena| {
        let mut ours: FrameSortedMap<'_, u16, Token> = FrameSortedMap::new();
        let mut set: FrameSortedSet<'_, u16> = FrameSortedSet::new();
        let mut model: std::collections::BTreeMap<u16, u64> = std::collections::BTreeMap::new();
        let keys = 1 + tape.below(60, "keys") as u16;
        for _ in 0..tape.index(80, "steps") {
            let key = tape.below(u64::from(keys), "key") as u16;
            let v = tape.below(1000, "value");
            match tape.below(8, "op") {
                0 | 1 => {
                    let old = ours.insert(&arena, key, Token::new(v)).map(|t| t.value);
                    if old != model.insert(key, v) {
                        return Err(Broke::Oracle(format!("insert {key}: the old value differs from the model")));
                    }
                    if set.insert(&arena, key) == old.is_some() {
                        return Err(Broke::Oracle(format!("set insert {key}: newness differs from the model")));
                    }
                }
                2 => {
                    let got = ours.get_or_insert_with(&arena, &key, |k| (*k, Token::new(v))).value;
                    let want = *model.entry(key).or_insert(v);
                    set.insert(&arena, key);
                    if got != want {
                        return Err(Broke::Oracle(format!("get_or_insert_with {key}: {got}, differs from the model's {want}")));
                    }
                }
                3 => {
                    let got = ours.entry(&arena, key).and_modify(|t| t.value += 7).or_insert_with(|| Token::new(v)).value;
                    let want = *model.entry(key).and_modify(|held| *held += 7).or_insert(v);
                    set.insert(&arena, key);
                    if got != want {
                        return Err(Broke::Oracle(format!("entry {key}: {got}, differs from the model's {want}")));
                    }
                }
                4 | 5 => {
                    let got = ours.remove(&key).map(|t| t.value);
                    if got != model.remove(&key) || set.remove(&key) != got.is_some() {
                        return Err(Broke::Oracle(format!("remove {key}: differs from the model")));
                    }
                }
                6 => {
                    let first = tape.coin("first");
                    let got = if first { ours.pop_first() } else { ours.pop_last() }.map(|(k, t)| (k, t.value));
                    let want = if first { model.pop_first() } else { model.pop_last() };
                    if let Some((k, _)) = got {
                        set.remove(&k);
                    }
                    if got != want {
                        return Err(Broke::Oracle(format!("pop: {got:?}, differs from the model's {want:?}")));
                    }
                }
                _ => {
                    let m = 2 + tape.below(3, "m") as u16;
                    ours.retain(|k, _| k % m != 0);
                    set.retain(|k| k % m != 0);
                    model.retain(|k, _| k % m != 0);
                }
            }
            let walked: StdVec<(u16, u64)> = ours.iter().map(|(k, t)| (*k, t.value)).collect();
            let modelled: StdVec<(u16, u64)> = model.iter().map(|(k, v)| (*k, *v)).collect();
            if walked != modelled || !set.iter().copied().eq(model.keys().copied()) {
                return Err(Broke::Oracle(format!("the walk {walked:?} differs from the model's {modelled:?}")));
            }
            for probe in 0..keys {
                if ours.get(&probe).map(|t| t.value) != model.get(&probe).copied() || set.contains(&probe) != model.contains_key(&probe) {
                    return Err(Broke::Oracle(format!("get {probe}: differs from the model")));
                }
            }
            let (lo, hi) = (key / 2, key);
            if !ours.range(lo..hi).map(|(k, t)| (*k, t.value)).eq(model.range(lo..hi).map(|(k, v)| (*k, *v))) {
                return Err(Broke::Oracle(format!("range {lo}..{hi}: differs from the model")));
            }
            tokens::check(model.len())?;
        }
        drop(ours);
        tokens::check(0)
    })
}

/// `FrameTexts` against a `Vec<String>` and `FrameLists` of `Token`s against a `Vec<Vec<u64>>`:
/// push, pop, clear, every row and string read back and the walks compared after every step,
/// the tokens counted; no arena call-back.
fn frame_flat_case(tape: &Tape) -> Result<(), Broke> {
    tokens::fresh();
    in_arena(|arena| {
        let mut texts = FrameTexts::new();
        let mut lists: FrameLists<'_, Token> = FrameLists::new();
        let mut model_texts: StdVec<StdString> = StdVec::new();
        let mut model_lists: StdVec<StdVec<u64>> = StdVec::new();
        for _ in 0..tape.index(60, "steps") {
            match tape.below(6, "op") {
                0 | 1 => {
                    let text = *tape.one_of(&["", "a", "naïve", "a longer line of text"], "text");
                    if texts.push(&arena, text) != model_texts.len() {
                        return Err(Broke::Oracle(format!("push {text:?}: the index differs from the model")));
                    }
                    model_texts.push(StdString::from(text));
                    let n = tape.index(6, "row len");
                    let v = tape.below(1000, "v");
                    let row: StdVec<u64> = (0..n as u64).map(|i| v + i).collect();
                    if lists.push_row(&arena, row.iter().map(|&x| Token::new(x))) != model_lists.len() {
                        return Err(Broke::Oracle(StdString::from("push_row: the index differs from the model")));
                    }
                    model_lists.push(row);
                }
                2 | 3 => {
                    if texts.pop() != model_texts.pop().is_some() || lists.pop_row() != model_lists.pop().is_some() {
                        return Err(Broke::Oracle(StdString::from("pop: differs from the model")));
                    }
                }
                4 => {
                    let at = tape.index(8, "row");
                    match (lists.get_mut(at), model_lists.get_mut(at)) {
                        (Some(ours), Some(theirs)) => {
                            ours.iter_mut().for_each(|t| t.value += 1);
                            theirs.iter_mut().for_each(|x| *x += 1);
                        }
                        (None, None) => {}
                        _ => return Err(Broke::Oracle(format!("get_mut {at}: differs from the model"))),
                    }
                }
                _ => {
                    texts.clear();
                    lists.clear();
                    model_texts.clear();
                    model_lists.clear();
                }
            }
            if !texts.iter().eq(model_texts.iter().map(StdString::as_str)) || texts.len() != model_texts.len() {
                return Err(Broke::Oracle(format!("the texts {texts:?} differ from the model's {model_texts:?}")));
            }
            let rows: StdVec<StdVec<u64>> = lists.iter().map(|row| row.iter().map(|t| t.value).collect()).collect();
            if rows != model_lists {
                return Err(Broke::Oracle(format!("the rows {rows:?} differ from the model's {model_lists:?}")));
            }
            tokens::check(model_lists.iter().map(StdVec::len).sum())?;
        }
        drop(lists);
        tokens::check(0)
    })
}

#[test]
fn frame_texts_and_lists_match_std() {
    blaze_sim::check(cases(300), frame_flat_case);
}

#[test]
#[cfg_attr(miri, ignore = "a planted bug: tests the oracle, not unsafe code; its clean half is `frame_texts_and_lists_match_std`")]
fn the_oracle_catches_a_pop_row_that_keeps_its_items() {
    let run = |tape: &Tape, p: Plant| plant::with(p, || frame_flat_case(tape));
    // The kept items are still live when the step's count is taken: the token book sees them.
    blaze_sim::control(cases(300), Plant::Clean, Plant::FrameListsPopKeepsItems, "never dropped", run);
}

#[test]
fn frame_sorted_map_and_set_match_std() {
    blaze_sim::check(cases(300), frame_sorted_case);
}

#[test]
#[cfg_attr(miri, ignore = "a planted bug: tests the oracle, not unsafe code; its clean half is `frame_sorted_map_and_set_match_std`")]
fn the_oracle_catches_a_sorted_insert_that_appends() {
    let run = |tape: &Tape, p: Plant| plant::with(p, || frame_sorted_case(tape));
    blaze_sim::control(cases(300), Plant::Clean, Plant::FrameSortedInsertAppends, "differs from the model", run);
}
