//! The arena-lived containers that do not carry their allocator (`UNMANAGED-RULES.md`):
//! [`Arena`] and its `put` family, [`Alloc::arena`]'s flag, and `FrameVec`'s added methods,
//! `FrameString` and `FrameDeque`, each against its std model with `Token`s counting the drops,
//! over a [`CountingBump`] that counts every `deallocate`, `grow` and `shrink` an arena
//! container must never make (`Arena`'s point 1), and each with one planted bug its oracle
//! must catch (rule 53):
//!
//! | container | plant | the line whose removal makes the control fail |
//! |---|---|---|
//! | `FrameVec` | `Plant::FrameRemoveSwaps` | frame_vec.rs, `FrameVec::remove`: `return self.raw.swap_remove(index);` |
//! | `FrameString` | `Plant::FrameStringTruncateKeepsLen` | frame_string.rs, `FrameString::truncate`: `return;` under the plant |
//! | `FrameDeque` | `Plant::FrameDequeGrowKeepsWrap` | frame_deque.rs, `try_grow_to`: the `let (head, first) = ..` under the plant |
//!
//! That the brand keeps a container inside its arena's borrow is a compile-time fact: the
//! `compile_fail` examples on [`Arena`] (a vector outliving its arena, a slice frozen out of
//! one), beside the passing one.

use core::fmt::Write as _;
use std::{
    collections::VecDeque as StdDeque,
    format,
    panic::{AssertUnwindSafe, catch_unwind},
    string::{String as StdString, ToString},
    vec::Vec as StdVec,
};

use blaze_sim::{Broke, Tape};

use super::{Counting, Token, bounds, cases, panics, same, tokens};
use crate::{
    Alloc, AllocFailure, Arena, Erased, FrameDeque, FrameString, FrameVec, Inline,
    plant::{self, Plant},
    testing::{self, CountingBump},
};

/// Room enough for a case's growth: every growth is a fresh block (never a resize), so a
/// case's blocks add up, at most a few times its largest.
const ROOM: usize = 1 << 16;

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

/// `Alloc::arena` is `Some` exactly for a bump arena's handle: the flag of the header's table.
#[test]
fn alloc_arena_is_some_only_for_a_bump_arena() {
    // A test frame: the process's test bump, an `Erased<TestBump>`.
    assert!(testing::bump().alloc().arena().is_some(), "the test bump's handle is an arena");
    // An `Inline` buffer's, through `Erased`.
    let inline = Inline::<256>::new();
    let erased = Erased::new(&inline);
    let arena = erased.handle().arena().expect("an `Erased<&Inline>` is a bump arena");
    let mut v = FrameVec::<u64>::new();
    v.push(&arena, 7);
    assert!(inline.used() >= 8, "the arena it gave allocates from the same buffer");
    // A counting bump over it: still an arena.
    let counted = Erased::new(CountingBump::new(&inline));
    assert!(counted.handle().arena().is_some());
    // The heap: not one.
    assert!(testing::heap().alloc().arena().is_none(), "the heap is not a bump arena");
    // A general allocator, counted: not one, though `Erased` wraps both.
    let general = Counting::new();
    let erased = Erased::new(&general);
    assert!(erased.handle().arena().is_none(), "a counting general allocator is not a bump arena");
}

#[test]
fn expect_arena_names_the_allocator_and_the_caller() {
    let general = Counting::new();
    let erased = Erased::new(&general);
    let handle: Alloc<'_> = erased.handle();
    let panic = catch_unwind(AssertUnwindSafe(|| handle.expect_arena())).expect_err("a general allocator is refused");
    let message = panic
        .downcast_ref::<StdString>()
        .cloned()
        .or_else(|| panic.downcast_ref::<&str>().map(|s| s.to_string()))
        .expect("a text panic");
    assert!(message.contains("expect_arena"), "names the call: {message}");
    assert!(message.contains("Counting"), "names the allocator's type: {message}");
    assert!(message.contains("not a bump arena"), "says why: {message}");
    // The caller is the panic's location (`#[track_caller]` on `expect_arena` and its cold
    // path), which the panic hook prints beside the message.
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
                match tape.below(12, "op") {
                    0 | 1 => {
                        ours.push(&arena, Token::new(v));
                        model.push(v);
                    }
                    2 => {
                        let at = tape.index(len + 1, "at");
                        ours.insert(&arena, at, Token::new(v));
                        model.insert(at, v);
                    }
                    3 if len > 0 => {
                        let at = tape.index(len, "at");
                        same("remove", [ours.remove(at).value].into_iter(), [model.remove(at)].into_iter())?;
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

/// The refinement: `FrameVec`'s insert, remove, retain, dedup, extend, drain, sorted insert and
/// freeze match std's `Vec`, run every drop once, and never call the arena back.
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

/// Every refused growth leaves the vector as it was: the `try_` forms of the added methods over
/// a buffer that holds four `u64`s.
#[test]
fn frame_vec_refusals_keep_the_contents() {
    let inline = Inline::<32>::new();
    let counted = Erased::new(CountingBump::new(&inline));
    let arena = Arena::of_frame(&counted);
    let mut v = FrameVec::<u64>::try_from_iter_in(&arena, [10, 20, 30, 40]).expect("four fit");
    let refused = v.try_insert(&arena, 1, 15).expect_err("a fifth does not");
    assert_eq!(refused.value, 15);
    assert!(matches!(refused.why, AllocFailure::Refused { .. }));
    assert_eq!(v.as_slice(), [10, 20, 30, 40]);
    assert!(matches!(v.try_extend(&arena, [50, 60]), Err(AllocFailure::Refused { .. })));
    assert_eq!(v.as_slice(), [10, 20, 30, 40], "nothing pushed past the room");
    let refused = v.try_sorted_insert(&arena, 25).expect_err("no room");
    assert_eq!(refused.value, 25);
    assert_eq!(v.as_slice(), [10, 20, 30, 40]);
    assert!(FrameVec::<u64>::try_from_iter_in(&arena, [1]).is_err(), "a second vector gets no room");
    // The ones that need no room still work.
    assert_eq!(v.remove(0), 10);
    v.try_insert(&arena, 0, 5).expect("the room `remove` left");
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
// FrameString.

const PIECES: [&str; 6] = ["", "a", "é", "日本", "🦀", "xyz"];

fn frame_string_case(tape: &Tape) -> Result<(), Broke> {
    in_arena(|arena| {
        let mut ours = FrameString::new();
        let mut model = StdString::new();
        for _ in 0..tape.index(40, "steps") {
            let piece = *tape.pick(&PIECES, "piece").unwrap_or(&"");
            match tape.below(7, "op") {
                0 | 1 => {
                    ours.push_str(&arena, piece);
                    model.push_str(piece);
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
/// `sink`'s writes) and never calls the arena back.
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
                match tape.below(7, "op") {
                    0 | 1 => {
                        ours.push_back(&arena, Token::new(v));
                        model.push_back(v);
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

/// The refinement: `FrameDeque` matches std's `VecDeque` through wraps and growth, runs every
/// drop once, and never calls the arena back.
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
