//! The compatibility search and iterator entry points against byte-at-a-time models.

use alloc::{format, vec::Vec};

use blaze_sim::{Broke, Config, Tape};

use crate::{memchr, memchr_iter, memchr2, memchr3, memmem, memrchr, memrchr2, memrchr3, paths};

/// The bytes the haystacks are made of: few, so hits are common; the ones the tree searches for.
const ALPHABET: &[u8] = b"ab\n\r\"\\*/";

fn byte(tape: &Tape) -> u8 {
    ALPHABET[tape.index(ALPHABET.len(), "byte")]
}

/// The reference model: the first byte of `haystack` in `needles`, one byte at a time.
fn naive_find(needles: &[u8], haystack: &[u8]) -> Option<usize> {
    haystack.iter().position(|b| needles.contains(b))
}

fn naive_rfind(needles: &[u8], haystack: &[u8]) -> Option<usize> {
    haystack.iter().rposition(|b| needles.contains(b))
}

/// The reference model: the first start of `needle`, compared at every start.
fn naive_find_bytes(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    let last = haystack.len().checked_sub(needle.len())?;
    (0..=last).find(|&at| haystack[at..at + needle.len()] == *needle)
}

/// The reference model of `find_iter`: the starts that do not overlap.
fn naive_find_all(haystack: &[u8], needle: &[u8]) -> Vec<usize> {
    let mut found = Vec::new();
    let mut at = 0;
    while at <= haystack.len() {
        let Some(start) = naive_find_bytes(&haystack[at..], needle) else { break };
        found.push(at + start);
        at += start + needle.len().max(1);
    }
    found
}

fn same<T: PartialEq + core::fmt::Debug>(what: &str, got: T, want: T) -> Result<(), Broke> {
    if got == want {
        Ok(())
    } else {
        Err(Broke::Oracle(format!("{what}: got {got:?}, the naive search {want:?}")))
    }
}

/// The refinement: each search on the vector `L` equals its byte-at-a-time model.
fn case(tape: &Tape) -> Result<(), Broke> {
    let buffer = tape.vec(0..=150, "haystack", byte);
    let start = tape.index(buffer.len() + 1, "start");
    let haystack = &buffer[start..];
    let [a, b, c] = [byte(tape), byte(tape), byte(tape)];
    let first = naive_find(&[a], haystack);
    same("memchr", memchr(a, haystack), first)?;
    same("portable_16", paths::portable_16(a, haystack), first)?;
    same("portable_32", paths::portable_32(a, haystack), first)?;
    same("memchr2", memchr2(a, b, haystack), naive_find(&[a, b], haystack))?;
    same("memchr3", memchr3(a, b, c, haystack), naive_find(&[a, b, c], haystack))?;
    same("memrchr", memrchr(a, haystack), naive_rfind(&[a], haystack))?;
    same("memrchr2", memrchr2(a, b, haystack), naive_rfind(&[a, b], haystack))?;
    same("memrchr3", memrchr3(a, b, c, haystack), naive_rfind(&[a, b, c], haystack))?;

    let needle = if tape.coin("independent needle") {
        tape.vec(0..=6, "needle", byte)
    } else {
        let from = tape.index(haystack.len() + 1, "needle start");
        let len = tape.index(haystack.len() - from + 1, "needle length").min(20);
        haystack[from..from + len].to_vec()
    };
    let want = naive_find_bytes(haystack, &needle);
    same("memmem::find", memmem::find(haystack, &needle), want)?;
    same("Two-Way", crate::find_two_way(haystack, &needle), want)
}

#[test]
fn dense_candidates_preserve_the_first_match_and_nonoverlapping_iteration() {
    let mut haystack = [b'a'; 4096];
    let mut needle = [b'a'; 257];
    for period in [2, 6, 16, 127, 256] {
        needle.fill(b'a');
        for index in (1..needle.len()).step_by(period) {
            needle[index] = b'b';
        }
        haystack.fill(b'a');
        let finder = memmem::Finder::new(&needle);
        assert_eq!(finder.find(&haystack), None);
        for start in [1023, 2048] {
            haystack[start..start + needle.len()].copy_from_slice(&needle);
        }
        assert_eq!(finder.find(&haystack), naive_find_bytes(&haystack, &needle));
        assert_eq!(
            finder.find_iter(&haystack).collect::<Vec<_>>(),
            naive_find_all(&haystack, &needle)
        );
    }
    // Long common prefixes force expensive failed verifications before the switch.
    needle.fill(b'a');
    needle[255] = b'b';
    haystack.fill(b'a');
    haystack[4094] = b'b';
    assert_eq!(memmem::find(&haystack, &needle), Some(haystack.len() - needle.len()));
}

#[derive(Clone, Copy, Debug)]
enum Plant {
    Clean,
    DropsLastLane,
}

fn find_swar_planted(needle: u8, haystack: &[u8], plant: Plant) -> Option<usize> {
    use crate::simd::swar::ByteChunk;

    let mut at = 0;
    let target = ByteChunk::splat(needle);
    while let Some(chunk) = ByteChunk::load_unaligned(&haystack[at..]) {
        let mask = chunk.eq(target).to_mask();
        let lane = match plant {
            Plant::Clean => mask.first_set(),
            Plant::DropsLastLane => mask.first_set().filter(|&lane| lane + 1 < ByteChunk::WIDTH),
        };
        if let Some(lane) = lane {
            return Some(at + lane);
        }
        at += ByteChunk::WIDTH;
    }
    haystack[at..].iter().position(|&b| b == needle).map(|lane| at + lane)
}

fn find_native_planted(needle: u8, haystack: &[u8], plant: Plant) -> Option<usize> {
    use crate::simd::ByteChunk;

    let mut at = 0;
    let target = ByteChunk::splat(needle);
    while let Some(chunk) = ByteChunk::load_unaligned(&haystack[at..]) {
        let mask = chunk.eq(target).to_mask();
        let lane = match plant {
            Plant::Clean => mask.first_set(),
            Plant::DropsLastLane => mask.first_set().filter(|&lane| lane + 1 < ByteChunk::WIDTH),
        };
        if let Some(lane) = lane {
            return Some(at + lane);
        }
        at += ByteChunk::WIDTH;
    }
    haystack[at..].iter().position(|&b| b == needle).map(|lane| at + lane)
}

#[test]
fn the_compatibility_searches_are_the_naive_search() {
    blaze_sim::check(Config::cases(500), case);
}

#[test]
fn the_oracle_catches_a_word_mask_that_drops_the_last_lane() {
    let run = |tape: &Tape, plant: Plant| {
        let buffer = tape.vec(0..=150, "haystack", byte);
        let start = tape.index(buffer.len() + 1, "start");
        let haystack = &buffer[start..];
        let needle = byte(tape);
        same(
            "word find",
            find_swar_planted(needle, haystack, plant),
            naive_find(&[needle], haystack),
        )
    };
    blaze_sim::control(
        Config::cases(500),
        Plant::Clean,
        Plant::DropsLastLane,
        "the naive search",
        run,
    );
}

#[test]
fn the_oracle_catches_a_native_mask_that_drops_the_last_lane() {
    let run = |tape: &Tape, plant: Plant| {
        let buffer = tape.vec(0..=150, "haystack", byte);
        let start = tape.index(buffer.len() + 1, "start");
        let haystack = &buffer[start..];
        let needle = byte(tape);
        same(
            "native find",
            find_native_planted(needle, haystack, plant),
            naive_find(&[needle], haystack),
        )
    };
    blaze_sim::control(
        Config::cases(500),
        Plant::Clean,
        Plant::DropsLastLane,
        "the naive search",
        run,
    );
}

/// The public paths, on this target's vector: the iterators from both ends and the finder.
fn iterators(tape: &Tape) -> Result<(), Broke> {
    let haystack = tape.vec(0..=150, "haystack", byte);
    let needle = byte(tape);
    let want: Vec<usize> = (0..haystack.len()).filter(|&at| haystack[at] == needle).collect();
    same("memchr_iter forward", memchr_iter(needle, &haystack).collect::<Vec<_>>(), want.clone())?;
    let mut backward: Vec<usize> = memchr_iter(needle, &haystack).rev().collect();
    backward.reverse();
    same("memchr_iter backward", backward, want)?;
    let bytes = tape.vec(0..=3, "needle", byte);
    same(
        &format!("find_iter {bytes:?} in {haystack:?}"),
        memmem::find_iter(&haystack, &bytes[..]).collect::<Vec<_>>(),
        naive_find_all(&haystack, &bytes),
    )?;
    same(
        "a finder",
        memmem::Finder::new(&bytes[..]).find(&haystack),
        naive_find_bytes(&haystack, &bytes),
    )
}

#[test]
fn the_iterators_and_the_finder_are_the_naive_search() {
    blaze_sim::check(Config::cases(300), iterators);
}
