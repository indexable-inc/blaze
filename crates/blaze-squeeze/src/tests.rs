//! The squeezed record's promises: every record comes back as it went in, with its dictionary or
//! none; a reader without the dictionary is refused by its name; corrupt bytes are refused or
//! decode to the very record (a flip in a bit nothing reads); truncated bytes and bytes after the
//! frame are refused; a size over the limit is refused before the output grows; and each oracle
//! catches the bug its control plants (taken through the plant seam, `blaze_own::planted`).
//!
//! Every buffer is in the test heap (`blaze_own::testing::TestHeap`, D102); the dictionary is
//! trained once per test and handed to its cases.

use std::format;
use std::string::String;

use blaze_own::Vec;
use blaze_own::planted::Planted;
use blaze_own::testing::TestHeap;
use blaze_sim::{Broke, Config, Tape};

use super::plant::Plant;
use super::{DictId, Dictionary, Decoder, Encoder, Refused, needs};

fn oracle(why: String) -> Broke {
    Broke::Oracle(why)
}

/// SplitMix64: bytes from a seed, so a case's record is one choice.
fn mix(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// A record the shape of a scope record: a header, then rows of a name, a 32-byte id from a
/// small set, and small fields; `seed` picks the rows.
fn record(seed: u64, rows: usize) -> Vec<u8, TestHeap> {
    let mut s = seed;
    let mut out = Vec::from_slice_in(b"BSR2\x00\x01", TestHeap);
    for _ in 0..rows {
        let r = mix(&mut s);
        let name = ["into_iter", "from", "fmt", "Option", "Result", "clone", "eq", "len"][(r % 8) as usize];
        out.extend_from_slice(name.as_bytes());
        let mut id = (r >> 3) % 24;
        for _ in 0..4 {
            out.extend_from_slice(&mix(&mut id).to_le_bytes());
        }
        out.extend_from_slice(&[(r >> 8) as u8 & 3, (r >> 16) as u8 & 7, 0, 1]);
    }
    out
}

/// The test's dictionary, trained on records of the shape `record` makes.
fn dictionary() -> Dictionary<TestHeap> {
    let mut samples: Vec<Vec<u8, TestHeap>, TestHeap> = Vec::new_in(TestHeap);
    samples.extend((0..200).map(|i| record(i, 20 + (i as usize % 40))));
    let mut refs: Vec<&[u8], TestHeap> = Vec::new_in(TestHeap);
    refs.extend(samples.iter().map(|s| s.as_slice()));
    Dictionary::train(&refs, 16 << 10, TestHeap).unwrap_or_else(|e| panic!("training the test dictionary: {e}"))
}

/// A record of a drawn shape: empty, shaped like the dictionary's, or noise.
fn draw_record(tape: &Tape) -> Vec<u8, TestHeap> {
    let seed = tape.next_u64("seed");
    match tape.below(4, "shape") {
        0 => Vec::new_in(TestHeap),
        1 => {
            let mut s = seed;
            let mut noise = Vec::new_in(TestHeap);
            noise.extend((0..tape.int_in(1usize..=3000, "noise len")).map(|_| mix(&mut s) as u8));
            noise
        }
        _ => record(seed, tape.int_in(0usize..=120, "rows")),
    }
}

struct Case {
    input: Vec<u8, TestHeap>,
    squeezed: Vec<u8, TestHeap>,
    dict: bool,
}

fn squeeze(tape: &Tape, dict: &Dictionary<TestHeap>, plant: impl Planted<Plant>) -> Result<Case, Broke> {
    let input = draw_record(tape);
    let with = tape.one_in(2, "with the dictionary");
    let level = tape.int_in(1i32..=19, "level");
    let mut enc = Encoder::new(level, with.then_some(dict)).map_err(|e| oracle(format!("encoder refused: {e}")))?;
    let mut squeezed = Vec::new_in(TestHeap);
    enc.squeeze_planted(&input, &mut squeezed, plant).map_err(|e| oracle(format!("squeeze refused: {e}")))?;
    Ok(Case { input, squeezed, dict: with })
}

fn unsqueeze(
    bytes: &[u8],
    dict: &Dictionary<TestHeap>,
    limit: usize,
    out: &mut Vec<u8, TestHeap>,
    plant: impl Planted<Plant>,
) -> Result<(), Refused> {
    let ours = |id: DictId| (id == dict.id()).then_some(dict);
    Decoder::new()?.unsqueeze_planted(bytes, ours, limit, out, plant)
}

fn round_trip(tape: &Tape, dict: &Dictionary<TestHeap>, plant: Plant) -> Result<(), Broke> {
    let case = squeeze(tape, dict, plant)?;
    let named = needs(&case.squeezed).map_err(|e| oracle(format!("round trip: the header refused: {e}")))?;
    if named != case.dict.then(|| dict.id()) {
        return Err(oracle(format!("round trip: the record names {named:?}")));
    }
    let mut out = Vec::from_elem_in(7u8, 3, TestHeap);
    unsqueeze(&case.squeezed, dict, case.input.len(), &mut out, plant)
        .map_err(|e| oracle(format!("round trip: refused: {e}")))?;
    if out[..3] != [7; 3] || out[3..] != case.input[..] {
        return Err(oracle(format!("round trip: {} bytes came back for {}", out.len() - 3, case.input.len())));
    }
    if case.dict {
        let mut out = Vec::new_in(TestHeap);
        let none = |_: DictId| -> Option<&'static Dictionary<TestHeap>> { None };
        match Decoder::new().map_err(|e| oracle(format!("{e}")))?.unsqueeze_planted(&case.squeezed, none, usize::MAX, &mut out, plant) {
            Err(Refused::MissingDictionary(id)) if id == dict.id() => {}
            got => return Err(oracle(format!("round trip: without its dictionary the read gave {got:?}"))),
        }
    }
    Ok(())
}

/// The invariant: every squeezed record round-trips only with its exact dictionary, refuses trailing or corrupt bytes, and rejects decoded sizes over the limit before growing the output.
#[test]
fn every_record_comes_back_with_its_dictionary_or_none() {
    let dict = dictionary();
    blaze_sim::check(Config::cases(300), |tape: &Tape| round_trip(tape, &dict, Plant::None));
}

#[test]
fn the_oracle_catches_a_record_naming_another_dictionary() {
    let dict = dictionary();
    let run = |tape: &Tape, p: Plant| round_trip(tape, &dict, p);
    blaze_sim::control(Config::cases(300), Plant::None, Plant::NamesOtherDictionary, "round trip", run);
}

fn damaged(tape: &Tape, dict: &Dictionary<TestHeap>, plant: Plant) -> Result<(), Broke> {
    let case = squeeze(tape, dict, plant)?;
    let mut bytes = Vec::from_slice_in(&case.squeezed, TestHeap);
    let mut out = Vec::new_in(TestHeap);
    match tape.below(3, "damage") {
        // A byte changed: refused, or the very record.
        0 => {
            let at = tape.index(bytes.len(), "at");
            bytes[at] ^= tape.int_in(1u8..=255, "flip");
            match unsqueeze(&bytes, dict, 1 << 20, &mut out, plant) {
                Err(_) => {}
                Ok(()) if out == case.input => {}
                Ok(()) => return Err(oracle(format!("corrupt: byte {at} changed and other bytes came back"))),
            }
        }
        // Cut short: refused.
        1 => {
            bytes.truncate(tape.index(bytes.len(), "cut"));
            if let Ok(()) = unsqueeze(&bytes, dict, 1 << 20, &mut out, plant) {
                return Err(oracle(format!("truncated: {} of {} bytes were read as a record", bytes.len(), case.squeezed.len())));
            }
        }
        // Bytes after the frame: refused by count.
        _ => {
            let extra = tape.int_in(1usize..=40, "extra");
            bytes.extend((0..extra).map(|i| i as u8));
            match unsqueeze(&bytes, dict, 1 << 20, &mut out, plant) {
                Err(Refused::Trailing { bytes: n }) if n == extra => {}
                got => return Err(oracle(format!("trailing: {extra} bytes after the frame gave {got:?}"))),
            }
        }
    }
    Ok(())
}

#[test]
fn corrupt_truncated_and_trailing_bytes_are_refused() {
    let dict = dictionary();
    blaze_sim::check(Config::cases(500), |tape: &Tape| damaged(tape, &dict, Plant::None));
}

#[test]
fn the_oracle_catches_trailing_bytes_kept() {
    let dict = dictionary();
    let run = |tape: &Tape, p: Plant| damaged(tape, &dict, p);
    blaze_sim::control(Config::cases(500), Plant::None, Plant::TrailingKept, "trailing", run);
}

fn over_the_limit(tape: &Tape, dict: &Dictionary<TestHeap>, plant: Plant) -> Result<(), Broke> {
    let case = squeeze(tape, dict, plant)?;
    if case.input.is_empty() {
        return Ok(());
    }
    let limit = tape.index(case.input.len(), "limit");
    let mut out: Vec<u8, TestHeap> = Vec::new_in(TestHeap);
    match unsqueeze(&case.squeezed, dict, limit, &mut out, plant) {
        Err(Refused::TooLarge { size, limit: l }) if size == case.input.len() as u64 && l == limit && out.capacity() == 0 => Ok(()),
        got => Err(oracle(format!(
            "limit: {} bytes under a limit of {limit} gave {got:?}, the output holding {} bytes of room",
            case.input.len(),
            out.capacity()
        ))),
    }
}

#[test]
fn a_size_over_the_limit_is_refused_before_the_output_grows() {
    let dict = dictionary();
    blaze_sim::check(Config::cases(300), |tape: &Tape| over_the_limit(tape, &dict, Plant::None));
}

#[test]
fn the_oracle_catches_the_limit_ignored() {
    let dict = dictionary();
    let run = |tape: &Tape, p: Plant| over_the_limit(tape, &dict, p);
    blaze_sim::control(Config::cases(300), Plant::None, Plant::LimitIgnored, "limit", run);
}

#[test]
fn a_dictionary_is_named_by_its_bytes() {
    let dict = dictionary();
    let again = Dictionary::from_record(Vec::from_slice_in(dict.bytes(), TestHeap)).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(again.id(), dict.id());
    let mut other = Vec::from_slice_in(dict.bytes(), TestHeap);
    let last = other.len() - 1;
    other[last] ^= 1;
    let other = Dictionary::from_record(other).unwrap_or_else(|e| panic!("{e}"));
    assert_ne!(other.id(), dict.id());
    assert_eq!(
        Dictionary::from_record(Vec::from_slice_in(b"not a dictionary", TestHeap)).err(),
        Some(Refused::Zstd { what: "not a zstd dictionary" })
    );
}
