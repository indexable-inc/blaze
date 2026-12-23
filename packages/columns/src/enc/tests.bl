//! `enc`'s properties: every column decodes to what was encoded, whole and one value at a
//! time; the vector unpack equals its scalar twin at every alignment; no bytes, however
//! corrupt, make a read panic or leave the column; and each oracle catches the bug its
//! control plants.

use alloc::{format, string::String, vec, vec::Vec};

use blaze_own::{Alloc, DropWith, LinearGuard, cap};
use blaze_sim::{Broke, Config, Tape};

use super::bits::{self, BLOCK, PAD};
use super::block::{GetCost, Scheme};
use super::ints::{DictUse, IntPolicy, encode_ints};
use super::plant::{self, Plant};
use super::strs::{StrPolicy, StrScheme, encode_strs};
use super::{IdView, IntView, StrView, encode_ids};

pub(super) type Bytes = LinearGuard<cap::Vec<u8>, fn(cap::Vec<u8>)>;

pub(super) fn buffer() -> Bytes {
    LinearGuard::new(cap::Vec::new(), |v| v.drop_with(global()))
}

pub(super) fn global() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

fn oracle(why: String) -> Broke {
    Broke::Oracle(why)
}

/// A column of one of the shapes records hold, and the ends that break codecs.
fn draw_values(tape: &Tape) -> Vec<u64> {
    let n = tape.int_in(0usize..=2600, "len");
    let shape = tape.below(8, "shape");
    let width = tape.int_in(0u32..=64, "width");
    let small = |tape: &Tape| match width {
        0 => 0,
        64 => tape.next_u64("value"),
        w => tape.below(1u64 << w, "value"),
    };
    let mut at: u64 = tape.int("start");
    let mut out = Vec::with_capacity(n);
    for j in 0..n {
        let j64 = u64::try_from(j).unwrap_or(0);
        let v = match shape {
            0 => tape.int::<u64>("any"),
            1 => small(tape),
            // Sorted or slowly growing: positions, offsets.
            2 => {
                at = at.wrapping_add(small(tape));
                at
            }
            // Runs: token kinds, parents.
            3 => {
                if j == 0 || tape.one_in(40, "run ends") {
                    at = small(tape);
                }
                at
            }
            // A few distinct values far apart: ids.
            4 => {
                const FEW: [u64; 6] = [0, 1, u64::MAX, 1 << 63, 12_345, u64::MAX - 1];
                FEW[tape.index(FEW.len(), "few")]
            }
            // A line with noise.
            5 => at.wrapping_add(j64.wrapping_mul(37)).wrapping_add(tape.below(4, "noise")),
            // Regular second differences.
            6 => {
                at = at.wrapping_add(j64.wrapping_mul(3));
                at
            }
            // Small values with outliers.
            _ => {
                if tape.one_in(100, "outlier") {
                    u64::MAX - tape.below(3, "outlier value")
                } else {
                    small(tape)
                }
            }
        };
        out.push(v);
    }
    out
}

fn policies() -> Vec<IntPolicy> {
    let mut all = vec![
        IntPolicy::RECORD,
        IntPolicy::CONSTANT,
        IntPolicy { max_get: GetCost::Block, dict: DictUse::Try, only: None },
        IntPolicy { dict: DictUse::Always, ..IntPolicy::RECORD },
    ];
    for scheme in Scheme::ALL {
        all.push(IntPolicy { max_get: GetCost::Block, dict: DictUse::Never, only: Some(scheme) });
    }
    all
}

fn encode(values: &[u64], policy: IntPolicy) -> Result<Bytes, Broke> {
    let mut out = buffer();
    with alloc = global() { encode_ints(values, policy, &mut *out) }
        .map_err(|e| oracle(format!("encode under {policy:?} was refused: {e}")))?;
    Ok(out)
}

/// The column of `values` under `policy`: the same bytes twice, a block decode by vector and
/// by scalar equal to the values, and every `get(i)` equal to `values[i]`.
fn check_ints(values: &[u64], policy: IntPolicy) -> Result<(), Broke> {
    let bytes = encode(values, policy)?;
    let mut public = buffer();
    with alloc = global() { encode_ints(values, policy, &mut public) }
        .map_err(|e| oracle(format!("public encode under {policy:?} was refused: {e}")))?;
    if public.as_slice() != bytes.as_slice() {
        return Err(oracle(format!("deterministic: two encodes of one column under {policy:?} differ")));
    }
    let view = IntView::open(&bytes).map_err(|e| oracle(format!("round trip under {policy:?}: open refused: {e}")))?;
    if view.len() != values.len() {
        return Err(oracle(format!("round trip under {policy:?}: {} values, not {}", view.len(), values.len())));
    }
    let (mut vector, mut scalar) = ([0u64; BLOCK], [0u64; BLOCK]);
    for b in 0..view.blocks() {
        let n = view.decode_block(b, &mut vector);
        let want = &values[b * BLOCK..(b * BLOCK + BLOCK).min(values.len())];
        if &vector[..n] != want {
            let at = (0..n).find(|&k| vector[k] != want[k]).unwrap_or(0);
            return Err(oracle(format!(
                "round trip under {policy:?}: block {b} value {at} is {}, not {}",
                vector[at], want[at]
            )));
        }
        view.decode_block_scalar(b, &mut scalar);
        if scalar[..n] != vector[..n] {
            return Err(oracle(format!("scalar twin: block {b}'s scalar decode differs under {policy:?}")));
        }
    }
    for (i, &want) in values.iter().enumerate() {
        let got = view.get(i);
        if got != want {
            return Err(oracle(format!("random access under {policy:?}: get({i}) is {got}, not {want}")));
        }
    }
    Ok(())
}

fn ints_round_trip(tape: &Tape) -> Result<(), Broke> {
    let values = draw_values(tape);
    for policy in policies() {
        check_ints(&values, policy)?;
    }
    Ok(())
}

/// The invariant: every encoded integer, string, and id column decodes back to its exact values, vector unpack equals scalar at every alignment, and corrupt bytes are refused or read in bounds.
#[test]
fn integer_columns_decode_to_their_values() {
    blaze_sim::check(Config::cases(300), ints_round_trip);
}

#[test]
fn integer_row_count_must_fit_the_header() {
    let max = blaze_int::idx(u32::MAX);
    assert_eq!(super::len32(max, "an integer column"), Ok(u32::MAX));
    if let Some(len) = max.checked_add(1) {
        assert_eq!(
            super::len32(len, "an integer column"),
            Err(super::EncError::TooLong { what: "an integer column", len })
        );
    }
}

#[test]
fn a_composed_dictionary_without_values_has_no_readable_rows() {
    let empty = encode(&[], IntPolicy::CONSTANT).unwrap_or_else(|e| panic!("{e:?}"));
    let rows = encode(&[0, 0], IntPolicy::CONSTANT).unwrap_or_else(|e| panic!("{e:?}"));
    let IntView::Blocks(values) = IntView::open(&empty).unwrap() else { panic!("expected blocks") };
    let IntView::Blocks(codes) = IntView::open(&rows).unwrap() else { panic!("expected blocks") };
    let view = IntView::Dict { values, codes };
    assert!(view.is_empty());
    assert_eq!(view.blocks(), 0);
    let mut out = [42u64; BLOCK];
    assert_eq!(view.decode_block(0, &mut out), 0);
    assert_eq!(view.decode_block_scalar(0, &mut out), 0);
    assert_eq!(out, [42u64; BLOCK]);
}

#[test]
fn invalid_run_starts_cannot_change_codes_between_validation_and_lookup() {
    let policy = IntPolicy { max_get: GetCost::Log, dict: DictUse::Never, only: Some(Scheme::Rle) };
    let mut bytes = encode(&[0, 1, 2, 0], policy).unwrap_or_else(|e| panic!("{e:?}"));
    let body = 5 + super::block::ENTRY;
    assert_eq!(bytes[body], 0xe4); // starts 0,1,2,3 in two bits each
    for starts in [0xe5, 0xe0, 0xcc] {
        bytes[body] = starts;
        assert!(IntView::open(&bytes).is_err());
    }
}

#[test]
fn id_width_error_reports_the_column_limit() {
    let error = super::EncError::TooLong { what: "an id's width", len: 256 };
    assert_eq!(format!("{error}"), "blaze_columns::enc: an id's width exceeds the column limit at 256");
}

#[test]
fn zero_width_ids_have_at_most_one_distinct_value() {
    let mut bytes = buffer();
    for n in [0, 3] {
        bytes.clear();
        with alloc = global() { encode_ids::<0>(&[[]; 3][..n], &mut bytes) }.unwrap();
        let view = IdView::<0>::open(&bytes).unwrap();
        assert_eq!(view.len(), n);
        assert_eq!(view.table().len(), n.min(1));
        if n != 0 {
            assert_eq!(view.get(n - 1), &[0u8; 0]);
        }
        bytes[2] = 2;
        assert!(IdView::<0>::open(&bytes).is_err());
    }
}

#[test]
fn point_reads_and_offset_pairs_cross_a_block_in_every_scheme() {
    // Wrapping arithmetic progressions and constant second differences force
    // the zero-width Delta and Delta2 cases, including a partial last block.
    for (mut step, step_change) in [(u64::MAX - 9, 0u64), (u64::MAX - 9, 17), (1 << 63, 0), (1 << 63, 1 << 63)] {
        let mut values = [0u64; BLOCK + 3];
        let mut value = 4u64;
        for slot in &mut values {
            *slot = value;
            value = value.wrapping_add(step);
            step = step.wrapping_add(step_change);
        }
        for scheme in Scheme::ALL {
            for dict in [DictUse::Never, DictUse::Always] {
                let policy = IntPolicy { max_get: GetCost::Block, dict, only: Some(scheme) };
                let bytes = encode(&values, policy).unwrap_or_else(|e| panic!("{e:?}"));
                let view = IntView::open(&bytes).expect("the generated column opens");
                for i in [0, 1, 2, BLOCK / 2, BLOCK - 2, BLOCK - 1, BLOCK, BLOCK + 1] {
                    assert_eq!(view.get(i), values[i], "{policy:?} at {i}");
                    assert_eq!(view.offsets(i), (values[i], values[i + 1]), "{policy:?} at {i}");
                }
                assert_eq!(view.get(BLOCK + 2), values[BLOCK + 2]);
                assert_eq!(view.decode_block(usize::MAX, &mut [0u64; BLOCK]), 0);
            }
        }
    }
}

#[test]
fn the_oracle_catches_a_pack_that_drops_a_bit() {
    let run = |tape: &Tape, p: Plant| plant::with(p, || check_ints(&draw_values(tape), IntPolicy::RECORD));
    blaze_sim::control(Config::cases(300), Plant::Clean, Plant::PackDropsTopBit, "round trip", run);
}

#[test]
fn the_oracle_catches_a_delta_get_one_short() {
    let policy = IntPolicy { max_get: GetCost::Block, dict: DictUse::Never, only: Some(Scheme::Delta) };
    let run = |tape: &Tape, p: Plant| plant::with(p, || check_ints(&draw_values(tape), policy));
    blaze_sim::control(Config::cases(300), Plant::Clean, Plant::DeltaGetSumsShort, "random access", run);
}

#[test]
fn the_oracle_catches_a_run_search_one_left() {
    let policy = IntPolicy { max_get: GetCost::Block, dict: DictUse::Never, only: Some(Scheme::Rle) };
    let run = |tape: &Tape, p: Plant| plant::with(p, || check_ints(&draw_values(tape), policy));
    blaze_sim::control(Config::cases(300), Plant::Clean, Plant::RunSearchLeft, "random access", run);
}

#[test]
fn the_oracle_catches_a_dictionary_code_one_off() {
    let policy = IntPolicy { dict: DictUse::Always, ..IntPolicy::RECORD };
    let run = |tape: &Tape, p: Plant| plant::with(p, || check_ints(&draw_values(tape), policy));
    blaze_sim::control(Config::cases(300), Plant::Clean, Plant::DictCodePlusOne, "round trip", run);
}

/// The vector unpack of `n` values of a drawn width equals the scalar one and the values, the
/// packed bytes starting at each of the 8 byte alignments.
fn twin(tape: &Tape) -> Result<(), Broke> {
    let w = tape.int_in(0u8..=64, "width");
    let n = tape.int_in(0usize..=300, "count");
    let values: Vec<u64> = (0..n).map(|_| tape.next_u64("value") & bits::mask(w)).collect();
    let mut packed = blaze_own::Vec::new_in(global());
    bits::pack(n, w, &mut packed, |j| values[j]).map_err(|e| oracle(format!("pack refused: {e}")))?;
    for align in 0..8 {
        let mut buf = vec![0u8; align];
        buf.extend_from_slice(&packed);
        buf.extend_from_slice(&[0; PAD]);
        let (mut vector, mut scalar) = (vec![0u64; n], vec![0u64; n]);
        bits::unpack(&buf[align..], w, &mut vector);
        bits::unpack_scalar(&buf[align..], w, &mut scalar);
        if vector != scalar || scalar != values {
            return Err(oracle(format!("scalar twin: {n} values of {w} bits at alignment {align} unpack differently")));
        }
    }
    Ok(())
}

#[test]
fn packed_reads_bound_extreme_indices_and_ninth_byte_tails() {
    let data = [0xffu8; 9];
    assert_eq!(bits::get_bit(&data, 7, 64), u64::MAX);
    assert_eq!(bits::get_bit(&data[..8], 7, 64), u64::MAX >> 7);
    assert_eq!(bits::get(&data, usize::MAX, 64), 0);
    assert_eq!(bits::get(&data, 0, 65), 0);
    assert_eq!(bits::packed_len(usize::MAX, 64), usize::MAX);
    assert_eq!(bits::packed_len(usize::MAX, 0), 0);
}

#[test]
fn the_vector_unpack_equals_its_scalar_twin_at_every_alignment() {
    // The byte length fits even when 64 * n would overflow the bit counter.
    let n = usize::MAX / 64 + 1;
    assert_eq!(bits::packed_len(n, 64), n * 8);
    blaze_sim::check(Config::cases(500), twin);
}

#[test]
fn the_oracle_catches_a_lane_shifted_short() {
    let run = |tape: &Tape, p: Plant| plant::with(p, || twin(tape));
    blaze_sim::control(Config::cases(500), Plant::Clean, Plant::LaneShiftShort, "scalar twin", run);
}

/// Strings that repeat, as names do, with bytes of every value among them.
fn draw_strs(tape: &Tape) -> Vec<Vec<u8>> {
    let pool: Vec<Vec<u8>> =
        tape.vec(1..=24, "pool", |tape| tape.text_from("abcdefgh_ijkl::ABC0123", 0..=20, "name").into_bytes());
    let n = tape.int_in(0usize..=500, "rows");
    (0..n)
        .map(|_| match tape.below(4, "row") {
            0 => tape.bytes(0..=12, "bytes"),
            _ => pool[tape.index(pool.len(), "pick")].clone(),
        })
        .collect()
}

fn check_strs(strs: &[Vec<u8>], policy: StrPolicy) -> Result<(), Broke> {
    let refs: Vec<&[u8]> = strs.iter().map(Vec::as_slice).collect();
    let mut bytes = buffer();
    with alloc = global() { encode_strs(&refs, policy, &mut bytes) }.map_err(|e| oracle(format!("encode under {policy:?} was refused: {e}")))?;
    let view = StrView::open(&bytes).map_err(|e| oracle(format!("round trip under {policy:?}: open refused: {e}")))?;
    if view.len() != strs.len() {
        return Err(oracle(format!("round trip under {policy:?}: {} strings, not {}", view.len(), strs.len())));
    }
    let mut buf = Vec::new();
    for (i, want) in strs.iter().enumerate() {
        buf.resize(view.need(i), 0);
        match view.get(i, &mut buf) {
            Ok(got) if got == want.as_slice() => {}
            Ok(got) => return Err(oracle(format!("round trip under {policy:?}: string {i} is {got:?}, not {want:?}"))),
            Err(e) => return Err(oracle(format!("round trip under {policy:?}: string {i} was refused: {e}"))),
        }
    }
    Ok(())
}

fn strs_round_trip(tape: &Tape) -> Result<(), Broke> {
    let strs = draw_strs(tape);
    check_strs(&strs, StrPolicy::RECORD)?;
    for scheme in StrScheme::ALL {
        check_strs(&strs, StrPolicy { only: Some(scheme), ..StrPolicy::RECORD })?;
    }
    Ok(())
}

#[test]
fn string_columns_decode_to_their_strings() {
    blaze_sim::check(Config::cases(200), strs_round_trip);
}

#[test]
fn the_oracle_catches_an_escape_without_its_byte() {
    let policy = StrPolicy { only: Some(StrScheme::Fsst), ..StrPolicy::RECORD };
    let run = |tape: &Tape, p: Plant| plant::with(p, || check_strs(&draw_strs(tape), policy));
    blaze_sim::control(Config::cases(200), Plant::Clean, Plant::EscapeDropsByte, "round trip", run);
}

/// Reads every value of whatever `open` accepts: a panic here is a read past a check.
fn read_all(bytes: &[u8]) {
    if let Ok(view) = IntView::open(bytes) {
        let mut out = [0u64; BLOCK];
        for b in 0..view.blocks() {
            let _ = view.decode_block(b, &mut out);
        }
        for i in 0..view.len() {
            let _ = core::hint::black_box(view.get(i));
        }
    }
    if let Ok(view) = StrView::open(bytes) {
        let mut buf = Vec::new();
        for i in 0..view.len() {
            buf.resize(view.need(i), 0);
            let _ = core::hint::black_box(view.get(i, &mut buf)).is_ok();
        }
    }
    if let Ok(view) = IdView::<4>::open(bytes) {
        for i in 0..view.len() {
            let _ = core::hint::black_box(view.get(i));
        }
    }
}

/// Ids of 4 bytes (the layout is `W`-generic; 4 keeps the cases small) drawn from a pool, so
/// rows repeat as a record's references to one item do.
fn draw_ids(tape: &Tape) -> Vec<[u8; 4]> {
    let pool: Vec<[u8; 4]> = tape.vec(1..=40, "pool", |tape| tape.next_u32("id").to_le_bytes());
    let n = tape.int_in(0usize..=2200, "rows");
    (0..n).map(|_| pool[tape.index(pool.len(), "pick")]).collect()
}

fn check_ids(rows: &[[u8; 4]]) -> Result<(), Broke> {
    let mut bytes = buffer();
    with alloc = global() { encode_ids(rows, &mut bytes) }.map_err(|e| oracle(format!("encode refused: {e}")))?;
    let view = IdView::<4>::open(&bytes).map_err(|e| oracle(format!("id round trip: open refused: {e}")))?;
    if view.len() != rows.len() {
        return Err(oracle(format!("id round trip: {} ids, not {}", view.len(), rows.len())));
    }
    for (i, row) in rows.iter().enumerate() {
        if view.get(i) != row {
            return Err(oracle(format!("id round trip: id {i}: {:?}, not {row:?}", view.get(i))));
        }
    }
    Ok(())
}

#[test]
fn id_columns_read_back_their_ids() {
    blaze_sim::check(Config::cases(300), |tape| check_ids(&draw_ids(tape)));
}

#[test]
fn the_oracle_catches_an_id_code_one_off() {
    let run = |tape: &Tape, p: Plant| plant::with(p, || check_ids(&draw_ids(tape)));
    blaze_sim::control(Config::cases(300), Plant::Clean, Plant::DictCodePlusOne, "id round trip", run);
}

#[test]
fn corrupt_bytes_are_refused_or_read_in_bounds() {
    blaze_sim::check(Config::cases(400), |tape| {
        let mut bytes = if tape.coin("from a column") {
            let mut bytes = buffer();
            if tape.coin("ids") {
                with alloc = global() { encode_ids(&draw_ids(tape), &mut bytes) }.map_err(|e| oracle(format!("encode refused: {e}")))?;
            } else if tape.coin("strings") {
                let strs = draw_strs(tape);
                let refs: Vec<&[u8]> = strs.iter().map(Vec::as_slice).collect();
                let scheme = *tape.one_of(&StrScheme::ALL, "scheme");
                with alloc = global() { encode_strs(&refs, StrPolicy { only: Some(scheme), ..StrPolicy::RECORD }, &mut bytes) }
                    .map_err(|e| oracle(format!("encode refused: {e}")))?;
            } else {
                let values = draw_values(tape);
                let policy = *tape.one_of(&policies(), "policy");
                with alloc = global() { encode_ints(&values, policy, &mut bytes) }.map_err(|e| oracle(format!("encode refused: {e}")))?;
            }
            bytes.as_slice().to_vec()
        } else {
            tape.bytes(0..=200, "bytes")
        };
        let flips = tape.int_in(0usize..=4, "flips");
        for _ in 0..flips {
            if bytes.is_empty() {
                break;
            }
            let at = tape.index(bytes.len(), "flip at");
            bytes[at] ^= tape.int_in(1u8..=255, "flip");
        }
        read_all(&bytes);
        Ok::<(), Broke>(())
    });
}

/// The layout of the smallest frame-of-reference column, byte for byte (columns.md).
#[test]
fn a_frame_of_reference_column_is_these_bytes() {
    // Not 5, 6, 7: a line through them leaves nothing to pack, so `Linear` wins with no body.
    let bytes = encode(&[5, 7, 6], IntPolicy::RECORD).unwrap_or_else(|_| panic!("encode refused"));
    // Kind 0 and `len` 3; the entry: base 5, slope 0, body at 0, width 2, scheme `For`, w2 0,
    // a zero byte; the body: 0, 2, 1 at two bits each.
    let mut want = vec![0u8, 3, 0, 0, 0];
    want.extend_from_slice(&[5, 0, 0, 0, 0, 0, 0, 0]);
    want.extend_from_slice(&[0; 8]);
    want.extend_from_slice(&[0, 0, 0, 0, 2, 1, 0, 0]);
    want.push(0b01_10_00);
    want.extend_from_slice(&[0; PAD]);
    assert_eq!(bytes.as_slice(), want.as_slice());
}
