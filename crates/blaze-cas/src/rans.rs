//! Four interleaved rANS states with a shared 12-bit model. The caller supplies
//! the exact decoded length via the output slice. All multibyte fields are LE.
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use blaze_int::{Int, Narrowed};
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, cap::Vec};

const SCALE: u32 = 12;
const TOTAL: u32 = 1 << SCALE;
const LOWER: u32 = 1 << 15;
const UPPER: u32 = LOWER << 16;
const LANES: usize = 4;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Error {
    Allocation(AllocFailure),
    Narrow(Narrowed),
    Model,
    State,
    Length,
}

fn frequencies(input: &[u8]) -> [u32; 256] {
    let mut counts = [0u64; 256];
    for &byte in input {
        if let Some(count) = counts.get_mut(usize::from(byte)) {
            *count += 1;
        }
    }
    let present = counts.iter().filter(|&&count| count != 0).count().widen_to::<u128>();
    let budget = u128::from(TOTAL) - present;
    let mut prefix = 0u128;
    let mut previous = 0;
    counts.map(|count| {
        if count == 0 {
            return 0;
        }
        prefix += u128::from(count);
        // prefix <= input.len(), so the quotient cannot exceed TOTAL.
        let apportioned = (prefix * budget / input.len().widen_to::<u128>()).saturate::<u32>();
        let frequency = 1 + apportioned - previous;
        previous = apportioned;
        frequency
    })
}

fn starts(frequencies: &[u32; 256]) -> [u32; 256] {
    let mut total = 0;
    frequencies.map(|frequency| {
        let start = total;
        total += frequency;
        start
    })
}

/// Empty input has no bytes. A constant stream stores just a count and symbol.
/// Other streams store the ascending (symbol, frequency) entries, four initial
/// decoder states, then the interleaved 16-bit renormalization words.
pub fn encode(input: &[u8]) -> Result<Vec<u8>, Error> using alloc: Alloc<'_> {
    if input.is_empty() {
        return Ok(Vec::new());
    }
    let frequencies = frequencies(input);
    let present = frequencies.iter().filter(|&&frequency| frequency != 0).count();
    let header = if present == 1 { 3 } else { 2 + present * 3 + LANES * 4 };
    let mut out = LinearGuard::new(
        Vec::try_with_capacity(header).map_err(Error::Allocation)?,
        |v: Vec<u8>| v.drop_with(alloc),
    );
    out.extend_from_slice(&present.narrow::<u16>().map_err(Error::Narrow)?.to_le_bytes());
    for (symbol, &frequency) in (0..=u8::MAX).zip(frequencies.iter()).filter(|&(_, &frequency)| frequency != 0) {
        out.push(symbol);
        if present > 1 {
            out.extend_from_slice(&frequency.narrow::<u16>().map_err(Error::Narrow)?.to_le_bytes());
        }
    }
    if present == 1 {
        return Ok(LinearGuard::dismiss(out));
    }
    out.resize(header, 0);
    let starts = starts(&frequencies);
    // A floor reciprocal may underestimate by one. Correct it after the
    // widening multiply so the four hot lanes need no integer division.
    let reciprocals = frequencies.map(|frequency| (1u64 << 32) / u64::from(frequency.max(1)));
    let mut states = [LOWER; LANES];
    for group in input.chunks(LANES).rev() {
        let mut words = [0u8; LANES * 2];
        let mut len = 0;
        for (state, &byte) in states.iter_mut().zip(group).rev() {
            let symbol = usize::from(byte);
            let frequency = *frequencies.get(symbol).ok_or(Error::Model)?;
            let start = *starts.get(symbol).ok_or(Error::Model)?;
            let reciprocal = *reciprocals.get(symbol).ok_or(Error::Model)?;
            if *state >= (UPPER >> SCALE) * frequency {
                let [lo, hi, ..] = state.to_le_bytes();
                words.get_mut(len..len + 2).ok_or(Error::State)?.copy_from_slice(&[hi, lo]);
                len += 2;
                *state >>= 16;
            }
            let quotient = ((u64::from(*state) * reciprocal) >> 32).narrow::<u32>().map_err(Error::Narrow)?;
            let remainder = *state - quotient * frequency;
            let correction = u32::from(remainder >= frequency);
            *state = ((quotient + correction) << SCALE) + remainder - correction * frequency + start;
        }
        let emitted = words.get(..len).ok_or(Error::State)?;
        out.try_reserve(emitted.len()).map_err(Error::Allocation)?;
        out.extend_from_slice(emitted);
    }
    out.get_mut(header..).ok_or(Error::Length)?.reverse();
    let initial = out.get_mut(header - LANES * 4..header).ok_or(Error::Length)?;
    for (bytes, state) in initial.chunks_exact_mut(4).zip(states) {
        bytes.copy_from_slice(&state.to_le_bytes());
    }
    Ok(LinearGuard::dismiss(out))
}

/// Decode into a slice of the exact original length. On error the slice may
/// contain a decoded prefix. Structural validation includes all final states
/// and exact consumption of the renormalization stream.
pub fn decode(input: &[u8], output: &mut [u8]) -> Result<(), Error> {
    if output.is_empty() {
        return if input.is_empty() { Ok(()) } else { Err(Error::Length) };
    }
    let present = usize::from(u16::from_le_bytes(*crate::prefix::<2>(input).ok_or(Error::Length)?));
    if present == 1 {
        if input.len() != 3 {
            return Err(Error::Length);
        }
        output.fill(*input.get(2).ok_or(Error::Length)?);
        return Ok(());
    }
    if !(2..=256).contains(&present) {
        return Err(Error::Model);
    }
    let header = 2 + present * 3 + LANES * 4;
    if header > input.len() {
        return Err(Error::Length);
    }
    let (header_bytes, mut stream) = input.split_at(header);
    let mut frequencies = [0u32; 256];
    let mut symbols = [0u8; blaze_int::idx(TOTAL)];
    let mut total = 0;
    let mut previous = None;
    let entries = header_bytes.get(2..header - LANES * 4).ok_or(Error::Length)?;
    for &[symbol, lo, hi] in crate::byte_rows::<3>(entries).0 {
        let frequency = u32::from(u16::from_le_bytes([lo, hi]));
        if frequency == 0 || total + frequency > TOTAL || previous.is_some_and(|last| last >= symbol) {
            return Err(Error::Model);
        }
        previous = Some(symbol);
        *frequencies.get_mut(usize::from(symbol)).ok_or(Error::Model)? = frequency;
        symbols.get_mut(blaze_int::idx(total)..blaze_int::idx(total + frequency)).ok_or(Error::Model)?.fill(symbol);
        total += frequency;
    }
    if total != TOTAL {
        return Err(Error::Model);
    }
    let starts = starts(&frequencies);
    let mut states = [0u32; LANES];
    let mut state_bytes = header_bytes.get(header - LANES * 4..).ok_or(Error::Length)?;
    for state in &mut states {
        let (word, rest) = crate::split_prefix::<4>(state_bytes).ok_or(Error::Length)?;
        *state = u32::from_le_bytes(*word);
        state_bytes = rest;
    }
    if states.iter().any(|state| !(LOWER..UPPER).contains(state)) {
        return Err(Error::State);
    }
    for group in output.chunks_mut(LANES) {
        for (lane, byte) in states.iter_mut().zip(group) {
            let slot = *lane & (TOTAL - 1);
            *byte = *symbols.get(blaze_int::idx(slot)).ok_or(Error::Model)?;
            let symbol = usize::from(*byte);
            let frequency = *frequencies.get(symbol).ok_or(Error::Model)?;
            let start = *starts.get(symbol).ok_or(Error::Model)?;
            let mut state = frequency * (*lane >> SCALE) + slot - start;
            if state < LOWER {
                let (word, rest) = crate::split_prefix::<2>(stream).ok_or(Error::Length)?;
                state = (state << 16) | u32::from(u16::from_le_bytes(*word));
                if state < LOWER {
                    return Err(Error::State);
                }
                stream = rest;
            }
            *lane = state;
        }
    }
    if !stream.is_empty() {
        return Err(Error::Length);
    }
    if states != [LOWER; LANES] {
        return Err(Error::State);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    extern crate alloc;

    use super::{Error, TOTAL, decode, encode, frequencies};
    use crate::must_ok;
    use blaze_own::{DropWith, Erased, LinearGuard, cap::Vec, testing::FailAt};
    use blaze_sim::Config;

    fn round_trip(input: &[u8]) -> usize {
        let alloc = crate::plain::test_root();
        let erased = Erased::new(&alloc);
        let cx = erased.handle();
        let encoded = must_ok(with (alloc = cx) { encode(input) }, "encode rANS input");
        let encoded = LinearGuard::new(encoded, |v: Vec<u8>| v.drop_with(cx));
        let model = frequencies(input);
        assert_eq!(model.iter().sum::<u32>(), if input.is_empty() { 0 } else { TOTAL });
        for &symbol in input {
            assert_ne!(model[usize::from(symbol)], 0);
        }
        let mut decoded = alloc::vec![0; input.len()];
        must_ok(decode(&encoded, &mut decoded), "decode rANS input");
        assert_eq!(decoded.as_slice(), input);
        encoded.len()
    }

    #[test]
    fn rans_round_trips_short_constant_and_seeded_inputs() {
        for len in [0, 1, 2, 3, 4, 5, 15, 16, 17, 255, 256, 257, 4095, 4096, 4097] {
            assert_eq!(round_trip(&alloc::vec![255; len]), if len == 0 { 0 } else { 3 });
            for seed in 1..=16u32 {
                let mut state = seed;
                let input: alloc::vec::Vec<_> = (0..len).map(|_| {
                    state ^= state << 13;
                    state ^= state >> 17;
                    state ^= state << 5;
                    state.to_be_bytes()[0]
                }).collect();
                round_trip(&input);
                round_trip(&input.iter().map(|byte| byte & 7).collect::<alloc::vec::Vec<_>>());
            }
        }
        round_trip(&(0..=u8::MAX).collect::<alloc::vec::Vec<_>>());
    }

    #[test]
    fn rans_property_round_trips_varying_alphabets_and_lane_tails() {
        blaze_sim::check(Config::cases(128), |tape| {
            let len = must_ok(usize::try_from(tape.below(1025, "rANS input length")), "input length");
            let alphabet = 1 + tape.below(256, "rANS alphabet size");
            let input: alloc::vec::Vec<_> = (0..len)
                .map(|_| must_ok(u8::try_from(tape.below(alphabet, "rANS symbol")), "input symbol"))
                .collect();
            round_trip(&input);
        });
    }

    #[test]
    fn rans_reports_allocation_refusal_at_header_and_renormalization() {
        let root = crate::plain::test_root();
        let input: [u8; 1024] = core::array::from_fn(|i| must_ok(u8::try_from(i % 7), "input symbol"));
        for at in [0, 1] {
            let alloc = FailAt::at(&root, at);
            let erased = Erased::new(&alloc);
            let cx = erased.handle();
            let result = with (alloc = cx) { encode(&input) }
                .map(|v| LinearGuard::new(v, |v: Vec<u8>| v.drop_with(cx)));
            assert!(matches!(result, Err(Error::Allocation(_))));
            assert_eq!(alloc.seen(), at + 1);
        }
    }

    #[test]
    fn rans_compresses_structured_record_columns() {
        let mut input = alloc::vec::Vec::new();
        for row in 0..4096u32 {
            for field in [row % 13, row, row / 4, 0, 0, 0, 0, 0] {
                input.extend_from_slice(&field.to_le_bytes());
            }
        }
        let encoded_bytes = round_trip(&input);
        assert_eq!((encoded_bytes, input.len()), (25_954, 131_072));
        assert!(encoded_bytes * 2 < input.len());
    }

    #[test]
    fn rans_rejects_bad_models_states_and_stream_lengths() {
        let input: alloc::vec::Vec<_> = (0..7u8).cycle().take(1025).collect();
        let alloc = crate::plain::test_root();
        let erased = Erased::new(&alloc);
        let cx = erased.handle();
        let encoded = must_ok(with (alloc = cx) { encode(&input) }, "encode rANS input");
        let encoded = LinearGuard::new(encoded, |v: Vec<u8>| v.drop_with(cx));
        let mut output = alloc::vec![0; input.len()];
        for len in 0..encoded.len() {
            assert!(matches!(decode(&encoded[..len], &mut output), Err(Error::Length | Error::Model | Error::State)));
        }
        let copy = with (alloc = cx) { encoded.clone_in() };
        let mut bad = LinearGuard::new(copy, |v: Vec<u8>| v.drop_with(cx));
        bad[3..5].fill(0);
        assert_eq!(decode(&bad, &mut output), Err(Error::Model));
        let copy = with (alloc = cx) { encoded.clone_in() };
        let mut bad = LinearGuard::new(copy, |v: Vec<u8>| v.drop_with(cx));
        bad[23..27].fill(0);
        assert_eq!(decode(&bad, &mut output), Err(Error::State));
        let mut bad = encoded;
        with (alloc = cx) { bad.push(0); }
        assert_eq!(decode(&bad, &mut output), Err(Error::Length));
    }
}
