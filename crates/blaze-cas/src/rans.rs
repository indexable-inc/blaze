//! Four interleaved rANS states with a shared 12-bit model. The caller supplies
//! the exact decoded length via the output slice. All multibyte fields are LE.
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use blaze_own::Vec;
use core::alloc::Allocator;

const SCALE: u32 = 12;
const TOTAL: u32 = 1 << SCALE;
const LOWER: u32 = 1 << 15;
const UPPER: u32 = LOWER << 16;
const LANES: usize = 4;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Error {
    Allocation,
    Model,
    State,
    Length,
}

fn frequencies(input: &[u8]) -> [u32; 256] {
    let mut counts = [0u64; 256];
    input.iter().for_each(|&byte| counts[usize::from(byte)] += 1);
    let present = counts.iter().filter(|&&count| count != 0).count() as u128;
    let budget = u128::from(TOTAL) - present;
    let mut prefix = 0u128;
    let mut previous = 0;
    counts.map(|count| {
        if count == 0 {
            return 0;
        }
        prefix += u128::from(count);
        let apportioned = (prefix * budget / input.len() as u128) as u32;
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
pub fn encode<A: Allocator>(input: &[u8], alloc: A) -> Result<Vec<u8, A>, Error> {
    if input.is_empty() {
        return Ok(Vec::new_in(alloc));
    }
    let frequencies = frequencies(input);
    let present = frequencies.iter().filter(|&&frequency| frequency != 0).count();
    let header = if present == 1 { 3 } else { 2 + present * 3 + LANES * 4 };
    let mut out = Vec::try_with_capacity_in(header, alloc).map_err(|_| Error::Allocation)?;
    out.extend_from_slice(&(present as u16).to_le_bytes());
    for (symbol, &frequency) in frequencies.iter().enumerate().filter(|&(_, &frequency)| frequency != 0) {
        out.push(symbol as u8);
        if present > 1 {
            out.extend_from_slice(&(frequency as u16).to_le_bytes());
        }
    }
    if present == 1 {
        return Ok(out);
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
        let symbols: [usize; LANES] = core::array::from_fn(|lane| usize::from(group.get(lane).copied().unwrap_or(group[0])));
        let frequencies = symbols.map(|symbol| frequencies[symbol]);
        let starts = symbols.map(|symbol| starts[symbol]);
        let reciprocals = symbols.map(|symbol| reciprocals[symbol]);
        for lane in (0..group.len()).rev() {
            if states[lane] >= (UPPER >> SCALE) * frequencies[lane] {
                words[len..len + 2].copy_from_slice(&(states[lane] as u16).to_be_bytes());
                len += 2;
                states[lane] >>= 16;
            }
        }
        out.try_reserve(len).map_err(|_| Error::Allocation)?;
        out.extend_from_slice(&words[..len]);
        let advanced: [u32; LANES] = core::array::from_fn(|lane| {
            let (state, frequency) = (states[lane], frequencies[lane]);
            let quotient = ((u64::from(state) * reciprocals[lane]) >> 32) as u32;
            let remainder = state - quotient * frequency;
            let correction = u32::from(remainder >= frequency);
            ((quotient + correction) << SCALE) + remainder - correction * frequency + starts[lane]
        });
        states[..group.len()].copy_from_slice(&advanced[..group.len()]);
    }
    out[header..].reverse();
    for (bytes, state) in out[header - LANES * 4..header].chunks_exact_mut(4).zip(states) {
        bytes.copy_from_slice(&state.to_le_bytes());
    }
    Ok(out)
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
        output.fill(input[2]);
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
    let mut symbols = [0u8; TOTAL as usize];
    let mut total = 0;
    let mut previous = None;
    for entry in header_bytes[2..header - LANES * 4].chunks_exact(3) {
        let symbol = entry[0];
        let frequency = u32::from(u16::from_le_bytes([entry[1], entry[2]]));
        if frequency == 0 || total + frequency > TOTAL || previous.is_some_and(|last| last >= symbol) {
            return Err(Error::Model);
        }
        previous = Some(symbol);
        frequencies[usize::from(symbol)] = frequency;
        symbols[total as usize..(total + frequency) as usize].fill(symbol);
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
        let slots = states.map(|state| state & (TOTAL - 1));
        let decoded = slots.map(|slot| symbols[slot as usize]);
        let advanced: [u32; LANES] = core::array::from_fn(|lane| {
            let symbol = usize::from(decoded[lane]);
            frequencies[symbol] * (states[lane] >> SCALE) + slots[lane] - starts[symbol]
        });
        group.copy_from_slice(&decoded[..group.len()]);
        for lane in 0..group.len() {
            let mut state = advanced[lane];
            if state < LOWER {
                let (word, rest) = crate::split_prefix::<2>(stream).ok_or(Error::Length)?;
                state = (state << 16) | u32::from(u16::from_le_bytes(*word));
                if state < LOWER {
                    return Err(Error::State);
                }
                stream = rest;
            }
            states[lane] = state;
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

    use super::*;
    use blaze_own::testing::FailAt;
    use blaze_sim::Config;

    fn round_trip(input: &[u8]) -> usize {
        let alloc = crate::plain::test_root();
        let encoded = encode(input, &alloc).unwrap();
        let model = frequencies(input);
        assert_eq!(model.iter().sum::<u32>(), if input.is_empty() { 0 } else { TOTAL });
        for &symbol in input {
            assert_ne!(model[usize::from(symbol)], 0);
        }
        let mut decoded = alloc::vec![0; input.len()];
        decode(&encoded, &mut decoded).unwrap();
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
                    (state >> 24) as u8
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
            let len = tape.below(1025, "rANS input length") as usize;
            let alphabet = 1 + tape.below(256, "rANS alphabet size");
            let input: alloc::vec::Vec<_> = (0..len)
                .map(|_| tape.below(alphabet, "rANS symbol") as u8)
                .collect();
            round_trip(&input);
        });
    }

    #[test]
    fn rans_reports_allocation_refusal_at_header_and_renormalization() {
        let root = crate::plain::test_root();
        let input: [u8; 1024] = core::array::from_fn(|i| (i % 7) as u8);
        for at in [0, 1] {
            let alloc = FailAt::at(&root, at);
            assert!(matches!(encode(&input, &alloc), Err(Error::Allocation)));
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
        let input: alloc::vec::Vec<_> = (0..1025).map(|i| (i % 7) as u8).collect();
        let alloc = crate::plain::test_root();
        let encoded = encode(&input, &alloc).unwrap();
        let mut output = alloc::vec![0; input.len()];
        for len in 0..encoded.len() {
            assert!(matches!(decode(&encoded[..len], &mut output), Err(Error::Length | Error::Model | Error::State)));
        }
        let mut bad = encoded.clone();
        bad[3..5].fill(0);
        assert_eq!(decode(&bad, &mut output), Err(Error::Model));
        let mut bad = encoded.clone();
        bad[23..27].fill(0);
        assert_eq!(decode(&bad, &mut output), Err(Error::State));
        let mut bad = encoded;
        bad.push(0);
        assert_eq!(decode(&bad, &mut output), Err(Error::Length));
    }
}
