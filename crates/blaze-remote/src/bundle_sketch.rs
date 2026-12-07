//! A static bucket serves a rateless stream in successively larger checked ranges.
//! The signed bundle remains the authority for segment membership and metadata.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

#[cfg(feature = "sign")]
use blaze_cas::iblt::{Encoder, Error, encode_batch};
#[cfg(feature = "sign")]
use blaze_own::{Alloc, Vec};

/// Include room for both sides to hold disjoint sets the size of the bundle.
pub(crate) fn symbol_limit(segments: usize) -> usize {
    8 * segments.next_power_of_two()
}

pub(crate) fn frame_symbols(at: usize) -> usize {
    at.max(1)
}

#[cfg(feature = "sign")]
pub(crate) fn encode<'a>(keys: &[[u8; 32]], segments: usize, alloc: Alloc<'a>) -> Result<Vec<u8, Alloc<'a>>, Error> {
    let mut encoder = Encoder::new(keys, alloc)?;
    let mut bytes = Vec::new_in(alloc);
    let mut frame = Vec::new_in(alloc);
    let mut at = 0;
    while at < symbol_limit(segments) {
        let count = frame_symbols(at);
        frame.clear();
        for _ in 0..count {
            frame.push(encoder.next_symbol()?);
        }
        encode_batch(&frame, &mut bytes)?;
        at += count;
    }
    Ok(bytes)
}
