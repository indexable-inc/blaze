//! blaze's own bzip2 decoder: one or more concatenated bzip2 streams (`BZh1` to `BZh9`) read by a
//! sans-IO state machine fed in pieces, written into the caller's slice, in bounded memory. No
//! dependency but blaze-own and blaze-text, `no_std`, no IO. It exists for the pinned native
//! inputs that ship only as `.tar.bz2` (CEF's distributions; blaze-fetch's `native`).
//!
//! | item | what |
//! |---|---|
//! | [`Decoder`] | the machine: `Decoder::new(DecoderOpts { alloc, limits })`, then [`step`](PlantedDecoder::step) and [`finish`](PlantedDecoder::finish) |
//! | [`Step`], [`Status`] | what a step took, wrote, and stopped for |
//! | [`Limits`] | the largest level (memory) and output (bombs) a stream may have |
//! | [`Bzip2Error`], [`Why`], [`At`] | a refusal: what, and where (stream, block, bit) |
//! | [`decompress`] | the machine run over a whole buffer into a vector |
//! | [`Crc32Msb`], [`crc32_msb`] | bzip2's CRC-32 (MSB first, 0x04C11DB7), not zlib's |
//!
//! Trust: a stream is held to its caller's [`Limits`] before a byte past them is written, every
//! count and index it sends is checked, and each block's CRC and each stream's are verified. A
//! CRC is not a check of trust: a fetched archive is checked against its digest before it is
//! decoded. A randomised block (bzip2 0.9.0 and earlier) is refused, not supported.
//!
//! Proven by the tests: the decoder agrees with bzip2 1.0.8 on the streams it wrote (`vectors/`),
//! and with the test encoder ([`testing`], behind the `testing` feature) on random inputs. The
//! decoder and that encoder were written together from the format, so agreement between them
//! alone would not show agreement with the reference; the reference vectors do, for what they
//! cover.

#![no_std]
#![cfg_attr(test, feature(allocator_api))]
// `#![blaze::sans_io]` names blaze's tool; inert under rustc.
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

#[cfg(test)]
extern crate std;

mod crc;
mod decode;
mod error;
mod huffman;
mod plant;
#[cfg(any(test, feature = "testing"))]
pub mod testing;

#[cfg(test)]
mod tests;

use core::alloc::Allocator;

use blaze_own::Vec;

pub use crc::{Crc32Msb, combine, crc32_msb};
pub use decode::{Decoder, DecoderOpts, Limits, PlantedDecoder, Status, Step};
pub use error::{At, Bzip2Error, Why};
pub use plant::Bzip2Plant;

/// Output bytes [`decompress`] writes per step, on the stack.
const PIECE: usize = 4096;

/// Every stream of `input` decoded under `limits`, appended to `out`; the decoder's working set
/// in `alloc`. Input that is not a whole number of streams is refused.
pub fn decompress<A: Allocator + Clone, B: Allocator>(
    input: &[u8],
    limits: Limits,
    alloc: A,
    out: &mut Vec<u8, B>,
) -> Result<(), Bzip2Error> {
    let mut decoder = Decoder::new(DecoderOpts { alloc, limits });
    let mut piece = [0u8; PIECE];
    let mut remaining = input;
    // Bounded: each pass takes input or writes a piece of output, which `limits.most_out` bounds.
    loop {
        let step = decoder.step(remaining, &mut piece)?;
        remaining = remaining.get(step.consumed..).ok_or_else(|| Bzip2Error {
            at: decoder.at(),
            why: Why::Truncated,
        })?;
        let written = piece.get(..step.produced).ok_or_else(|| Bzip2Error {
            at: decoder.at(),
            why: Why::OutputOver { most: limits.most_out },
        })?;
        out.try_extend_from_slice(written).map_err(|failure| Bzip2Error { at: decoder.at(), why: Why::Alloc(failure) })?;
        match step.status {
            Status::OutputFull => {}
            Status::NeedsInput | Status::Done => break,
        }
    }
    decoder.finish()
}
