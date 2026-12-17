//! The LZ4 block format (https://github.com/lz4/lz4/blob/dev/doc/lz4_Block_format.md), which is
//! Parquet's LZ4_RAW: a page is one block, no frame. The tree's earlier LZ4 was `lz4_flex`, a
//! crate from outside, gone with the store's hot tier; this is the same greedy single-pass
//! compressor (a 4096-entry hash of 4-byte sequences, LZ4's level 1) in about a hundred lines.
//!
//! A block is sequences: a token (the literals' length in its high four bits, the match's less
//! four in its low four, 15 meaning more bytes follow, each 255 meaning more again), the literals,
//! the match's offset back (two bytes, 1 to 65 535) and the length's extra bytes. The last
//! sequence is literals only, at least five of them, and the last match starts at least twelve
//! bytes before the end.

use blaze_int::Int;
use blaze_own::{Alloc, AllocFailure, cap};

use crate::thrift::ByteSink;

/// The least bytes past a match's start before the end: LZ4's MFLIMIT.
const MATCH_ROOM: usize = 12;
/// The bytes a block ends with that are always literals: LZ4's LASTLITERALS.
const LAST_LITERALS: usize = 5;
const HASH_BITS: u32 = 12;
const MOST_OFFSET: usize = 65_535;

/// The most bytes `n` bytes compress to.
pub const fn bound(n: usize) -> usize {
    n.saturating_add(n / 255).saturating_add(16)
}

fn read4(bytes: &[u8], at: usize) -> Option<u32> {
    let &[a, b, c, d, ..] = bytes.get(at..)? else { return None };
    Some(u32::from_le_bytes([a, b, c, d]))
}

fn hash(word: u32) -> usize {
    (word.wrapping_mul(2_654_435_761) >> (32 - HASH_BITS)).widen_to::<usize>()
}

/// A length past 15, as LZ4 writes it after a token: 255s, then the rest.
fn length(out: &mut impl ByteSink, mut rest: usize) -> Result<(), AllocFailure> {
    while rest >= 255 {
        out.append_bytes(&[255])?;
        rest -= 255;
    }
    out.append_bytes(&[rest.truncate_to::<u8>()])
}

/// One sequence: `literals`, then a match of `len` bytes `offset` back (none in the last).
fn sequence(out: &mut impl ByteSink, literals: &[u8], matched: Option<(usize, usize)>) -> Result<(), AllocFailure> {
    let lit = literals.len();
    let extra = matched.map_or(0, |(_, len)| len - 4);
    out.append_bytes(&[(lit.min(15).truncate_to::<u8>() << 4) | extra.min(15).truncate_to::<u8>()])?;
    if lit >= 15 {
        length(out, lit - 15)?;
    }
    out.append_bytes(literals)?;
    if let Some((offset, _)) = matched {
        out.append_bytes(&offset.truncate_to::<u16>().to_le_bytes())?;
        if extra >= 15 {
            length(out, extra - 15)?;
        }
    }
    Ok(())
}

/// Append one LZ4 block. A refused reservation leaves the original prefix intact.
pub fn compress(input: &[u8], out: &mut cap::Vec<u8>) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
    out.try_reserve(bound(input.len()))?;
    encode(input, &mut (out, alloc))
}

pub(crate) fn encode(input: &[u8], out: &mut impl ByteSink) -> Result<(), AllocFailure> {
    let n = input.len();
    let mut anchor = 0;
    let mut pending = input;
    if n > MATCH_ROOM {
        let mut table = [0u32; 1 << HASH_BITS];
        let end = n - LAST_LITERALS;
        let mut i = 0;
        while i + MATCH_ROOM <= n {
            let Some(word) = read4(input, i) else { break };
            let Some(slot) = table.get_mut(hash(word)) else { break };
            let mut from = slot.widen_to::<usize>();
            // Below 4 GiB: a page is below 2 GiB.
            *slot = i.truncate_to::<u32>();
            if from < i && i - from <= MOST_OFFSET && read4(input, from) == Some(word) {
                let mut len = 4;
                while i + len < end && input.get(from + len) == input.get(i + len) {
                    len += 1;
                }
                while i > anchor && from > 0 && input.get(i - 1) == input.get(from - 1) {
                    i -= 1;
                    from -= 1;
                    len += 1;
                }
                let Some(literals) = pending.get(..i - anchor) else { break };
                let Some(rest) = input.get(i + len..) else { break };
                sequence(out, literals, Some((i - from, len)))?;
                pending = rest;
                i += len;
                anchor = i;
            } else {
                // Past a run of misses, step faster (LZ4's acceleration).
                i += 1 + ((i - anchor) >> 6);
            }
        }
    }
    sequence(out, pending, None)
}

/// Why an LZ4 block could not be read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Corrupt(pub &'static str);

fn read_length(input: &[u8], at: &mut usize, mut len: usize) -> Result<usize, Corrupt> {
    if len == 15 {
        loop {
            let byte = *input.get(*at).ok_or(Corrupt("a length past the block"))?;
            *at += 1;
            len = len.checked_add(usize::from(byte)).ok_or(Corrupt("a length past memory"))?;
            if byte != 255 {
                break;
            }
        }
    }
    Ok(len)
}

/// The LZ4 block `input` into `out`, which it must fill exactly.
pub fn decompress(input: &[u8], out: &mut [u8]) -> Result<(), Corrupt> {
    walk(input, out.len(), Some(out))
}

/// Validate large declared output sizes before allocating the page. The same walk with
/// an output slice also copies literals and expands matches.
pub(crate) fn walk(input: &[u8], size: usize, mut output: Option<&mut [u8]>) -> Result<(), Corrupt> {
    let (mut i, mut o) = (0usize, 0usize);
    loop {
        let token = *input.get(i).ok_or(Corrupt("a block that ends before its last literals"))?;
        i += 1;
        let lit = read_length(input, &mut i, usize::from(token >> 4))?;
        let end = i.checked_add(lit).ok_or(Corrupt("literals past memory"))?;
        let src = input.get(i..end).ok_or(Corrupt("literals past the block"))?;
        let next = o.checked_add(lit).filter(|&n| n <= size).ok_or(Corrupt("literals past the page's size"))?;
        if let Some(out) = output.as_deref_mut() {
            out.get_mut(o..next).ok_or(Corrupt("literals past output"))?.copy_from_slice(src);
        }
        i = end;
        o = next;
        if i == input.len() {
            if lit < LAST_LITERALS && lit != size {
                return Err(Corrupt("too few final literals"));
            }
            break;
        }
        let end = i.checked_add(2).ok_or(Corrupt("an offset past the block"))?;
        let Some(&[lo, hi]) = input.get(i..end) else {
            return Err(Corrupt("an offset past the block"));
        };
        let offset = usize::from(u16::from_le_bytes([lo, hi]));
        i = end;
        let from = o.checked_sub(offset).ok_or(Corrupt("a match before the page's start"))?;
        if offset == 0 {
            return Err(Corrupt("a match before the page's start"));
        }
        let len = read_length(input, &mut i, usize::from(token & 15))?.checked_add(4).ok_or(Corrupt("a match past memory"))?;
        let next = o.checked_add(len).ok_or(Corrupt("a match past the page's size"))?;
        if size.saturating_sub(o) < MATCH_ROOM || size.saturating_sub(next) < LAST_LITERALS {
            return Err(Corrupt("a match past the page's size"));
        }
        if let Some(out) = output.as_deref_mut() {
            let page = out.get_mut(..next).ok_or(Corrupt("a match past output"))?;
            if o > page.len() {
                return Err(Corrupt("a match past output"));
            }
            let (history, dest) = page.split_at_mut(o);
            let pattern = history.get(from..).ok_or(Corrupt("a match before the page's start"))?;
            if offset >= len {
                dest.copy_from_slice(pattern.get(..len).ok_or(Corrupt("a match past output"))?);
            } else {
                // Overlap repeats the offset bytes immediately preceding the match.
                for (byte, &value) in dest.iter_mut().zip(pattern.iter().cycle()) {
                    *byte = value;
                }
            }
        }
        o = next;
    }
    if o != size {
        return Err(Corrupt("a block of fewer bytes than the page's size"));
    }
    Ok(())
}
