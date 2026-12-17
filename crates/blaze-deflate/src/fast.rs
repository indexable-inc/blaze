//! The fast decoder's tables: one lookup for every code of at most `MAIN` bits, one more through
//! a subtable for a longer one, each entry packed with all its symbol says.
//!
//! An entry is a `u32`:
//!
//! | bits | holds |
//! |---|---|
//! | 0..4 | the code's length in bits (a subtable pointer: 0) |
//! | 4 | [`LITERAL`]: bits 16..24 are the byte |
//! | 5 | [`SUB`]: bits 16..32 are the subtable's start, bits 8..12 its index bits |
//! | 6 | [`END`]: end of block |
//! | 7 | [`VALUE`]: a length or distance; bits 16..32 its base, bits 8..12 its extra bits |
//!
//! Zero is no code (an incomplete code's holes, symbols 286, 287, 30 and 31): the fast loop
//! stops before it and the careful decoder reports it.
//!
//! Sizes: zlib's `enough` program bounds the main table and its subtables together, over
//! complete codes of at most 15 bits (the only incomplete codes accepted, a single code of one
//! bit or none, need less): 2342 entries for 288 literal/length symbols at 11 bits, 402 for 32
//! distance symbols at 8 bits (the bounds libdeflate also uses).

#![blaze::sans_io]

use crate::{
    error::{Tree, Why},
    tables::{DIST_BASE, DIST_EXTRA, LEN_BASE, LEN_EXTRA, reverse},
};

pub(crate) const LITERAL: u32 = 1 << 4;
pub(crate) const SUB: u32 = 1 << 5;
pub(crate) const END: u32 = 1 << 6;
pub(crate) const VALUE: u32 = 1 << 7;

pub(crate) const LIT_BITS: u32 = 11;
pub(crate) const DIST_BITS: u32 = 8;
pub(crate) const LIT_ENOUGH: usize = 2342;
pub(crate) const DIST_ENOUGH: usize = 402;

/// The entry of literal/length symbol `symbol`, without its code length.
fn lit_entry(symbol: usize) -> u32 {
    if let Ok(byte) = u8::try_from(symbol) {
        return LITERAL | (u32::from(byte) << 16);
    }
    if symbol == 256 {
        return END;
    }
    let code = symbol - 257;
    value_entry(LEN_BASE.get(code), LEN_EXTRA.get(code))
}

/// The entry of distance symbol `symbol`, without its code length.
fn dist_entry(symbol: usize) -> u32 {
    value_entry(DIST_BASE.get(symbol), DIST_EXTRA.get(symbol))
}

fn value_entry(base: Option<&u16>, extra: Option<&u8>) -> u32 {
    match (base, extra) {
        (Some(&base), Some(&extra)) => VALUE | (u32::from(base) << 16) | (u32::from(extra) << 8),
        // Reserved codes have no base or extra bits.
        (None, _) | (_, None) => 0,
    }
}

/// The literal/length table of `lens` (a code the careful decoder already accepted).
pub(crate) fn build_lit(lens: &[u8], table: &mut [u32; LIT_ENOUGH]) -> Result<(), Why> {
    build(lens, LIT_BITS, table, lit_entry, Tree::Literals)
}

/// The distance table of `lens` (a code the careful decoder already accepted).
pub(crate) fn build_dist(lens: &[u8], table: &mut [u32; DIST_ENOUGH]) -> Result<(), Why> {
    build(lens, DIST_BITS, table, dist_entry, Tree::Distances)
}

fn build(lens: &[u8], main: u32, table: &mut [u32], entry: fn(usize) -> u32, tree: Tree) -> Result<(), Why> {
    let bad = Why::BadCode(tree);
    let size = 1usize << main;
    let mut counts = [0u32; 16];
    for &len in lens {
        if len != 0 {
            *counts.get_mut(usize::from(len)).ok_or(bad)? += 1;
        }
    }
    let mut next = [0u32; 16];
    let mut code = 0u32;
    for (slot, count) in next.iter_mut().skip(1).zip(counts) {
        code = (code + count) << 1;
        *slot = code;
    }
    // Each long code's prefix gets a subtable as deep as its longest code under that prefix.
    let mut deepest = [0u8; 1 << LIT_BITS];
    let mut probe = next;
    for &len in lens {
        if u32::from(len) > main {
            let code = probe.get_mut(usize::from(len)).ok_or(bad)?;
            let Ok(rev) = usize::try_from(reverse(*code, u32::from(len))) else {
                return Err(bad);
            };
            *code += 1;
            let slot = deepest.get_mut(rev & (size - 1)).ok_or(bad)?;
            *slot = (*slot).max(len);
        }
    }
    table.get_mut(..size).ok_or(bad)?.fill(0);
    let mut free = size;
    for (prefix, &depth) in deepest.get(..size).ok_or(bad)?.iter().enumerate() {
        if depth != 0 {
            let bits = u32::from(depth) - main;
            let end = free + (1 << bits);
            table.get_mut(free..end).ok_or(bad)?.fill(0);
            let Ok(start) = u16::try_from(free) else {
                return Err(bad);
            };
            *table.get_mut(prefix).ok_or(bad)? = SUB | (u32::from(start) << 16) | (bits << 8);
            free = end;
        }
    }
    for (symbol, &len) in lens.iter().enumerate() {
        if len == 0 {
            continue;
        }
        let code = next.get_mut(usize::from(len)).ok_or(bad)?;
        let len = u32::from(len);
        let Ok(rev) = usize::try_from(reverse(*code, len)) else {
            return Err(bad);
        };
        *code += 1;
        let e = match entry(symbol) {
            0 => 0,
            e => e | len,
        };
        if len <= main {
            let mut i = rev;
            while i < size {
                *table.get_mut(i).ok_or(bad)? = e;
                i += 1 << len;
            }
        } else {
            let pointer = *table.get(rev & (size - 1)).ok_or(bad)?;
            let Ok(start) = usize::try_from(pointer >> 16) else {
                return Err(bad);
            };
            let bits = (pointer >> 8) & 15;
            let mut i = rev >> main;
            while i < 1 << bits {
                *table.get_mut(start + i).ok_or(bad)? = e;
                i += 1 << (len - main);
            }
        }
    }
    Ok(())
}
