//! One of a block's Huffman tables: canonical codes of 1 to 20 bits, read MSB first, looked up
//! by the next [`FAST_BITS`] bits with a walk over the longer lengths behind it.
//!
//! **Which codes are refused, and why.** bzip2 sends a table as one length per symbol (1 to 20,
//! checked while they are read) and nothing else, so its lengths may say more or fewer codes than
//! the code space holds:
//!
//! - *Over-subscribed* (the Kraft sum past 1): no encoder writes one (bzip2's tables come from a
//!   Huffman tree), and its codes are not prefix-free, so what they decode to is ambiguous. Such
//!   a table is marked when it is built and refused when a selector first picks it
//!   ([`crate::Why::Oversubscribed`]): a table no group uses decodes nothing, so it refuses
//!   nothing, as with the reference decoder, which reads such a table and never checks it.
//! - *Incomplete* (the sum below 1): a valid prefix code with some patterns unused. It is
//!   accepted, as the format and the reference decoder accept it; bits that are one of its unused
//!   patterns are refused where they are met ([`crate::Why::BadCode`]).
//!
//! **Decoding.** Codes are assigned in order of length, then of symbol (bzip2's
//! `hbAssignCodes`). The first-level table maps each [`FAST_BITS`]-bit prefix to its symbol and
//! length when the code is at most that long; a longer code is found by comparing its first `L`
//! bits with the first code and count of each length `L` past [`FAST_BITS`] (at most ten
//! comparisons).

#![blaze::sans_io]

/// The most symbols of a block's alphabet: RUNA, RUNB, 255 move-to-front indices past 0, and the
/// end of the block.
pub(crate) const MAX_ALPHA: usize = 258;

/// The longest code bzip2 sends.
pub(crate) const MAX_LEN: u8 = 20;

/// The bits of the first-level table.
const FAST_BITS: u8 = 10;
const FAST_SIZE: usize = 1 << FAST_BITS;

/// A first-level entry: the symbol in the low nine bits, the code's length above them; 0 for a
/// prefix of a longer code or of no code.
const LEN_SHIFT: u32 = 9;
const SYMBOL_MASK: u16 = (1 << LEN_SHIFT) - 1;

pub(crate) struct Table {
    fast: [u16; FAST_SIZE],
    /// Per length `L` (index `L`, 1 to 20): the first code of that length, as an `L`-bit value.
    first: [u32; 21],
    /// Per length: how many codes have it.
    count: [u16; 21],
    /// Per length: where its symbols start in `sorted`.
    offset: [u16; 21],
    /// The symbols in code order: by length, then by symbol.
    sorted: [u16; MAX_ALPHA],
    /// Whether the lengths give more codes than fit (see the module's doc).
    pub(crate) oversubscribed: bool,
}

impl Table {
    pub(crate) const EMPTY: Table = Table {
        fast: [0; FAST_SIZE],
        first: [0; 21],
        count: [0; 21],
        offset: [0; 21],
        sorted: [0; MAX_ALPHA],
        oversubscribed: false,
    };

    /// The reader validates the alphabet and lengths. Invalidate the whole table on a
    /// bad rebuild so no prefix can still decode to an old or renumbered symbol.
    pub(crate) fn build(&mut self, lens: &[u8]) {
        *self = Self::EMPTY;
        if self.populate(lens).is_none() {
            *self = Self::EMPTY;
        }
    }

    fn populate(&mut self, lens: &[u8]) -> Option<()> {
        if lens.len() > MAX_ALPHA {
            return None;
        }
        for &len in lens {
            if len == 0 {
                return None;
            }
            *self.count.get_mut(usize::from(len))? += 1;
        }
        // The Kraft sum in units of 2^-20: at most 258 << 19, far below u32's range.
        let mut kraft = 0u32;
        for (len, &count) in (0u32..).zip(self.count.iter()).skip(1) {
            kraft += u32::from(count) << (u32::from(MAX_LEN) - len);
        }
        self.oversubscribed = kraft > 1 << MAX_LEN;
        if self.oversubscribed {
            // Never decoded from: a selector that picks it is refused.
            return Some(());
        }
        // Canonical codes: each length's first code follows the last code of the length before,
        // shifted one bit longer. Not over-subscribed, so every code of length `L` fits `L` bits.
        let (mut code, mut at) = (0u32, 0u16);
        for ((first, offset), &count) in self.first.iter_mut().zip(&mut self.offset).zip(&self.count).skip(1) {
            *first = code;
            *offset = at;
            at += count;
            code = (code + u32::from(count)) << 1;
        }
        let mut next = self.offset;
        for (symbol, &len) in (0u16..).zip(lens.iter()) {
            // Each length owns exactly count[len] slots, at most MAX_ALPHA in all.
            let slot = next.get_mut(usize::from(len))?;
            *self.sorted.get_mut(usize::from(*slot))? = symbol;
            *slot += 1;
        }
        for len in 1..=FAST_BITS {
            let at = usize::from(len);
            let span = 1usize << (FAST_BITS - len);
            let first = *self.first.get(at)?;
            let offset = *self.offset.get(at)?;
            for k in 0..*self.count.get(at)? {
                let symbol = *self.sorted.get(usize::from(offset + k))?;
                let entry = symbol | (u16::from(len) << LEN_SHIFT);
                // Kraft ensures the code is below 2^len, so its span fits FAST_SIZE.
                let Ok(prefix) = usize::try_from(first + u32::from(k)) else {
                    return None;
                };
                let start = prefix * span;
                self.fast.get_mut(start..start + span)?.fill(entry);
            }
        }
        Some(())
    }

    /// The symbol whose code starts the 20 bits `next` (MSB first) and the code's length, or
    /// `None` for bits that are no code.
    #[inline]
    pub(crate) fn decode(&self, next: u32) -> Option<(u16, u32)> {
        if self.oversubscribed || next >= 1 << MAX_LEN {
            return None;
        }
        let Ok(prefix) = usize::try_from(next >> (MAX_LEN - FAST_BITS)) else {
            return None;
        };
        let entry = *self.fast.get(prefix)?;
        if entry != 0 {
            return Some((entry & SYMBOL_MASK, u32::from(entry >> LEN_SHIFT)));
        }
        for len in FAST_BITS + 1..=MAX_LEN {
            let at = usize::from(len);
            let code = next >> (MAX_LEN - len);
            let first = *self.first.get(at)?;
            let count = u32::from(*self.count.get(at)?);
            if code >= first && code - first < count {
                let offset = u32::from(*self.offset.get(at)?);
                let Ok(index) = usize::try_from(offset + (code - first)) else {
                    return None;
                };
                return self.sorted.get(index).map(|&symbol| (symbol, u32::from(len)));
            }
        }
        None
    }
}
