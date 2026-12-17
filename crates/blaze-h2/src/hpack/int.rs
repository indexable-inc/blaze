//! Integers with an N-bit prefix (RFC 7541 section 5.1):
//!
//! > If the integer value is small enough, i.e., strictly less than 2^N-1, it is encoded within
//! > the N-bit prefix. Otherwise, all the bits of the prefix are set to 1, and the value,
//! > decreased by 2^N-1, is encoded using a list of one or more octets. The most significant bit
//! > of each octet is used as a continuation flag ... The remaining bits of the octets are used
//! > to encode the decreased value, least significant group first.
//!
//! Values are bounded to `u32`: no length, index or size here needs more, and the section asks
//! that "Integer encodings that exceed implementation limits ... MUST be treated as decoding
//! errors".

#![blaze::sans_io]

use blaze_own::cap::Vec;
use blaze_own::{Alloc, AllocFailure};

use super::{HpackFault, low_byte};

/// The prefix mask of an `n`-bit prefix, `n` in 1..=8.
fn mask(n: u8) -> Option<u32> {
    if !(1..=8).contains(&n) {
        return None;
    }
    1u32.checked_shl(u32::from(n))?.checked_sub(1)
}

/// Appends `value` with an `n`-bit prefix (`n` in 1..=8) to `out`, the bits above the prefix in
/// the first byte taken from `flags`.
pub fn put_int(out: &mut Vec<u8>, flags: u8, n: u8, value: u32) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
    let mask = mask(n).ok_or(AllocFailure::CapacityOverflow {
        what: "HPACK prefix width", len: 0, additional: usize::from(n),
    })?;
    let flags = flags & !low_byte(mask);
    let Some(mut rest) = value.checked_sub(mask) else {
        return out.try_extend_from_slice(&[flags | low_byte(value)]);
    };
    // The first byte and at most five seven-bit groups for a u32.
    let mut bytes = [0u8; 6];
    let [first, ..] = &mut bytes;
    *first = flags | low_byte(mask);
    let overflow = AllocFailure::CapacityOverflow { what: "HPACK integer", len: 6, additional: 1 };
    for i in 1..bytes.len() {
        let slot = bytes.get_mut(i).ok_or(overflow)?;
        if rest < 128 {
            *slot = low_byte(rest);
            return out.try_extend_from_slice(bytes.get(..=i).ok_or(overflow)?);
        }
        *slot = low_byte(rest & 0x7f) | 0x80;
        rest >>= 7;
    }
    Err(overflow)
}

/// The integer with an `n`-bit prefix starting at `input[*at]`, `*at` moved past it.
pub fn get_int(input: &[u8], at: &mut usize, n: u8) -> Result<u32, HpackFault> {
    let mask = mask(n).ok_or(HpackFault::IntegerOverflow)?;
    let Some(&first) = input.get(*at) else {
        return Err(HpackFault::Truncated);
    };
    *at = at.checked_add(1).ok_or(HpackFault::IntegerOverflow)?;
    let prefix = u32::from(first) & mask;
    if prefix < mask {
        return Ok(prefix);
    }
    let mut value = mask;
    // Only four bits of the fifth continuation group fit in a u32.
    for shift in [0u32, 7, 14, 21, 28] {
        let Some(&byte) = input.get(*at) else {
            return Err(HpackFault::Truncated);
        };
        *at = at.checked_add(1).ok_or(HpackFault::IntegerOverflow)?;
        let group = u32::from(byte & 0x7f);
        if shift == 28 && group > 15 {
            return Err(HpackFault::IntegerOverflow);
        }
        value = value.checked_add(group << shift).ok_or(HpackFault::IntegerOverflow)?;
        if byte & 0x80 == 0 {
            // Section 5.1 permits zero groups within the encoded length limit.
            return Ok(value);
        }
    }
    Err(HpackFault::IntegerOverflow)
}
