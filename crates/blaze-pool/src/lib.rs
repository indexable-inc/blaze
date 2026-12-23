//! Insertion-ordered pools with checked generational links.
#![no_std]
#![forbid(unsafe_code)]

/// The ECS uses the whole stamp for its generation and reserves raw zero.
pub mod raw {
    pub const fn pack(slot: u32, stamp: u32) -> u64 {
        let [a, b, c, d] = slot.to_le_bytes();
        let [e, f, g, h] = stamp.to_le_bytes();
        u64::from_le_bytes([a, b, c, d, e, f, g, h])
    }

    pub const fn slot(bits: u64) -> u32 {
        let [a, b, c, d, _, _, _, _] = bits.to_le_bytes();
        u32::from_le_bytes([a, b, c, d])
    }

    pub const fn stamp(bits: u64) -> u32 {
        let [_, _, _, _, e, f, g, h] = bits.to_le_bytes();
        u32::from_le_bytes([e, f, g, h])
    }
}
