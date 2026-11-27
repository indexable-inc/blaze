//! [`Put`] on `blaze_own::Vec` (a buffer in the caller's allocator, the bstd move) against the
//! `Put` it replaces, on `alloc`'s `Vec`: equal bytes for equal input, or a caller that moves
//! changes what it writes. A wrong body (a missed `truncate` after the 8-byte store, a sign byte
//! of the unsigned form) fails here.
//!
//! Expected: `test own_tests::in_forms_write_the_bytes_the_old_forms_write ... ok`.

use crate::cursor::Put;

/// Values at every length boundary of LEB128 (1 to 10 bytes, both signs), so both paths of
/// blaze-leb128's `append` run under the `Put` on `blaze_own::Vec`: the 8-byte store with room
/// for it and the plain extend without. The `std` `Put` writes by `encode_u64`, the other path.
const UNSIGNED: [u64; 12] =
    [0, 0x7f, 0x80, 0x3fff, 0x4000, (1 << 49) - 1, 1 << 49, (1 << 56) - 1, 1 << 56, 1 << 63, u64::MAX - 1, u64::MAX];
const SIGNED: [i64; 12] = [0, 63, 64, -64, -65, 8191, -8193, (1 << 55) - 1, -(1 << 55), i64::MAX, i64::MIN, -1];

#[test]
fn in_forms_write_the_bytes_the_old_forms_write() {
    let alloc = blaze_own::testing::heap().alloc();
    // `lead` bytes already written, the capacity exact or 16 over: whether the 8-byte store
    // has room turns on both.
    for lead in [0usize, 3, 9] {
        for spare in [0usize, 16] {
            for &value in &UNSIGNED {
                let mut old: Vec<u8> = Vec::with_capacity(lead + blaze_leb128::len_u64(value) + spare);
                let mut new = blaze_own::Vec::with_capacity_in(lead + blaze_leb128::len_u64(value) + spare, alloc);
                old.resize(lead, 0xaa);
                new.resize(lead, 0xaa);
                old.put_uleb(value);
                new.put_uleb(value);
                old.put_bytes_u32(&value.to_le_bytes());
                new.put_bytes_u32(&value.to_le_bytes());
                old.pad_to(8);
                new.pad_to(8);
                assert_eq!(new.as_slice(), old.as_slice(), "Put on blaze_own::Vec of {value:#x}");
            }
            for &value in &SIGNED {
                let mut old: Vec<u8> = Vec::with_capacity(lead + blaze_leb128::len_i64(value) + spare);
                let mut new = blaze_own::Vec::with_capacity_in(lead + blaze_leb128::len_i64(value) + spare, alloc);
                old.resize(lead, 0xaa);
                new.resize(lead, 0xaa);
                old.put_sleb(value);
                new.put_sleb(value);
                assert_eq!(new.as_slice(), old.as_slice(), "put_sleb on blaze_own::Vec of {value}");
            }
        }
    }
}
