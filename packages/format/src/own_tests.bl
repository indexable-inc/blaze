//! Compare the heap capability sink with std and verify shortest-form LEB128 independently.

use blaze_own::{cap, testing::heap};

use crate::cursor::Put;

const UNSIGNED: [u64; 12] =
    [0, 0x7f, 0x80, 0x3fff, 0x4000, (1 << 49) - 1, 1 << 49, (1 << 56) - 1, 1 << 56, 1 << 63, u64::MAX - 1, u64::MAX];
const SIGNED: [i64; 12] = [0, 63, 64, -64, -65, 8191, -8193, (1 << 55) - 1, -(1 << 55), i64::MAX, i64::MIN, -1];

#[test]
fn capability_writes_match_std_at_leb_boundaries() {
    let handle = heap().alloc();
    with alloc = handle {
        for lead in [0usize, 3, 9] {
            for spare in [0usize, 16] {
                for &value in &UNSIGNED {
                    let end = lead + blaze_leb128::len_u64(value);
                    let mut reference = Vec::<u8>::with_capacity(end + spare);
                    let mut bytes = cap::Vec::<u8>::with_capacity(end + spare);
                    reference.resize(lead, 0xaa);
                    bytes.resize(lead, 0xaa);
                    reference.put_uleb(value);
                    (&mut bytes, handle).put_uleb(value);
                    let mut at = lead;
                    assert_eq!(blaze_leb128::read_u64_shortest(bytes.as_slice(), &mut at), Ok(value));
                    assert_eq!(at, end);
                    reference.put_bytes_u32(&value.to_le_bytes());
                    (&mut bytes, handle).put_bytes_u32(&value.to_le_bytes());
                    reference.pad_to(8);
                    (&mut bytes, handle).pad_to(8);
                    assert_eq!(bytes.as_slice(), reference.as_slice(), "unsigned {value:#x}");
                }
                for &value in &SIGNED {
                    let end = lead + blaze_leb128::len_i64(value);
                    let mut reference = Vec::<u8>::with_capacity(end + spare);
                    let mut bytes = cap::Vec::<u8>::with_capacity(end + spare);
                    reference.resize(lead, 0xaa);
                    bytes.resize(lead, 0xaa);
                    reference.put_sleb(value);
                    (&mut bytes, handle).put_sleb(value);
                    let mut at = lead;
                    assert_eq!(blaze_leb128::read_i64_shortest(bytes.as_slice(), &mut at), Ok(value));
                    assert_eq!(at, end);
                    assert_eq!(bytes.as_slice(), reference.as_slice(), "signed {value}");
                }
            }
        }
    }
}
