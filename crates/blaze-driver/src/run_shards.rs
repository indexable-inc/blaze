//! Radix routing, dirty masks and per-crate body digests for the BZRM run-ID manifest.

use blaze_ids::{ContentId, Hasher};
use blaze_typeck::ItemKey;
use bstd::int::Int;

const BODY_ROW_ACC_DOMAIN: &str = "blaze-cli run ids body row multiset 1";
const CRATE_BODIES_DIGEST_DOMAIN: &str = "blaze-cli run ids crate bodies digest 1";

/// The high eight bytes of an item key identify its crate.
pub fn prefix_of(item: ItemKey) -> [u8; 8] {
    let b = item.0.to_be_bytes();
    [b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]
}

/// Deterministic 256-way radix bucket for a workspace body's [`ItemKey`].
/// Mixes both the 8-byte crate prefix (`hi`) and the 8-byte item hash (`lo`) so:
/// - a single 500k-LOC crate splits evenly across all 256 shards (~32-64 KiB each);
/// - 500 tiny crates pack into the same bounded 256 shards with zero tiny-file explosion.
#[inline]
pub fn body_bucket(item: ItemKey) -> u8 {
    let hi = (item.0 >> 64).truncate_to::<u64>();
    let lo = item.0.truncate_to::<u64>();
    bucket(lo ^ hi.rotate_left(17))
}

/// Edges with a common parent must reside in the same shard.
#[inline]
pub fn edge_bucket(subject: ContentId, kind: u8) -> u8 {
    let [a, b, c, d, e, f, g, h, ..] = subject.0;
    let lo = u64::from_le_bytes([a, b, c, d, e, f, g, h]);
    bucket(lo ^ u64::from(kind).wrapping_mul(0x9e37_79b9_7f4a_7c15))
}

#[inline]
fn bucket(mut x: u64) -> u8 {
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^= x >> 31;
    (x >> 56).truncate_to::<u8>()
}

#[inline]
pub fn set_bucket_bit(mask: &mut [u64; 4], bucket: u8) {
    let idx = usize::from(bucket);
    mask[idx / 64] |= 1u64 << (idx % 64);
}

#[inline]
pub fn bucket_bit_set(mask: [u64; 4], bucket: u8) -> bool {
    let idx = usize::from(bucket);
    (mask[idx / 64] & (1u64 << (idx % 64))) != 0
}

#[inline]
pub fn page_masks_intersect(a: [u64; 8], b: [u64; 8]) -> bool {
    let mut i = 0;
    while i < 8 {
        if (a[i] & b[i]) != 0 {
            return true;
        }
        i += 1;
    }
    false
}

/// 256-bit additive multiset hash contribution of one canonical 192-byte `BODY_ROW`
/// (order-independent, O(1) incremental add/subtract across dirty shards, Rule 25).
pub fn body_row_acc_term(row_bytes: &[u8]) -> [u64; 4] {
    let h = ContentId::of(BODY_ROW_ACC_DOMAIN, row_bytes).0;
    [
        u64::from_le_bytes([h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7]]),
        u64::from_le_bytes([h[8], h[9], h[10], h[11], h[12], h[13], h[14], h[15]]),
        u64::from_le_bytes([h[16], h[17], h[18], h[19], h[20], h[21], h[22], h[23]]),
        u64::from_le_bytes([h[24], h[25], h[26], h[27], h[28], h[29], h[30], h[31]]),
    ]
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RowError {
    Short { len: usize },
    Padding,
}

pub fn field<const N: usize>(bytes: &[u8], at: usize) -> Result<[u8; N], RowError> {
    let short = RowError::Short { len: bytes.len() };
    let end = at.checked_add(N).ok_or(short)?;
    bytes.get(at..end).ok_or(short)?.try_into().map_err(|_| short)
}

/// Per-workspace-crate summary row stored in the `BZRM` v6 manifest for O(log C)
/// `crate_bodies_digest(prefix)` lookup with ZERO shard mounts.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CrateDigestRow {
    pub prefix: [u8; 8],
    pub body_count: u32,
    pub acc: [u64; 4],
}

impl CrateDigestRow {
    pub fn add_row(&mut self, row_bytes: &[u8]) {
        let term = body_row_acc_term(row_bytes);
        for k in 0..4 {
            self.acc[k] = self.acc[k].wrapping_add(term[k]);
        }
        self.body_count = self.body_count.wrapping_add(1);
    }

    pub fn sub_row(&mut self, row_bytes: &[u8]) {
        let term = body_row_acc_term(row_bytes);
        for k in 0..4 {
            self.acc[k] = self.acc[k].wrapping_sub(term[k]);
        }
        self.body_count = self.body_count.wrapping_sub(1);
    }

    pub fn digest(&self) -> ContentId {
        let mut h = Hasher::new(CRATE_BODIES_DIGEST_DOMAIN);
        h.update(&self.prefix).update(&self.body_count.to_le_bytes());
        for lane in self.acc {
            h.update(&lane.to_le_bytes());
        }
        h.finish()
    }

    pub fn put_into(&self, mut append: impl FnMut(&[u8])) {
        append(&self.prefix);
        append(&self.body_count.to_le_bytes());
        append(&0u32.to_le_bytes());
        for lane in self.acc {
            append(&lane.to_le_bytes());
        }
    }

    pub fn decode(b: &[u8]) -> Result<CrateDigestRow, RowError> {
        if u32::from_le_bytes(field(b, 12)?) != 0 {
            return Err(RowError::Padding);
        }
        let prefix = field(b, 0)?;
        let body_count = u32::from_le_bytes(field(b, 8)?);
        let acc = [u64::from_le_bytes(field(b, 16)?), u64::from_le_bytes(field(b, 24)?), u64::from_le_bytes(field(b, 32)?), u64::from_le_bytes(field(b, 40)?)];
        Ok(CrateDigestRow { prefix, body_count, acc })
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::Vec;

    use super::{CrateDigestRow, RowError};

    #[test]
    fn digest_rows_round_trip_and_reverse_edits() {
        let mut row = CrateDigestRow { prefix: *b"test-id!", body_count: 0, acc: [0; 4] };
        let before = row;
        row.add_row(&[7; 192]);
        let mut bytes = Vec::new_in(blaze_own::testing::heap().alloc());
        row.put_into(|part| bytes.extend_from_slice(part));
        assert_eq!(bytes.len(), 48);
        assert_eq!(CrateDigestRow::decode(&bytes), Ok(row));
        assert_eq!(CrateDigestRow::decode(&[]), Err(RowError::Short { len: 0 }));
        let Some(padding) = bytes.get_mut(12) else { panic!("missing padding") };
        *padding = 1;
        assert_eq!(CrateDigestRow::decode(&bytes), Err(RowError::Padding));
        row.sub_row(&[7; 192]);
        assert_eq!(row, before);
        assert_eq!(row.digest(), before.digest());
    }
}
