//! Additive multiset digest with 1024 independent wrapping lanes.
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use blaze_ids::b3;

pub const BYTES: usize = 2048;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LtHash([u16; BYTES / 2]);

impl Default for LtHash {
    fn default() -> Self {
        Self::zero()
    }
}

impl LtHash {
    pub const fn zero() -> Self {
        Self([0; BYTES / 2])
    }

    fn expand(key: &[u8; 32]) -> Self {
        let mut bytes = [0; BYTES];
        let mut hasher = b3::Hasher::new();
        hasher.update(key);
        hasher.finalize_xof().fill(&mut bytes);
        Self::from_bytes(&bytes)
    }

    pub fn add(&mut self, key: &[u8; 32]) {
        self.combine(&Self::expand(key));
    }

    pub fn remove(&mut self, key: &[u8; 32]) {
        self.subtract(&Self::expand(key));
    }

    pub fn combine(&mut self, other: &Self) {
        self.0.iter_mut().zip(&other.0).for_each(|(a, b)| *a = a.wrapping_add(*b));
    }

    pub fn subtract(&mut self, other: &Self) {
        self.0.iter_mut().zip(&other.0).for_each(|(a, b)| *a = a.wrapping_sub(*b));
    }

    pub fn checksum(&self) -> [u8; 32] {
        b3::hash(&self.to_bytes())
    }

    pub fn to_bytes(&self) -> [u8; BYTES] {
        let mut bytes = [0; BYTES];
        bytes.chunks_exact_mut(2).zip(&self.0).for_each(|(pair, lane)| pair.copy_from_slice(&lane.to_le_bytes()));
        bytes
    }

    pub fn from_bytes(bytes: &[u8; BYTES]) -> Self {
        let mut out = Self::zero();
        let pairs: &[[u8; 2]; BYTES / 2] = blaze_own::pod::cast_ref(bytes);
        out.0.iter_mut().zip(pairs).for_each(|(lane, pair)| *lane = u16::from_le_bytes(*pair));
        out
    }
}
