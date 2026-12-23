//! A value's derived [`core::hash::Hash`] fed to a [`Hasher`] through
//! [`blaze_hash::Blake3Hasher`], integers at a fixed width: [`Hasher::std`].

use core::hash::Hash;

use blaze_hash::{Blake3, Blake3Hasher};

use crate::Hasher;

impl Blake3 for Hasher {
    #[inline]
    fn update(&mut self, bytes: &[u8]) {
        Hasher::update(self, bytes);
    }

    fn first_word(&self) -> u64 {
        self.finish().first_word()
    }
}

impl Hasher {
    /// Feeds what `value`'s [`Hash`] writes, integers at a fixed width.
    pub fn std<T: Hash + ?Sized>(&mut self, value: &T) -> &mut Hasher {
        value.hash(&mut Blake3Hasher(self));
        self
    }
}

#[cfg(test)]
mod tests {
    use blaze_int::Int;
    use std::hash::Hasher as _;

    use blaze_sim::Config;

    use crate::Hasher;

    const DOMAIN: &str = "blaze v2 ids test std 1";

    #[test]
    fn std_writes_fixed_width_little_endian() {
        let mut fed = Hasher::new(DOMAIN);
        fed.std(&(7usize, -2isize, "ab", 3u16));
        let mut expected = Hasher::new(DOMAIN);
        expected
            .update(&7u64.to_le_bytes())
            .update(&(-2i64).to_le_bytes())
            .update(b"ab")
            .update(&[0xff])
            .update(&3u16.to_le_bytes());
        assert_eq!(fed.finish(), expected.finish());
    }

    #[test]
    fn every_width() {
        let mut fed = Hasher::new(DOMAIN);
        let mut out = blaze_hash::Blake3Hasher(&mut fed);
        out.write_u8(1);
        out.write_i8(-1);
        out.write_u16(0x0302);
        out.write_i16(-2);
        out.write_u32(0x0706_0504);
        out.write_i32(-3);
        out.write_u64(8);
        out.write_i64(-4);
        out.write_u128(9);
        out.write_i128(-5);
        out.write_usize(10);
        out.write_isize(-6);
        let mut want = vec![1, 0xff, 2, 3];
        want.extend((-2i16).to_le_bytes());
        want.extend([4, 5, 6, 7]);
        want.extend((-3i32).to_le_bytes());
        want.extend(8u64.to_le_bytes());
        want.extend((-4i64).to_le_bytes());
        want.extend(9u128.to_le_bytes());
        want.extend((-5i128).to_le_bytes());
        want.extend(10u64.to_le_bytes());
        want.extend((-6i64).to_le_bytes());
        assert_eq!(fed.finish(), crate::ContentId::of(DOMAIN, &want));
    }

    /// Against the reference: the hand-written forwarders `blaze-hashcons`, `hir-ty-share`,
    /// `hir-ty-codegen` and the old query engine each carried, here as the bytes they wrote.
    #[test]
    fn matches_the_reference() {
        blaze_sim::check(Config::cases(if cfg!(miri) { 16 } else { 256 }), |tape| {
            let a: u8 = tape.int("a");
            let b: i16 = tape.int("b");
            let c: u32 = tape.int("c");
            let d: i64 = tape.int("d");
            let e: u128 = tape.u128("e");
            let f: usize = tape.int("f");
            let g: isize = tape.int("g");
            let s: String = tape.text(0..=32, "s");
            let mut want = vec![a];
            want.extend(b.to_le_bytes());
            want.extend(c.to_le_bytes());
            want.extend(d.to_le_bytes());
            want.extend(e.to_le_bytes());
            want.extend(f.widen_to::<u64>().to_le_bytes());
            want.extend(g.widen_to::<i64>().to_le_bytes());
            want.extend(s.as_bytes());
            want.push(0xff);
            let mut fed = Hasher::new(DOMAIN);
            fed.std(&(a, b, c, d, e, f, g, s.as_str()));
            assert_eq!(fed.finish(), crate::ContentId::of(DOMAIN, &want));
        });
    }
}
