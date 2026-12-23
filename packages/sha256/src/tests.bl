use alloc::{string::{String, ToString}, vec, vec::Vec};

use blaze_ids::rng::SplitMix64;
use blaze_sim::Config;

use super::*;

#[test]
fn hmac_reduces_only_keys_longer_than_one_block() {
    let key = [0u8; 65];
    let message = [0x5a; 56];
    // A 63-byte key gains a zero by padding. A 65-byte key is hashed first.
    let full = hmac(&key[..64], &message);
    assert_eq!(hmac(&key[..63], &message), full);
    assert_ne!(hmac(&reference(&key[..64]), &message), full);
    assert_eq!(hmac(&key, &message), hmac(&reference(&key), &message));
}

#[test]
fn hmac_clears_chaining_words_and_buffered_bytes() {
    assert!(core::mem::needs_drop::<HmacSha256>());
    let mut mac = HmacSha256::new(&[0xa5; 65]);
    mac.update(b"partial");
    for hash in [&mut mac.inner, &mut mac.outer] {
        hash.clear();
        assert_eq!(hash.state, [0; 8]);
        assert_eq!(hash.pending, [0; 64]);
        assert_eq!((hash.pending_len, hash.len), (0, 0));
    }
}

#[test]
fn last_representable_byte_and_empty_update() {
    let mut hash = Sha256::new();
    hash.len = u64::MAX / 8 - 1;
    hash.pending_len = 62;
    hash.update(&[1]);
    assert_eq!(hash.len, u64::MAX / 8);
    let digest = hash.finish();
    assert_eq!(hash.update(&[]).finish(), digest);
}

#[test]
fn bit_length_wraps_without_losing_the_completed_block() {
    let mut hash = Sha256::new();
    hash.len = u64::MAX / 8 - 1;
    hash.pending_len = 62;
    hash.update(&[1, 2]);
    assert_eq!((hash.len, hash.pending_len), (1u64 << 61, 0));

    // At exactly 2^64 bits the final length field is zero.
    let mut expected = Sha256::new();
    let mut block = [0; 64];
    block[62] = 1;
    block[63] = 2;
    expected.update(&block);
    expected.len = 0;
    assert_eq!(hash.finish(), expected.finish());
}

#[cfg(not(blaze_check))]
#[global_allocator]
static ALLOC: blaze_alloc_count::Counting = blaze_alloc_count::Counting;

/// The reference: the copy `blaze-cargo`'s and `blaze-engine`'s build scripts each carried, the
/// simplest of the four, one portable block at a time through a growable buffer.
struct Reference {
    state: [u32; 8],
    pending: Vec<u8>,
    len: u64,
}

impl Reference {
    fn new() -> Reference {
        Reference { state: INITIAL, pending: Vec::with_capacity(64), len: 0 }
    }

    fn update(&mut self, mut bytes: &[u8]) {
        self.len += u64::try_from(bytes.len()).expect("len fits u64");
        if !self.pending.is_empty() {
            let take = (64 - self.pending.len()).min(bytes.len());
            self.pending.extend_from_slice(&bytes[..take]);
            bytes = &bytes[take..];
            if self.pending.len() < 64 {
                return;
            }
            let block: [u8; 64] = self.pending[..].try_into().expect("reference filled one SHA-256 block");
            self.compress(&block);
            self.pending.clear();
        }
        let blocks = bytes.chunks_exact(64);
        let rest = blocks.remainder();
        for block in blocks {
            self.compress(block);
        }
        self.pending.extend_from_slice(rest);
    }

    fn finish(mut self) -> [u8; 32] {
        let bits = self.len * 8;
        let mut tail = vec![0x80];
        tail.resize((119 - self.pending.len()) % 64 + 1, 0);
        tail.extend_from_slice(&bits.to_be_bytes());
        self.update(&tail);
        let mut out = [0; 32];
        for (word, at) in self.state.iter().zip(out.chunks_exact_mut(4)) {
            at.copy_from_slice(&word.to_be_bytes());
        }
        out
    }

    fn compress(&mut self, block: &[u8]) {
        let mut w = [0u32; 64];
        for (word, at) in w.iter_mut().zip(block.chunks_exact(4)) {
            *word = u32::from_be_bytes([at[0], at[1], at[2], at[3]]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = self.state;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ (!e & g);
            let t1 = h.wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            (h, g, f, e, d, c, b, a) = (g, f, e, d.wrapping_add(t1), c, b, a, t1.wrapping_add(t2));
        }
        for (word, add) in self.state.iter_mut().zip([a, b, c, d, e, f, g, h]) {
            *word = word.wrapping_add(add);
        }
    }
}

fn reference(bytes: &[u8]) -> [u8; 32] {
    let mut hasher = Reference::new();
    hasher.update(bytes);
    hasher.finish()
}

/// Every compression enabled for this target, by name, for the differential tests.
#[cfg_attr(
    all(
        not(miri),
        any(
            all(target_arch = "aarch64", target_endian = "little", target_feature = "neon", target_feature = "sha2"),
            all(
                target_arch = "x86_64", target_feature = "sse2",
                target_feature = "sha", target_feature = "ssse3", target_feature = "sse4.1"
            )
        )
    ),
    expect(unsafe_code, reason = "the target guarantees the features of each enabled hardware backend")
)]
fn paths() -> Vec<(&'static str, fn(&mut [u32; 8], &[u8]))> {
    let mut out: Vec<(&'static str, fn(&mut [u32; 8], &[u8]))> = Vec::new();
    out.push(("portable", portable));
    #[cfg(all(
        not(miri), target_arch = "aarch64", target_endian = "little",
        target_feature = "neon", target_feature = "sha2"
    ))]
    if AARCH64_SHA2 {
        // SAFETY: the target guarantees NEON and SHA-256.
        out.push(("aarch64 sha2", |state, blocks| unsafe { aarch64::compress(state, blocks) }));
    }
    #[cfg(all(
        not(miri), target_arch = "x86_64", target_feature = "sse2",
        target_feature = "sha", target_feature = "ssse3", target_feature = "sse4.1"
    ))]
    if X86_SHA_NI {
        // SAFETY: the target guarantees SHA-NI, SSE2, SSSE3 (which implies SSE3) and SSE4.1.
        out.push(("x86-64 sha-ni", |state, blocks| unsafe { x86::compress(state, blocks) }));
    }
    out
}

fn noise(len: usize, seed: u64) -> Vec<u8> {
    let mut out = vec![0; len];
    SplitMix64::new(seed).fill(&mut out);
    out
}

#[test]
fn known_digests() {
    let cases: [(&[u8], &str); 4] = [
        (b"", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
        (b"abc", "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
        (
            b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1",
        ),
        (
            b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu",
            "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1",
        ),
    ];
    for (input, want) in cases {
        assert_eq!(blaze_hex::Hex(&digest(input)).to_string(), want, "{}", String::from_utf8_lossy(input));
        assert_eq!(blaze_hex::Hex(&reference(input)).to_string(), want, "reference: {}", String::from_utf8_lossy(input));
    }
    let million = vec![b'a'; 1_000_000];
    assert_eq!(
        blaze_hex::Hex(&digest(&million)).to_string(),
        "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"
    );
}

/// The lengths around one and two padding blocks, and the page sizes a code signature hashes.
#[test]
fn every_length_around_the_padding() {
    let bytes = noise(70_000, 1);
    for len in [0, 1, 55, 56, 57, 63, 64, 65, 119, 120, 127, 128, 129, 1024, 4096, 16384, 69_952, 70_000]
    {
        assert_eq!(digest(&bytes[..len]), reference(&bytes[..len]), "{len} bytes");
    }
}

/// NIST FIPS 180-4 vectors and unaligned slices (0 B, 1 B, 55 B, 64 B, 1024 B) across all paths.
#[test]
fn nist_key_lengths_and_unaligned_slices() {
    // 1-byte NIST SHA-256("a") vector.
    assert_eq!(
        blaze_hex::Hex(&digest(b"a")).to_string(),
        "ca978112ca1bbdcafac231b39a23dc4da786eff8147c4e72b9807785afee48bb"
    );
    // 55-byte single-block boundary and 64-byte two-block boundary on unaligned offsets.
    let buf = noise(1024 + 16, 42);
    for &len in &[0usize, 1, 55, 64, 1024] {
        for &offset in &[0usize, 1, 3, 5, 7] {
            let slice = &buf[offset..offset + len];
            assert_eq!(digest(slice), reference(slice), "digest offset={offset} len={len}");
            if len % 64 == 0 {
                let mut want = INITIAL;
                portable(&mut want, slice);
                for (name, path) in paths() {
                    let mut got = INITIAL;
                    path(&mut got, slice);
                    assert_eq!(got, want, "{name}: offset={offset} len={len}");
                }
            }
        }
    }
}

#[test]
fn instructions_as_portable() {
    let bytes = noise(70_000, 2);
    for len in [0, 64, 128, 4096, 16384, 69_952] {
        let (mut fast, mut slow) = (INITIAL, INITIAL);
        let blocks = &bytes[..len];
        compress(&mut fast, blocks);
        portable(&mut slow, blocks);
        assert_eq!(fast, slow, "{len} bytes");
        for (name, path) in paths() {
            let mut state = INITIAL;
            path(&mut state, blocks);
            assert_eq!(state, slow, "{name}, {len} bytes");
        }
    }
}

#[test]
fn every_path_on_random_states() {
    let mut rng = SplitMix64::new(3);
    for round in 0..64 {
        let blocks = 1 + rng.index(8);
        let bytes = noise(blocks * 64, rng.next_u64());
        let start: [u32; 8] = core::array::from_fn(|_| rng.next_u32());
        let mut want = start;
        portable(&mut want, &bytes);
        for (name, path) in paths() {
            let mut state = start;
            path(&mut state, &bytes);
            assert_eq!(state, want, "{name}, round {round}");
        }
    }
}

#[test]
fn parts_hash_as_the_whole() {
    let bytes = noise(10_000, 4);
    let whole = digest(&bytes);
    let mut rng = SplitMix64::new(5);
    for _ in 0..100 {
        let mut hasher = Sha256::new();
        let mut at = 0;
        while at < bytes.len() {
            let len = rng.index(200).min(bytes.len() - at);
            hasher.update(&bytes[at..at + len]);
            at += len;
        }
        assert_eq!(hasher.finish(), whole);
    }
    let mut hasher = Sha256::default();
    hasher.update(b"ab").update(b"c");
    assert_eq!(
        blaze_hex::Hex(&hasher.finish()).to_string(),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
}

#[test]
fn hashing_allocates_nothing() {
    let bytes = noise(70_000, 6);
    let want = reference(&bytes);
    let got = blaze_alloc_count::assert_at_most(0, "SHA-256", || {
        let mut hasher = Sha256::new();
        hasher.update(&bytes[..13]).update(&bytes[13..]);
        assert_eq!(hasher.finish(), digest(&bytes));
        digest(&bytes)
    });
    assert_eq!(got, want);
}

#[test]
fn matches_the_reference() {
    blaze_sim::check(Config::DEFAULT, |tape| {
        let bytes: Vec<u8> = tape.bytes(0..=1999, "bytes");
        let want = reference(&bytes);
        assert_eq!(digest(&bytes), want);
        let mut cuts: Vec<usize> =
            tape.vec(0..=5, "cuts", |tape| tape.int_in(0..=bytes.len(), "cut"));
        cuts.sort_unstable();
        let mut hasher = Sha256::new();
        let mut at = 0;
        for cut in cuts.into_iter().chain([bytes.len()]) {
            hasher.update(&bytes[at..cut]);
            at = cut;
        }
        assert_eq!(hasher.finish(), want);
    });
}

/// RFC 4231's cases 1 to 4, 6 and 7 (case 5 is a truncated tag): short, "Jefe", 0xdd data,
/// a 25-byte key, and a 131-byte key (hashed first) with short and long data.
#[test]
fn hmac_rfc4231_vectors() {
    let long_key = [0xaau8; 131];
    let counting: Vec<u8> = (1..=25).collect();
    let cases: [(&[u8], &[u8], &str); 6] = [
        (&[0x0b; 20], b"Hi There", "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7"),
        (b"Jefe", b"what do ya want for nothing?", "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843"),
        (&[0xaa; 20], &[0xdd; 50], "773ea91e36800e46854db8ebd09181a72959098b3ef8c122d9635514ced565fe"),
        (&counting, &[0xcd; 50], "82558a389a443c0ea4cc819899f2083a85f0faa3e578f8077a2e3ff46729665b"),
        (
            &long_key,
            b"Test Using Larger Than Block-Size Key - Hash Key First",
            "60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54",
        ),
        (
            &long_key,
            b"This is a test using a larger than block-size key and a larger than block-size data. The key needs to be hashed before being used by the HMAC algorithm.",
            "9b09ffa71b942fcb27635fbcd5b0e944bfdc63644f0713938a7f51535c3a35e2",
        ),
    ];
    for (key, message, want) in cases {
        assert_eq!(blaze_hex::Hex(&hmac(key, message)).to_string(), want, "key of {} bytes", key.len());
        // In parts, the same tag; and `finish` leaves the value able to take more.
        let mut mac = HmacSha256::new(key);
        let half = message.len() / 2;
        mac.update(&message[..half]);
        assert_eq!(mac.finish(), hmac(key, &message[..half]));
        mac.update(&message[half..]);
        assert_eq!(blaze_hex::Hex(&mac.finish()).to_string(), want);
    }
}
