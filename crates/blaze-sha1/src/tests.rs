//! FIPS 180's and RFC 3174's known answers, RFC 2202's HMAC-SHA-1 vectors, the lengths around
//! the padding against a reference, and parts hashing as the whole.

use alloc::{string::{String, ToString}, vec, vec::Vec};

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
    assert!(core::mem::needs_drop::<HmacSha1>());
    let mut mac = HmacSha1::new(&[0xa5; 65]);
    mac.update(b"partial");
    for hash in [&mut mac.inner, &mut mac.outer] {
        hash.clear();
        assert_eq!(hash.state, [0; 5]);
        assert_eq!(hash.pending, [0; BLOCK_LEN]);
        assert_eq!((hash.pending_len, hash.len), (0, 0));
    }
}

#[test]
fn last_representable_byte_and_empty_update() {
    let mut hash = Sha1::new();
    hash.len = u64::MAX / 8 - 1;
    hash.pending_len = 62;
    hash.update(&[1]);
    assert_eq!(hash.len, u64::MAX / 8);
    let digest = hash.finish();
    assert_eq!(hash.update(&[]).finish(), digest);
}

#[test]
fn bit_length_wraps_without_losing_the_completed_block() {
    let mut hash = Sha1::new();
    hash.len = u64::MAX / 8 - 1;
    hash.pending_len = 62;
    hash.update(&[1, 2]);
    assert_eq!((hash.len, hash.pending_len), (1u64 << 61, 0));

    // At exactly 2^64 bits the final length field is zero.
    let mut expected = Sha1::new();
    let mut block = [0; 64];
    block[62] = 1;
    block[63] = 2;
    expected.update(&block);
    expected.len = 0;
    assert_eq!(hash.finish(), expected.finish());
}

/// The reference: the copy bstd's `ws` and blaze-launch-rt's viewer each carried, the 80-word
/// schedule over one padded buffer, written as FIPS 180-4 section 6.1.2 states it.
fn reference(bytes: &[u8]) -> [u8; DIGEST_LEN] {
    let mut h = INITIAL;
    let mut padded = Vec::with_capacity(bytes.len() + 72);
    padded.extend_from_slice(bytes);
    padded.push(0x80);
    while padded.len() % 64 != 56 {
        padded.push(0);
    }
    let len = u64::try_from(bytes.len()).expect("len fits u64");
    padded.extend_from_slice(&(len * 8).to_be_bytes());
    for chunk in padded.chunks_exact(64) {
        let mut w = [0u32; 80];
        for (i, word) in chunk.chunks_exact(4).enumerate() {
            w[i] = u32::from_be_bytes([word[0], word[1], word[2], word[3]]);
        }
        for i in 16..80 {
            w[i] = (w[i - 3] ^ w[i - 8] ^ w[i - 14] ^ w[i - 16]).rotate_left(1);
        }
        let [mut a, mut b, mut c, mut d, mut e] = h;
        for (i, &wi) in w.iter().enumerate() {
            let (f, k) = match i {
                0..=19 => ((b & c) | ((!b) & d), 0x5a82_7999),
                20..=39 => (b ^ c ^ d, 0x6ed9_eba1),
                40..=59 => ((b & c) | (b & d) | (c & d), 0x8f1b_bcdc),
                _ => (b ^ c ^ d, 0xca62_c1d6),
            };
            let t = a.rotate_left(5).wrapping_add(f).wrapping_add(e).wrapping_add(k).wrapping_add(wi);
            e = d;
            d = c;
            c = b.rotate_left(30);
            b = a;
            a = t;
        }
        for (slot, v) in h.iter_mut().zip([a, b, c, d, e]) {
            *slot = slot.wrapping_add(v);
        }
    }
    let mut out = [0u8; DIGEST_LEN];
    for (word, at) in h.iter().zip(out.chunks_exact_mut(4)) {
        at.copy_from_slice(&word.to_be_bytes());
    }
    out
}

/// Bytes from a fixed xorshift, so a failure replays.
fn noise(len: usize, seed: u64) -> Vec<u8> {
    let mut x = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1;
    (0..len)
        .map(|_| {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            x.to_le_bytes()[0]
        })
        .collect()
}

/// FIPS 180-2 appendix A (one block, two blocks, a million `a`), the empty message, and the
/// 896-bit message of the NIST example set.
#[test]
fn known_digests() {
    let cases: [(&[u8], &str); 4] = [
        (b"", "da39a3ee5e6b4b0d3255bfef95601890afd80709"),
        (b"abc", "a9993e364706816aba3e25717850c26c9cd0d89d"),
        (
            b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
            "84983e441c3bd26ebaae4aa1f95129e5e54670f1",
        ),
        (
            b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu",
            "a49b2446a02c645bf419f995b67091253a04a259",
        ),
    ];
    for (input, want) in cases {
        assert_eq!(blaze_hex::Hex(&digest(input)).to_string(), want, "{}", String::from_utf8_lossy(input));
        assert_eq!(blaze_hex::Hex(&reference(input)).to_string(), want, "reference: {}", String::from_utf8_lossy(input));
    }
    let million = vec![b'a'; 1_000_000];
    assert_eq!(blaze_hex::Hex(&digest(&million)).to_string(), "34aa973cd4c4daa4f61eeb2bdbad27316534016f");
}

/// The lengths around one and two padding blocks.
#[test]
fn every_length_around_the_padding() {
    let bytes = noise(4200, 1);
    for len in [0, 1, 55, 56, 57, 63, 64, 65, 119, 120, 127, 128, 129, 4095, 4096, 4097, 4200] {
        assert_eq!(digest(&bytes[..len]), reference(&bytes[..len]), "len {len}");
    }
}

#[test]
fn parts_hash_as_the_whole() {
    let bytes = noise(3000, 2);
    let whole = digest(&bytes);
    for step in [1, 3, 7, 63, 64, 65, 200, 3000] {
        let mut hasher = Sha1::new();
        for part in bytes.chunks(step) {
            hasher.update(part);
        }
        assert_eq!(hasher.finish(), whole, "parts of {step}");
    }
    let mut hasher = Sha1::default();
    hasher.update(b"ab").update(b"c");
    assert_eq!(blaze_hex::Hex(&hasher.finish()).to_string(), "a9993e364706816aba3e25717850c26c9cd0d89d");
    // `finish` borrows: the value takes more after it.
    hasher.update(b"d");
    assert_eq!(hasher.finish(), digest(b"abcd"));
}

/// RFC 2202 section 3 gives all seven full tags, including case 5 before truncation.
#[test]
fn hmac_rfc2202_vectors() {
    let ascending_key: Vec<u8> = (1..=25).collect();
    let cases: [(&[u8], &[u8], &str); 7] = [
        (&[0x0b; 20], b"Hi There", "b617318655057264e28bc0b6fb378c8ef146be00"),
        (b"Jefe", b"what do ya want for nothing?", "effcdf6ae5eb2fa2d27416d5f184df9c259a7c79"),
        (&[0xaa; 20], &[0xdd; 50], "125d7342b9ac11cd91a39af48aa17b4f63f175d3"),
        (&ascending_key, &[0xcd; 50], "4c9007f4026250c6bc8414f9bf50c86c2d7235da"),
        (&[0x0c; 20], b"Test With Truncation", "4c1a03424b55e07fe7f27be1d58bb9324a9a5a04"),
        (
            &[0xaa; 80],
            b"Test Using Larger Than Block-Size Key - Hash Key First",
            "aa4ae5e15272d00e95705637ce8a3b55ed402112",
        ),
        (
            &[0xaa; 80],
            b"Test Using Larger Than Block-Size Key and Larger Than One Block-Size Data",
            "e8e99d0f45237d786d6bbaa7965c7808bbff1a91",
        ),
    ];
    for (key, message, want) in cases {
        assert_eq!(blaze_hex::Hex(&hmac(key, message)).to_string(), want, "{}", String::from_utf8_lossy(message));
        let mut mac = HmacSha1::new(key);
        for part in message.chunks(5) {
            mac.update(part);
        }
        assert_eq!(blaze_hex::Hex(&mac.finish()).to_string(), want, "in parts");
    }
}
