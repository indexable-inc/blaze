//! RFC 8032 section 7.1 known-answer Ed25519 test vectors plus deterministic mutation testing
//! via `blaze-sim` (pure Rust, zero `ring` dependency, runs under Miri too).

use blaze_ed25519::verify;
use blaze_int::Cast;
use blaze_sim::{Config, Tape};

/// Group order L of Ed25519, little-endian.
const L: [u8; 32] = [
    0xed, 0xd3, 0xf5, 0x5c, 0x1a, 0x63, 0x12, 0x58, 0xd6, 0x9c, 0xf7, 0xa2, 0xde, 0xf9, 0xde, 0x14,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x10,
];

fn hex_bytes(hex: &str) -> Vec<u8> {
    let clean: Vec<u8> = hex.bytes().filter(|b| !b.is_ascii_whitespace()).collect();
    assert!(clean.len() % 2 == 0, "odd hex length");
    clean
        .chunks_exact(2)
        .map(|pair| {
            let s = core::str::from_utf8(pair).expect("ascii hex");
            u8::from_str_radix(s, 16).expect("valid hex")
        })
        .collect()
}

struct Vector {
    name: &'static str,
    public_key: &'static str,
    message: &'static str,
    signature: &'static str,
}

/// Official RFC 8032 section 7.1 Ed25519 test vectors (TEST 1, TEST 2, TEST 3, TEST SHA(abc)).
const RFC8032_VECTORS: &[Vector] = &[
    Vector {
        name: "RFC 8032 TEST 1 (empty message)",
        public_key: "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a",
        message: "",
        signature: "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155\
                    5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b",
    },
    Vector {
        name: "RFC 8032 TEST 2 (1-byte 0x72)",
        public_key: "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c",
        message: "72",
        signature: "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da\
                    085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00",
    },
    Vector {
        name: "RFC 8032 TEST 3 (2-byte 0xaf82)",
        public_key: "fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025",
        message: "af82",
        signature: "6291d657deec24024827e69c3abe01a30ce548a284743a445e3680d7db5ac3ac\
                    18ff9b538d16f290ae67f760984dc6594a7c15e9716ed28dc027beceea1ec40a",
    },
    Vector {
        name: "RFC 8032 TEST SHA(abc)",
        public_key: "ec172b93ad5e563bf4932c70e1245034c35467ef2efd4d64ebf819683467e2bf",
        message: "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a\
                  2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f",
        signature: "dc2a4459e7369633a52b1bf277839a00201009a3efbf3ecb69bea2186c26b589\
                    09351fc9ac90b3ecfdfbc7c66431e0303dca179c138ac17ad9bef1177331a704",
    },
];

fn mutate(
    tape: &Tape,
    key: &mut [u8; 32],
    message: &mut Vec<u8>,
    signature: &mut [u8; 64],
) -> &'static str {
    match tape.below(5, "mutation") {
        0 => {
            let bit = tape.index(256, "key bit");
            key[bit / 8] ^= 1 << (bit % 8);
            "a key bit"
        }
        1 => {
            let bit = tape.index(512, "signature bit");
            signature[bit / 8] ^= 1 << (bit % 8);
            "a signature bit"
        }
        2 => {
            if message.is_empty() {
                message.push(0);
            } else {
                let bit = tape.index(message.len() * 8, "message bit");
                message[bit / 8] ^= 1 << (bit % 8);
            }
            "a message bit"
        }
        3 => {
            // S + L: non-canonical scalar must be refused even though it satisfies the group equation.
            let mut carry = 0u16;
            for (s, l) in signature[32..].iter_mut().zip(L) {
                let sum = u16::from(*s) + u16::from(l) + carry;
                *s = Cast::<u16, u8>::truncate(sum);
                carry = sum >> 8;
            }
            "S + L"
        }
        _ => {
            tape.fill(&mut signature[..], "signature");
            "a drawn signature"
        }
    }
}

#[test]
fn rfc8032_known_answer_vectors_and_mutations() {
    let parsed: Vec<([u8; 32], Vec<u8>, [u8; 64], &'static str)> = RFC8032_VECTORS
        .iter()
        .map(|v| {
            let key: [u8; 32] = hex_bytes(v.public_key).try_into().expect("32-byte pubkey");
            let msg = hex_bytes(v.message);
            let sig: [u8; 64] = hex_bytes(v.signature).try_into().expect("64-byte sig");
            assert_eq!(verify(&key, &msg, &sig), Ok(()), "{} must verify", v.name);
            (key, msg, sig, v.name)
        })
        .collect();

    blaze_sim::check(Config::cases(500), |tape| {
        let idx = tape.index(parsed.len(), "vector");
        let (mut key, mut msg, mut sig, name) = parsed[idx].clone();
        let what = mutate(tape, &mut key, &mut msg, &mut sig);
        assert!(verify(&key, &msg, &sig).is_err(), "{name}: accepted after mutating {what}");
    });
}
