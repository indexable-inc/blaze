//! blaze's BLAKE3 wrappers against `blaze-blake3`'s scalar engine (`Engine::SCALAR`), byte for
//! byte, as blaze's IDs use it: a context key, then parts of every length, and the one-shot
//! calls. `blaze-blake3`'s own tests hold `Engine::SCALAR` and every SIMD engine to the official
//! test vectors and official `blake3` crate; these hold the wrappers and batchers here.

use blaze_blake3::{Engine, Mode};
use blaze_int::Int;

use super::{context_key, derive_key_with, hash};
use crate::{ContentId, rng::SplitMix64};

/// The hasher and the one-shot calls agree with `blaze-blake3`'s scalar engine over random
/// parts, mostly short as blaze's are, some past many chunks.
#[test]
fn hashes_as_official_blake3() {
    let mut rng = SplitMix64::new(7);
    // Under Miri, a few chunks (1 KiB each) and a few rounds a context.
    let (most, rounds) = if cfg!(miri) { (4_100, 6) } else { (70_000, 200) };
    let mut bytes = vec![0; most];
    rng.fill(&mut bytes);
    for context in ["blaze v2 a 1", "", "blaze v2 a domain of some length 7"] {
        let key = context_key(context);
        assert_eq!(key, blaze_blake3::context_key(context), "{context:?}");
        for _ in 0..rounds {
            let mut ours = super::Hasher::new_from_context_key(&key);
            let mut derived = super::Hasher::new_derive_key(context);
            let mut scalar = blaze_blake3::Hasher::on(Engine::SCALAR, Mode::DeriveKey(key));
            let mut whole = Vec::new();
            for _ in 0..rng.range(0..12) {
                let bound = if rng.one_in(8) { most.widen_to::<u64>() } else { 80 };
                let len = rng.range(0..bound).narrow_or_stop::<usize>();
                let start = rng.index(bytes.len() - len + 1);
                let part = &bytes[start..start + len];
                ours.update(part);
                derived.update(part);
                scalar.update(part);
                whole.extend_from_slice(part);
            }
            let want = scalar.finalize();
            assert_eq!(ours.finalize(), want, "{context:?}, {} B", whole.len());
            assert_eq!(derived.finalize(), want, "{context:?}, {} B", whole.len());
            assert_eq!(derive_key_with(&key, &whole), want, "{context:?}, {} B", whole.len());
            assert_eq!(
                hash(&whole),
                blaze_blake3::digest_on(Engine::SCALAR, Mode::Hash, &whole),
                "{} B",
                whole.len()
            );
        }
    }
}

/// [`ContentId::of_many_in`] at every one-chunk length and group size, and beyond a chunk, is
/// `blaze-blake3`'s scalar derived key of each input.
#[test]
fn of_many_is_official_blake3() {
    let bytes: Vec<u8> =
        (0..2100u32).map(|n| (n.wrapping_mul(2_654_435_761) >> 24).truncate_to::<u8>()).collect();
    let key = blaze_blake3::context_key("blaze v2 a 1");
    // Under Miri, each side of 8 and 16 lanes, at one length in 37 across a chunk and past it.
    let all: &[usize] =
        if cfg!(miri) { &[1, 8, 9, 16, 17] } else { &[1, 2, 3, 7, 8, 9, 16, 17, 64, 65] };
    for &copies in all {
        let inputs: Vec<&[u8]> = (0..=1100)
            .step_by(if cfg!(miri) { 37 } else if copies > 16 { 7 } else { 1 })
            .flat_map(|len| (0..copies).map(move |copy| (len, copy)))
            .map(|(len, copy)| &bytes[copy * 13..copy * 13 + len])
            .collect();
        let ids = ContentId::of_many_in("blaze v2 a 1", &inputs, blaze_own::testing::TestHeap);
        for (input, id) in inputs.iter().zip(&ids) {
            let expected =
                ContentId(blaze_blake3::digest_on(Engine::SCALAR, Mode::DeriveKey(key), input));
            assert_eq!(*id, expected, "{} bytes", input.len());
        }
    }
}
