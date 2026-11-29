use blaze_ids::ContentId;
use blaze_ids::rng::SplitMix64;
use blaze_own::{Alloc, String, Vec};
use blaze_sim::{Config, Tape};
use blaze_text::{PutDisplay, Writes, text_in};

use super::*;

/// The test's allocator: blaze-own's test heap.
fn heap() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

/// The paths this CPU runs, made as a driver makes them: detected on x86-64; on aarch64 NEON,
/// its one vector path, is in every build's features.
#[cfg(all(target_arch = "x86_64", not(miri)))]
fn paths() -> Paths {
    let cpu = blaze_sys::CpuFeatures::detect().expect("the CPU's features");
    // SAFETY: what detection found on the CPU this test runs on.
    unsafe { Paths::detected(cpu) }
}

/// The paths this CPU runs: the build's (NEON on aarch64; under Miri, which has no CPUID,
/// SSE2 on x86-64).
#[cfg(not(all(target_arch = "x86_64", not(miri))))]
fn paths() -> Paths {
    Paths::built()
}

/// `value`'s `Display` form, in the test heap.
fn shown(value: &dyn core::fmt::Display) -> String<Alloc<'static>> {
    text_in(heap(), |out| out.put_display(value))
}

/// The offset `compare` names is the first at which the two differ, or the shorter's length
/// when one is the other's prefix, and equal bytes compare equal.
#[test]
fn the_named_byte_is_the_first_that_differs() {
    blaze_sim::check(Config::cases(200), first_difference_case);
}

/// One case of [`the_named_byte_is_the_first_that_differs`].
fn first_difference_case(tape: &Tape) {
    let stored = tape.vec(0..=40, "stored", |tape| tape.int_in(0u8..=3, "stored byte"));
    let mut recomputed = Vec::from_slice_in(&stored, heap());
    match tape.int_in(0u8..=3, "edit") {
        0 => {}
        1 if !recomputed.is_empty() => {
            let at = tape.index(recomputed.len(), "flip at");
            recomputed[at] ^= 1 + tape.int_in(0u8..=254, "flip bits");
        }
        2 => recomputed.truncate(tape.int_in(0usize..=stored.len(), "cut to")),
        _ => recomputed.push(tape.int::<u8>("pushed")),
    }
    let naive =
        (0..stored.len().max(recomputed.len())).find(|&n| stored.get(n) != recomputed.get(n));
    let hit = Hit { function: "f", identity: ContentId([1; 32]), reads: &[], stored: &stored };
    match (compare(paths(), &hit, &recomputed), naive) {
        (Ok(()), None) => {}
        (Err(it), Some(at)) => {
            assert_eq!(it.at, at);
            assert_eq!(
                (it.stored, it.recomputed),
                (stored.get(at).copied(), recomputed.get(at).copied())
            );
        }
        (got, naive) => panic!("compare gave {got:?}, the first difference is {naive:?}"),
    }
}

/// A mismatch's message names the function, the identity, the reads and the byte.
#[test]
fn a_mismatch_names_the_function_identity_reads_and_byte() {
    let reads = [RecordedRead { what: "layout of `Foo`", hash: ContentId([7; 32]) }];
    let hit = Hit {
        function: "fixture::f",
        identity: ContentId([9; 32]),
        reads: &reads,
        stored: &[1, 2, 3],
    };
    let message = shown(&compare(paths(), &hit, &[1, 2, 4]).unwrap_err());
    let identity = text_in(heap(), |out| out.hex_bytes(&ContentId([9; 32]).0));
    for part in ["`fixture::f`", identity.as_str(), "layout of `Foo`", "byte 2", "0x03", "0x04"] {
        assert!(message.contains(part), "{part} is not in: {}", message.as_str());
    }
}

/// Sampling is a function of the seed and the identity: the same every time, about the rate
/// over many identities, and another seed samples others.
#[test]
fn sampling_is_deterministic_and_near_the_rate() {
    let ids = Vec::from_iter_in(
        (0..4000u32).map(|n| ContentId::of("blaze v2 verify test 1", &n.to_le_bytes())),
        heap(),
    );
    let tenth = Setting::parse("0.1", heap()).unwrap();
    let taken = Vec::from_iter_in(ids.iter().map(|it| tenth.sampled(it)), heap());
    assert_eq!(taken, Vec::from_iter_in(ids.iter().map(|it| tenth.sampled(it)), heap()));
    let count = taken.iter().filter(|it| **it).count();
    assert!((300..500).contains(&count), "{count} of 4000 at a rate of 0.1");
    let other = Setting::parse(r#"{"rate": 0.1, "seed": 3}"#, heap()).unwrap();
    assert_ne!(taken, Vec::from_iter_in(ids.iter().map(|it| other.sampled(it)), heap()));
    assert!(ids.iter().all(|it| Setting::ALL.sampled(it) && !Setting::OFF.sampled(it)));
}

/// What is no setting is refused naming the variable, never read as off.
#[test]
fn a_bad_setting_is_refused() {
    for bad in ["", "yes", "1.5", "-0.1", r#"{"rate": 0.1, "sed": 3}"#, r#"{"seed": 3}"#] {
        let why = shown(&Setting::parse(bad, heap()).unwrap_err());
        assert!(why.starts_with(VAR), "{bad}: {}", why.as_str());
    }
    let env = |value: &'static str| [(VAR, value)];
    assert_eq!(Setting::from_env(&[], heap()).unwrap(), Setting::OFF);
    assert_eq!(Setting::from_env(&env("1"), heap()).unwrap(), Setting::ALL);
    assert!(Setting::from_env(&env("x"), heap()).is_err());
}

struct Again(&'static [u8]);

impl Recompute for Again {
    type Bytes = &'static [u8];
    type Error = core::convert::Infallible;

    fn recompute(&self, _: &Hit<'_>) -> Result<&'static [u8], core::convert::Infallible> {
        Ok(self.0)
    }
}

/// `check` recomputes what it samples and passes it when equal.
#[test]
fn check_recomputes_what_it_samples() {
    let hit = Hit { function: "f", identity: ContentId([2; 32]), reads: &[], stored: &[5, 6] };
    assert_eq!(check(&Setting::OFF, paths(), &hit, &Again(&[0])), Ok(false));
    assert_eq!(check(&Setting::ALL, paths(), &hit, &Again(&[5, 6])), Ok(true));
    assert!(
        matches!(check(&Setting::ALL, paths(), &hit, &Again(&[5])), Err(VerifyError::Mismatch(it)) if it.at == 1)
    );
}

/// A path the CPU does not run is refused, never taken: `Paths` holds no vector path of the
/// other architecture, and scalar runs on every one.
#[test]
fn a_path_of_another_architecture_does_not_run() {
    let paths = paths();
    assert!(paths.runs(bytes::Simd::Scalar));
    #[cfg(target_arch = "x86_64")]
    assert!(!paths.runs(bytes::Simd::Neon) && paths.runs(bytes::Simd::Sse2));
    #[cfg(target_arch = "aarch64")]
    assert!(paths.runs(bytes::Simd::Neon) && !paths.runs(bytes::Simd::Avx2));
    assert_eq!(paths.available().last(), Some(bytes::Simd::Scalar));
    assert_eq!(paths.available().next(), Some(paths.fastest()));
}

/// Random bytes of `len`, in the test heap.
fn random(rng: &mut SplitMix64, len: usize) -> Vec<u8, Alloc<'static>> {
    Vec::from_iter_in((0..len).map(|_| rng.next_u64() as u8), heap())
}

#[test]
fn every_simd_path_finds_the_first_difference_the_scalar_one_does() {
    let mut rng = SplitMix64::new(1606);
    let paths = paths();
    for len in (0..300).chain([1 << 12, (1 << 16) + 7]) {
        let a = random(&mut rng, len);
        let mut cases = Vec::new_in(heap());
        cases.push((a.clone(), None));
        for _ in 0..4 {
            if len == 0 {
                break;
            }
            let at = rng.below(len as u64) as usize;
            let mut b = a.clone();
            b[at] ^= 1 << rng.below(8);
            // A second difference after the first must not hide it.
            if at + 1 < len {
                b[len - 1] ^= 0x80;
            }
            cases.push((b, Some(at)));
        }
        let mut shorter = a.clone();
        shorter.truncate(len / 2);
        cases.push((shorter, if len / 2 < len { Some(len / 2) } else { None }));
        for (b, want) in cases.iter() {
            for path in paths.available() {
                assert_eq!(
                    bytes::first_difference_with(paths, path, &a, b),
                    *want,
                    "{path:?}, length {len}"
                );
                assert_eq!(
                    bytes::first_difference_with(paths, path, b, &a),
                    *want,
                    "{path:?}, length {len}, swapped"
                );
            }
        }
    }
}

#[test]
fn every_simd_path_finds_each_difference_in_a_block_and_the_overlapping_tail() {
    let paths = paths();
    let mut rng = SplitMix64::new(77);
    // Every length across the four-vector blocks (up to 256 bytes) and the tails after them;
    // a single difference at every offset, so each lane of each vector and of the last,
    // overlapping one is where the first difference is.
    for len in (0..=600).chain([1023, 1024, 1025, 4096 + 63]) {
        let a = random(&mut rng, len);
        for path in paths.available() {
            assert_eq!(bytes::first_difference_with(paths, path, &a, &a), None, "{path:?}, length {len}");
        }
        let offsets = if len <= 300 {
            Vec::from_iter_in(0..len, heap())
        } else {
            Vec::from_iter_in((0..64).map(|_| rng.below(len as u64) as usize), heap())
        };
        for &at in offsets.iter() {
            let mut b = a.clone();
            b[at] = !b[at];
            for path in paths.available() {
                assert_eq!(
                    bytes::first_difference_with(paths, path, &a, &b),
                    Some(at),
                    "{path:?}, length {len}, at {at}"
                );
            }
        }
    }
}

/// A build that must be checked runs at the least rate whatever its request asked: an unset
/// or lower setting is raised, its seed kept, and a higher one stays.
#[test]
fn at_least_raises_a_lower_rate_and_keeps_the_seed() {
    assert_eq!(Setting::OFF.at_least(0.05), Setting { rate: 0.05, seed: 0 });
    assert_eq!(Setting { rate: 0.01, seed: 7 }.at_least(0.05), Setting { rate: 0.05, seed: 7 });
    assert_eq!(Setting::ALL.at_least(0.05), Setting::ALL);
    assert!(!Setting::OFF.at_least(0.05).is_off());
}
