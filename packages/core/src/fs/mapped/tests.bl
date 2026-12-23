use std::path::Path;

use blaze_ids::rng::SplitMix64;
use blaze_sim::Config;

use super::{Advice, MapOptions, Mapped};
use crate::ok;

fn dir(what: &str) -> crate::temp::TempDir {
    crate::temp::TempDir::for_test(&format!("blaze-core-mapped-{what}-"))
}

/// The safe reference: the file read whole.
fn reference(path: &Path) -> Vec<u8> {
    ok(std::fs::read(path))
}

fn pattern(len: usize, seed: u64) -> Vec<u8> {
    let mut bytes = vec![0; len];
    SplitMix64::new(seed).fill(&mut bytes);
    bytes
}

const ADVICE: [Advice; 4] = [Advice::Normal, Advice::Sequential, Advice::Random, Advice::WillNeed];

fn every_option() -> impl Iterator<Item = MapOptions> {
    [false, true].into_iter().flat_map(|populate| {
        [false, true].into_iter().flat_map(move |huge| {
            ADVICE.into_iter().map(move |advice| {
                MapOptions::new().populate(populate).huge_pages(huge).advise(advice)
            })
        })
    })
}

#[test]
fn a_mapping_has_the_bytes_a_read_gives_with_every_option() {
    let dir = dir("sizes");
    // Around a page, a 16 KiB page, and a 2 MiB huge page.
    for len in [1, 4095, 4096, 4097, 16 << 10, (16 << 10) + 1, 2 << 20, (2 << 20) + 3] {
        let path = dir.join(format!("{len}"));
        ok(std::fs::write(&path, pattern(len, ok(u64::try_from(len)))));
        let read = reference(&path);
        for options in every_option() {
            // SAFETY: the test's own file, written once above.
            let mapped = ok(unsafe { options.open(&path) });
            assert_eq!(mapped.bytes(), &read[..], "{len} bytes, {options:?}");
            assert_eq!(mapped.len(), len);
        }
    }
}

#[test]
fn a_file_maps_through_its_handle_and_outlives_it() {
    let dir = dir("handle");
    let path = dir.join("pack");
    ok(std::fs::write(&path, b"sealed pack"));
    let file = ok(std::fs::File::open(&path));
    // SAFETY: the test's own file, never written again.
    let mapped = ok(unsafe { Mapped::map(&file) });
    drop(file);
    assert_eq!(&*mapped, b"sealed pack");
    assert_eq!(mapped.as_ref(), b"sealed pack");
}

#[test]
fn an_empty_file_maps_nothing() {
    let dir = dir("empty");
    let path = dir.join("empty");
    ok(std::fs::write(&path, b""));
    // SAFETY: the test's own file.
    let mapped = ok(unsafe { Mapped::open(&path) });
    assert!(mapped.is_empty());
    assert_eq!(mapped.bytes(), b"");
    assert!(Mapped::EMPTY.bytes().is_empty());
}

#[test]
fn a_missing_file_is_an_error() {
    let dir = dir("missing");
    // SAFETY: nothing is mapped.
    let failed = unsafe { Mapped::open(&dir.join("missing")) }.unwrap_err();
    assert_eq!(failed.kind(), std::io::ErrorKind::NotFound);
}

/// The store and the image replace a mapped file only by renaming another over it: the
/// mapping keeps the bytes it had.
#[cfg(unix)]
#[test]
fn a_mapping_keeps_its_bytes_when_another_file_is_renamed_over_it() {
    let dir = dir("renamed");
    let path = dir.join("image");
    ok(std::fs::write(&path, b"first image"));
    // SAFETY: the file is replaced below only by a rename, never written in place.
    let mapped = ok(unsafe { Mapped::open(&path) });
    let next = dir.join("image.next");
    ok(std::fs::write(&next, b"second image, longer"));
    ok(std::fs::rename(&next, &path));
    assert_eq!(mapped.bytes(), b"first image");
    // SAFETY: as above.
    assert_eq!(ok(unsafe { Mapped::open(&path) }).bytes(), b"second image, longer");
}

/// The length is the one taken at map time: a file that grows after shows none of what was
/// added, and every read stays below that length.
#[test]
fn a_mapping_keeps_its_length_when_the_file_grows() {
    use std::io::Write as _;
    let dir = dir("grows");
    let path = dir.join("pack");
    ok(std::fs::write(&path, pattern(5000, 11)));
    // SAFETY: the file is only appended to below, past the mapped length, so no byte under the
    // slice changes; it is never written in place or cut.
    let mapped = ok(unsafe { Mapped::open(&path) });
    ok(ok(std::fs::OpenOptions::new().append(true).open(&path)).write_all(&pattern(9000, 12)));
    assert_eq!(mapped.len(), 5000);
    assert_eq!(mapped.bytes(), &pattern(5000, 11)[..]);
    assert!(mapped.get(5000).is_none());
    assert_eq!(ok(std::fs::metadata(&path)).len(), 14_000);
}

#[test]
fn reading_a_mapping_allocates_nothing() {
    let dir = dir("alloc");
    let path = dir.join("file");
    ok(std::fs::write(&path, pattern(64 << 10, 7)));
    // SAFETY: the test's own file, written once above.
    let mapped = ok(unsafe { Mapped::open(&path) });
    let sum = blaze_alloc_count::assert_at_most(0, "reading a mapping", || {
        let mut sum = 0u64;
        for round in 0..1000 {
            let bytes = mapped.bytes();
            sum = sum.wrapping_add(u64::from(bytes[(round * 61) % bytes.len()]));
            sum = sum.wrapping_add(bytes.get(100..200).map_or(0, |it| ok(u64::try_from(it.len()))));
        }
        sum
    });
    assert_ne!(sum, 0);
}

#[test]
fn a_mapping_is_shared_across_threads() {
    const fn shared<T: Send + Sync>() {}
    shared::<Mapped>();
    let dir = dir("threads");
    let path = dir.join("file");
    ok(std::fs::write(&path, pattern(1 << 20, 3)));
    let read = reference(&path);
    // SAFETY: the test's own file, written once above.
    let mapped = std::sync::Arc::new(ok(unsafe { Mapped::open(&path) }));
    std::thread::scope(|scope| {
        for n in 0..4 {
            let (mapped, read) = (&mapped, &read);
            scope.spawn(move || {
                let at = n * (1 << 18);
                assert_eq!(&mapped[at..at + (1 << 18)], &read[at..at + (1 << 18)]);
            });
        }
    });
}

/// The mapping against the safe reference, for any bytes and any options.
#[test]
fn a_mapping_is_the_file_read() {
    blaze_sim::check(Config::cases(64), |tape| {
        let bytes: Vec<u8> = tape.bytes(0..=39_999, "bytes");
        let populate = tape.bool("populate");
        let huge = tape.bool("huge");
        let advice: usize = tape.int_in(0..=3, "advice");
        let dir = dir("prop");
        let path = dir.join(format!("{:016x}", blaze_hash::fnv1a_64(&bytes)));
        ok(std::fs::write(&path, &bytes));
        let options = MapOptions::new().populate(populate).huge_pages(huge).advise(ADVICE[advice]);
        // SAFETY: the case's own file; cases run one at a time, and each drops its mapping
        // before the next writes a file.
        let mapped = ok(unsafe { options.open(&path) });
        assert_eq!(mapped.bytes(), &reference(&path)[..]);
        assert_eq!(mapped.bytes(), &bytes[..]);
    })
}

/// A range maps exactly its bytes: from an offset off the granularity, the slack is how far past
/// it the offset is, the slice is the range's bytes and nothing past its length; a range past the
/// file's end is refused, naming the range and the length.
#[test]
fn a_range_maps_its_bytes_and_nothing_past_its_length() {
    let dir = dir("range");
    let path = dir.join("pack");
    let granule = super::granularity();
    let len = 3 * granule + 123;
    let bytes = pattern(len, 7);
    ok(std::fs::write(&path, &bytes));
    let file = ok(std::fs::File::open(&path));
    for (at, take) in [(0, 1), (1, 10), (granule - 1, 2), (granule, granule), (granule + 77, 2 * granule), (len - 5, 5)] {
        // SAFETY: the test's own file, never written again.
        let mapped = ok(unsafe {
            MapOptions::new().map_range(&file, ok(u64::try_from(at)), ok(u64::try_from(take)))
        });
        assert_eq!(mapped.bytes(), &bytes[at..at + take], "{take} bytes at {at}");
        assert_eq!(mapped.len(), take, "nothing past the range's length is shown");
        assert_eq!(mapped.slack(), at % granule, "the slack is the offset past the granularity");
    }
    // SAFETY: as above; nothing is mapped.
    let past = unsafe { MapOptions::new().map_range(&file, ok(u64::try_from(len - 4)), 5) }.unwrap_err();
    let said = past.to_string();
    assert!(said.contains(&format!("5 bytes at {}", len - 4)) && said.contains(&len.to_string()), "{said}");
    // SAFETY: as above.
    let whole = ok(unsafe { Mapped::map(&file) });
    assert_eq!((whole.bytes(), whole.slack()), (&bytes[..], 0));
}

#[test]
fn mapping_advise_handles_all_advice_variants() {
    use crate::{MapAdvice, Mapping};

    let dir = dir("advise");
    let path = dir.join("data");
    let payload = pattern(64 << 10, 99);
    ok(std::fs::write(&path, &payload));

    let file_map = ok(Mapping::map_file(&path));
    for advice in [
        MapAdvice::Normal,
        MapAdvice::Random,
        MapAdvice::Sequential,
        MapAdvice::WillNeed,
        MapAdvice::PageOut,
    ] {
        ok(file_map.advise(advice));
    }
    // Even after PageOut, reading the file-backed mapping re-faults the exact bytes cleanly.
    assert_eq!(file_map.bytes(), &payload[..]);

    // In-memory / simulated mappings accept all advice variants as no-ops.
    let mem_map = Mapping::copy(&payload);
    for advice in [
        MapAdvice::Normal,
        MapAdvice::Random,
        MapAdvice::Sequential,
        MapAdvice::WillNeed,
        MapAdvice::PageOut,
    ] {
        ok(mem_map.advise(advice));
    }
    assert_eq!(mem_map.bytes(), &payload[..]);
}
