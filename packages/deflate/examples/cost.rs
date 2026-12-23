//! What blaze-deflate costs, against the tree's old `miniz_oxide` (flate2's rust backend), on
//! the workspace's own Rust source: MB/s of uncompressed bytes, the best of five runs, and the
//! compressed sizes; then each vector routine against its scalar twin.
//!
//! Run (release, or the numbers mean nothing):
//! `cargo +nightly-2026-10-27 run --release -p blaze-deflate --example cost [megabytes]`

#![forbid(unsafe_code)]

use core::hint::black_box;
// The edge left on std: bstd's facade depends on blaze-deflate, so an example on bstd would
// link two copies of this crate. Std's here: the command line, the directory walk and reads,
// the clock, and `miniz_oxide`'s own `Vec` (its API's return type).
use std::{path::Path, time::Instant};

use blaze_deflate::{
    Inflate, InflateInto, Level, Limits, MAX_RATIO,
    simd::{adler_run, adler_run_scalar, match_len, match_len_scalar},
};
use blaze_own::{Alloc, CollectIn as _, Vec};

const RUNS: usize = 5;

/// The benchmark's allocator (D102): the process heap's handle, never `Global`.
fn heap() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

/// Every `.rs` file under `dir`, in path order, appended to `out` until it holds `most` bytes.
fn gather(dir: &Path, most: usize, out: &mut Vec<u8, Alloc<'static>>) -> std::io::Result<()> {
    let mut paths = Vec::new_in(heap());
    for entry in std::fs::read_dir(dir)? {
        paths.push(entry?.path());
    }
    // Each path once: the unstable sort orders them as the stable one would.
    paths.sort_unstable();
    for path in paths.iter() {
        if out.len() >= most {
            break;
        }
        let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
        let kind = path.symlink_metadata()?.file_type();
        if kind.is_dir() && name != "target" && !name.starts_with('.') {
            gather(path, most, out)?;
        } else if kind.is_file() && name.ends_with(".rs") {
            let bytes = std::fs::read(path)?;
            let take = bytes.len().min(most - out.len());
            out.try_extend_from_slice(&bytes[..take]).map_err(std::io::Error::other)?;
        }
    }
    Ok(())
}

/// The best of [`RUNS`] timings of `f`, as MB/s of `bytes`.
fn rate(bytes: usize, mut f: impl FnMut()) -> f64 {
    let mut best = f64::MAX;
    for _ in 0..RUNS {
        let start = Instant::now();
        f();
        best = best.min(start.elapsed().as_secs_f64().max(1e-9));
    }
    bytes as f64 / best / 1e6
}

fn line(what: &str, ours: f64, theirs: f64) {
    println!("{what:<34} {ours:>9.1} MB/s  {theirs:>9.1} MB/s  {:>5.2}x", ours / theirs);
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mb = std::env::args().nth(1).map(|a| a.parse::<usize>()).transpose()?.unwrap_or(8);
    let most = mb.checked_mul(1 << 20).ok_or("input size overflows usize")?;
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut text = Vec::new_in(heap());
    gather(&root.join("crates"), most, &mut text)?;
    if text.len() < 258 {
        return Err("need at least 258 bytes of Rust source to benchmark matches".into());
    }
    println!("input: {} bytes of the workspace's Rust source; best of {RUNS}", text.len());
    println!("{:<34} {:>14}  {:>14}  ratio", "", "blaze-deflate", "miniz_oxide");

    let mut fast_size = 0;
    for (level, theirs_level) in [(Level::Fast, 1u8), (Level::Default, 6u8)] {
        let mut ours = Vec::new_in(heap());
        let o = rate(text.len(), || {
            ours.clear();
            blaze_deflate::deflate(&text, level, heap(), &mut ours).expect("deflate");
            black_box(&ours);
        });
        let mut theirs = std::vec::Vec::new();
        let t = rate(text.len(), || theirs = black_box(miniz_oxide::deflate::compress_to_vec(&text, theirs_level)));
        line(&format!("deflate {level:?} (theirs level {theirs_level})"), o, t);
        println!("{:<34} {:>9} B       {:>9} B", "  compressed size", ours.len(), theirs.len());
        if level == Level::Fast {
            fast_size = ours.len();
        }
    }
    // The curve: miniz at each level, and the first whose output is no larger than Fast's.
    println!("miniz_oxide by level (size, MB/s); Fast is {fast_size} B:");
    let mut equal = None;
    for theirs_level in 1..=9u8 {
        let mut theirs = std::vec::Vec::new();
        let t = rate(text.len(), || theirs = black_box(miniz_oxide::deflate::compress_to_vec(&text, theirs_level)));
        println!("  level {theirs_level}: {:>9} B {t:>9.1} MB/s", theirs.len());
        if equal.is_none() && theirs.len() <= fast_size {
            equal = Some((theirs_level, t));
        }
    }
    match equal {
        Some((theirs_level, t)) => println!("  at equal size: level {theirs_level}, {t:.1} MB/s"),
        None => println!("  no level reaches Fast's size"),
    }

    let stream = miniz_oxide::deflate::compress_to_vec(&text, 6);
    let limits = Limits { most_out: u64::try_from(text.len())?, most_ratio: MAX_RATIO, most_header: 0 };
    let theirs = rate(text.len(), || {
        black_box(miniz_oxide::inflate::decompress_to_vec(&stream).expect("inflate"));
    });
    let mut out = Vec::new_in(heap());
    let ours = rate(text.len(), || {
        out.clear();
        let mut i = Inflate::new_in(limits, heap());
        i.feed(&stream, &mut out).expect("inflate");
        i.finish().expect("ends");
        black_box(&out);
    });
    line("inflate into a vector", ours, theirs);
    let mut flat = Vec::from_elem_in(0u8, text.len(), heap());
    let into = rate(text.len(), || {
        let mut i = InflateInto::new(limits);
        i.feed(&stream, &mut flat).expect("inflate");
        i.finish().expect("ends");
        black_box(&flat);
    });
    line("inflate into a slice", into, theirs);
    assert!(out[..] == text[..] && flat == text, "an inflater read the stream wrongly");
    let careful = rate(text.len(), || {
        let mut i = InflateInto::careful(limits);
        i.feed(&stream, &mut flat).expect("inflate");
        i.finish().expect("ends");
        black_box(&flat);
    });
    line("  its careful twin", careful, theirs);
    let ours_stream = {
        let mut s = Vec::new_in(heap());
        blaze_deflate::deflate(&text, Level::Default, heap(), &mut s).expect("deflate");
        s
    };
    let theirs_own = rate(text.len(), || {
        black_box(miniz_oxide::inflate::decompress_to_vec(&ours_stream).expect("inflate"));
    });
    let into_own = rate(text.len(), || {
        let mut i = InflateInto::new(limits);
        i.feed(&ours_stream, &mut flat).expect("inflate");
        i.finish().expect("ends");
        black_box(&flat);
    });
    line("inflate into a slice (our stream)", into_own, theirs_own);

    println!("{:<34} {:>14}  {:>14}", "", "core::simd", "scalar twin");
    let v = rate(text.len(), || {
        let mut s = (1, 0);
        for run in text.chunks(5_552) {
            s = adler_run(s.0, s.1, run);
            s = (s.0 % 65_521, s.1 % 65_521);
        }
        black_box(s);
    });
    let s = rate(text.len(), || {
        let mut s = (1, 0);
        for run in text.chunks(5_552) {
            s = adler_run_scalar(s.0, s.1, run);
            s = (s.0 % 65_521, s.1 % 65_521);
        }
        black_box(s);
    });
    line("adler-32", v, s);
    // Match lengths as the deflater asks them: the text against its copy, so each
    // compare runs to the cap of 258.
    let starts = (0..=(text.len() - 258)).step_by(97).collect_in(heap());
    let bytes = starts.len().checked_mul(258).ok_or("match byte count overflows usize")?;
    let mut twice = text.clone();
    twice.try_extend_from_slice(&text)?;
    let v = rate(bytes, || {
        let n: usize = starts.iter().map(|&p| match_len(&twice, p, p + text.len(), 2, 258)).sum();
        black_box(n);
    });
    let s = rate(bytes, || {
        let n: usize = starts.iter().map(|&p| match_len_scalar(&twice, p, p + text.len(), 2, 258)).sum();
        black_box(n);
    });
    line("match length (258-byte matches)", v, s);
    Ok(())
}
