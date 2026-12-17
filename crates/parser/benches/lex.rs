//! `LexedStr::new` and `LexedStr::new_hashed` on every UTF-8 `.rs` file of `library/`, against the
//! speed-of-light bounds of the kernel this build has
//! (`docs/plan/design/bottom.md` section 13).
//!
//! The clock is measured, not assumed: a chain of dependent adds runs one add per cycle on
//! every core blaze targets, so its time gives cycles per nanosecond. The lexer's median of 11
//! passes over the corpus, warm, is then cycles per byte. The last line is the verdict: `ok`
//! within 10% of the bound, `bug` past it (and the exit status is 1).

use std::{
    hint::black_box,
    path::{Path, PathBuf},
    time::Instant,
};

use parser::{Edition, LexedStr};

/// Cycles per byte at the bound, by kernel (the speed-of-light doc derives each).
const BOUNDS: [(&str, f64); 5] =
    [("avx512vbmi", 2.0), ("avx2", 2.25), ("neon", 2.25), ("sse2", 2.6), ("scalar", 6.85)];

/// Cycles per byte `LexedStr::new_hashed` adds to the bound on every kernel: hashing each name
/// for the interner (the speed-of-light doc's "Hashing names for the interner").
const HASHED: f64 = 0.45;

/// More than 10% over the bound is a bug.
const SLACK: f64 = 1.10;

/// Adds per run of the clock chain (the `.rept` count in [`chain`]).
#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
const ADDS: u64 = 1000;

/// `ADDS` dependent adds, so `ADDS` cycles.
#[cfg(target_arch = "x86_64")]
#[inline(never)]
fn chain(mut x: u64) -> u64 {
    // SAFETY: every add wraps in the initialized u64 inout register. The sequence falls
    // through, uses no memory or stack, and only clobbers arithmetic flags as asm! permits.
    unsafe {
        std::arch::asm!(".rept 1000", "add {x}, 1", ".endr", x = inout(reg) x, options(nomem, nostack));
    }
    x
}

/// `ADDS` dependent adds, so `ADDS` cycles.
#[cfg(target_arch = "aarch64")]
#[inline(never)]
fn chain(mut x: u64) -> u64 {
    // SAFETY: every add wraps in the initialized u64 inout register. The sequence falls
    // through, uses no memory or stack, and ADD (unlike ADDS) leaves flags unchanged.
    unsafe {
        std::arch::asm!(
            ".rept 1000",
            "add {x}, {x}, #1",
            ".endr",
            x = inout(reg) x,
            options(nomem, nostack, preserves_flags)
        );
    }
    x
}

/// Cycles per nanosecond: the median of 11 timings of 20,000 chains.
#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
fn clock() -> f64 {
    const RUNS: u64 = 20_000;
    let mut x = 0;
    let mut samples: Vec<f64> = (0..11)
        .map(|_| {
            let start = Instant::now();
            for _ in 0..RUNS {
                x = chain(black_box(x));
            }
            (RUNS * ADDS) as f64 / start.elapsed().as_nanos() as f64
        })
        .collect();
    black_box(x);
    samples.sort_by(f64::total_cmp);
    samples[samples.len() / 2]
}

#[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
fn clock() -> f64 {
    eprintln!(
        "the clock chain is written for x86-64 and AArch64 only; this target has no cycle count"
    );
    std::process::exit(1);
}

fn rust_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    let reading = |e| format!("reading {}: {e}", dir.display());
    let mut entries = std::fs::read_dir(dir)
        .map_err(reading)?
        .collect::<Result<Vec<_>, _>>()
        .map_err(reading)?;
    entries.sort_by_cached_key(|entry| entry.file_name());
    for entry in entries {
        let name = entry.file_name();
        if name.as_encoded_bytes().starts_with(b".") || name == "target" {
            continue;
        }
        let path = entry.path();
        // Do not descend through directory symlinks, which can point back to an ancestor.
        let kind = entry.file_type().map_err(|e| format!("inspecting {}: {e}", path.display()))?;
        if kind.is_dir() {
            rust_files(&path, out)?;
        } else if kind.is_file() && name.as_encoded_bytes().ends_with(b".rs") {
            out.push(path);
        }
    }
    Ok(())
}

fn main() -> Result<(), String> {
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../library");
    let mut paths = Vec::new();
    rust_files(&library, &mut paths)?;
    let mut texts = Vec::with_capacity(paths.len());
    for path in paths {
        let data = std::fs::read(&path).map_err(|e| format!("reading {}: {e}", path.display()))?;
        // The corpus includes deliberately invalid UTF-8 fixtures.
        match String::from_utf8(data) {
            Ok(text) => texts.push(text),
            Err(e) => eprintln!("skipping {}: {e}", path.display()),
        }
    }
    if texts.len() <= 1000 {
        return Err(format!("only {} Rust files under {}", texts.len(), library.display()));
    }
    let bytes: usize = texts.iter().map(String::len).sum();

    // The median of 11 warm passes over the corpus, in nanoseconds.
    let median = |lex: fn(Edition, &str) -> usize| {
        let pass = || {
            texts
                .iter()
                .map(|text| black_box(lex(Edition::CURRENT, black_box(text))))
                .sum::<usize>()
        };
        black_box(pass());
        let mut samples: Vec<f64> = (0..11)
            .map(|_| {
                let start = Instant::now();
                black_box(pass());
                start.elapsed().as_nanos() as f64
            })
            .collect();
        samples.sort_by(f64::total_cmp);
        samples[samples.len() / 2]
    };
    let tokens: usize = texts.iter().map(|text| LexedStr::new(Edition::CURRENT, text).len()).sum();
    if bytes == 0 || tokens == 0 {
        return Err(format!("empty lexer corpus under {}", library.display()));
    }
    let plain = median(|edition, text| LexedStr::new(edition, text).len());
    let hashed = median(|edition, text| LexedStr::new_hashed(edition, text).name_hashes().len());

    let kernel = LexedStr::KERNEL;
    let bound = BOUNDS
        .iter()
        .find(|(name, _)| *name == kernel)
        .ok_or_else(|| format!("no bound for kernel {kernel}"))?
        .1;
    let ghz = clock();
    if !ghz.is_finite() || ghz <= 0.0 || plain == 0.0 || hashed == 0.0 {
        return Err("clock resolution too low to measure lexer throughput".into());
    }
    println!("kernel: {kernel}, clock {ghz:.2} GHz");
    println!(
        "{} files, {:.1} MiB, {tokens} tokens ({:.2} B/token)",
        texts.len(),
        bytes as f64 / (1 << 20) as f64,
        bytes as f64 / tokens as f64
    );
    let mut bugs = 0;
    for (what, ns, bound) in [("lex", plain, bound), ("lex hashed", hashed, bound + HASHED)] {
        let per_byte = ns * ghz / bytes as f64;
        println!(
            "{what}: {:.2} ms, {:.2} GB/s, {per_byte:.2} cycles/B; bound {bound:.2} cycles/B ({:.2} GB/s), x{:.3}",
            ns / 1e6,
            bytes as f64 / ns,
            ghz / bound,
            per_byte / bound
        );
        if per_byte > bound * SLACK {
            println!("{what}: {per_byte:.2} cycles/B is past x{SLACK} of the bound, {bound:.2}");
            bugs += 1;
        }
    }
    if bugs == 0 {
        println!("verdict: ok (within x{SLACK} of the {kernel} bounds)");
        Ok(())
    } else {
        println!("verdict: bug ({bugs} past x{SLACK} of the {kernel} bounds)");
        std::process::exit(1);
    }
}
