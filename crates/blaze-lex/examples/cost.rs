//! What each piece of blaze-lex costs over `library/` (or the directories given): MB/s and ns a
//! line for rustc_lexer, the lexer, the body skipper and UTF-8 validation (against
//! `core::str::from_utf8`), on every path this machine runs, on one thread and on all of them.
//! The files are read once and timed in memory, best of 5.
//!
//! The floor aimed at (rule 67), on one core at about 3.5 GHz:
//! - UTF-8: memory bandwidth on ASCII, about 0.1 cycle a byte (one load and one OR per vector,
//!   one test per 64 bytes): over 20 GB/s.
//! - The skipper: classification once per byte (two table lookups, an `&` and one mask per
//!   vector, about 0.3 cycle a byte) and one scalar step per structural byte (about one byte in
//!   twelve of Rust is `{ } " ' / #`): about 1 cycle a byte, 3 GB/s.
//! - The lexer: a token every 4 to 5 bytes, each a dispatch on its first byte, a run by
//!   `trailing_ones` and its kind and length: about 12 cycles a token, 3 a byte, 1 GB/s.

use core::hint::black_box;
use core::sync::atomic::{AtomicUsize, Ordering};
// The rest is std's, the program's edge: bstd's facade depends on blaze-lex (through
// blaze-report), so an example on bstd would link two copies of this crate. Left: the
// command line, the directory walk and reads, the clock, and a scope of N threads.
use std::path::PathBuf;
use std::time::Instant;

use blaze_int::{Cast, idx};
use blaze_lex::{Cpu, FrontmatterAllowed, skip_body, tokenize, validate};
use rustc_lexer::TokenKind;

fn widest() -> Cpu {
    #[cfg(target_arch = "x86_64")]
    {
        use blaze_blake3::cpu;
        if cpu::has(cpu::Feature::Avx2) {
            // SAFETY: has checks AVX2 and OS support for saving YMM registers. As with
            // the process-wide detector, we rely on a uniform ISA across worker CPUs.
            return unsafe { Cpu::avx2_unchecked() };
        }
    }
    Cpu::BASELINE
}

fn float(n: usize) -> f64 {
    // Both halves are exact in f64. Only the final sum can round.
    let [a, b, c, d, e, f, g, h] = Cast::<usize, u64>::widen(n).to_le_bytes();
    let low = u32::from_le_bytes([a, b, c, d]);
    let high = u32::from_le_bytes([e, f, g, h]);
    f64::from(high) * 4_294_967_296.0 + f64::from(low)
}

/// The `{` of every fn body: the first `{` after each `fn`, before any `;`.
fn fn_bodies(text: &str) -> Vec<usize> {
    let mut bodies = Vec::new();
    let mut at = 0usize;
    let mut after_fn = false;
    for token in rustc_lexer::tokenize(text, rustc_lexer::FrontmatterAllowed::No) {
        let len = idx(token.len);
        if token.kind == TokenKind::Ident && &text[at..at + len] == "fn" {
            after_fn = true;
        } else if token.kind == TokenKind::OpenBrace && after_fn {
            bodies.push(at);
            after_fn = false;
        } else if token.kind == TokenKind::Semi {
            after_fn = false;
        }
        at += len;
    }
    bodies
}

struct File {
    text: String,
    lines: usize,
    bodies: Vec<usize>,
}

/// Runs `work` over every file, best of 5, on `threads` threads taking files from one counter.
/// `work` returns the bytes it covered, which the rate is of.
fn best(files: &[File], threads: usize, work: &(dyn Fn(&File) -> (usize, usize) + Sync)) -> (f64, usize, usize) {
    let mut fastest = f64::MAX;
    let (mut bytes, mut lines) = (0, 0);
    for _ in 0..5 {
        let next = AtomicUsize::new(0);
        let covered = AtomicUsize::new(0);
        let covered_lines = AtomicUsize::new(0);
        let start = Instant::now();
        std::thread::scope(|scope| {
            for _ in 0..threads {
                scope.spawn(|| {
                    let (mut mine, mut mine_lines) = (0, 0);
                    while let Some(file) = files.get(next.fetch_add(1, Ordering::Relaxed)) {
                        let (b, l) = work(file);
                        mine += b;
                        mine_lines += l;
                    }
                    covered.fetch_add(mine, Ordering::Relaxed);
                    covered_lines.fetch_add(mine_lines, Ordering::Relaxed);
                });
            }
        });
        fastest = fastest.min(start.elapsed().as_secs_f64());
        bytes = covered.load(Ordering::Relaxed);
        lines = covered_lines.load(Ordering::Relaxed);
    }
    (fastest, bytes, lines)
}

fn main() -> Result<(), String> {
    let mut stack: Vec<PathBuf> = std::env::args_os().skip(1).map(PathBuf::from).collect();
    if stack.is_empty() {
        stack.push(PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../library"));
    }
    let mut paths = Vec::new();
    while let Some(dir) = stack.pop() {
        let entries = std::fs::read_dir(&dir).map_err(|err| format!("{}: {err}", dir.display()))?;
        for entry in entries {
            let entry = entry.map_err(|err| format!("{}: {err}", dir.display()))?;
            let path = entry.path();
            // Follow only real directories so a link back to an ancestor cannot loop.
            let kind = entry.file_type().map_err(|err| format!("{}: {err}", path.display()))?;
            if kind.is_dir() {
                stack.push(path);
            } else if kind.is_file() && path.extension().is_some_and(|it| it == "rs") {
                paths.push(path);
            }
        }
    }
    paths.sort();
    let mut files = Vec::new();
    for path in paths {
        let text = match std::fs::read_to_string(&path) {
            Ok(text) => text,
            Err(err) => {
                eprintln!("skipping {}: {err}", path.display());
                continue;
            }
        };
        if u32::try_from(text.len()).is_err() {
            return Err(format!("{} exceeds the lexer's u32 byte range", path.display()));
        }
        files.push(File { lines: text.lines().count(), bodies: fn_bodies(&text), text });
    }
    let bytes: usize = files.iter().map(|it| it.text.len()).sum();
    let lines: usize = files.iter().map(|it| it.lines).sum();
    println!("{} files, {} lines, {:.1} MB", files.len(), lines, float(bytes) / 1e6);

    let cpus: Vec<Cpu> = widest().and_narrower().collect();
    let most = std::thread::available_parallelism().map_or(1, usize::from);
    let whole = |f: &File| (f.text.len(), f.lines);
    let mut rows: Vec<(String, Box<dyn Fn(&File) -> (usize, usize) + Sync>)> = Vec::new();
    rows.push((
        "rustc_lexer::tokenize".into(),
        Box::new(move |f: &File| {
            black_box(rustc_lexer::tokenize(&f.text, rustc_lexer::FrontmatterAllowed::Yes).count());
            whole(f)
        }),
    ));
    for &cpu in &cpus {
        rows.push((
            format!("blaze_lex::tokenize, {}", cpu.name()),
            Box::new(move |f: &File| {
                black_box(tokenize(&f.text, FrontmatterAllowed::Yes, cpu).count());
                whole(f)
            }),
        ));
    }
    rows.push((
        "tokenize and count braces, every fn body (rustc_lexer)".into(),
        Box::new(move |f: &File| {
            let mut covered = 0;
            for &body in &f.bodies {
                let mut depth = 0usize;
                let mut at = 0usize;
                for token in rustc_lexer::tokenize(&f.text[body..], rustc_lexer::FrontmatterAllowed::No) {
                    at += idx(token.len);
                    if token.kind == TokenKind::OpenBrace {
                        depth += 1;
                    } else if token.kind == TokenKind::CloseBrace {
                        // Each body begins at a verified opening brace.
                        depth -= 1;
                        if depth == 0 {
                            break;
                        }
                    }
                }
                covered += at;
            }
            (covered, 0)
        }),
    ));
    for &cpu in &cpus {
        rows.push((
            format!("blaze_lex::skip_body, every fn body, {}", cpu.name()),
            Box::new(move |f: &File| {
                let mut covered = 0;
                for &body in &f.bodies {
                    covered += skip_body(cpu, &f.text[body..]).map_or(0, |end| end + 1);
                }
                (covered, 0)
            }),
        ));
    }
    rows.push((
        "core::str::from_utf8".into(),
        Box::new(move |f: &File| {
            black_box(core::str::from_utf8(black_box(f.text.as_bytes())).is_ok());
            whole(f)
        }),
    ));
    for &cpu in &cpus {
        rows.push((
            format!("blaze_lex::validate, {}", cpu.name()),
            Box::new(move |f: &File| {
                black_box(validate(cpu, black_box(f.text.as_bytes())).is_ok());
                whole(f)
            }),
        ));
    }

    for (name, work) in &rows {
        for threads in [1, most] {
            let (seconds, covered, covered_lines) = best(&files, threads, work.as_ref());
            if seconds == 0.0 {
                return Err(format!("{name}: elapsed time below clock resolution"));
            }
            let per_line = if covered_lines == 0 {
                String::from("-")
            } else {
                format!("{:.1}", seconds * 1e9 / float(covered_lines))
            };
            println!(
                "{name:<58} {threads:>3} threads: {:>9.1} MB/s, {per_line:>6} ns a line ({:.1} MB in {:.2} ms)",
                float(covered) / 1e6 / seconds,
                float(covered) / 1e6,
                seconds * 1e3
            );
            if most == 1 {
                break;
            }
        }
    }
    Ok(())
}
