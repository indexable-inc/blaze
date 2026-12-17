//! What a digest costs on this machine: ns a call and MB/s at 16 B to 16 MiB for this crate's
//! BLAKE3, a scalar reference written here (for comparison only), the official `blake3` crate (a
//! dev-dependency, for comparison only, never in the normal graph). Then compare batches
//! of short inputs against hashing one at a time. Run it with
//! `bash /Volumes/Projects/blaze-int-1112-notes/examplerun.sh blaze-blake3 cost`.
//!
//! Each number is the best of seven timed runs of about 20 ms each, hot in cache: the cost of the
//! compute, not of memory.

use core::hint::black_box;
// The clock: the example cannot run on bstd (bstd's facade depends on this crate: two copies).
use std::time::Instant;

const SIZES: &[usize] = &[16, 64, 256, 1024, 2048, 3072, 4096, 8192, 65536, 16 << 20];

/// Seconds a call of `f`, best of seven runs of about 20 ms.
fn seconds_a_call(mut f: impl FnMut()) -> f64 {
    let mut calls = 1u64;
    loop {
        let start = Instant::now();
        for _ in 0..calls {
            f();
        }
        if start.elapsed().as_secs_f64() > 0.005 {
            break;
        }
        calls = calls.checked_mul(2).expect("clock failed to advance during calibration");
    }
    calls = calls.checked_mul(4).expect("calibrated iteration count overflow");
    let mut best = f64::MAX;
    for _ in 0..7 {
        let start = Instant::now();
        for _ in 0..calls {
            f();
        }
        best = best.min(start.elapsed().as_secs_f64() / calls as f64);
    }
    assert!(best > 0.0, "measurement below clock resolution");
    best
}

fn input(len: usize, seed: u32) -> Vec<u8> {
    (0u32..)
        .take(len)
        .map(|at| at.wrapping_add(seed).wrapping_mul(2_654_435_761).to_be_bytes()[0])
        .collect()
}

fn cell(len: usize, seconds: f64) -> String {
    format!("{:>9.1} ns {:>7.0} MB/s", seconds * 1e9, len as f64 / seconds / 1e6)
}

fn main() {
    reference::check();

    println!("# one input a call (ns a call, MB/s)");
    println!(
        "{:>9} | {:>24} | {:>24} | {:>24}",
        "bytes", "blaze_blake3::hash", "scalar reference", "official blake3 crate"
    );
    for &len in SIZES {
        let data = input(len, 7);
        let ours = seconds_a_call(|| {
            black_box(blaze_blake3::hash(black_box(&data)));
        });
        let reference = seconds_a_call(|| {
            black_box(reference::hash(black_box(&data)));
        });
        let official = seconds_a_call(|| {
            black_box(blake3::hash(black_box(&data)));
        });
        println!(
            "{len:>9} | {} | {} | {}",
            cell(len, ours),
            cell(len, reference),
            cell(len, official),
        );
    }

    println!();
    println!("# many inputs (a tape of short inputs; M inputs a second, MB/s)");
    println!(
        "{:>14} | {:>22} | {:>22}",
        "input bytes", "one at a time", "hash_many"
    );
    for (name, lens) in tapes() {
        let total: usize = lens.iter().sum();
        let datas: Vec<Vec<u8>> =
            (0u32..).zip(&lens).map(|(at, &len)| input(len, at)).collect();
        let inputs: Vec<&[u8]> = datas.iter().map(Vec::as_slice).collect();
        let mut out = vec![[0u8; 32]; inputs.len()];
        let rate = |seconds: f64| {
            format!(
                "{:>7.2} M/s {:>7.0} MB/s",
                inputs.len() as f64 / seconds / 1e6,
                total as f64 / seconds / 1e6
            )
        };
        let single = seconds_a_call(|| {
            for (input, slot) in inputs.iter().zip(out.iter_mut()) {
                *slot = blaze_blake3::hash(black_box(input));
            }
            black_box(&out);
        });
        let many = seconds_a_call(|| {
            blaze_blake3::hash_many(black_box(&inputs), &mut out);
            black_box(&out);
        });
        let one_at_a_time: Vec<[u8; 32]> = inputs.iter().map(|input| blaze_blake3::hash(input)).collect();
        blaze_blake3::hash_many(&inputs, &mut out);
        assert!(out == one_at_a_time, "hash_many differs from hash one at a time on {name}");
        println!("{name:>14} | {} | {}", rate(single), rate(many));
    }

    engines::tables();
}

/// The strategies at the crate's one seam ([`blaze_blake3::Engine`]), measured one against
/// another and against the official crate, so the default per CPU is a measured choice:
///
/// - by degree: MB/s of one input a call at 1, 2, 4, 8 and 16 lanes (the scalar lone-block
///   form), and at the default degree with the row lone-block form, beside the official crate
///   and the default engine (`hash`);
/// - one block: ns of a chain of dependent compressions, scalar against rows (the latency a
///   lone block pays), and of the lanes kernel a block a lane at each width;
/// - streaming: MB/s of a hasher fed small pieces, ours against the official crate's;
/// - many: M inputs a second of `many_checked_on` at each degree.
mod engines {
    use core::hint::black_box;

    use blaze_blake3::{Degree, Engine, EngineOpts, Hasher, Isa, Mode, Pair, Single};

    use super::{input, seconds_a_call, tapes};

    fn isas() -> Vec<Isa> {
        let mut isas = vec![Isa::BASELINE];
        let detected = Isa::detected();
        if detected != Isa::BASELINE {
            isas.push(detected);
        }
        #[cfg(target_arch = "x86_64")]
        if detected.name() == "avx512f" && blaze_blake3::cpu::has(blaze_blake3::cpu::Feature::Avx2) {
            // SAFETY: the AVX2 check covers its prerequisites and OS XMM/YMM support.
            // As for Isa::detected(), this process requires a common ISA across its CPUs.
            isas.push(unsafe { Isa::avx2_unchecked() });
        }
        isas
    }

    fn mbs(len: usize, seconds: f64) -> String {
        format!("{:>8.0}", len as f64 / seconds / 1e6)
    }

    pub(super) fn tables() {
        let sizes = [64, 1024, 2048, 3072, 4096, 8192, 65536, 16 << 20];
        for isa in isas() {
            let default = isa.default_degree();
            println!();
            println!(
                "# by degree on {} (MB/s, one input a call; default x{} scalar; rows = the row lone-block form at the default degree; pair = the default degree with batches two wide interleaved in general registers)",
                isa.name(),
                default.lanes()
            );
            println!(
                "{:>9} | {:>8} | {:>8} | {:>8} | {:>8} | {:>8} | {:>8} | {:>8} | {:>8} | {:>8} | {:>8}",
                "bytes", "official", "hash", "x1", "x2", "x4", "x8", "x16", "rows", "pair", "best/off"
            );
            for len in sizes {
                let data = input(len, 11);
                let official = seconds_a_call(|| {
                    black_box(blake3::hash(black_box(&data)));
                });
                let ours = seconds_a_call(|| {
                    black_box(blaze_blake3::hash(black_box(&data)));
                });
                let by_degree: Vec<f64> = Degree::ALL
                    .iter()
                    .map(|&degree| {
                        let engine = Engine::new(EngineOpts { single: Single::Scalar, degree, pair: Pair::Lanes, isa });
                        seconds_a_call(|| {
                            black_box(blaze_blake3::digest_on(engine, Mode::Hash, black_box(&data)));
                        })
                    })
                    .collect();
                let rows_engine =
                    Engine::new(EngineOpts { single: Single::Rows, degree: default, pair: Pair::Lanes, isa });
                let rows = seconds_a_call(|| {
                    black_box(blaze_blake3::digest_on(rows_engine, Mode::Hash, black_box(&data)));
                });
                let pair_engine =
                    Engine::new(EngineOpts { single: Single::Scalar, degree: default, pair: Pair::Interleaved, isa });
                let pair = seconds_a_call(|| {
                    black_box(blaze_blake3::digest_on(pair_engine, Mode::Hash, black_box(&data)));
                });
                let best = by_degree.iter().copied().chain([rows, pair, ours]).fold(f64::MAX, f64::min);
                println!(
                    "{len:>9} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {:>8.2}",
                    mbs(len, official),
                    mbs(len, ours),
                    mbs(len, by_degree[0]),
                    mbs(len, by_degree[1]),
                    mbs(len, by_degree[2]),
                    mbs(len, by_degree[3]),
                    mbs(len, by_degree[4]),
                    mbs(len, rows),
                    mbs(len, pair),
                    official / best,
                );
            }

            println!();
            println!("# one block on {} (ns a compression, a chain of dependent ones)", isa.name());
            let scalar = Engine::new(EngineOpts { single: Single::Scalar, degree: Degree::One, pair: Pair::Lanes, isa });
            let rows = Engine::new(EngineOpts { single: Single::Rows, degree: Degree::One, pair: Pair::Lanes, isa });
            let mut block = [0; 16];
            for (at, word) in (0u32..).zip(&mut block) {
                *word = at.wrapping_mul(0x9E37_79B9);
            }
            for (label, engine) in [("scalar", scalar), ("rows", rows)] {
                let mut cv = blaze_blake3::IV;
                let chain = 64;
                let seconds = seconds_a_call(|| {
                    for _ in 0..chain {
                        let out = blaze_blake3::compress_by(engine, &cv, black_box(&block), 0, 64, 0);
                        cv = [out[0], out[1], out[2], out[3], out[4], out[5], out[6], out[7]];
                    }
                    black_box(&cv);
                });
                println!("{label:>9} | {:>8.1} ns", seconds * 1e9 / f64::from(chain));
            }

            println!();
            println!("# streaming on {} (MB/s, 64 KiB fed in pieces of each size)", isa.name());
            println!("{:>9} | {:>8} | {:>8} | {:>8}", "piece", "official", "ours", "ours/off");
            let data = input(64 * 1024, 5);
            for piece in [1, 8, 13, 32, 64, 100, 1024, 4096] {
                let official = seconds_a_call(|| {
                    let mut hasher = blake3::Hasher::new();
                    for part in data.chunks(piece) {
                        hasher.update(black_box(part));
                    }
                    black_box(hasher.finalize());
                });
                let engine = Engine::new(EngineOpts { single: Single::Scalar, degree: default, pair: Pair::Lanes, isa });
                let ours = seconds_a_call(|| {
                    let mut hasher = Hasher::on(engine, Mode::Hash);
                    for part in data.chunks(piece) {
                        hasher.update(black_box(part));
                    }
                    black_box(hasher.finalize());
                });
                println!(
                    "{piece:>9} | {} | {} | {:>8.2}",
                    mbs(data.len(), official),
                    mbs(data.len(), ours),
                    official / ours
                );
            }

            println!();
            println!("# many at a time on {} (M inputs a second, by degree)", isa.name());
            println!(
                "{:>14} | {:>8} | {:>8} | {:>8} | {:>8} | {:>8}",
                "input bytes", "x1", "x2", "x4", "x8", "x16"
            );
            for (name, lens) in tapes() {
                let datas: Vec<Vec<u8>> =
                    (0u32..).zip(&lens).map(|(at, &len)| input(len, at)).collect();
                let inputs: Vec<&[u8]> = datas.iter().map(Vec::as_slice).collect();
                let mut out = vec![[0u8; 32]; inputs.len()];
                let rates: Vec<String> = Degree::ALL
                    .iter()
                    .map(|&degree| {
                        let engine = Engine::new(EngineOpts { single: Single::Scalar, degree, pair: Pair::Lanes, isa });
                        let seconds = seconds_a_call(|| {
                            blaze_blake3::many_checked_on(engine, Mode::Hash, black_box(&inputs), &mut out)
                                .expect("a slot for each input");
                            black_box(&out);
                        });
                        format!("{:>8.2}", inputs.len() as f64 / seconds / 1e6)
                    })
                    .collect();
                println!("{name:>14} | {}", rates.join(" | "));
            }
        }
        lanes_kernel();
    }

    /// The lanes kernel alone, a chain of dependent compressions at each width: ns a block a
    /// lane, the floor the wide tree is held to (rule 67).
    fn lanes_kernel() {
        println!();
        println!("# the lanes kernel at the baseline (ns a block a lane, a chain of dependent ones)");
        fn at<const L: usize>() -> f64 {
            let mut rows = [[0; 16]; L];
            for (word, slot) in (0u32..).zip(rows.iter_mut().flatten()) {
                *slot = word;
            }
            let message = blaze_blake3::lanes::columns(&rows);
            let mut cv = blaze_blake3::broadcast::<L>(&blaze_blake3::IV);
            let chain = 64;
            let seconds = seconds_a_call(|| {
                for _ in 0..chain {
                    cv = blaze_blake3::lanes::compress(&cv, black_box(&message), [0; L], [0; L], [64; L], 0);
                }
                black_box(&cv);
            });
            seconds * 1e9 / f64::from(chain) / L as f64
        }
        println!(
            "{:>8} | {:>8} | {:>8} | {:>8}\n{:>8.1} | {:>8.1} | {:>8.1} | {:>8.1}",
            "x2",
            "x4",
            "x8",
            "x16",
            at::<2>(),
            at::<4>(),
            at::<8>(),
            at::<16>()
        );
    }
}

/// Tapes of 65,536 inputs: equal lengths, then lengths spread from 1 to 1,024 bytes, log-uniform
/// (most items of a source file are short, a few run to a chunk).
fn tapes() -> Vec<(String, Vec<usize>)> {
    let count = 1 << 16;
    let mut tapes: Vec<(String, Vec<usize>)> =
        [16, 64, 256, 1024].iter().map(|&len| (format!("{len}"), vec![len; count])).collect();
    let mut state = 0x9E37_79B9_7F4A_7C15u64;
    let spread = (0..count)
        .map(|_| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            // 2^(10 u), u in [0, 1): 1 to 1,024 bytes, log-uniform.
            let u = (state >> 11) as f64 / (1u64 << 53) as f64;
            (2f64.powf(10.0 * u)) as usize
        })
        .collect();
    tapes.push(("1..1024 log".to_owned(), spread));
    tapes
}

/// BLAKE3 as its paper writes it: one block at a time, the tree built by recursion. For
/// comparison only; the crate is held to the official vectors by its tests.
mod reference {
    use blaze_int::Int;

    const IV: [u32; 8] = [
        0x6A09_E667, 0xBB67_AE85, 0x3C6E_F372, 0xA54F_F53A, 0x510E_527F, 0x9B05_688C, 0x1F83_D9AB,
        0x5BE0_CD19,
    ];
    const SCHEDULE: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];
    const CHUNK_START: u32 = 1;
    const CHUNK_END: u32 = 2;
    const PARENT: u32 = 4;
    const ROOT: u32 = 8;

    fn g(s: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize, x: u32, y: u32) {
        s[a] = s[a].wrapping_add(s[b]).wrapping_add(x);
        s[d] = (s[d] ^ s[a]).rotate_right(16);
        s[c] = s[c].wrapping_add(s[d]);
        s[b] = (s[b] ^ s[c]).rotate_right(12);
        s[a] = s[a].wrapping_add(s[b]).wrapping_add(y);
        s[d] = (s[d] ^ s[a]).rotate_right(8);
        s[c] = s[c].wrapping_add(s[d]);
        s[b] = (s[b] ^ s[c]).rotate_right(7);
    }

    fn compress(cv: &[u32; 8], block: &[u32; 16], counter: u64, len: u32, flags: u32) -> [u32; 16] {
        let mut s = [
            cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7], IV[0], IV[1], IV[2], IV[3],
            counter.truncate_to::<u32>(), (counter >> 32).truncate_to::<u32>(), len, flags,
        ];
        let mut m = *block;
        for _ in 0..7 {
            g(&mut s, 0, 4, 8, 12, m[0], m[1]);
            g(&mut s, 1, 5, 9, 13, m[2], m[3]);
            g(&mut s, 2, 6, 10, 14, m[4], m[5]);
            g(&mut s, 3, 7, 11, 15, m[6], m[7]);
            g(&mut s, 0, 5, 10, 15, m[8], m[9]);
            g(&mut s, 1, 6, 11, 12, m[10], m[11]);
            g(&mut s, 2, 7, 8, 13, m[12], m[13]);
            g(&mut s, 3, 4, 9, 14, m[14], m[15]);
            let previous = m;
            for word in 0..16 {
                m[word] = previous[SCHEDULE[word]];
            }
        }
        for w in 0..8 {
            s[w] ^= s[w + 8];
            s[w + 8] ^= cv[w];
        }
        s
    }

    fn words(block: &[u8]) -> [u32; 16] {
        let mut padded = [0u8; 64];
        padded[..block.len()].copy_from_slice(block);
        let mut words = [0; 16];
        for (word, bytes) in words.iter_mut().zip(padded.as_chunks::<4>().0) {
            *word = u32::from_le_bytes(*bytes);
        }
        words
    }

    /// A node not yet compressed: chaining value in, block, counter, length, flags.
    type Node = ([u32; 8], [u32; 16], u64, u32, u32);

    fn cv(node: &Node) -> [u32; 8] {
        let out = compress(&node.0, &node.1, node.2, node.3, node.4);
        [out[0], out[1], out[2], out[3], out[4], out[5], out[6], out[7]]
    }

    fn node(input: &[u8], counter: u64) -> Node {
        if input.len() <= 1024 {
            let mut cv = IV;
            let blocks = input.len().max(1).div_ceil(64);
            for b in 0..blocks - 1 {
                let flags = if b == 0 { CHUNK_START } else { 0 };
                let out = compress(&cv, &words(&input[64 * b..64 * b + 64]), counter, 64, flags);
                cv = [out[0], out[1], out[2], out[3], out[4], out[5], out[6], out[7]];
            }
            let last = &input[64 * (blocks - 1)..];
            let start = if blocks == 1 { CHUNK_START } else { 0 };
            return (cv, words(last), counter, u32::try_from(last.len()).expect("at most 64 bytes"), start | CHUNK_END);
        }
        let chunks = input.len().div_ceil(1024);
        let left_chunks = 1usize << (usize::BITS - 1 - (chunks - 1).leading_zeros());
        let left = cv(&node(&input[..left_chunks * 1024], counter));
        let right = cv(&node(&input[left_chunks * 1024..], counter + left_chunks as u64));
        let block = [
            left[0], left[1], left[2], left[3], left[4], left[5], left[6], left[7],
            right[0], right[1], right[2], right[3], right[4], right[5], right[6], right[7],
        ];
        (IV, block, 0, 64, PARENT)
    }

    pub(crate) fn hash(input: &[u8]) -> [u8; 32] {
        let root = node(input, 0);
        let out = compress(&root.0, &root.1, 0, root.3, root.4 | ROOT);
        let mut digest = [0; 32];
        for (bytes, word) in digest.as_chunks_mut::<4>().0.iter_mut().zip(out) {
            *bytes = word.to_le_bytes();
        }
        digest
    }

    pub(crate) fn check() {
        for len in [0, 1, 63, 64, 65, 1023, 1024, 1025, 2048, 2049, 5000, 17 * 1024 + 3] {
            let data = super::input(len, 3);
            assert_eq!(hash(&data), blaze_blake3::hash(&data), "the reference at {len} B");
        }
    }
}
