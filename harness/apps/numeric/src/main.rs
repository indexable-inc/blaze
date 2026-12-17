//! Numeric work spread over rayon's pool: every result is the same whatever the order the
//! threads ran in, so the output is compared byte for byte.

use rayon::prelude::*;

/// Iterations until the point leaves the set, up to `limit`.
fn escape(cx: f64, cy: f64, limit: u32) -> u32 {
    let (mut x, mut y) = (0.0f64, 0.0f64);
    for i in 0..limit {
        let (xx, yy) = (x * x, y * y);
        if xx + yy > 4.0 {
            return i;
        }
        y = 2.0 * x * y + cy;
        x = xx - yy + cx;
    }
    limit
}

fn mandelbrot(size: u32, limit: u32) -> u64 {
    (0..size).into_par_iter().map(|py| {
        let cy = f64::from(py) / f64::from(size) * 2.0 - 1.0;
        (0..size).map(|px| {
            let cx = f64::from(px) / f64::from(size) * 3.5 - 2.5;
            u64::from(escape(cx, cy, limit))
        }).sum::<u64>()
    }).sum()
}

/// A stream of numbers that is the same on every machine.
struct Lcg(u64);

impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0 >> 11
    }

    fn unit(&mut self) -> f64 {
        let [a, b, c, d, e, f, g, h] = self.next().to_le_bytes();
        let [lo, hi] = [[a, b, c, d], [e, f, g, h]].map(u32::from_le_bytes).map(f64::from);
        (hi * 4_294_967_296.0 + lo) / 9_007_199_254_740_992.0
    }
}

fn matrix(n: usize, seed: u64) -> Vec<f64> {
    let mut lcg = Lcg(seed);
    (0..n * n).map(|_| lcg.unit() - 0.5).collect()
}

fn multiply(a: &[f64], b: &[f64], n: usize) -> Vec<f64> {
    let mut out = vec![0.0; n * n];
    out.par_chunks_mut(n).zip(a.par_chunks(n)).for_each(|(row, left)| {
        for (&aik, right) in left.iter().zip(b.chunks(n)) {
            for (cell, &bkj) in row.iter_mut().zip(right) {
                *cell += aik * bkj;
            }
        }
    });
    out
}

fn sieve(limit: usize) -> usize {
    let root = limit.isqrt() + 1;
    let small: Vec<usize> = (2..=root).filter(|n| (2..*n).take_while(|d| d * d <= *n).all(|d| n % d != 0)).collect();
    let block = 1 << 16;
    (0..limit.div_ceil(block))
        .into_par_iter()
        .map(|at| {
            let (low, high) = (at * block, ((at + 1) * block).min(limit));
            let mut composite = vec![false; high - low];
            for &p in &small {
                let first = (low.div_ceil(p) * p).max(p * p);
                for flag in composite.iter_mut().skip(first - low).step_by(p) {
                    *flag = true;
                }
            }
            composite.iter().enumerate().filter(|(i, c)| !**c && low + i >= 2).count()
        })
        .sum()
}

fn fnv(bytes: impl Iterator<Item = u8>) -> u64 {
    bytes.fold(0xcbf29ce484222325, |hash, byte| (hash ^ u64::from(byte)).wrapping_mul(0x100000001b3))
}

fn sorted_hash(count: usize) -> u64 {
    let mut lcg = Lcg(7);
    let mut values: Vec<u64> = (0..count).map(|_| lcg.next()).collect();
    values.par_sort_unstable();
    fnv(values.iter().step_by(97).flat_map(|it| it.to_le_bytes()))
}

fn nbody(steps: usize) -> f64 {
    let mut lcg = Lcg(11);
    let mut bodies: Vec<([f64; 3], [f64; 3])> =
        (0..400).map(|_| ([lcg.unit(), lcg.unit(), lcg.unit()], [0.0; 3])).collect();
    for _ in 0..steps {
        let places: Vec<[f64; 3]> = bodies.iter().map(|it| it.0).collect();
        bodies.par_iter_mut().for_each(|(place, speed)| {
            let mut pull = [0.0; 3];
            let [x, y, z] = *place;
            for &[ox, oy, oz] in &places {
                let (dx, dy, dz) = (ox - x, oy - y, oz - z);
                let r2 = dx * dx + dy * dy + dz * dz + 1e-3;
                let scale = 1.0 / (r2 * r2.sqrt());
                for (force, delta) in pull.iter_mut().zip([dx, dy, dz]) {
                    *force += delta * scale;
                }
            }
            for ((pos, vel), force) in place.iter_mut().zip(speed).zip(pull) {
                *vel += force * 1e-5;
                *pos += *vel * 1e-2;
            }
        });
    }
    bodies.iter().map(|([x, y, z], _)| x + y + z).sum()
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let scale: usize = std::env::args().nth(1).and_then(|it| it.parse().ok()).unwrap_or(1);
    if let Some(threads) = std::env::args().nth(2).and_then(|it| it.parse().ok()) {
        rayon::ThreadPoolBuilder::new().num_threads(threads).build_global()?;
    }
    println!("mandelbrot {}", mandelbrot(u32::try_from(300 * scale)?, 200));
    let n = 120 * scale;
    let product = multiply(&matrix(n, 1), &matrix(n, 2), n);
    println!("matrix {:x}", fnv(product.iter().flat_map(|it| it.to_bits().to_le_bytes())));
    println!("trace {:.9}", product.iter().step_by(n + 1).sum::<f64>());
    println!("primes {}", sieve(2_000_000 * scale));
    println!("sorted {:x}", sorted_hash(300_000 * scale));
    println!("nbody {:.12}", nbody(10 * scale));
    let (evens, odds): (Vec<u64>, Vec<u64>) = (0..100_000u64).into_par_iter().partition(|n| n % 2 == 0);
    println!("partition {} {}", evens.len(), odds.iter().sum::<u64>());
    let words = ["alpha", "beta", "gamma", "delta"];
    let joined = (0..250).into_par_iter().flat_map_iter(|_| words).collect::<Vec<_>>().join("");
    println!("joined {:x}", fnv(joined.bytes()));
    let caught = std::panic::catch_unwind(|| (0..100).into_par_iter().for_each(|i| assert!(i != 57, "fifty-seven")));
    println!("panic crossed the pool: {}", caught.is_err());
    Ok(())
}
