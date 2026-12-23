//! Field order: a table of rows visited at random,
//! the loop reading two fields of each, `key` (declared first) and `weight` (declared last), and
//! never the payload between them.
//!
//! rustc sorts a `Row`'s fields by their size as an alignment (16, 168 and 4 bytes): `key` at 0,
//! `payload` at 16, `weight` at 184, so a visit reads two cache lines of the row. With a field
//! order plan from a profile of this program, blaze lays `weight` out beside `key` (at 16, the
//! payload after it, the row still 192 bytes), so a visit reads one. Everything printed is the
//! same whatever the layout, the row's size included.
//!
//!     fieldorder [ROWS_LOG2 [VISITS]]

use std::process::ExitCode;

/// A row of the table.
struct Row {
    key: [u32; 4],
    payload: [u64; 21],
    weight: u32,
}

/// A stream of numbers that is the same on every machine.
struct Lcg(u64);

impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0 >> 11
    }

    fn next_word(&mut self) -> u32 {
        let [a, b, c, d, ..] = self.next().to_le_bytes();
        u32::from_le_bytes([a, b, c, d])
    }
}

/// `rows` rows, every field written once.
#[inline(never)]
fn fill(rows: usize) -> Vec<Row> {
    let mut lcg = Lcg(0x6669_6c6c);
    let mut table = Vec::with_capacity(rows);
    for _ in 0..rows {
        let key = std::array::from_fn(|_| lcg.next_word());
        let seed = lcg.next();
        let mut payload = [0u64; 21];
        for (at, it) in (0u32..).zip(&mut payload) {
            *it = seed.rotate_left(at);
        }
        table.push(Row { key, payload, weight: lcg.next_word() });
    }
    table
}

/// `visits` rows picked at random, each read for its `key` and `weight`: the hot loop.
#[inline(never)]
fn visit(rows: &[Row], visits: u64) -> Result<u64, Box<dyn std::error::Error>> {
    let mut lcg = Lcg(0x7669_7369_74);
    // `rows.len()` is a power of two.
    let mask = u64::try_from(rows.len().checked_sub(1).ok_or("empty table")?)?;
    let mut sum = 0u64;
    for _ in 0..visits {
        let row = rows.get(usize::try_from(lcg.next() & mask)?).ok_or("row outside table")?;
        let [first, ..] = row.key;
        sum = sum.wrapping_mul(31).wrapping_add(u64::from(first ^ row.weight));
    }
    Ok(sum)
}

/// The payload of the first rows, read once: the cold path.
#[inline(never)]
fn checksum(rows: &[Row]) -> u64 {
    let mut sum = 0u64;
    for row in rows.iter().take(4096) {
        for &it in &row.payload {
            sum = sum.rotate_left(5) ^ it;
        }
    }
    sum
}

fn main() -> Result<ExitCode, Box<dyn std::error::Error>> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let usage = || {
        eprintln!("usage: fieldorder [ROWS_LOG2 (0 to 28) [VISITS]]");
        Ok(ExitCode::FAILURE)
    };
    let rows_log2: u32 = match args.first().map(|it| it.parse::<u32>()) {
        None => 10,
        Some(Ok(it)) if it <= 28 => it,
        Some(Ok(_) | Err(_)) => return usage(),
    };
    let visits: u64 = match args.get(1).map(|it| it.parse::<u64>()) {
        None => 10_000,
        Some(Ok(it)) => it,
        Some(Err(_)) => return usage(),
    };
    if args.len() > 2 {
        return usage();
    }
    let rows = fill(1 << rows_log2);
    let sum = visit(&rows, visits)?;
    println!(
        "{} rows of {} bytes, {visits} visits: sum {sum:016x}, payload {:016x}",
        rows.len(),
        std::mem::size_of::<Row>(),
        checksum(&rows)
    );
    Ok(ExitCode::SUCCESS)
}
