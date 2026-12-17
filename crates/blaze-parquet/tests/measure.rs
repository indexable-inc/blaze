//! Sizes and speeds of the profile's tables in each encoding and codec, on real profile files:
//! `BLAZE_PARQUET_MEASURE` names a directory of them (`<n>-<id>.<table>.parquet`, as the
//! profile crate, deleted 2026-11-27, wrote its history). Ignored unless asked for (`--ignored --nocapture`), on a
//! release build: it prints the crate doc's table.

#![feature(allocator_api)]

use std::{alloc::Global, collections::BTreeMap, time::Instant};

use blaze_columns::{
    Batch, Values,
    enc::{EncError, IntPolicy, StrPolicy, encode_strs, ints_size},
};
use blaze_int::Int;
use blaze_own::{Alloc, cap};
use blaze_parquet::{Compression, Encoding, File, Options, ParquetError, write};

const CONFIGS: [(&str, Encoding, Compression); 5] = [
    ("plain, none", Encoding::Plain, Compression::None),
    ("encoded, none", Encoding::Auto, Compression::None),
    ("encoded, lz4_raw", Encoding::Auto, Compression::Lz4),
    ("encoded, zstd 1", Encoding::Auto, Compression::Zstd { level: 1 }),
    ("encoded, zstd 3", Encoding::Auto, Compression::Zstd { level: 3 }),
];

/// The least of `runs` timings of `f`, in seconds.
fn best(runs: usize, mut f: impl FnMut() -> Result<(), ParquetError>) -> Result<f64, ParquetError> {
    let mut fastest = f64::MAX;
    for _ in 0..runs {
        let start = Instant::now();
        f()?;
        fastest = fastest.min(start.elapsed().as_secs_f64());
    }
    Ok(fastest)
}

/// The bytes `values` take in blaze-columns' own encodings (`ints_size` / `encode_strs` at
/// their record policies), for comparison: each value read in place, no page decoded.
fn columns_bytes(values: &Values<Global>) -> Result<usize, EncError> using alloc: Alloc<'_> {
    match values {
        Values::Bool(it) => Ok(it.len().div_ceil(8)),
        Values::I32(it) => integer_bytes(it.iter().map(|v| u64::from(u32::from_ne_bytes(v.to_ne_bytes())))),
        Values::U16(it) => integer_bytes(it.iter().map(|v| u64::from(*v))),
        Values::U32(it) => integer_bytes(it.iter().map(|v| u64::from(*v))),
        Values::I64(it) => integer_bytes(it.iter().map(|v| u64::from_ne_bytes(v.to_ne_bytes()))),
        Values::U64(it) => integer_bytes(it.iter().copied()),
        Values::F64(it) => integer_bytes(it.iter().map(|v| v.to_bits())),
        Values::Text(it) => string_bytes(it.iter().map(str::as_bytes)),
        Values::Dict { keys, values } => string_bytes(
            keys.iter().map(|k| values.get(k.widen_to::<usize>()).as_bytes()),
        ),
    }
}

fn integer_bytes(values: impl Iterator<Item = u64>) -> Result<usize, EncError> using alloc: Alloc<'_> {
    let mut all = cap::Vec::new();
    if let Err(error) = all.try_extend_from_iter(values) {
        all.free();
        return Err(EncError::Alloc(error));
    }
    let size = ints_size(all.as_slice(), IntPolicy::RECORD, alloc);
    all.free();
    size
}

fn string_bytes<'a>(strings: impl Iterator<Item = &'a [u8]>) -> Result<usize, EncError> using alloc: Alloc<'_> {
    let mut strs = cap::Vec::new();
    if let Err(error) = strs.try_extend_from_iter(strings) {
        strs.free();
        return Err(EncError::Alloc(error));
    }
    let mut out = cap::Vec::new();
    let encoded = encode_strs(strs.as_slice(), StrPolicy::RECORD, &mut out);
    let size = out.len();
    out.free();
    strs.free();
    encoded?;
    Ok(size)
}

/// A batch's bytes in blaze-columns' encodings: each column's values, a list's offsets as
/// integers, a nullable column's validity as a bitmap.
fn batch_columns_bytes(batch: &Batch<Global>) -> Result<usize, EncError> using alloc: Alloc<'_> {
    let mut total = 0;
    for column in batch.columns() {
        total += columns_bytes(column.buffer())?;
        if let Some(offsets) = column.list_offsets() {
            total += integer_bytes(offsets.iter().map(|v| u64::from(*v)))?;
        }
        if let Some(valid) = column.validity() {
            total += valid.len().div_ceil(8);
        }
    }
    Ok(total)
}

#[derive(Default, Clone, Copy)]
struct Sums {
    bytes: usize,
    write_s: f64,
    read_s: f64,
}

#[test]
#[ignore = "a measurement: BLAZE_PARQUET_MEASURE names the files, on a release build"]
fn measure_the_profiles_tables() -> Result<(), Box<dyn std::error::Error>> {
    let dir = std::env::var("BLAZE_PARQUET_MEASURE")?;
    let mut paths = Vec::new();
    for entry in std::fs::read_dir(&dir)? {
        let path = entry?.path();
        if path.extension().is_some_and(|e| e == "parquet") {
            paths.push(path);
        }
    }
    paths.sort();
    // table -> (old bytes, files, rows, per config sums)
    let mut tables: BTreeMap<String, (usize, usize, i64, [Sums; CONFIGS.len()], usize)> = BTreeMap::new();
    let mut refused = vec![];
    for path in &paths {
        let name = path.file_name().and_then(|name| name.to_str()).ok_or_else(|| format!("invalid file name {path:?}"))?;
        let table = name.split('.').nth(1).ok_or_else(|| format!("missing table in {name}"))?.to_owned();
        let old = std::fs::read(path)?;
        let file = match File::open(&old, Global) {
            Ok(it) => it,
            Err(error) => {
                refused.push(format!("{name}: {error}"));
                continue;
            }
        };
        let batches = match file.read_all() {
            Ok(it) => it,
            Err(error) => {
                refused.push(format!("{name}: {error}"));
                continue;
            }
        };
        let fields = file.fields();
        let batches: &[Batch<Global>] = &batches;
        let entry = tables.entry(table).or_insert((0, 0, 0, [Sums::default(); CONFIGS.len()], 0));
        entry.0 += old.len();
        entry.1 += 1;
        entry.2 += file.num_rows();
        entry.4 += with alloc = blaze_own::testing::heap().alloc() {
            let mut bytes = 0;
            for batch in batches {
                bytes += batch_columns_bytes(batch)?;
            }
            bytes
        };
        for (at, ((_, encoding, compression), sums)) in CONFIGS.iter().zip(&mut entry.3).enumerate() {
            let options = Options { encoding: *encoding, compression: *compression, ..Options::DEFAULT };
            let mut bytes = vec![];
            let write_s = best(3, || {
                bytes = write(fields, batches, &[], options, Global)?.as_slice().to_vec();
                Ok(())
            })?;
            let read_s = best(3, || {
                let file = File::open(&bytes, Global)?;
                std::hint::black_box(file.read_all()?);
                Ok(())
            })?;
            // `BLAZE_PARQUET_MEASURE_OUT` keeps each config's files, for DuckDB's `parquet_metadata`.
            if let Ok(out) = std::env::var("BLAZE_PARQUET_MEASURE_OUT") {
                let dir = std::path::Path::new(&out).join(format!("{at}"));
                std::fs::create_dir_all(&dir)?;
                std::fs::write(dir.join(name), &bytes)?;
            }
            sums.bytes += bytes.len();
            sums.write_s += write_s;
            sums.read_s += read_s;
        }
    }
    let mb = |bytes: usize| u32::try_from(bytes).map(|n| f64::from(n) / 1e6);
    println!("refused: {}", refused.len());
    for line in &refused {
        println!("  {line}");
    }
    print!("| table | files | rows | before (arrow-rs, zstd) |");
    for (name, ..) in CONFIGS {
        print!(" {name} |");
    }
    println!(" blaze-columns, none |");
    let mut total = (0usize, 0usize, 0i64, [Sums::default(); CONFIGS.len()]);
    let mut columns_total = 0;
    for (table, (old, files, rows, sums, columns)) in &tables {
        print!("| {table} | {files} | {rows} | {:.2} |", mb(*old)?);
        for sum in sums {
            print!(" {:.2} |", mb(sum.bytes)?);
        }
        println!(" {:.2} |", mb(*columns)?);
        columns_total += columns;
        total.0 += old;
        total.1 += files;
        total.2 += rows;
        for (overall, sum) in total.3.iter_mut().zip(sums) {
            overall.bytes += sum.bytes;
            overall.write_s += sum.write_s;
            overall.read_s += sum.read_s;
        }
    }
    print!("| all | {} | {} | {:.2} |", total.1, total.2, mb(total.0)?);
    for sum in &total.3 {
        print!(" {:.2} |", mb(sum.bytes)?);
    }
    println!(" {:.2} |", mb(columns_total)?);
    // Speeds over the data's PLAIN, uncompressed bytes: one measure of work for every codec.
    let data = total.3[0].bytes;
    println!("\nMB/s of the {:.1} MB the tables are as PLAIN, uncompressed:", mb(data)?);
    println!("| codec | bytes (MB) | write (s) | write MB/s | full scan (s) | read MB/s |");
    for ((name, ..), sum) in CONFIGS.iter().zip(&total.3) {
        println!(
            "| {name} | {:.2} | {:.3} | {:.0} | {:.3} | {:.0} |",
            mb(sum.bytes)?,
            sum.write_s,
            mb(data)? / sum.write_s,
            sum.read_s,
            mb(data)? / sum.read_s
        );
    }
    Ok(())
}
