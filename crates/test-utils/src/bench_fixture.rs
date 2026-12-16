//! Large snippets of Rust code for the benchmarks, read from `bench_data/`.

use std::{fs, path::Path};

pub fn glorious_old_parser() -> String {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("bench_data/glorious_old_parser");
    fs::read_to_string(&path).unwrap_or_else(|error| panic!("can't read {}: {error}", path.display()))
}
