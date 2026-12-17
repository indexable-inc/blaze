//! Large snippets of Rust code for the benchmarks, embedded from `bench_data/`.

pub fn glorious_old_parser() -> String {
    include_str!("../bench_data/glorious_old_parser").to_owned()
}
