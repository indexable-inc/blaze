// Rung-2 test 15: multi-crate `--extern` linking with cross-crate `#[macro_export]`,
// `pub use` re-exports, isolated `crate::` roots, AND direct Rust calls into REAL UNMODIFIED
// `crates/blaze-mem/src/align.rs` + `crates/blaze-own/src/xxhash.rs`!

use ext_fmt_core::Header;

const LOCAL_TAG: u64 = 99u64;

define_record!(SpansRecord, 3u32);

fn main() {
    let aligned = blaze_align::align_up(17usize, 16usize);
    let h = blaze_xxh::xxh64(b"hello", 0u64);
    let rec = SpansRecord::build(crate::LOCAL_TAG, aligned);
    let hdr: Header = rec.hdr;

    assert!(hdr.magic == 0xBEEFu64);
    assert!(hdr.version == 3u32);
    assert!(hdr.payload_len == 32usize);
    assert!(h == 0x26C7827D889F6DA3u64);

    println!("aligned={} tag={} ver={} magic={}", hdr.payload_len, rec.tag, hdr.version, hdr.magic);
    println!("xxh64_hello={}", h);
}
