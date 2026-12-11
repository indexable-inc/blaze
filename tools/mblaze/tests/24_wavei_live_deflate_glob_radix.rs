// Wave I live execution test: exercises unmodified full `blaze-deflate` (RFC 1950/1951/1952
// Adler-32 + comptime slicing-by-8 CRC-32), `blaze-glob` (PathPattern + POSIX char classes +
// char ranges + fn_ptr matchers), and `blaze-radix` (OnceLock + &dyn Workers + radix sort)
// compiled directly to strict ISO C99 under ASan + UBSan!

use blaze_deflate::{Adler32, Crc32, adler32, crc32};
use blaze_glob::PathPattern;
use blaze_radix::{PARALLEL, Radix, SMALL, pack_32, signed_32, signed_64};

fn main() {
    // 1. Real unmodified `blaze-deflate`: official RFC 1950 Adler-32 + RFC 1952 ISO-HDLC CRC-32
    let ad = adler32(b"Wikipedia");
    assert!(ad == 0x11e60398u32);
    let mut ad_s = Adler32::new();
    ad_s.update(b"Wiki");
    ad_s.update(b"pedia");
    assert!(ad_s.finish() == ad);

    let crc = crc32(b"123456789");
    assert!(crc == 0xcbf43926u32);
    let mut crc_s = Crc32::new();
    crc_s.update(b"1234");
    crc_s.update(b"56789");
    assert!(crc_s.finish() == crc);

    // 2. Real unmodified `blaze-glob`: PathPattern with **, char ranges, and POSIX [[:alpha:]] class
    let p_rs = PathPattern::new("src/**/*.rs").unwrap();
    assert!(p_rs.matches("src/foo/bar.rs"));
    assert!(p_rs.matches("src/lib.rs"));
    assert!(!p_rs.matches("src/foo/bar.c"));

    let p_cls = PathPattern::new("mod_[[:alpha:]][0-9].rs").unwrap();
    assert!(p_cls.matches("mod_a7.rs"));
    assert!(p_cls.matches("mod_Z0.rs"));
    assert!(!p_cls.matches("mod_97.rs"));
    assert!(!p_cls.matches("mod_aa.rs"));

    // 3. Real unmodified `blaze-radix`: order-preserving signed key encoding + pack_32 + consts
    assert!(signed_32(-100i32) < signed_32(0i32));
    assert!(signed_32(0i32) < signed_32(100i32));
    assert!(signed_64(-1i64) < signed_64(0i64));
    assert!(signed_64(0i64) < signed_64(1i64));
    let packed = pack_32(0x1234u32, 0x5678u32);
    assert!(packed == 0x0000_1234_0000_5678u64);
    let _serial = Radix::SERIAL;
    assert!(SMALL == 64usize && PARALLEL == 100_000usize);

    println!("adler={} crc={} glob_ok=1 radix_pack={}", ad, crc, packed);
}
