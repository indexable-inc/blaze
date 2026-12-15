// Wave H live execution test: exercises unmodified full `blaze-own`,
// `blaze-hex`, `blaze-base64`, `blaze-zstd`, `blaze-leb128`, and
// `blaze-blake3` compiled directly to strict ISO C99 under ASan + UBSan!

use blaze_base64::{STANDARD, URL_SAFE_NO_PAD};
use blaze_blake3::hash as blake3_hash;
use blaze_hex::{encode_into, encode_u32, nibble};
use blaze_leb128::{decode_i64, decode_u64, put_i64, put_u64};
use blaze_own::{Alloc, Erased, Inline};
use blaze_own::cap::{Box, String, Vec};
use blaze_own::os_str::HostPath;
use blaze_own::pow2_table::Pow2Array;
use blaze_own::xxhash::xxh64;
use blaze_zstd::frame_content_size;

fn message() -> Vec<u8> using alloc: Alloc<'_> {
    let mut bytes = Vec::<u8>::with_capacity(4);
    bytes.push(7);
    bytes.extend_from_slice(&[8u8, 9u8]);
    bytes
}

fn containers() -> u64 using alloc: Alloc<'_> {
    let bytes = message();
    let mut copy = bytes.clone_in();
    bytes.free();
    let last = copy.pop().unwrap();
    assert_eq!(copy.len(), 2usize);
    copy.free();
    let mut text = String::with_capacity(8);
    text.push_str("cap");
    text.push_str("s");
    assert!(text.as_str() == "caps");
    text.free();
    let boxed = Box::new(last as u64);
    boxed.into_inner()
}

fn main() {
    // 1. Real unmodified `blaze-own`. The handle cannot outlive the erased allocator.
    let mut inline = Inline::<1024>::new();
    {
        let erased = Erased::new(&inline);
        let last = with alloc = erased.handle() { containers() };
        assert_eq!(last, 9u64);
    }
    inline.reset();
    assert_eq!(inline.used(), 0usize);
    let h_empty = xxh64(b"", 0);
    assert!(h_empty == 0xef46db3751d8e999u64);
    let hp = HostPath::from_text("/Volumes/Projects/blaze/src/lib.rs");
    assert!(hp.is_rooted());
    let fname = hp.file_name().unwrap().to_str().unwrap();
    assert!(fname == "lib.rs");
    let ext = hp.extension().unwrap().to_str().unwrap();
    assert!(ext == "rs");
    let p2: Pow2Array<u32, 4> = Pow2Array::new([10u32, 20u32, 30u32, 40u32]);
    let p2_sum = p2.get_masked(0) + p2.get_masked(7);
    assert!(p2_sum == 50u32);

    // 2. Real unmodified `blaze-hex`:
    let mut hex_buf = [0u8; 8];
    let hex_s = encode_into(&[0xdeu8, 0xadu8, 0xbeu8, 0xefu8], &mut hex_buf).unwrap();
    assert!(hex_s == "deadbeef");
    let u32_hex = encode_u32(0xcafebabeu32);
    assert!(u32_hex[0] == b'c' && u32_hex[7] == b'e');
    assert!(nibble(b'f').unwrap() == 15u8);

    // 3. Real unmodified `blaze-base64` (RFC 4648 encode + decode round-trip):
    let msg = b"Hello, Blaze C99!";
    let mut b64_buf = [0u8; 32];
    let b64_len = STANDARD.encode_into(msg, &mut b64_buf).unwrap();
    assert!(b64_len == 24usize);
    assert!(b64_buf[0] == b'S' && b64_buf[1] == b'G' && b64_buf[23] == b'=');
    let mut dec_buf = [0u8; 32];
    let dec_len = STANDARD.decode_into(&b64_buf[..b64_len], &mut dec_buf).unwrap();
    assert!(dec_len == msg.len());
    let mut k: usize = 0;
    while k < dec_len {
        assert!(dec_buf[k] == msg[k]);
        k += 1;
    }
    let mut url_buf = [0u8; 8];
    let url_len = URL_SAFE_NO_PAD.encode_into(&[0xfbu8, 0xffu8, 0xfeu8], &mut url_buf).unwrap();
    assert!(url_len == 4usize);
    assert!(url_buf[0] == b'-' && url_buf[1] == b'_' && url_buf[2] == b'_' && url_buf[3] == b'-');

    // 4. Real unmodified `blaze-zstd` (RFC 8878 frame header & content size):
    // Magic 0xFD2FB528 LE, FHD=0x20 (single-segment, 1-byte FCS), FCS=5, raw last block "blaze".
    let zstd_frame: [u8; 14] = [
        0x28u8, 0xb5u8, 0x2fu8, 0xfdu8,
        0x20u8, 0x05u8,
        0x29u8, 0x00u8, 0x00u8,
        b'b', b'l', b'a', b'z', b'e',
    ];
    let fcs = frame_content_size(&zstd_frame).unwrap().unwrap();
    assert!(fcs == 5u64);

    // 5. Real unmodified `blaze-leb128` (unsigned + signed varint round-trip):
    let mut leb_buf = [0u8; 16];
    let leb_u_len = put_u64(&mut leb_buf, 624485u64).unwrap();
    assert!(leb_u_len == 3usize);
    assert!(leb_buf[0] == 0xe5u8 && leb_buf[1] == 0x8eu8 && leb_buf[2] == 0x26u8);
    let (leb_u_val, leb_u_used) = decode_u64(&leb_buf[..leb_u_len]).unwrap();
    assert!(leb_u_val == 624485u64 && leb_u_used == 3usize);
    let leb_i_len = put_i64(&mut leb_buf, -123456i64).unwrap();
    let (leb_i_val, leb_i_used) = decode_i64(&leb_buf[..leb_i_len]).unwrap();
    assert!(leb_i_val == -123456i64 && leb_i_used == leb_i_len);

    // 6. Real unmodified `blaze-blake3` (official empty-input BLAKE3 digest):
    let b3_empty = blake3_hash(b"");
    assert!(b3_empty[0] == 0xafu8 && b3_empty[1] == 0x13u8 && b3_empty[31] == 0x62u8);
    let mut b3_hex = [0u8; 8];
    let b3_prefix = encode_into(&b3_empty[..4], &mut b3_hex).unwrap();
    assert!(b3_prefix == "af1349b9");

    println!("own={} fname={} ext={} p2={} hex={} b64_len={} dec_len={} url_len={} zstd_fcs={} leb_u={} leb_i={} b3={}",
             h_empty, fname, ext, p2_sum, hex_s, b64_len, dec_len, url_len, fcs, leb_u_val, leb_i_val, b3_prefix);
}
