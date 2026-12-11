// Wave G live execution harness: 5 newly unlocked full unmodified Blaze crates
// executing together under strict ISO C99 + ASan + UBSan:
//   1. blaze-blake3 (with --extern blaze-int): official BLAKE3 vectors + streaming multi-chunk Hasher
//   2. blaze-sha1: official FIPS 180-4 SHA-1 + RFC 2202 HMAC-SHA-1
//   3. blaze-sfi-verify: Lean-4-verified AArch64 SFI Binary Verifier
//   4. blaze-text-size: TextSize / TextRange arithmetic & &str indexing
//   5. blaze-sniff: zero-alloc PNG header dimension & Rust file sniffing

fn main() {
    // 1. blaze-blake3: official empty "" and "abc" test vectors + multi-chunk streaming Hasher (> 2 chunks)
    let b3_empty = blaze_blake3::hash(b"");
    assert_eq!(b3_empty[0], 0xafu8);
    assert_eq!(b3_empty[1], 0x13u8);
    assert_eq!(b3_empty[2], 0x49u8);
    assert_eq!(b3_empty[3], 0xb9u8);
    assert_eq!(b3_empty[30], 0x32u8);
    assert_eq!(b3_empty[31], 0x62u8);

    let b3_abc = blaze_blake3::hash(b"abc");
    assert_eq!(b3_abc[0], 0x64u8);
    assert_eq!(b3_abc[1], 0x37u8);
    assert_eq!(b3_abc[2], 0xb3u8);
    assert_eq!(b3_abc[3], 0xacu8);
    assert_eq!(b3_abc[30], 0x9du8);
    assert_eq!(b3_abc[31], 0x85u8);

    // Multi-chunk streaming test (2500 bytes -> exercises tree, lanes, rows, Hasher, OutputReader)
    let mut big = [0u8; 2500];
    let mut i: usize = 0;
    while i < 2500 {
        big[i] = (i % 251) as u8;
        i += 1;
    }
    let b3_oneshot = blaze_blake3::hash(&big);
    let mut h = blaze_blake3::Hasher::new();
    h.update(&big[..777]);
    h.update(&big[777..1800]);
    h.update(&big[1800..]);
    let b3_stream = h.finalize();
    let mut j: usize = 0;
    while j < 32 {
        assert_eq!(b3_oneshot[j], b3_stream[j]);
        j += 1;
    }

    // 2. blaze-sha1: FIPS 180-4 SHA-1 + HMAC-SHA-1
    let s1_empty = blaze_sha1::digest(b"");
    assert_eq!(s1_empty[0], 0xdau8);
    assert_eq!(s1_empty[1], 0x39u8);
    assert_eq!(s1_empty[18], 0x07u8);
    assert_eq!(s1_empty[19], 0x09u8);

    let s1_abc = blaze_sha1::digest(b"abc");
    assert_eq!(s1_abc[0], 0xa9u8);
    assert_eq!(s1_abc[1], 0x99u8);
    assert_eq!(s1_abc[18], 0xd8u8);
    assert_eq!(s1_abc[19], 0x9du8);

    let mac = blaze_sha1::hmac(b"key", b"The quick brown fox jumps over the lazy dog");
    assert_eq!(mac[0], 0xdeu8);
    assert_eq!(mac[1], 0x7cu8);
    assert_eq!(mac[18], 0xb4u8);
    assert_eq!(mac[19], 0xd9u8);

    // 3. blaze-sfi-verify: accept safe ADD+RET, reject SVC #0
    let ok_blob: [u32; 2] = [0x9100_0400u32, 0xD65F_03C0u32]; // ADD x0, x0, #1; RET
    let bad_blob: [u32; 2] = [0xD400_0001u32, 0xD65F_03C0u32]; // SVC #0; RET
    let v_ok = blaze_sfi_verify::verify_aarch64_blob(&ok_blob, blaze_sfi_verify::SfiVerifyPolicy::Basic);
    assert!(v_ok.is_ok());
    let v_bad = blaze_sfi_verify::verify_aarch64_blob(&bad_blob, blaze_sfi_verify::SfiVerifyPolicy::Basic);
    assert!(v_bad.is_err());

    // 4. blaze-text-size: TextSize / TextRange arithmetic & &str indexing
    let src = "hello blaze world";
    let start = blaze_text_size::TextSize::new(6u32);
    let end = blaze_text_size::TextSize::new(11u32);
    let rng = blaze_text_size::TextRange::new(start, end);
    assert_eq!(rng.len(), blaze_text_size::TextSize::new(5u32));
    assert_eq!(&src[rng], "blaze");

    // 5. blaze-sniff: real PNG magic header + 640x480 dimensions & Rust source detection
    let png_head: [u8; 24] = [
        0x89u8, 0x50u8, 0x4Eu8, 0x47u8, 0x0Du8, 0x0Au8, 0x1Au8, 0x0Au8,
        0x00u8, 0x00u8, 0x00u8, 0x0Du8, 0x49u8, 0x48u8, 0x44u8, 0x52u8,
        0x00u8, 0x00u8, 0x02u8, 0x80u8, // width = 640
        0x00u8, 0x00u8, 0x01u8, 0xE0u8, // height = 480
    ];
    let png_res = blaze_sniff::sniff_file("logo.png", &png_head);
    assert!(png_res.is_binary);
    assert_eq!(png_res.label, "PNG");
    let (pw, ph) = png_res.dims.unwrap();
    assert_eq!(pw, 640u32);
    assert_eq!(ph, 480u32);

    let rs_res = blaze_sniff::sniff_file("src/main.rs", b"fn main() {}\n");
    assert!(!rs_res.is_binary);
    assert_eq!(rs_res.label, "Rust");

    println!(
        "waveg_live5_ok b3={} s1={} sfi=1 ts={} png={}x{}",
        b3_oneshot[0], s1_abc[0], u32::from(rng.len()), pw, ph
    );
}
