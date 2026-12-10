/* Wave F: live ASan+UBSan execution of 5 NEW complete unmodified real Blaze foundation crates:
 *   1. crates/blaze-rng/src/lib.rs        (SplitMix64 + fill + shuffle)
 *   2. crates/blaze-leb128/src/lib.rs     (unrolled SWAR LEB128 encode/decode/put/padded)
 *   3. crates/blaze-memchr/src/lib.rs     (SWAR memchr/memchr2/memchr3/memrchr/memmem/simd)
 *   4. crates/blaze-sha256/src/lib.rs     (FIPS 180-4 SHA-256 single-shot + streaming)
 *   5. crates/blaze-bitflags/src/lib.rs   (Bits trait + Flags trait + IterNames)
 */

struct Perm(u8);

impl blaze_bitflags::Flags for Perm {
    type Bits = u8;
    const FLAGS: &'static [(&'static str, Self)] = &[
        ("R", Perm(1)),
        ("W", Perm(2)),
        ("X", Perm(4)),
    ];
    fn bits(&self) -> u8 {
        self.0
    }
    fn from_bits_retain(bits: u8) -> Self {
        Perm(bits)
    }
}

fn check_hex_prefix(digest: &[u8; 32], b0: u8, b1: u8, b2: u8, b3: u8, b30: u8, b31: u8) -> bool {
    digest[0] == b0
        && digest[1] == b1
        && digest[2] == b2
        && digest[3] == b3
        && digest[30] == b30
        && digest[31] == b31
}

fn main() {
    /* 1. blaze-rng: SplitMix64 canonical Steele-Lea-Flood vectors + fill + shuffle */
    let mut rng = blaze_rng::SplitMix64::new(0);
    let r0 = rng.next_u64();
    let r1 = rng.next_u64();
    let rng_vec_ok = r0 == 0xe220_a839_7b1d_cdaf && r1 == 0x6e78_9e6a_a1b9_65f4;
    let mut fill_buf = [0u8; 13];
    rng.fill(&mut fill_buf);
    let fill_nonzero = fill_buf[0] != 0 || fill_buf[8] != 0 || fill_buf[12] != 0;
    let mut deck: [u32; 6] = [1, 2, 3, 4, 5, 6];
    rng.shuffle(&mut deck);
    let mut deck_sum: u32 = 0;
    let mut di: usize = 0;
    while di < 6 {
        deck_sum += deck[di];
        di += 1;
    }
    println!("rng={} {} {}", rng_vec_ok, fill_nonzero, deck_sum);

    /* 2. blaze-leb128: encode_u64 / decode_u64 / put_u64 / padded_u32 round-trips */
    let mut lbuf = [0u8; 16];
    let n1 = match blaze_leb128::put_u64(&mut lbuf, 624485u64) {
        Ok(n) => n,
        Err(_) => 0,
    };
    /* 624485 == 0xE5 0x8E 0x26 (DWARF standard example!) */
    let dwarf_ok = n1 == 3 && lbuf[0] == 0xE5 && lbuf[1] == 0x8E && lbuf[2] == 0x26;
    let dec1 = match blaze_leb128::decode_u64(&lbuf) {
        Ok((v, len)) => v == 624485u64 && len == 3,
        Err(_) => false,
    };
    let (enc_max, max_len) = blaze_leb128::encode_u64(u64::MAX);
    let dec_max = match blaze_leb128::decode_u64(&enc_max[..max_len]) {
        Ok((v, len)) => v == u64::MAX && len == 10,
        Err(_) => false,
    };
    let pad = blaze_leb128::padded_u32(42u32);
    let dec_pad = match blaze_leb128::decode_u64(&pad) {
        Ok((v, len)) => v == 42u64 && len == 5,
        Err(_) => false,
    };
    println!("leb128={} {} {} {}", dwarf_ok, dec1, dec_max, dec_pad);

    /* 3. blaze-memchr: SWAR byte search, memrchr, memmem::find & Finder */
    let hay = b"0123456789abcdef_hello_blaze_memchr_world_0123456789";
    let p_b = blaze_memchr::memchr(b'b', hay);
    let p_2 = blaze_memchr::memchr2(b'z', b'w', hay);
    let p_r = blaze_memchr::memrchr(b'_', hay);
    let p_sub = blaze_memchr::memmem::find(hay, b"blaze_memchr");
    let finder = blaze_memchr::memmem::Finder::new(b"world");
    let p_f = finder.find(hay);
    let memchr_ok = p_b == Some(11)
        && p_2 == Some(26)
        && p_r == Some(41)
        && p_sub == Some(23)
        && p_f == Some(36);
    println!("memchr={}", memchr_ok);

    /* 4. blaze-sha256: NIST FIPS 180-4 vectors (empty, "abc", 56-byte two-block streaming) */
    let d_empty = blaze_sha256::digest(b"");
    let ok_empty = check_hex_prefix(&d_empty, 0xe3, 0xb0, 0xc4, 0x42, 0xb8, 0x55);
    let d_abc = blaze_sha256::digest(b"abc");
    let ok_abc = check_hex_prefix(&d_abc, 0xba, 0x78, 0x16, 0xbf, 0x15, 0xad);
    let mut st = blaze_sha256::Sha256::new();
    st.update(b"abcdbcdecdefdefgefghfghighij");
    st.update(b"hijkijkljklmklmnlmnomnopnopq");
    let d_stream = st.finish();
    let ok_stream = check_hex_prefix(&d_stream, 0x24, 0x8d, 0x6a, 0x61, 0x06, 0xc1);
    println!("sha256={} {} {}", ok_empty, ok_abc, ok_stream);

    /* 5. blaze-bitflags: real Flags impl + blaze_bitflags::iter::IterNames */
    let rw = Perm(1 | 4);
    let it = blaze_bitflags::iter::IterNames::<Perm>::new(&rw);
    let rem = it.remaining();
    println!("bitflags={} {}", rw.bits(), rem.bits());
}
