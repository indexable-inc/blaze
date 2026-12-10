// Wave E live cross-crate test: compiles and executes REAL unmodified Blaze crates
// (`edition`, `blaze-unicode`, `blaze-phf`, `rustc_lexer`) via `--extern` under ASan + UBSan!

fn main() {
    // 1. REAL crates/edition
    let ed = edition::Edition::from_str("2024").unwrap();
    let ed_ok = ed.at_least_2024() && ed.number() == 2024;
    let be = edition::BlazeEdition::of_manifest("blaze-2027").unwrap().unwrap();
    let be_ok = be.closed_effects_by_default() && be.rust() == edition::Edition::Edition2024;
    println!("edition={} {}", ed_ok, be_ok);

    // 2. REAL crates/blaze-unicode (XID, emoji, display width, NFD canonical equivalence)
    let xid_ok = blaze_unicode::is_xid_start('α') && !blaze_unicode::is_xid_start('9')
        && blaze_unicode::is_xid_continue('9');
    let emoji_ok = blaze_unicode::is_emoji('😀');
    let width = blaze_unicode::width::str_width("hello世界");
    let nfd_eq = blaze_unicode::nfd::eq_canonical("e\u{0301}", "\u{00e9}");
    println!("unicode={} {} {} {}", xid_ok, emoji_ok, width, nfd_eq);

    // 3. REAL crates/blaze-phf (slots, buckets, 128-bit name_hash & seeded hash)
    let sl = blaze_phf::slots(10);
    let bk = blaze_phf::buckets(10);
    let h_fn = blaze_phf::name_hash(b"fn");
    let h_let = blaze_phf::name_hash(b"let");
    let h_seed = blaze_phf::hash(b"blaze", 0);
    println!("phf={} {} {} {}", sl, bk, h_fn != h_let, h_seed != 0);

    // 4. REAL crates/blaze-int (128-bit checked narrowing & saturation)
    let narrow_ok = blaze_int::Cast::<u64, u16>::narrow(42u64).unwrap() == 42u16;
    let narrow_err = blaze_int::Cast::<u64, u8>::narrow(300u64).is_err();
    let sat_u8 = blaze_int::Cast::<u64, u8>::saturate(999u64);
    println!("int={} {} {}", narrow_ok, narrow_err, sat_u8 as u64);

    // 5. REAL crates/rustc_lexer (ALL 1,298 lines + blaze-unicode!)
    let id_ok = rustc_lexer::is_ident("hello_world")
        && !rustc_lexer::is_ident("123bad")
        && rustc_lexer::is_ident("αβγ");
    let sh1 = rustc_lexer::strip_shebang("#!/usr/bin/env blaze\nfn main() {}").unwrap_or(0);
    let sh2_none = rustc_lexer::strip_shebang("#![no_std]\nfn main() {}").is_none();
    let raw_ok = rustc_lexer::validate_raw_str("r##\"hello\"##", 1).is_ok();
    let raw_err = rustc_lexer::validate_raw_str("r##\"unterminated\"", 1).is_err();

    let src = "fn main() { let x = 0x2a_u32; /* nested /* ok */ */ }";
    let mut cursor = rustc_lexer::Cursor::new(src, rustc_lexer::FrontmatterAllowed::No);
    let mut tok_count: usize = 0;
    let mut byte_sum: usize = 0;
    let mut block_comments: usize = 0;
    let mut literals: usize = 0;
    loop {
        let tok = cursor.advance_token();
        if tok.kind == rustc_lexer::TokenKind::Eof {
            break;
        }
        tok_count += 1;
        byte_sum += tok.len as usize;
        if let rustc_lexer::TokenKind::BlockComment { .. } = tok.kind {
            block_comments += 1;
        }
        if let rustc_lexer::TokenKind::Literal { .. } = tok.kind {
            literals += 1;
        }
    }
    println!("rustc_lexer={} {} {} {} {} {} {} {} {}",
        id_ok, sh1, sh2_none, raw_ok, raw_err, tok_count, byte_sum == src.len(), block_comments, literals);
}
