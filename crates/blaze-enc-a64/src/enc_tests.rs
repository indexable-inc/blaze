use crate::enc::{self, Barrier, Cond, Lse, Size};

#[test]
fn logical_immediate_requires_the_entire_value_to_fit() {
    assert_eq!(enc::logical_imm(0, 32), None);
    assert_eq!(enc::logical_imm(0, 64), None);
    assert_eq!(enc::logical_imm(0xffff_ffff, 32), None);
    assert_eq!(enc::logical_imm(u64::MAX, 64), None);
    assert_eq!(enc::logical_imm(1, 32), Some(0));
    assert_eq!(enc::logical_imm(0x8000_0000, 32), Some(1 << 6));
    assert_eq!(enc::logical_imm(0x8000_0001, 32), Some((1 << 6) | 1));
    assert_eq!(enc::logical_imm(0xffff_ffff_8000_0000, 32), None);
    assert_eq!(enc::logical_imm(0xffff_ffff_8000_0000, 64), Some((1 << 12) | (33 << 6) | 32));
    assert_eq!(enc::logical_imm(0x1_0000_0001, 32), None);
    assert_eq!(enc::logical_imm(0x1_0000_0001, 64), Some(0));
}

#[test]
#[should_panic]
fn probe_sub_rejects_register_overflow() {
    crate::enc_probe::sub_ext_uxtx(31, 31, 32);
}

#[test]
#[should_panic]
fn probe_cmp_rejects_register_overflow() {
    crate::enc_probe::cmp_imm_lsl12(32, 0);
}

#[test]
#[should_panic]
fn probe_cmp_rejects_immediate_overflow() {
    crate::enc_probe::cmp_imm_lsl12(17, 4096);
}

/// The forms, each against the word `clang -c -arch arm64` assembles for it (the text in the
/// comment), and the patched fields against the assembler's PC-relative words.
#[test]
fn encodings() {
    let cases: &[(u32, u32, &str)] = &[
        (enc::movz(9, 0x1234, 1), 0xd2a2_4689, "movz x9, #0x1234, lsl #16"),
        (enc::movk(10, 0xbeef, 3), 0xf2f7_ddea, "movk x10, #0xbeef, lsl #48"),
        (enc::movn(11, 5, 0), 0x9280_00ab, "movn x11, #5"),
        (enc::movz_w(0, 42), 0x5280_0540, "mov w0, #42"),
        (enc::add(9, 9, 10), 0x8b0a_0129, "add x9, x9, x10"),
        (enc::sub(9, 9, 10), 0xcb0a_0129, "sub x9, x9, x10"),
        (enc::add_imm(9, 31, 0x123, false), 0x9104_8fe9, "add x9, sp, #0x123"),
        (enc::add_imm(12, 31, 5, true), 0x9140_17ec, "add x12, sp, #5, lsl #12"),
        (enc::add_imm(12, 12, 0x10, false), 0x9100_418c, "add x12, x12, #0x10"),
        (enc::sub_imm(31, 31, 0x10, false), 0xd100_43ff, "sub sp, sp, #0x10"),
        (enc::sub_imm(31, 31, 2, true), 0xd140_0bff, "sub sp, sp, #2, lsl #12"),
        (enc::cmp_imm(9, 7), 0xf100_1d3f, "cmp x9, #7"),
        (enc::cmn_imm(10, 1), 0xb100_055f, "cmn x10, #1"),
        (enc::cmp(9, 10), 0xeb0a_013f, "cmp x9, x10"),
        (enc::adcs(9, 9, 10), 0xba0a_0129, "adcs x9, x9, x10"),
        (enc::mul(9, 9, 10), 0x9b0a_7d29, "mul x9, x9, x10"),
        (enc::sdiv(11, 9, 10), 0x9aca_0d2b, "sdiv x11, x9, x10"),
        (enc::udiv(11, 9, 10), 0x9aca_092b, "udiv x11, x9, x10"),
        (enc::msub(9, 11, 10, 9), 0x9b0a_a569, "msub x9, x11, x10, x9"),
        (enc::and(9, 9, 10), 0x8a0a_0129, "and x9, x9, x10"),
        (enc::orr(9, 9, 10), 0xaa0a_0129, "orr x9, x9, x10"),
        (enc::eor(9, 9, 10), 0xca0a_0129, "eor x9, x9, x10"),
        (enc::lslv(9, 9, 10), 0x9aca_2129, "lsl x9, x9, x10"),
        (enc::lsrv(9, 9, 10), 0x9aca_2529, "lsr x9, x9, x10"),
        (enc::asrv(9, 9, 10), 0x9aca_2929, "asr x9, x9, x10"),
        (enc::rorv(9, 9, 10), 0x9aca_2d29, "ror x9, x9, x10"),
        (enc::mvn(9, 10), 0xaa2a_03e9, "mvn x9, x10"),
        (enc::neg(9, 10), 0xcb0a_03e9, "neg x9, x10"),
        (enc::mov(9, 0), 0xaa00_03e9, "mov x9, x0"),
        (enc::cset(9, Cond::Lt), 0x9a9f_a7e9, "cset x9, lt"),
        (enc::csel(9, 10, 11, Cond::Ne), 0x9a8b_1149, "csel x9, x10, x11, ne"),
        (enc::sxtb(9, 9), 0x9340_1d29, "sxtb x9, w9"),
        (enc::sxth(9, 9), 0x9340_3d29, "sxth x9, w9"),
        (enc::sxtw(9, 9), 0x9340_7d29, "sxtw x9, w9"),
        (enc::uxtb(9, 9), 0xd340_1d29, "ubfx x9, x9, #0, #8"),
        (enc::uxth(9, 9), 0xd340_3d29, "ubfx x9, x9, #0, #16"),
        (enc::zext(9, 9, 32), 0xd340_7d29, "ubfx x9, x9, #0, #32"),
        (enc::zext(10, 10, 1), 0xd340_014a, "ubfx x10, x10, #0, #1"),
        (enc::sext(9, 9, 1), 0x9340_0129, "sbfx x9, x9, #0, #1"),
        (enc::lsr_imm(16, 16, 6), 0xd346_fe10, "lsr x16, x16, #6"),
        (enc::lsl_imm(16, 16, 6), 0xd37a_e610, "lsl x16, x16, #6"),
        (enc::ldr(Size::B, 9, 10, 3), 0x3940_0d49, "ldrb w9, [x10, #3]"),
        (enc::ldr(Size::H, 9, 10, 3), 0x7940_0d49, "ldrh w9, [x10, #6]"),
        (enc::ldr(Size::W, 9, 10, 3), 0xb940_0d49, "ldr w9, [x10, #12]"),
        (enc::ldr(Size::X, 9, 31, 511), 0xf947_ffe9, "ldr x9, [sp, #4088]"),
        (enc::str(Size::B, 9, 10, 3), 0x3900_0d49, "strb w9, [x10, #3]"),
        (enc::str(Size::H, 9, 10, 3), 0x7900_0d49, "strh w9, [x10, #6]"),
        (enc::str(Size::W, 9, 10, 3), 0xb900_0d49, "str w9, [x10, #12]"),
        (enc::str(Size::X, 9, 31, 2), 0xf900_0be9, "str x9, [sp, #16]"),
        (enc::str(Size::X, 31, 31, 4), 0xf900_13ff, "str xzr, [sp, #32]"),
        (enc::ldur(Size::B, 9, 10, -1), 0x385f_f149, "ldurb w9, [x10, #-1]"),
        (enc::ldur(Size::H, 9, 10, -2), 0x785f_e149, "ldurh w9, [x10, #-2]"),
        (enc::ldur(Size::W, 9, 10, -4), 0xb85f_c149, "ldur w9, [x10, #-4]"),
        (enc::ldur(Size::X, 9, 10, -8), 0xf85f_8149, "ldur x9, [x10, #-8]"),
        (enc::stur(Size::B, 9, 10, -1), 0x381f_f149, "sturb w9, [x10, #-1]"),
        (enc::stur(Size::H, 9, 10, -2), 0x781f_e149, "sturh w9, [x10, #-2]"),
        (enc::stur(Size::W, 9, 10, -4), 0xb81f_c149, "stur w9, [x10, #-4]"),
        (enc::stur(Size::X, 9, 10, -8), 0xf81f_8149, "stur x9, [x10, #-8]"),
        (enc::ldr_reg(Size::B, 9, 10, 11), 0x386b_6949, "ldrb w9, [x10, x11]"),
        (enc::ldr_reg(Size::X, 9, 10, 11), 0xf86b_6949, "ldr x9, [x10, x11]"),
        (enc::str_reg(Size::H, 9, 10, 11), 0x782b_6949, "strh w9, [x10, x11]"),
        (enc::str_reg(Size::X, 9, 10, 11), 0xf82b_6949, "str x9, [x10, x11]"),
        (enc::fp_access(enc::ldr(Size::X, 9, 10, 3)), 0xfd40_0d49, "ldr d9, [x10, #24]"),
        (enc::fp_access(enc::ldr(Size::W, 9, 10, 3)), 0xbd40_0d49, "ldr s9, [x10, #12]"),
        (enc::fp_access(enc::str(Size::W, 9, 10, 3)), 0xbd00_0d49, "str s9, [x10, #12]"),
        (enc::fp_access(enc::ldur(Size::X, 9, 10, -8)), 0xfc5f_8149, "ldur d9, [x10, #-8]"),
        (enc::fp_access(enc::stur(Size::W, 9, 10, -4)), 0xbc1f_c149, "stur s9, [x10, #-4]"),
        (enc::fp_access(enc::ldr_reg(Size::X, 9, 10, 11)), 0xfc6b_6949, "ldr d9, [x10, x11]"),
        (enc::fp_access(enc::str_reg(Size::W, 9, 10, 11)), 0xbc2b_6949, "str s9, [x10, x11]"),
        (enc::stp_pre(29, 30, 31, -16), 0xa9bf_7bfd, "stp x29, x30, [sp, #-16]!"),
        (enc::ldp_post(29, 30, 31, 16), 0xa8c1_7bfd, "ldp x29, x30, [sp], #16"),
        (enc::add_imm(29, 31, 0, false), 0x9100_03fd, "mov x29, sp"),
        (enc::add_imm(31, 29, 0, false), 0x9100_03bf, "mov sp, x29"),
        (enc::ldr_lit(16, 4), 0x5800_0090, "ldr x16, . + 16"),
        (enc::adr(9, 20), 0x1000_00a9, "adr x9, . + 20"),
        (enc::b(2), 0x1400_0002, "b . + 8"),
        (enc::b_cond(Cond::Ne, -2), 0x54ff_ffc1, "b.ne . - 8"),
        (enc::cbz(9, 3), 0xb400_0069, "cbz x9, . + 12"),
        (enc::cbnz(9, -1), 0xb5ff_ffe9, "cbnz x9, . - 4"),
        (enc::br(16), 0xd61f_0200, "br x16"),
        (enc::blr(16), 0xd63f_0200, "blr x16"),
        (enc::ret(), 0xd65f_03c0, "ret"),
        (enc::brk(0xff00), 0xd43f_e000, "brk #0xff00"),
    ];
    for &(got, want, text) in cases {
        assert_eq!(got, want, "{text}: {got:#010x}, the assembler's is {want:#010x}");
    }
    let patched: &[(enc::Field, u32, i64, u32)] = &[
        (enc::Field::Imm26, enc::b(0), 8, 0x1400_0002),
        (enc::Field::Imm19, enc::b_cond(Cond::Ne, 0), -8, 0x54ff_ffc1),
        (enc::Field::Imm19, enc::cbnz(9, 0), -4, 0xb5ff_ffe9),
        (enc::Field::Imm19, enc::ldr_lit(16, 0), 16, 0x5800_0090),
        (enc::Field::Adr, enc::adr(9, 0), 20, 0x1000_00a9),
        (enc::Field::Adr, enc::adr(9, 0), -3, enc::adr(9, -3)),
    ];
    for &(field, word, bytes, want) in patched {
        assert_eq!(field.patch(word, bytes), Some(want), "{field:?} by {bytes}");
    }
    assert_eq!(enc::Field::Imm19.patch(enc::cbz(9, 0), 1 << 20), None, "past ±1 MiB");
    assert_eq!(enc::Field::Imm26.patch(enc::b(0), 6), None, "not a whole word");
}

/// The instruction forms added for pairs, bit operations, atomics, bulk memory and
/// thread-locals, each against a word written by hand from its encoding diagram in the Arm
/// Architecture Reference Manual (DDI 0487), chapter C6 ("A64 Base Instruction Descriptions",
/// C6.2 the alphabetical list) and C7 for the SIMD forms. Each expected word is spelled as
/// binary, one `_`-separated group per field of the diagram, named in the comment beside it.
#[test]
fn new_encodings() {
    let cases: &[(u32, u32, &str)] = &[
        // C6.2 BL: 1 00101 imm26.
        (enc::bl(0), 0b1_00101_00000000000000000000000000, "bl #0"),
        (enc::bl(4), 0b1_00101_00000000000000000000000100, "bl #+16"),
        // C6.2 BIC / ORN / EON (shifted register, N=1): sf opc 01010 shift N=1 Rm imm6 Rn Rd.
        (enc::bic(0, 1, 2), 0b1_00_01010_00_1_00010_000000_00001_00000, "bic x0, x1, x2"),
        (enc::orn(0, 1, 2), 0b1_01_01010_00_1_00010_000000_00001_00000, "orn x0, x1, x2"),
        (enc::eon(0, 1, 2), 0b1_10_01010_00_1_00010_000000_00001_00000, "eon x0, x1, x2"),
        // C6.2 EOR (immediate): sf=1 opc=10 100100 N:immr:imms Rn Rd.
        (enc::eor_imm_nrs(0, 1, (1 << 12) | 0), 0b1_10_100100_1_000000_000000_00001_00000, "eor x0, x1, #1"),
        // C6.2 EXTR: sf 00 100111 N 0 Rm imms Rn Rd.
        (enc::extr(0, 1, 1, 7), 0b1_00_100111_1_0_00001_000111_00001_00000, "ror x0, x1, #7"),
        (enc::extr_w(0, 1, 1, 5), 0b0_00_100111_0_0_00001_000101_00001_00000, "ror w0, w1, #5"),
        // C6.2 CSINC / CSINV / CSNEG: sf op 0 11010100 Rm cond 0 o2 Rn Rd.
        (enc::csinc(0, 1, 2, Cond::Eq), 0b1_0_0_11010100_00010_0000_0_1_00001_00000, "csinc x0, x1, x2, eq"),
        (enc::csinv(0, 1, 2, Cond::Ne), 0b1_1_0_11010100_00010_0001_0_0_00001_00000, "csinv x0, x1, x2, ne"),
        (enc::csneg(0, 1, 2, Cond::Ge), 0b1_1_0_11010100_00010_1010_0_1_00001_00000, "csneg x0, x1, x2, ge"),
        // C6.2 STP / LDP (signed offset): 10 101 0 010 L imm7 Rt2 Rn Rt.
        (enc::stp_off(0, 1, 2, 16), 0b10_101_0_010_0_0000010_00001_00010_00000, "stp x0, x1, [x2, #16]"),
        (enc::ldp_off(0, 1, 2, 16), 0b10_101_0_010_1_0000010_00001_00010_00000, "ldp x0, x1, [x2, #16]"),
        // C6.2 LDR/STR/LDRSW (register, scaled): size 111 0 00 opc 1 Rm 011 1 10 Rn Rt.
        (enc::ldr_reg_scaled(Size::X, 0, 1, 2), 0b11_111_0_00_01_1_00010_011_1_10_00001_00000, "ldr x0, [x1, x2, lsl #3]"),
        (enc::str_reg_scaled(Size::W, 0, 1, 2), 0b10_111_0_00_00_1_00010_011_1_10_00001_00000, "str w0, [x1, x2, lsl #2]"),
        (enc::ldrsw_reg_scaled(0, 1, 2), 0b10_111_0_00_10_1_00010_011_1_10_00001_00000, "ldrsw x0, [x1, x2, lsl #2]"),
        // C6.2 TBZ / TBNZ: b5 011011 op b40 imm14 Rt.
        (enc::tbz(0, 3, 2), 0b0_011011_0_00011_00000000000010_00000, "tbz w0, #3, #+8"),
        (enc::tbnz(1, 35, 4), 0b1_011011_1_00011_00000000000100_00001, "tbnz x1, #35, #+16"),
        // C6.2 UMULL / SMULL.
        (enc::umull(0, 1, 2), 0b1_00_11011_1_01_00010_0_11111_00001_00000, "umull x0, w1, w2"),
        (enc::smull(0, 1, 2), 0b1_00_11011_0_01_00010_0_11111_00001_00000, "smull x0, w1, w2"),
        // C6.2 ADDS (shifted register): sf op S 01011 shift 0 Rm imm6 Rn Rd.
        (enc::adds(0, 1, 2), 0b1_0_1_01011_00_0_00010_000000_00001_00000, "adds x0, x1, x2"),
        // C6.2 SUBS (shifted register): op = 1.
        (enc::subs(0, 1, 2), 0b1_1_1_01011_00_0_00010_000000_00001_00000, "subs x0, x1, x2"),
        // C6.2 UMULH: sf 00 11011 U=1 10 Rm o0=0 Ra=11111 Rn Rd.
        (enc::umulh(0, 1, 2), 0b1_00_11011_1_10_00010_0_11111_00001_00000, "umulh x0, x1, x2"),
        // C6.2 SMULH: U = 0.
        (enc::smulh(0, 1, 2), 0b1_00_11011_0_10_00010_0_11111_00001_00000, "smulh x0, x1, x2"),
        // C6.2 ASR (immediate), an alias of SBFM: sf opc=00 100110 N immr=shift imms=63 Rn Rd.
        (enc::asr_imm(0, 1, 63), 0b1_00_100110_1_111111_111111_00001_00000, "asr x0, x1, #63"),
        (enc::asr_imm(9, 10, 5), 0b1_00_100110_1_000101_111111_01010_01001, "asr x9, x10, #5"),
        // C6.2 RORV: sf=0 0 S=0 11010110 Rm 0010 op2=11 Rn Rd.
        (enc::rorv_w(0, 1, 2), 0b0_0_0_11010110_00010_0010_11_00001_00000, "ror w0, w1, w2"),
        // C6.2 CLZ / RBIT / REV16 / REV: sf 1 S=0 11010110 opcode2=00000 opcode Rn Rd.
        (enc::clz(0, 1), 0b1_1_0_11010110_00000_000100_00001_00000, "clz x0, x1"),
        (enc::rbit(0, 1), 0b1_1_0_11010110_00000_000000_00001_00000, "rbit x0, x1"),
        (enc::rev16_w(0, 1), 0b0_1_0_11010110_00000_000001_00001_00000, "rev16 w0, w1"),
        (enc::rev_w(0, 1), 0b0_1_0_11010110_00000_000010_00001_00000, "rev w0, w1"),
        (enc::rev(0, 1), 0b1_1_0_11010110_00000_000011_00001_00000, "rev x0, x1"),
        // C6.2 AND (immediate): sf opc=00 100100 N immr imms Rn Rd; ~7 is 61 ones (imms = 60)
        // rotated right by 61.
        (enc::and_imm(11, 11, 1, 61, 60), 0b1_00_100100_1_111101_111100_01011_01011, "and x11, x11, #~7"),
        // C6.2 ORR (immediate): opc = 01; one bit (imms = 0) rotated right by 64 - bit.
        (enc::orr_imm(9, 9, 1, 56, 0), 0b1_01_100100_1_111000_000000_01001_01001, "orr x9, x9, #0x100"),
        (enc::orr_bit(9, 9, 8), 0b1_01_100100_1_111000_000000_01001_01001, "orr x9, x9, #0x100"),
        (enc::orr_bit(9, 9, 32), 0b1_01_100100_1_100000_000000_01001_01001, "orr x9, x9, #1 << 32"),
        // C7.2 FMOV (general): sf 0 S=0 11110 ftype=01 1 rmode=00 opcode Rn Rd; 111 to D, 110 from.
        (enc::fmov_to_d(0, 1), 0b1_0_0_11110_01_1_00_111_000000_00001_00000, "fmov d0, x1"),
        (enc::fmov_from_d(0, 1), 0b1_0_0_11110_01_1_00_110_000000_00001_00000, "fmov x0, d1"),
        // C7.2 CNT: 0 Q=0 U=0 01110 size=00 10000 00101 10 Rn Rd.
        (enc::cnt_8b(0, 1), 0b0_0_0_01110_00_10000_00101_10_00001_00000, "cnt v0.8b, v1.8b"),
        // C7.2 ADDV: 0 Q=0 U=0 01110 size=00 11000 11011 10 Rn Rd.
        (enc::addv_8b(0, 1), 0b0_0_0_01110_00_11000_11011_10_00001_00000, "addv b0, v1.8b"),
        // C6.2 LDR (register): size=11 111 V=0 00 opc=01 1 Rm option=011 S=1 10 Rn Rt.
        (enc::ldr_lsl3(0, 11, 10), 0b11_111_0_00_01_1_01010_011_1_10_01011_00000, "ldr x0, [x11, x10, lsl #3]"),
        // C6.2 LDAR / STLR: size 001000 o2=1 L o1=0 Rs=11111 o0=1 Rt2=11111 Rn Rt.
        (enc::ldar(Size::X, 0, 1), 0b11_001000_1_1_0_11111_1_11111_00001_00000, "ldar x0, [x1]"),
        (enc::ldar(Size::B, 0, 1), 0b00_001000_1_1_0_11111_1_11111_00001_00000, "ldarb w0, [x1]"),
        (enc::stlr(Size::X, 0, 1), 0b11_001000_1_0_0_11111_1_11111_00001_00000, "stlr x0, [x1]"),
        (enc::stlr(Size::H, 0, 1), 0b01_001000_1_0_0_11111_1_11111_00001_00000, "stlrh w0, [x1]"),
        // C6.2 LDXR / LDAXR: size 001000 o2=0 L=1 o1=0 Rs=11111 o0 Rt2=11111 Rn Rt.
        (enc::ldxr(Size::X, false, 0, 1), 0b11_001000_0_1_0_11111_0_11111_00001_00000, "ldxr x0, [x1]"),
        (enc::ldxr(Size::X, true, 0, 1), 0b11_001000_0_1_0_11111_1_11111_00001_00000, "ldaxr x0, [x1]"),
        (enc::ldxr(Size::H, true, 3, 4), 0b01_001000_0_1_0_11111_1_11111_00100_00011, "ldaxrh w3, [x4]"),
        // C6.2 STXR / STLXR: L=0, Rs the status register.
        (enc::stxr(Size::X, false, 2, 0, 1), 0b11_001000_0_0_0_00010_0_11111_00001_00000, "stxr w2, x0, [x1]"),
        (enc::stxr(Size::X, true, 2, 0, 1), 0b11_001000_0_0_0_00010_1_11111_00001_00000, "stlxr w2, x0, [x1]"),
        (enc::stxr(Size::B, true, 13, 12, 9), 0b00_001000_0_0_0_01101_1_11111_01001_01100, "stlxrb w13, w12, [x9]"),
        // C6.2 CLREX: 1101010100 0 00 011 0011 CRm=1111 010 11111.
        (enc::clrex(), 0b1101010100_0_00_011_0011_1111_010_11111, "clrex"),
        // C6.2 DMB: 1101010100 0 00 011 0011 CRm 1 01 11111; ISH = 1011, ISHLD = 1001.
        (enc::dmb(Barrier::Ish), 0b1101010100_0_00_011_0011_1011_1_01_11111, "dmb ish"),
        (enc::dmb(Barrier::IshLd), 0b1101010100_0_00_011_0011_1001_1_01_11111, "dmb ishld"),
        // C6.2 LDADD, LDCLR, LDEOR, LDSET, LDSMAX, LDSMIN, LDUMAX, LDUMIN, SWP:
        // size 111 V=0 00 A R 1 Rs o3 opc 00 Rn Rt.
        (enc::lse(Lse::Add, Size::X, true, true, 1, 0, 2), 0b11_111_0_00_1_1_1_00001_0_000_00_00010_00000, "ldaddal x1, x0, [x2]"),
        (enc::lse(Lse::Add, Size::B, false, false, 1, 0, 2), 0b00_111_0_00_0_0_1_00001_0_000_00_00010_00000, "ldaddb w1, w0, [x2]"),
        (enc::lse(Lse::Clr, Size::H, true, false, 10, 11, 9), 0b01_111_0_00_1_0_1_01010_0_001_00_01001_01011, "ldclrah w10, w11, [x9]"),
        (enc::lse(Lse::Eor, Size::W, false, true, 10, 11, 9), 0b10_111_0_00_0_1_1_01010_0_010_00_01001_01011, "ldeorl w10, w11, [x9]"),
        (enc::lse(Lse::Set, Size::X, false, false, 10, 11, 9), 0b11_111_0_00_0_0_1_01010_0_011_00_01001_01011, "ldset x10, x11, [x9]"),
        (enc::lse(Lse::Smax, Size::X, true, true, 10, 11, 9), 0b11_111_0_00_1_1_1_01010_0_100_00_01001_01011, "ldsmaxal x10, x11, [x9]"),
        (enc::lse(Lse::Smin, Size::W, true, false, 10, 11, 9), 0b10_111_0_00_1_0_1_01010_0_101_00_01001_01011, "ldsmina w10, w11, [x9]"),
        (enc::lse(Lse::Umax, Size::B, false, true, 10, 11, 9), 0b00_111_0_00_0_1_1_01010_0_110_00_01001_01011, "ldumaxlb w10, w11, [x9]"),
        (enc::lse(Lse::Umin, Size::H, false, false, 10, 11, 9), 0b01_111_0_00_0_0_1_01010_0_111_00_01001_01011, "lduminh w10, w11, [x9]"),
        (enc::lse(Lse::Swp, Size::X, true, true, 10, 11, 9), 0b11_111_0_00_1_1_1_01010_1_000_00_01001_01011, "swpal x10, x11, [x9]"),
        // C6.2 CAS, CASA, CASL, CASAL: size 0010001 L 1 Rs o0 11111 Rn Rt; L acquires, o0 releases.
        (enc::cas(Size::X, true, true, 0, 1, 2), 0b11_0010001_1_1_00000_1_11111_00010_00001, "casal x0, x1, [x2]"),
        (enc::cas(Size::X, false, false, 0, 1, 2), 0b11_0010001_0_1_00000_0_11111_00010_00001, "cas x0, x1, [x2]"),
        (enc::cas(Size::W, true, false, 12, 11, 9), 0b10_0010001_1_1_01100_0_11111_01001_01011, "casa w12, w11, [x9]"),
        (enc::cas(Size::B, false, true, 12, 11, 9), 0b00_0010001_0_1_01100_1_11111_01001_01011, "caslb w12, w11, [x9]"),
        // C6.2 MRS: 1101010100 L=1 1 o0 op1 CRn CRm op2 Rt; TPIDRRO_EL0 is op0=11 (o0 = 1),
        // op1=011, CRn=1101, CRm=0000, op2=011.
        (enc::mrs_tpidrro_el0(11), 0b1101010100_1_1_1_011_1101_0000_011_01011, "mrs x11, tpidrro_el0"),
        // C7.2 128-bit NEON SIMD encoders.
        (enc::ldp_q_off(0, 1, 2, 0), 0xad40_0440, "ldp q0, q1, [x2]"),
        (enc::stp_q_off(0, 1, 2, 1), 0xad00_8440, "stp q0, q1, [x2, #16]"),
        (enc::ldr_q_reg(0, 1, 2, true), 0x3ce2_7820, "ldr q0, [x1, x2, lsl #4]"),
        (enc::str_q_reg(0, 1, 2, false), 0x3ca2_6820, "str q0, [x1, x2]"),
        (enc::movi_zero_v(3), 0x6f00_e403, "movi v3.2d, #0"),
        (enc::dup_gen_v(3, 0, 1), 0x4e08_0c20, "dup v0.2d, x1"),
        (enc::dup_gen_v(2, 0, 1), 0x4e04_0c20, "dup v0.4s, w1"),
        (enc::dup_elem0_v(3, 0, 1), 0x4e08_0420, "dup v0.2d, v1.d[0]"),
        (enc::add_v(3, 0, 1, 2), 0x4ee2_8420, "add v0.2d, v1.2d, v2.2d"),
        (enc::add_v(2, 0, 1, 2), 0x4ea2_8420, "add v0.4s, v1.4s, v2.4s"),
        (enc::sub_v(3, 0, 1, 2), 0x6ee2_8420, "sub v0.2d, v1.2d, v2.2d"),
        (enc::mul_v(2, 0, 1, 2), 0x4ea2_9c20, "mul v0.4s, v1.4s, v2.4s"),
        (enc::mla_v(2, 0, 1, 2), 0x4ea2_9420, "mla v0.4s, v1.4s, v2.4s"),
        (enc::orr_v(0, 1, 2), 0x4ea2_1c20, "orr v0.16b, v1.16b, v2.16b"),
        (enc::eor_v(0, 1, 2), 0x6e22_1c20, "eor v0.16b, v1.16b, v2.16b"),
        (enc::fadd_v(true, 0, 1, 2), 0x4e62_d420, "fadd v0.2d, v1.2d, v2.2d"),
        (enc::fmul_v(false, 0, 1, 2), 0x6e22_dc20, "fmul v0.4s, v1.4s, v2.4s"),
        (enc::fmla_v(true, 0, 1, 2), 0x4e62_cc20, "fmla v0.2d, v1.2d, v2.2d"),
        (enc::addv_v(2, 0, 1), 0x4eb1_b820, "addv s0, v1.4s"),
        (enc::addp_d(0, 1), 0x5ef1_b820, "addp d0, v1.2d"),
        (enc::faddp_scalar(true, 0, 1), 0x7e70_d820, "faddp d0, v1.2d"),
        (enc::umov_lane(3, 0, 0, 1), 0x4e08_3c20, "umov x0, v1.d[0]"),
        (enc::umov_lane(3, 1, 0, 1), 0x4e18_3c20, "umov x0, v1.d[1]"),
        (enc::umov_lane(2, 0, 0, 1), 0x0e04_3c20, "umov w0, v1.s[0]"),
        (enc::ext_v(0, 1, 2, 8), 0x6e02_4020, "ext v0.16b, v1.16b, v2.16b, #8"),
        // ARMv8.9/v9.4 CSSC 1-instruction scalar intrinsics.
        (enc::cssc_minmax(false, false, 0, 1, 2), 0x9ac2_6020, "smax x0, x1, x2"),
        (enc::cssc_minmax(true, false, 0, 1, 2), 0x9ac2_6420, "umax x0, x1, x2"),
        (enc::cssc_minmax(false, true, 0, 1, 2), 0x9ac2_6820, "smin x0, x1, x2"),
        (enc::cssc_minmax(true, true, 0, 1, 2), 0x9ac2_6c20, "umin x0, x1, x2"),
        (enc::cssc_cnt(0, 1), 0xdac0_1c20, "cnt x0, x1"),
        (enc::cssc_abs(0, 1), 0xdac0_2020, "abs x0, x1"),
        // C6.2 SVC / BRK / CSET.
        (enc::svc(0), 0b11010100_000_0000000000000000_000_01, "svc #0"),
        (enc::svc(0x80), 0b11010100_000_0000000010000000_000_01, "svc #0x80"),
        (enc::brk(1), 0b11010100_001_0000000000000001_000_00, "brk #1"),
        (enc::cset(0, Cond::Hs), 0b1_0_0_11010100_11111_0011_0_1_11111_00000, "cset x0, cs"),
        // ARMv8.4-DIT (FEAT_DIT, C5.2.4 / C6.2 MSR immediate & MRS/MSR register):
        // MSR DIT, #imm: 1101010100 0 00 op1=011 0100 CRm=imm4 op2=010 11111.
        (enc::msr_dit_enable(), 0b1101010100_0_00_011_0100_0001_010_11111, "msr dit, #1"),
        (enc::msr_dit_disable(), 0b1101010100_0_00_011_0100_0000_010_11111, "msr dit, #0"),
        // MRS/MSR DIT: op0=11 (o0=1), op1=011, CRn=0100, CRm=0010, op2=101, Rt.
        (enc::mrs_dit(0), 0b1101010100_1_1_1_011_0100_0010_101_00000, "mrs x0, dit"),
        (enc::mrs_dit(12), 0b1101010100_1_1_1_011_0100_0010_101_01100, "mrs x12, dit"),
        (enc::msr_dit_reg(0), 0b1101010100_0_1_1_011_0100_0010_101_00000, "msr dit, x0"),
        (enc::msr_dit_reg(12), 0b1101010100_0_1_1_011_0100_0010_101_01100, "msr dit, x12"),
    ];
    for &(got, want, text) in cases {
        assert_eq!(got, want, "{text}: {got:#010x}, the manual's is {want:#010x}");
    }
    // Pin exact hex constants for ARMv8.4-DIT (verified against clang -march=armv8.4-a / objdump).
    assert_eq!(enc::msr_dit_enable(), 0xd503_415f);
    assert_eq!(enc::msr_dit_disable(), 0xd503_405f);
    assert_eq!(enc::mrs_dit(0), 0xd53b_42a0);
    assert_eq!(enc::msr_dit_reg(0), 0xd51b_42a0);
}

#[test]
fn aarch64_spectre_instruction_encodings_match_arm_arm_bit_for_bit() {
    use crate::aarch64_spectre::{
        BTI_C, BTI_J, BTI_JC, CSDB, MSR_SSBS_0, MSR_SSBS_1, SB, encode_csel_x,
    };
    // Exact ARMv8 Architecture Reference Manual encodings:
    // HINT #imm7 is `0xD503_201F | (imm7 << 5)` where imm7 = (CRm:op2).
    assert_eq!(CSDB, 0xD503_201F | (20 << 5));
    assert_eq!(CSDB, 0xD503_229F);

    assert_eq!(BTI_C, 0xD503_201F | (34 << 5));
    assert_eq!(BTI_C, 0xD503_245F);
    assert_eq!(BTI_J, 0xD503_201F | (36 << 5));
    assert_eq!(BTI_JC, 0xD503_201F | (38 << 5));

    // SB (Speculation Barrier): 0xD503_30FF.
    assert_eq!(SB, 0xD503_30FF);

    // MSR SSBS, #0 / #1 (PSTATE.SSBS immediate, op1=3, op2=1):
    assert_eq!(MSR_SSBS_0, 0xD503_403F);
    assert_eq!(MSR_SSBS_1, 0xD503_413F);
    // Regression guard: 0xD500_40BF / 0xD500_41BF are privileged `MSR SPSel, #0/#1`, not SSBS.
    assert!(MSR_SSBS_0 != 0xD500_40BF, "0xD500_40BF is privileged MSR SPSel, #0");
    assert!(MSR_SSBS_1 != 0xD500_41BF, "0xD500_41BF is privileged MSR SPSel, #1");

    // CSEL x0, x1, xzr, lo (cond = 3): `0x9A9F_3020`.
    assert_eq!(encode_csel_x(0, 1, 31, 3), 0x9A9F_3020);
}
