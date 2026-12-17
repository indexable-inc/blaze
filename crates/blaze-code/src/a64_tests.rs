//! [`crate::a64`]'s words against the constants the copies wrote by hand (blaze-export's
//! `start.rs` frame and stub words, the launcher's veneer), each checked against the Arm ARM,
//! and every pc-relative form read back by its decoder across its whole reach.

use crate::a64::{
    ADD64, ADR, ADRP, BL, BLR_X16, BR_X16, LDP_FP_LR, LDR64, MOV_FP_SP, NOP, RET, RETAA,
    RETAB, OutOfReach, Reg, STP_FP_LR, add_lo12, adr, adr_target, adrp_add_target, adrp_ldr_target,
    adrp_to, b, bl, bl_target, blr, br, branch_target, brk, brk_code, cbnz, cbz, cond_target,
    expect, is_ret, is_terminator, ldp, ldp_post, ldr_literal, ldr_lo12, lo12, mov, mov_sp,
    mov_u64_fixed, mov_u64_fixed_value, movk, movk_w, movn, movz, movz_w, ret, stp, stp_pre, up,
};
use crate::image::ImageError;
use crate::record::Symbol;

const X0: Reg = Reg::new(0);
const X1: Reg = Reg::new(1);
const X2: Reg = Reg::new(2);

#[test]
fn words_equal_the_hand_written_copies() {
    assert_eq!(ret(Reg::LR), RET);
    assert_eq!(br(Reg::X16), BR_X16);
    assert_eq!(blr(Reg::X16), BLR_X16);
    assert_eq!(brk(0), 0xD420_0000);
    assert_eq!(stp_pre(Reg::FP, Reg::LR, Reg::SP, -16), Some(STP_FP_LR));
    assert_eq!(stp_pre(Reg::FP, Reg::LR, Reg::SP, -32), Some(0xA9BE_7BFD));
    assert_eq!(stp_pre(Reg::FP, Reg::LR, Reg::SP, -48), Some(0xA9BD_7BFD));
    assert_eq!(ldp_post(Reg::FP, Reg::LR, Reg::SP, 16), Some(LDP_FP_LR));
    assert_eq!(ldp_post(Reg::FP, Reg::LR, Reg::SP, 48), Some(0xA8C3_7BFD));
    assert_eq!(stp(X0, X1, Reg::SP, 16), Some(0xA901_07E0));
    assert_eq!(ldp(X0, X1, Reg::SP, 16), Some(0xA941_07E0));
    assert_eq!(ldp(X1, X2, Reg::SP, 16), Some(0xA941_0BE1));
    assert_eq!(mov_sp(Reg::FP, Reg::SP), MOV_FP_SP);
    assert_eq!(mov_sp(Reg::new(6), Reg::SP), 0x9100_03E6);
    assert_eq!(mov(X2, X1), 0xAA01_03E2);
    assert_eq!(mov(Reg::new(5), X0), 0xAA00_03E5);
    assert_eq!(movz(Reg::FP, 0, 0), 0xD280_001D);
    assert_eq!(movz(X0, 0x1234, 0), 0xD282_4680);
    assert_eq!(movz_w(Reg::new(3), 0, 0), 0x5280_0003);
    assert_eq!(movk(X0, 0xFFFF, 3), 0xF2FF_FFE0);
    assert_eq!(movn(X0, 0, 0), 0x9280_0000);
    assert_eq!(ldr_literal(Reg::X16, 0x1000, 0x1010), Ok(0x5800_0090));
    assert_eq!(b(0x1000, 0x1008), Ok(0x1400_0002));
}

#[test]
fn recognisers() {
    for word in [RET, RETAA, RETAB, ret(Reg::X16)] {
        assert!(is_ret(word), "{word:#010x}");
        assert!(is_terminator(word), "{word:#010x}");
    }
    for word in [BR_X16, brk(7), 0x1400_0000, 0x0000_0000] {
        assert!(is_terminator(word), "{word:#010x}");
    }
    for word in [NOP, BLR_X16, 0x9400_0000, STP_FP_LR] {
        assert!(!is_terminator(word), "{word:#010x}");
    }
    assert_eq!(brk_code(brk(0x1234)), Some(0x1234));
    assert_eq!(brk_code(NOP), None);
    assert_eq!(cond_target(0x3400_0040, 0x1000), Some(0x1008), "cbz w0, +8");
    assert_eq!(cond_target(NOP, 0x1000), None);
    assert_eq!(branch_target(0x9400_0001, 0x2000), Some(0x2004), "bl +4");
    assert_eq!(branch_target(NOP, 0x2000), None);
}

/// Each pc-relative encoder, at its reach's both ends and around zero, reads back to where it
/// was asked to go; one step past either end is refused.
#[test]
fn pc_relative_forms_read_back_across_their_reach() {
    let pc = 0x4000_0000u64;
    let reach_b = 1u64 << 27;
    for to in [pc - reach_b, pc - 4, pc, pc + 4, pc + reach_b - 4] {
        assert_eq!(b(pc, to).ok().and_then(|word| branch_target(word, pc)), Some(to), "{to:#x}");
    }
    assert!(b(pc, pc - reach_b - 4).is_err());
    assert!(b(pc, pc + reach_b).is_err());
    assert!(b(pc, pc + 2).is_err(), "a branch reaches words only");
    let reach = 1u64 << 20;
    for to in [pc - reach, pc - 4, pc, pc + 4, pc + reach - 4] {
        assert_eq!(cbz(X0, pc, to).ok().and_then(|word| cond_target(word, pc)), Some(to));
        assert_eq!(cbnz(X0, pc, to).ok().and_then(|word| cond_target(word, pc)), Some(to));
        assert!(ldr_literal(X0, pc, to).is_ok());
    }
    assert!(cbz(X0, pc, pc + reach).is_err());
    assert!(ldr_literal(X0, pc, pc - reach - 4).is_err());
    for to in [pc - reach, pc - 1, pc, pc + 3, pc + reach - 1] {
        assert_eq!(adr(X1, pc, to).ok().and_then(|word| adr_target(word, pc)), Some(to), "{to:#x}");
    }
    assert!(adr(X1, pc, pc + reach).is_err());
}

#[test]
fn fixed_moves_and_pairs() {
    for value in [0, 1, 0xFFFF, 0x1_0000, 0x0123_4567_89AB_CDEF, u64::MAX] {
        let words = mov_u64_fixed(Reg::X17, value);
        assert_eq!(mov_u64_fixed_value(words), Some(value), "{value:#x}");
    }
    let mut words = mov_u64_fixed(X0, 7);
    words[2] = movk(X1, 0, 2);
    assert_eq!(mov_u64_fixed_value(words), None, "the words move into two registers");
    assert_eq!(stp_pre(X0, X1, Reg::SP, -12), None);
    assert_eq!(stp_pre(X0, X1, Reg::SP, -520), None);
    assert_eq!(ldp_post(X0, X1, Reg::SP, 512), None);
    assert!(stp_pre(X0, X1, Reg::SP, -512).is_some());
    assert!(ldp_post(X0, X1, Reg::SP, 504).is_some());
}

#[test]
fn image_distances_are_linear_across_the_sign_bit() {
    let symbol = Symbol([0; 32]);
    let split = 1u64 << 63;
    for (pc, to) in [(split - 4, split), (split, split - 4)] {
        assert_eq!(bl(pc, to, symbol).map(|word| bl_target(word, pc)), Ok(Some(to)));
    }
    let to = u64::MAX - 3;
    assert_eq!(
        bl(0, to, symbol),
        Err(ImageError::A64Reach { symbol, cause: OutOfReach { what: "bl (128 MiB)", from: 0, to } })
    );
    assert_eq!(
        crate::a64::adrp(ADRP.1, 0, to, symbol),
        Err(ImageError::A64Reach { symbol, cause: OutOfReach { what: crate::a64::ADRP_REACH, from: 0, to } })
    );
    assert!(b(u64::MAX - 3, 0).is_err());
    assert!(adr(X0, 0, u64::MAX).is_err());
    assert_eq!(bl_target(0x97ff_ffff, 0), None);
    assert_eq!(cond_target(0x3400_0020, u64::MAX - 3), None);
    assert_eq!(adr_target(0x70ff_ffe0, 0), None);
    assert!(bl(1, 5, symbol).is_err());
    assert!(ldr_literal(X0, 2, 6).is_err());
    assert!(adr(X0, 2, 7).is_err());
    assert!(adrp_to(ADRP.1, 1, 0).is_err());
}

#[test]
fn page_pairs_require_data_flow_and_representable_addresses() -> Result<(), OutOfReach> {
    let pc = 1u64 << 32;
    let page = adrp_to(ADRP.1, pc, 0)?;
    assert_eq!(adrp_add_target(page, ADD64.1 | 1, pc), Some(0));
    assert_eq!(adrp_add_target(page, ADD64.1 | 32, pc), None);
    assert_eq!(adrp_ldr_target(page, LDR64.1 | 32, pc), None);
    assert_eq!(adrp_add_target(page | 31, ADD64.1 | (31 << 5), pc), None);
    assert_eq!(adrp_add_target(page, ADD64.1, pc - 4), None);
    assert_eq!(adrp_ldr_target(ADRP.1, LDR64.1 | (512 << 10), u64::MAX - 7), None);
    assert!(adrp_to(ADRP.1, pc, pc * 2).is_err());
    Ok(())
}

#[test]
fn invalid_sites_and_scales_are_rejected_before_read_or_shift() {
    let symbol = Symbol([0; 32]);
    let bytes = BL.1.to_le_bytes();
    for at in [1, 4, u64::MAX - 3] {
        assert!(expect(&bytes, at, BL, symbol, "bl").is_err());
    }
    assert!(expect(&bytes[..3], 0, BL, symbol, "bl").is_err());
    for scale in [5, 32, 255] {
        assert_eq!(lo12(LDR64.1, 0, scale), None);
    }
    assert_eq!(lo12(LDR64.1, 7, 3), None);
}

#[test]
fn pair_aliases_are_rejected_only_when_unpredictable() {
    assert_eq!(stp_pre(X0, X1, X1, -16), None);
    assert_eq!(ldp_post(X0, X1, X0, 16), None);
    assert_eq!(ldp_post(X0, X0, Reg::SP, 16), None);
    assert_eq!(ldp(X1, X1, X2, 0), None);
    assert!(stp_pre(Reg::ZR, Reg::ZR, Reg::SP, -16).is_some());
    assert!(ldp(X0, X1, X0, 0).is_some());
}

#[test]
#[should_panic(expected = "move halfword")]
fn move_x_does_not_wrap_invalid_shifts() {
    movz(X0, 1, 4);
}

#[test]
#[should_panic(expected = "move halfword")]
fn move_w_does_not_wrap_invalid_shifts() {
    movk_w(X0, 1, 2);
}

#[test]
#[should_panic(expected = "8-aligned")]
fn import_load_does_not_round_down() {
    ldr_lo12(LDR64.1, 9);
}

#[test]
#[should_panic(expected = "aligned offset exceeds u64")]
fn alignment_does_not_wrap() {
    assert_eq!(up(u64::MAX, 1), u64::MAX);
    up(u64::MAX, 2);
}

#[test]
#[should_panic(expected = "power of two")]
fn invalid_alignment_is_rejected() {
    up(8, 3);
}

#[test]
fn page_relocations_match_opcode_and_access_width() {
    assert!(adrp_to(ADR.1, 0, 0x1000).is_err());
    assert_eq!(lo12(NOP, 0, 0), None);
    assert_eq!(lo12(ADD64.1 | (1 << 22), 1, 0), None);
    assert_eq!(lo12(LDR64.1, 8, 0), None);
    for (inst, scale) in [
        (ADD64.1, 0),
        (0x5100_0000, 0), // sub w
        (0x3980_0000, 0), // ldrsb x
        (0x79C0_0000, 1), // ldrsh w
        (0xB980_0000, 2), // ldrsw x
        (LDR64.1, 3),
        (0xFD40_0000, 3), // ldr d
        (0x3D80_0000, 4), // str q
        (0x3DC0_0000, 4), // ldr q
    ] {
        assert_eq!(lo12(inst, 1u64 << scale, scale), Some(inst | (1 << 10)));
        assert_eq!(lo12(inst, 0, scale + 1), None);
    }
    assert_eq!(lo12(0x7DC0_0000, 0, 4), None);
    assert_eq!(lo12(0xB9C0_0000, 0, 2), None);
}

#[test]
fn low_page_wrappers_preserve_registers_and_replace_offsets() {
    let load = LDR64.1 | (15 << 10) | 0x21;
    assert_eq!(ldr_lo12(load, 0x1008), LDR64.1 | (1 << 10) | 0x21);
    let add = add_lo12(load, 0x1003);
    assert_eq!(add, ADD64.1 | (3 << 10) | 0x21);
    assert_eq!(add_lo12(add, 0), ADD64.1 | 0x21);
}

#[test]
#[should_panic(expected = "expected 64-bit ldr")]
fn import_load_rejects_store_of_the_same_size() {
    ldr_lo12(0xF900_0000, 8);
}

#[test]
#[should_panic(expected = "expected unshifted")]
fn relaxed_add_rejects_shifted_add() {
    add_lo12(ADD64.1 | (1 << 22), 1);
}

#[test]
#[should_panic(expected = "overwrite sp")]
fn relaxed_add_cannot_turn_zero_register_into_stack_pointer() {
    add_lo12(LDR64.1 | 31, 1);
}

#[test]
fn got_site_rejects_xzr_before_relaxation_but_poll_accepts_it() {
    let symbol = Symbol([0; 32]);
    let poll = 0xF940_021Fu32;
    let code = poll.to_le_bytes();
    assert!(expect(&code, 0, LDR64, symbol, "ldr").is_err());
    assert_eq!(expect(&code, 0, (0xFFC0_03FF, poll), symbol, "poll"), Ok(poll));
}
