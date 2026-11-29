//! [`crate::a64`]'s words against the constants the copies wrote by hand (blaze-export's
//! `start.rs` frame and stub words, the launcher's veneer), each checked against the Arm ARM,
//! and every pc-relative form read back by its decoder across its whole reach.

use crate::a64::*;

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
