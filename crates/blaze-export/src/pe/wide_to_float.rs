//! ARM64 leaf routines for the four compiler-rt integer-to-float casts.
//! Blaze passes the low half in x0 and the high half in x1, and reads s0 or
//! d0 on return. Integer rounding is independent of FPCR and never goes
//! through an intermediate float, which could round a second time.

use blaze_code::a64::RET;

pub(super) fn to_float(signed: bool, double: bool, emit: &mut impl FnMut(u32)) {
    if signed {
        // x6 is the sign mask. Take the unsigned magnitude, including i128::MIN.
        emit(0x937F_FC26); // asr  x6, x1, #63
        emit(0xCA06_0000); // eor  x0, x0, x6
        emit(0xCA06_0021); // eor  x1, x1, x6
        emit(0xEB06_0000); // subs x0, x0, x6
        emit(0xDA06_0021); // sbc  x1, x1, x6
    }

    // Move the first nonzero limb into x1. The zero case returns +0 in
    // either precision. x5 counts leading zeros across both limbs.
    emit(0xF100_003F); // cmp  x1, #0
    emit(0x9A81_0001); // csel x1, x0, x1, eq
    emit(0x9A80_03E0); // csel x0, xzr, x0, eq
    emit(0x9A9F_17E5); // cset x5, eq
    emit(0xB500_0061); // cbnz x1, nonzero
    emit(0x9E67_03E0); // fmov d0, xzr
    emit(RET);
    emit(0xDAC0_1022); // nonzero: clz x2, x1
    emit(0x8B05_1845); // add  x5, x2, x5, lsl #6

    // Normalize x1:x0. The carry into x1 is x0 >> (64 - x2), split into
    // two shifts so x2 == 0 discards the entire low limb even on ARM64,
    // where register shifts mask the count to six bits.
    emit(0xAA22_03E3); // mvn  x3, x2
    emit(0xD341_FC04); // lsr  x4, x0, #1
    emit(0x9AC3_2484); // lsr  x4, x4, x3
    emit(0x9AC2_2021); // lsl  x1, x1, x2
    emit(0xAA04_0021); // orr  x1, x1, x4
    emit(0x9AC2_2000); // lsl  x0, x0, x2

    // x1 keeps the significand including its leading one. x4 holds the
    // next discarded bits, with the half-ULP bit at position 63.
    if double {
        emit(0xD34B_2824); // lsl x4, x1, #53
        emit(0xD34B_FC21); // lsr x1, x1, #11
    } else {
        emit(0xD368_9C24); // lsl x4, x1, #24
        emit(0xD368_FC21); // lsr x1, x1, #40
    }
    // Set bit zero of x4 if the low limb is nonzero or the retained
    // significand is odd. The unsigned comparison now rounds exact ties
    // upward only for odd results, implementing round-to-nearest-even.
    emit(0x9240_0023); // and  x3, x1, #1
    emit(0xAA03_0000); // orr  x0, x0, x3
    emit(0xF100_001F); // cmp  x0, #0
    emit(0x9A84_0484); // cinc x4, x4, ne
    emit(0xD2F0_0003); // mov  x3, #0x8000000000000000
    emit(0xEB03_009F); // cmp  x4, x3
    emit(0x9A81_9421); // cinc x1, x1, hi

    // Add bias + 127 - clz - 1 to account for the retained leading one.
    // A rounding carry increments the exponent, including overflow to +inf
    // for the largest u128 values converted to f32.
    if double {
        emit(0xD280_8FA3); // mov x3, #1149
        emit(0xCB05_0063); // sub x3, x3, x5
        emit(0x8B03_D021); // add x1, x1, x3, lsl #52
        if signed {
            emit(0xAA06_FC21); // orr x1, x1, x6, lsl #63
        }
        emit(0x9E67_0020); // fmov d0, x1
    } else {
        emit(0xD280_1FA3); // mov x3, #253
        emit(0xCB05_0063); // sub x3, x3, x5
        emit(0x8B03_5C21); // add x1, x1, x3, lsl #23
        if signed {
            emit(0xAA06_7C21); // orr x1, x1, x6, lsl #31
        }
        emit(0x1E27_0020); // fmov s0, w1
    }
    emit(RET);
}

#[cfg(test)]
mod tests {
    use super::to_float;
    use blaze_code::a64::{self, Reg};

    #[test]
    fn arm64_wide_float_leaves_skip_zero_and_round_at_the_destination_precision() {
        for signed in [false, true] {
            for double in [false, true] {
                let mut words = [0u32; 35];
                let mut len = 0;
                to_float(signed, double, &mut |word| {
                    words[len] = word;
                    len += 1;
                });
                assert_eq!(len, if signed { 35 } else { 29 });
                let prefix = if signed { 5 } else { 0 };
                let body = &words[prefix..len];
                // The only branch skips the zero return and lands on CLZ.
                assert_eq!(a64::cond_target(body[4], 16), Some(28));
                assert_eq!(&body[5..8], &[0x9E67_03E0, a64::RET, 0xDAC0_1022]);
                let fraction = if double { 52 } else { 23 };
                let bias = if double { 1023 } else { 127 };
                // UBFM's immr encodes the number of bits discarded from x1.
                assert_eq!((body[15] >> 16) & 63, 63 - fraction);
                assert_eq!((body[16] >> 16) & 63, 63 - fraction);
                assert_eq!(body[24], a64::movz(Reg::new(3), bias + 126, 0));
                assert_eq!((body[26] >> 10) & 63, fraction);
                assert_eq!(words[len - 2], if double { 0x9E67_0020 } else { 0x1E27_0020 });
                assert_eq!(words[len - 1], a64::RET);
            }
        }
    }
}
