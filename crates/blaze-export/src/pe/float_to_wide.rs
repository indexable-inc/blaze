//! ARM64 PE leaves for __fix{,uns}{sf,df}ti. Blaze passes the IEEE bits in
//! s0/d0 and takes the low and high result words in x0 and x1 respectively.
//! Integer operations keep NaNs, subnormals and truncation independent of FPCR.

pub(super) fn from_float(signed: bool, double: bool, emit: &mut impl FnMut(u32)) {
    const RET: u32 = 0xD65F_03C0;
    // x3 = unbiased exponent e. |value| < 1 always truncates to zero.
    if double {
        emit(0x9E66_0002); // fmov x2, d0
        emit(0xD374_F843); // ubfx x3, x2, #52, #11
        emit(0xF10F_FC63); // subs x3, x3, #1023
    } else {
        emit(0x1E26_0002); // fmov w2, s0
        emit(0xD357_7843); // ubfx x3, x2, #23, #8
        emit(0xF101_FC63); // subs x3, x3, #127
    }
    if !signed {
        // Keep N set for e < 0, otherwise set N from the input sign.
        emit(if double { 0xFA40_5848 } else { 0x7A40_5848 }); // ccmp x2/w2, #0, #8, pl
    }
    emit(0x5400_0085); // b.pl classify
    emit(0xAA1F_03E0); // zero: mov x0, xzr
    emit(0xAA1F_03E1); // mov x1, xzr
    emit(RET);

    // classify: x4 = fraction left-aligned without the implicit leading bit.
    emit(if double { 0xD374_CC44 } else { 0xD357_5844 }); // lsl x4, x2, #12/#41
    emit(if signed { 0xF101_FC7F } else { 0xF102_007F }); // cmp x3, #127/#128
    emit(if signed { 0x5400_010B } else { 0x5400_00EB }); // b.lt convert
    // An all-ones exponent and a nonzero fraction indicate NaN. Saturate
    // everything else here, including infinities and the exact signed minimum.
    emit(if double { 0xF110_007F } else { 0xF102_007F }); // cmp x3, #1024/#128
    emit(0xFA40_0884); // ccmp x4, #0, #4, eq
    emit(0x54FF_FF01); // b.ne zero
    if signed {
        emit(if double { 0x937F_FC40 } else { 0x935F_7C40 }); // sbfx x0, x2, #63/#31, #1
        emit(0xAA20_03E0); // mvn x0, x0
        emit(0xD241_0001); // eor x1, x0, #0x8000000000000000
    } else {
        emit(0x9280_0000); // mov x0, #-1
        emit(0x9280_0001); // mov x1, #-1
    }
    emit(RET);

    // convert: the leading one belongs at bit k = e mod 64 of the top
    // occupied word. Variable shifts mask the count to six bits, so ~e
    // shifts by 63 - k. Only the fraction spills into the lower word.
    emit(0xD2F0_0005); // mov x5, #0x8000000000000000
    emit(0xAA44_04A5); // orr x5, x5, x4, lsr #1
    emit(0xAA23_03E6); // mvn x6, x3
    emit(0x9AC6_24A1); // lsr x1, x5, x6
    emit(0x9AC3_2080); // lsl x0, x4, x3
    emit(0xF27A_007F); // tst x3, #64
    emit(0x9A80_0020); // csel x0, x1, x0, eq
    emit(0x9A81_03E1); // csel x1, xzr, x1, eq
    if signed {
        emit(if double { 0xB6F8_0062 } else { 0x36F8_0062 }); // tbz x2/w2, #63/#31, done
        emit(0xEB00_03E0); // negs x0, x0
        emit(0xDA01_03E1); // ngc x1, x1
    }
    emit(RET); // done
}

#[cfg(test)]
mod tests {
    use super::from_float;

    #[test]
    fn float_to_wide_exponent_bounds_and_branches() {
        for (double, fraction, bias) in [(true, 52u32, 1023u32), (false, 23, 127)] {
            for signed in [true, false] {
                let mut code = [0u32; 29];
                let mut len = 0;
                from_float(signed, double, &mut |word| {
                    code[len] = word;
                    len += 1;
                });
                let zero = if signed { 4 } else { 5 };
                let classify = zero + 3;
                let convert = 17;
                assert_eq!(len, if signed { 29 } else { 26 });
                assert_eq!((code[1] >> 16) & 63, fraction);
                assert_eq!((code[2] >> 10) & 4095, bias);
                assert_eq!((code[classify] >> 16) & 63, fraction);
                assert_eq!((code[classify + 1] >> 10) & 4095, if signed { 127 } else { 128 });
                assert_eq!((code[classify + 3] >> 10) & 4095, bias + 1);

                // Decode the PC-relative B.cond offsets including the backward
                // NaN branch. All three exits must end in a leaf return.
                let target = |pc: usize| {
                    let offset = (code[pc] >> 5) & 0x7_FFFF;
                    (pc + usize::try_from(offset).unwrap()) & 0x7_FFFF
                };
                assert_eq!(target(zero - 1), classify);
                assert_eq!(target(classify + 2), convert);
                assert_eq!(target(classify + 5), zero);
                for end in [classify, convert, len] {
                    assert_eq!(code[end - 1], 0xD65F_03C0);
                }
                if signed {
                    let tbz = code[len - 4];
                    assert_eq!((tbz >> 31) * 32 + ((tbz >> 19) & 31), if double { 63 } else { 31 });
                    assert_eq!((tbz >> 5) & 0x3FFF, 3);
                }
            }
        }
    }
}
