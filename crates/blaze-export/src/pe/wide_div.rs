//! Windows ARM64 has no system DLL exports for `__{u,}{div,mod}ti3`.
//! Blaze calls these leaves with (lo, hi) in (x0, x1) and (x2, x3) and takes
//! the result in (x0, x1). The caller handles division by zero and overflow.

/// Emit one leaf using only x0..x9. Branches stay within each optional block
/// or target its end, so the common loop has the same encoding in all four.
pub(super) fn div_rem(signed: bool, remainder: bool, emit: &mut impl FnMut(u32)) {
    if signed {
        // Save the result sign before converting both operands to magnitudes.
        // Unsigned magnitudes also represent the absolute value of i128::MIN.
        if remainder {
            emit(0xAA01_03E9); // mov x9, x1
        } else {
            emit(0xCA03_0029); // eor x9, x1, x3
        }
        emit(0xB6F8_0061); // tbz x1, #63, .+12
        emit(0xEB00_03E0); // negs x0, x0
        emit(0xDA01_03E1); // ngc x1, x1
        emit(0xB6F8_0063); // tbz x3, #63, .+12
        emit(0xEB02_03E2); // negs x2, x2
        emit(0xDA03_03E3); // ngc x3, x3
    }

    // Use hardware division if both magnitudes fit in one word.
    emit(0xAA1F_03E5); // mov x5, xzr
    emit(0xAA03_0024); // orr x4, x1, x3
    emit(0xB500_00A4); // cbnz x4, wide
    emit(0x9AC2_0806); // udiv x6, x0, x2
    emit(0x9B02_80C4); // msub x4, x6, x2, x0
    emit(0xAA06_03E0); // mov x0, x6
    emit(0x1400_000E); // b result

    // wide: shift one dividend bit into the remainder x5:x4 per iteration.
    // After k bits the remainder is below 2^k, so the last shift still fits.
    emit(0xAA1F_03E4); // mov x4, xzr
    emit(0x5280_1008); // mov w8, #128
    emit(0xAB00_0000); // loop: adds x0, x0, x0
    emit(0xBA01_0021); // adcs x1, x1, x1
    emit(0xBA04_0084); // adcs x4, x4, x4
    emit(0x9A05_00A5); // adc x5, x5, x5

    // Keep the difference iff subtraction did not borrow. Append that carry
    // as the next quotient bit in the space vacated by the dividend.
    emit(0xEB02_0086); // subs x6, x4, x2
    emit(0xFA03_00A7); // sbcs x7, x5, x3
    emit(0x9A84_20C4); // csel x4, x6, x4, hs
    emit(0x9A85_20E5); // csel x5, x7, x5, hs
    emit(0x9A1F_0000); // adc x0, x0, xzr
    emit(0x7100_0508); // subs w8, w8, #1
    emit(0x54FF_FEC1); // b.ne loop

    // result: x1:x0 is the quotient and x5:x4 is the remainder.
    if remainder {
        emit(0xAA04_03E0); // mov x0, x4
        emit(0xAA05_03E1); // mov x1, x5
    }
    if signed {
        emit(0xB6F8_0069); // tbz x9, #63, .+12
        emit(0xEB00_03E0); // negs x0, x0
        emit(0xDA01_03E1); // ngc x1, x1
    }
    emit(0xD65F_03C0); // ret
}

#[cfg(test)]
mod tests {
    use super::div_rem;
    use blaze_code::a64::{self, Reg};

    #[test]
    fn both_division_paths_reach_the_selected_result() {
        for signed in [false, true] {
            for remainder in [false, true] {
                let mut words = [0u32; 33];
                let mut len = 0usize;
                div_rem(signed, remainder, &mut |word| {
                    words[len] = word;
                    len += 1;
                });
                let start = if signed { 7 } else { 0 };
                let body = &words[start..len];
                // Check the three fixed displacements against instruction boundaries.
                assert_eq!(a64::cond_target(body[2], 2 * 4), Some(7 * 4)); // wide
                assert_eq!(a64::cond_target(body[19], 19 * 4), Some(9 * 4)); // loop
                assert_eq!(a64::branch_target(body[6], 6 * 4), Some(20 * 4)); // result
                if remainder {
                    assert_eq!(body[20], a64::mov(Reg::new(0), Reg::new(4)));
                    assert_eq!(body[21], a64::mov(Reg::new(1), Reg::new(5)));
                }
                let end = if remainder { 22 } else { 20 };
                if signed {
                    let sign = if remainder { a64::mov(Reg::new(9), Reg::new(1)) } else { 0xCA03_0029 };
                    assert_eq!(words[0], sign);
                    assert_eq!(body[end], 0xB6F8_0069); // tbz x9, #63, ret
                }
                assert_eq!(body.len(), end + if signed { 4 } else { 1 });
                assert_eq!(body[body.len() - 1], a64::RET);
            }
        }
    }
}
