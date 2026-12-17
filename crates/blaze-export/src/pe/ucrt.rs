//! Windows ARM64 wrappers for CRT functions implemented inline in the SDK.
//! The PE writer resolves each call through its import table. The JIT uses
//! the same instructions with calls to the pinned UCRT module.

use blaze_code::a64::{self, Reg};

use super::Arm64Saves;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Shim {
    Printf,
    Fprintf,
    Snprintf,
    Vsnprintf,
    Ldexpf,
    Frexpf,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Inst {
    Word(u32),
    Call(&'static str),
}

impl Shim {
    /// The hosted runtime keeps one slot per wrapper for the entire run.
    pub const COUNT: usize = 6;

    pub fn named(name: &str) -> Option<Self> {
        match name {
            "printf" => Some(Self::Printf),
            "fprintf" => Some(Self::Fprintf),
            "snprintf" => Some(Self::Snprintf),
            "vsnprintf" => Some(Self::Vsnprintf),
            "ldexpf" => Some(Self::Ldexpf),
            "frexpf" => Some(Self::Frexpf),
            _ => None,
        }
    }

    pub(super) fn saves(self) -> Arm64Saves {
        match self {
            Self::Printf | Self::Fprintf | Self::Snprintf => Arm64Saves::Variadic,
            Self::Vsnprintf | Self::Ldexpf | Self::Frexpf => Arm64Saves::Pairs(0),
        }
    }

    pub fn emit(self, emit: &mut impl FnMut(Inst)) {
        use self::Inst::{Call, Word};

        const X0: Reg = Reg::new(0);
        const X1: Reg = Reg::new(1);
        const X2: Reg = Reg::new(2);
        const X3: Reg = Reg::new(3);
        const X4: Reg = Reg::new(4);
        const X5: Reg = Reg::new(5);

        let saves = self.saves();
        if saves == Arm64Saves::Variadic {
            // Windows ARM64 passes even floating-point varargs in x0..x7.
            // Their homes end exactly at the caller's SP, so va_list walks
            // seamlessly from the last register to the first stacked argument.
            emit(Word(a64::stp_pre(Reg::FP, Reg::LR, Reg::SP, -80).expect("variadic frame")));
            emit(Word(a64::MOV_FP_SP));
            for pair in 0u8..4 {
                let home = a64::stp(Reg::new(2 * pair), Reg::new(2 * pair + 1), Reg::FP, 16 * (1 + i32::from(pair)));
                emit(Word(home.expect("variadic register home")));
            }
        } else {
            emit(Word(a64::STP_FP_LR));
            emit(Word(a64::MOV_FP_SP));
        }

        match self {
            Self::Printf | Self::Fprintf => {
                // __stdio_common_vfprintf(0, stream, format, NULL, args)
                if self == Self::Printf {
                    emit(Word(a64::movz_w(X0, 1, 0))); // stdout
                    emit(Call("__acrt_iob_func"));
                    emit(Word(0xF940_0BA2)); // ldr x2, [fp, #16] (saved format)
                    emit(Word(0x9100_63A4)); // add x4, fp, #24 (first vararg in x1)
                } else {
                    emit(Word(a64::mov(X2, X1)));
                    emit(Word(0x9100_83A4)); // add x4, fp, #32 (first vararg in x2)
                }
                emit(Word(a64::mov(X1, X0)));
                emit(Word(a64::mov(X0, Reg::ZR)));
                emit(Word(a64::mov(X3, Reg::ZR)));
                emit(Call("__stdio_common_vfprintf"));
            }
            Self::Snprintf | Self::Vsnprintf => {
                // __stdio_common_vsprintf(options, buf, size, format, NULL, args)
                if self == Self::Snprintf {
                    emit(Word(0x9100_A3A5)); // add x5, fp, #40 (first vararg in x3)
                } else {
                    emit(Word(a64::mov(X5, X3))); // explicit va_list
                }
                emit(Word(a64::mov(X3, X2)));
                emit(Word(a64::mov(X2, X1)));
                emit(Word(a64::mov(X1, X0)));
                emit(Word(a64::movz(X0, 2, 0))); // _CRT_INTERNAL_PRINTF_STANDARD_SNPRINTF_BEHAVIOR
                emit(Word(a64::mov(X4, Reg::ZR)));
                emit(Call("__stdio_common_vsprintf"));
                // The SDK maps every negative result to -1. Truncation still
                // returns the required length, including for a zero-size buffer.
                emit(Word(0x7100_001F)); // cmp w0, #0
                emit(Word(0x5A9F_A000)); // csinv w0, w0, wzr, ge
            }
            Self::Ldexpf | Self::Frexpf => {
                // Nonvariadic FP and integer argument registers are independent.
                // Keep the exponent in w0 or the exponent pointer in x0.
                emit(Word(0x1E22_C000)); // fcvt d0, s0
                emit(Call(if self == Self::Ldexpf { "ldexp" } else { "frexp" }));
                emit(Word(0x1E62_4000)); // fcvt s0, d0
            }
        }

        // SP never moved after the frame was established.
        emit(Word(saves.pop_fp_lr()));
        emit(Word(a64::RET));
    }
}
