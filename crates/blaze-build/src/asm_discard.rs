//! The register a discarded `asm!` output (`out(<reg>) _`) writes, as both builders (the walk's
//! walk/asm.rs and blaze-body-build's asm.rs) give it a type in the block: the whole register,
//! so all of it counts as written (the Reference, "Register operands" and "Register names").
//!
//! AArch64: `reg` and `x`/`w` registers (and `lr`) are 64 bits; `vreg`, `vreg_low16` and
//! `v`/`q`/`d`/`s`/`h`/`b` registers 128. x86-64: `reg`, `reg_abcd`, `reg_byte` and the
//! general registers (`rax`..`r15` in each width) are 64 bits; `xmm_reg` and `xmm0`..`xmm15`
//! 128. Any other class or name is `None`, which the builders refuse by name.

use blaze_lir::builder::RegKind;

/// How much of a register a discarded output writes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Discarded {
    /// A 64-bit general register: an `i64`.
    Word,
    /// A 128-bit vector register: a `<2 x i64>`.
    Vector,
}

/// The register `reg` (a class when `kind` says so) of a discarded output on x86-64
/// (`x86_64`) or AArch64.
pub fn discarded(x86_64: bool, reg: &str, kind: RegKind) -> Option<Discarded> {
    match (x86_64, kind) {
        (false, RegKind::Class) => match reg {
            "reg" => Some(Discarded::Word),
            "vreg" | "vreg_low16" => Some(Discarded::Vector),
            _ => None,
        },
        (false, RegKind::Reg) => match reg.as_bytes().first() {
            _ if reg == "lr" => Some(Discarded::Word),
            Some(b'x' | b'w') => Some(Discarded::Word),
            Some(b'v' | b'q' | b'd' | b's' | b'h' | b'b') => Some(Discarded::Vector),
            _ => None,
        },
        (true, RegKind::Class) => match reg {
            "reg" | "reg_abcd" | "reg_byte" => Some(Discarded::Word),
            "xmm_reg" => Some(Discarded::Vector),
            _ => None,
        },
        (true, RegKind::Reg) => match reg {
            _ if reg.starts_with("xmm") => Some(Discarded::Vector),
            "ax" | "cx" | "dx" | "si" | "di" | "al" | "cl" | "dl" | "sil" | "dil" => Some(Discarded::Word),
            _ if reg.starts_with('r') || reg.starts_with('e') => Some(Discarded::Word),
            _ => None,
        },
    }
}
