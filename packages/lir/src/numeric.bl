//! Numeric contract lowering and verification bridge for LIR floating-point operations.
//!
//! Translates a source-level numeric contract bitmask ([`NumericContractMask`], matching
//! `blaze_ty::numeric_contract::NumericContract::lir_fast_math_bits()`) onto LIR's per-instruction
//! [`Flags`] column for [`FlagClass::Float`] operations only:
//!
//! - [`apply_numeric_contract`]: unions a contract's fast-math promise bits onto every
//!   [`FlagClass::Float`] instruction while leaving integer, pointer, memory, atomic, and control
//!   flag classes completely untouched.
//! - [`strip_fast_math_promises`]: strictening / promise-drop refinement pass that clears
//!   [`Flags::FAST`] from every [`FlagClass::Float`] instruction (always a sound refinement, as
//!   every bit in [`FlagClass::Float`] is a [`crate::FlagKind::Promise`]).
//! - [`verify_float_contract`]: verifies that no [`FlagClass::Float`] instruction carries any
//!   fast-math promise bit outside an allowed [`NumericContractMask`].

use core::{alloc::Allocator, fmt};

use crate::{
    flags::{FlagClass, Flags, Shown},
    func::{Func, View},
    op::Op,
};

/// LIR fast-math promise bitmask lowered from a source-level numeric contract.
///
/// Its bit layout matches `blaze_ty::numeric_contract::NumericContract::lir_fast_math_bits()` and
/// [`Flags`]'s [`FlagClass::Float`] promise bits (`0x7f` = [`Flags::FAST`]):
///
/// - bit 0: [`Flags::NNAN`]
/// - bit 1: [`Flags::NINF`]
/// - bit 2: [`Flags::NSZ`]
/// - bit 3: [`Flags::ARCP`]
/// - bit 4: [`Flags::CONTRACT`]
/// - bit 5: [`Flags::AFN`]
/// - bit 6: [`Flags::REASSOC`]
///
/// Reserved bit 7 is always masked to `0`, so every `NumericContractMask` converts cleanly into a
/// valid [`FlagClass::Float`] flag byte.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
#[repr(transparent)]
pub struct NumericContractMask {
    bits: u8,
}

impl NumericContractMask {
    /// Strict IEEE-754 semantics: zero fast-math promises permitted (`0x00`).
    pub const STRICT: Self = Self { bits: 0 };

    /// Reassociative floating-point arithmetic and FMA contraction (`REASSOC | CONTRACT`).
    pub const REASSOCIATIVE: Self = Self {
        bits: Flags::REASSOC.bits() | Flags::CONTRACT.bits(),
    };

    /// Tensor-core numeric contract (`NNAN | NINF | NSZ | CONTRACT | AFN | REASSOC`).
    pub const TENSOR_CORE: Self = Self {
        bits: Flags::NNAN.bits()
            | Flags::NINF.bits()
            | Flags::NSZ.bits()
            | Flags::CONTRACT.bits()
            | Flags::AFN.bits()
            | Flags::REASSOC.bits(),
    };

    /// Constructs a mask from raw fast-math bits, masking with [`Flags::FAST`] (`0x7f`).
    #[inline]
    pub const fn from_fast_math_bits(bits: u8) -> Self {
        Self {
            bits: bits & Flags::FAST.bits(),
        }
    }

    /// Returns the raw masked fast-math bits (`bits & 0x7f`).
    #[inline]
    pub const fn bits(self) -> u8 {
        self.bits
    }

    /// Converts this contract mask cleanly into [`Flags`] float promise bits.
    #[inline]
    pub const fn to_flags(self) -> Flags {
        Flags(self.bits & Flags::FAST.bits())
    }

    /// Whether floating-point reassociation ([`Flags::REASSOC`]) is permitted.
    #[inline]
    pub const fn allows_reassociate(self) -> bool {
        self.to_flags().contains(Flags::REASSOC)
    }

    /// Whether floating-point contraction ([`Flags::CONTRACT`], e.g. FMA fusion) is permitted.
    #[inline]
    pub const fn allows_contract(self) -> bool {
        self.to_flags().contains(Flags::CONTRACT)
    }

    /// Whether approximate math function lowering ([`Flags::AFN`]) is permitted.
    #[inline]
    pub const fn allows_approx_fn(self) -> bool {
        self.to_flags().contains(Flags::AFN)
    }
}

const _: () = assert!(Flags::FAST.bits() == 0x7f);
const _: () = assert!(NumericContractMask::STRICT.bits() == 0);
const _: () = assert!(
    NumericContractMask::REASSOCIATIVE.bits() == (Flags::REASSOC.bits() | Flags::CONTRACT.bits())
);
const _: () = assert!(
    NumericContractMask::TENSOR_CORE.bits()
        == (Flags::NNAN.bits()
            | Flags::NINF.bits()
            | Flags::NSZ.bits()
            | Flags::CONTRACT.bits()
            | Flags::AFN.bits()
            | Flags::REASSOC.bits())
);

/// Summary counts returned by [`apply_numeric_contract`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct NumericPassStats {
    /// Number of [`FlagClass::Float`] instructions that gained at least one new fast-math bit.
    pub float_ops_annotated: u32,
    /// Total number of individual fast-math flag bits newly added across all float instructions.
    pub flags_added: u32,
    /// Number of instructions skipped because their [`FlagClass`] is not [`FlagClass::Float`].
    pub non_float_ops_skipped: u32,
}

/// Violation reported by [`verify_float_contract`] when a [`FlagClass::Float`] instruction carries
/// fast-math promise bits outside the permitted [`NumericContractMask`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct FloatContractViolation {
    /// Index of the violating [`FlagClass::Float`] instruction in `func.ops`.
    pub inst: u32,
    /// Fast-math promise bits present on `inst` that are not permitted by `allowed`.
    pub forbidden: Flags,
}

impl fmt::Display for FloatContractViolation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "float instruction v{} carries forbidden fast-math flags ({:#04x}{})",
            self.inst,
            self.forbidden.bits(),
            Shown {
                class: FlagClass::Float,
                flags: self.forbidden,
            },
        )
    }
}

impl core::error::Error for FloatContractViolation {}

/// Applies `contract`'s fast-math promise bits to every [`FlagClass::Float`] instruction in `func`
/// by unioning `contract.to_flags()` into `func.flags[i]`.
///
/// Only instructions with `op.info().flags == FlagClass::Float` are modified; integer, pointer,
/// memory, atomic, and control-flow instructions are skipped so their flag bits are never
/// corrupted.
pub fn apply_numeric_contract<A: Allocator>(
    func: &mut Func<A>,
    contract: NumericContractMask,
) -> NumericPassStats {
    let mut stats = NumericPassStats::default();
    let contract_flags = contract.to_flags();
    for (&byte, flags) in func.ops.iter().zip(func.flags.iter_mut()) {
        let Some(op) = Op::from_byte(byte) else {
            stats.non_float_ops_skipped = stats.non_float_ops_skipped.saturating_add(1);
            continue;
        };
        if op.info().flags != FlagClass::Float {
            stats.non_float_ops_skipped = stats.non_float_ops_skipped.saturating_add(1);
            continue;
        }
        let before = Flags(*flags);
        let after = before.union(contract_flags);
        let added = after.bits() & !before.bits();
        if added != 0 {
            *flags = after.bits();
            stats.float_ops_annotated = stats.float_ops_annotated.saturating_add(1);
            stats.flags_added = stats.flags_added.saturating_add(added.count_ones());
        }
    }
    stats
}

/// Strictening / promise-drop refinement pass: drops [`Flags::FAST`] on every [`FlagClass::Float`]
/// instruction in `func`, leaving all non-float flags untouched.
///
/// Because every bit of [`FlagClass::Float`] is a [`crate::FlagKind::Promise`], clearing them
/// refines the function's semantics. Returns the number of float instructions whose flags changed.
pub fn strip_fast_math_promises<A: Allocator>(func: &mut Func<A>) -> u32 {
    let mut stripped = 0u32;
    for (&byte, flags) in func.ops.iter().zip(func.flags.iter_mut()) {
        let Some(op) = Op::from_byte(byte) else {
            continue;
        };
        if op.info().flags != FlagClass::Float {
            continue;
        }
        let before = Flags(*flags);
        let after = before.without(Flags::FAST);
        if after != before {
            *flags = after.bits();
            stripped = stripped.saturating_add(1);
        }
    }
    stripped
}

/// Verifies that no [`FlagClass::Float`] instruction in `func` carries any fast-math promise bit
/// outside `allowed.to_flags()`.
///
/// Returns `Ok(())` if every float instruction complies, or `Err(FloatContractViolation { inst,
/// forbidden })` naming the first violating float instruction and its disallowed bits.
pub fn verify_float_contract(
    func: &View<'_>,
    allowed: NumericContractMask,
) -> Result<(), FloatContractViolation> {
    let allowed_bits = allowed.to_flags().bits();
    for (i, (&byte, &flags)) in func.ops.iter().zip(func.flags.iter()).enumerate() {
        let Some(op) = Op::from_byte(byte) else {
            continue;
        };
        if op.info().flags != FlagClass::Float {
            continue;
        }
        let forbidden_bits = flags & !allowed_bits;
        if forbidden_bits != 0 {
            return Err(FloatContractViolation {
                inst: u32::try_from(i).unwrap_or(crate::func::NONE),
                forbidden: Flags(forbidden_bits),
            });
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use core::fmt::Write as _;

    use blaze_own::testing::TestHeap;

    use super::{
        FloatContractViolation, NumericContractMask, NumericPassStats, apply_numeric_contract,
        strip_fast_math_promises, verify_float_contract,
    };
    use crate::{
        tests::{must_err_msg, must_ok_msg},
        builder::{Builder, Full, Param, Variadic},
        flags::Flags,
        func::{BlockKind, Conv, Func},
        op::Op,
        ty::Ty,
        verify::verify_in,
    };

    /// Mixed integer + float test function:
    /// - v0..=v3: params `(i32, i32, f32, f32)` (`FlagClass::None`)
    /// - v4: `add.nsw i32` (`FlagClass::Wrap`, `NSW` — shares bit 0 with `NNAN`)
    /// - v5: `mul.nsw.nuw i32` (`FlagClass::Wrap`, `NSW | NUW` — shares bits 0..2 with `NNAN | NINF`)
    /// - v6: `sitofp f32` (`FlagClass::None`)
    /// - v7: `fmul f32` (`FlagClass::Float`)
    /// - v8: `fadd f32` (`FlagClass::Float`)
    /// - v9: `fma f32` (`FlagClass::Float`)
    /// - v10: `return f32` (`FlagClass::None`)
    fn build_mixed_int_float_func(float_flags: Flags) -> Func<TestHeap> {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[
                Param::of(Ty::I32),
                Param::of(Ty::I32),
                Param::of(Ty::F32),
                Param::of(Ty::F32),
            ],
            &[Param::of(Ty::F32)],
        );
        b.set_signature(sig);

        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let i0 = b.param(Ty::I32);
        let i1 = b.param(Ty::I32);
        let f0 = b.param(Ty::F32);
        let f1 = b.param(Ty::F32);

        let i_sum = b.binary(Op::Add, Flags::NSW, i0, i1);
        let i_prod = b.binary(Op::Mul, Flags::NSW | Flags::NUW, i_sum, i1);
        let f_from_i = b.convert(Op::SitoFp, Flags::NONE, Ty::F32, i_prod);

        let f_prod = b.binary(Op::Fmul, float_flags, f0, f1);
        let f_sum = b.binary(Op::Fadd, float_flags, f_prod, f_from_i);
        let f_acc = b.ternary(Op::Fma, float_flags, f_sum, f0, f1);
        b.ret(&[f_acc]);

        must_ok_msg(b.finish(), "valid mixed int/float LIR function")
    }

    #[test]
    fn mask_constants_and_predicates_match_flags_layout() {
        assert_eq!(NumericContractMask::default(), NumericContractMask::STRICT);
        assert_eq!(NumericContractMask::STRICT.to_flags(), Flags::NONE);
        assert!(!NumericContractMask::STRICT.allows_reassociate());
        assert!(!NumericContractMask::STRICT.allows_contract());
        assert!(!NumericContractMask::STRICT.allows_approx_fn());

        assert_eq!(
            NumericContractMask::REASSOCIATIVE.to_flags(),
            Flags::REASSOC | Flags::CONTRACT,
        );
        assert!(NumericContractMask::REASSOCIATIVE.allows_reassociate());
        assert!(NumericContractMask::REASSOCIATIVE.allows_contract());
        assert!(!NumericContractMask::REASSOCIATIVE.allows_approx_fn());

        let expected_tensor = Flags::NNAN
            | Flags::NINF
            | Flags::NSZ
            | Flags::CONTRACT
            | Flags::AFN
            | Flags::REASSOC;
        assert_eq!(NumericContractMask::TENSOR_CORE.to_flags(), expected_tensor);
        assert!(NumericContractMask::TENSOR_CORE.allows_reassociate());
        assert!(NumericContractMask::TENSOR_CORE.allows_contract());
        assert!(NumericContractMask::TENSOR_CORE.allows_approx_fn());
        assert!(!NumericContractMask::TENSOR_CORE.to_flags().contains(Flags::ARCP));

        // Reserved bit 7 (0x80) is masked out by `from_fast_math_bits`.
        let masked = NumericContractMask::from_fast_math_bits(0xff);
        assert_eq!(masked.to_flags(), Flags::FAST);
        assert_eq!(masked.bits(), 0x7f);
    }

    #[test]
    fn apply_annotates_only_float_ops_and_preserves_integer_flags() {
        let mut func = build_mixed_int_float_func(Flags::NONE);
        must_ok_msg(verify_in(func.view(), TestHeap), "initial LIR verifies");

        // Applying STRICT is a no-op on float flags.
        let strict_stats = apply_numeric_contract(&mut func, NumericContractMask::STRICT);
        assert_eq!(
            strict_stats,
            NumericPassStats {
                float_ops_annotated: 0,
                flags_added: 0,
                non_float_ops_skipped: 8,
            },
        );
        assert_eq!(func.view().flags(4), Flags::NSW);
        assert_eq!(func.view().flags(5), Flags::NSW | Flags::NUW);
        assert_eq!(func.view().flags(7), Flags::NONE);
        assert_eq!(func.view().flags(8), Flags::NONE);
        assert_eq!(func.view().flags(9), Flags::NONE);

        // Applying REASSOCIATIVE adds REASSOC | CONTRACT (2 bits each) to all 3 float ops only.
        let reassoc_stats = apply_numeric_contract(&mut func, NumericContractMask::REASSOCIATIVE);
        assert_eq!(
            reassoc_stats,
            NumericPassStats {
                float_ops_annotated: 3,
                flags_added: 6,
                non_float_ops_skipped: 8,
            },
        );
        must_ok_msg(verify_in(func.view(), TestHeap), "LIR verifies after apply_numeric_contract");

        // Integer NSW / NUW flags and non-float ops remain completely untouched.
        assert_eq!(func.view().flags(4), Flags::NSW);
        assert_eq!(func.view().flags(5), Flags::NSW | Flags::NUW);
        assert_eq!(func.view().flags(6), Flags::NONE);
        assert_eq!(func.view().flags(10), Flags::NONE);

        // Float ops carry REASSOC | CONTRACT.
        let expected_float = NumericContractMask::REASSOCIATIVE.to_flags();
        assert_eq!(func.view().flags(7), expected_float);
        assert_eq!(func.view().flags(8), expected_float);
        assert_eq!(func.view().flags(9), expected_float);

        // Re-applying the same contract is idempotent (0 new bits).
        let repeat_stats = apply_numeric_contract(&mut func, NumericContractMask::REASSOCIATIVE);
        assert_eq!(
            repeat_stats,
            NumericPassStats {
                float_ops_annotated: 0,
                flags_added: 0,
                non_float_ops_skipped: 8,
            },
        );

        // Upgrading to TENSOR_CORE adds only the 4 newly enabled bits (NNAN, NINF, NSZ, AFN) x 3.
        let tensor_stats = apply_numeric_contract(&mut func, NumericContractMask::TENSOR_CORE);
        assert_eq!(
            tensor_stats,
            NumericPassStats {
                float_ops_annotated: 3,
                flags_added: 12,
                non_float_ops_skipped: 8,
            },
        );
        must_ok_msg(verify_in(func.view(), TestHeap), "LIR verifies after TENSOR_CORE upgrade");
        assert_eq!(func.view().flags(4), Flags::NSW);
        assert_eq!(func.view().flags(5), Flags::NSW | Flags::NUW);
    }

    #[test]
    fn strip_fast_math_promises_refines_floats_without_touching_integers() {
        let mut func = build_mixed_int_float_func(Flags::NONE);
        must_ok_msg(verify_in(func.view(), TestHeap), "initial LIR verifies");

        apply_numeric_contract(&mut func, NumericContractMask::TENSOR_CORE);
        must_ok_msg(verify_in(func.view(), TestHeap), "annotated LIR verifies");

        let stripped = strip_fast_math_promises(&mut func);
        assert_eq!(stripped, 3);
        must_ok_msg(verify_in(func.view(), TestHeap), "stripped LIR verifies");

        // All float ops are back to strict IEEE-754 (`Flags::NONE`).
        assert_eq!(func.view().flags(7), Flags::NONE);
        assert_eq!(func.view().flags(8), Flags::NONE);
        assert_eq!(func.view().flags(9), Flags::NONE);

        // Integer NSW / NUW promises were never touched despite overlapping bit positions.
        assert_eq!(func.view().flags(4), Flags::NSW);
        assert_eq!(func.view().flags(5), Flags::NSW | Flags::NUW);

        // Stripping again is a no-op.
        assert_eq!(strip_fast_math_promises(&mut func), 0);
        assert_eq!(verify_float_contract(&func.view(), NumericContractMask::STRICT), Ok(()));
    }

    #[test]
    fn verify_float_contract_accepts_compliant_and_rejects_forbidden_reassoc() {
        let mut func = build_mixed_int_float_func(Flags::NONE);

        // Strict function passes STRICT, REASSOCIATIVE, and TENSOR_CORE.
        assert_eq!(verify_float_contract(&func.view(), NumericContractMask::STRICT), Ok(()));
        assert_eq!(
            verify_float_contract(&func.view(), NumericContractMask::REASSOCIATIVE),
            Ok(()),
        );
        assert_eq!(verify_float_contract(&func.view(), NumericContractMask::TENSOR_CORE), Ok(()));

        // Carry REASSOC on float ops: allowed by REASSOCIATIVE/TENSOR_CORE, rejected by STRICT.
        let reassoc_only = NumericContractMask::from_fast_math_bits(Flags::REASSOC.bits());
        apply_numeric_contract(&mut func, reassoc_only);
        must_ok_msg(verify_in(func.view(), TestHeap), "reassoc LIR verifies");

        assert_eq!(
            verify_float_contract(&func.view(), NumericContractMask::REASSOCIATIVE),
            Ok(()),
        );
        assert_eq!(verify_float_contract(&func.view(), NumericContractMask::TENSOR_CORE), Ok(()));

        let err = must_err_msg(
            verify_float_contract(&func.view(), NumericContractMask::STRICT),
            "STRICT must reject float op carrying REASSOC",
        );
        assert_eq!(
            err,
            FloatContractViolation {
                inst: 7,
                forbidden: Flags::REASSOC,
            },
        );

        // Verify Display formatting without heap allocation.
        struct StackBuf {
            bytes: [u8; 128],
            len: usize,
        }
        impl core::fmt::Write for StackBuf {
            fn write_str(&mut self, s: &str) -> core::fmt::Result {
                let rem = self.bytes.len().saturating_sub(self.len);
                let take = s.len().min(rem);
                self.bytes[self.len..self.len + take].copy_from_slice(&s.as_bytes()[..take]);
                self.len += take;
                Ok(())
            }
        }
        let mut buf = StackBuf { bytes: [0; 128], len: 0 };
        assert!(write!(&mut buf, "{err}").is_ok());
        let msg = must_ok_msg(core::str::from_utf8(&buf.bytes[..buf.len]), "utf8");
        assert!(msg.contains("v7"), "unexpected Display output: {msg}");
        assert!(msg.contains(".reassoc"), "unexpected Display output: {msg}");
    }

    #[test]
    fn numeric_contract_pass_is_deterministic() {
        let mut a = build_mixed_int_float_func(Flags::NONE);
        let mut b = build_mixed_int_float_func(Flags::NONE);

        let stats_a = apply_numeric_contract(&mut a, NumericContractMask::TENSOR_CORE);
        let stats_b = apply_numeric_contract(&mut b, NumericContractMask::TENSOR_CORE);

        assert_eq!(stats_a, stats_b);
        assert_eq!(a.flags.as_slice(), b.flags.as_slice());
        assert_eq!(a.ops.as_slice(), b.ops.as_slice());

        let stripped_a = strip_fast_math_promises(&mut a);
        let stripped_b = strip_fast_math_promises(&mut b);
        assert_eq!(stripped_a, stripped_b);
        assert_eq!(a.flags.as_slice(), b.flags.as_slice());
    }
}
