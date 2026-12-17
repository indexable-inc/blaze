//! `target_intrinsic` in the reference evaluator (THREADS.md D1).
//!
//! The four target intrinsics blaze builds (blaze-build `intrinsics::target::Target`, the one
//! home of the set; blaze-lir sits below blaze-build and cannot name it, so the names are
//! listed here and blaze-build's test runs this evaluator on what it builds) are the aarch64
//! barriers and hints: `isb`, `dmb`, `dsb` and `hint`. They order or pace the processor and
//! have no meaning in the evaluator's single-threaded abstract machine: each tier must equal
//! the evaluator in observable results, and none of the four changes a value or a byte of
//! memory. So each runs as no effect. Any other name is refused, never guessed.

use core::alloc::Allocator;

use super::{EvalError, Outcome, Run, Val};
use crate::Op;

#[cfg(test)]
mod tests;

/// The link names the evaluator runs as no effect: blaze-build `Target::link_name` of each of
/// `ALL`.
pub(super) const NO_EFFECT: [&[u8]; 4] = [b"llvm.aarch64.isb", b"llvm.aarch64.dmb", b"llvm.aarch64.dsb", b"llvm.aarch64.hint"];

/// Reflected IEEE 802.3 CRC-32 polynomial (`crc32b`/`crc32x`).
const CRC32_IEEE_POLY: u32 = 0xEDB8_8320;

/// Reflected Castagnoli CRC-32C polynomial (`crc32cb`/`crc32cx`).
const CRC32_CASTAGNOLI_POLY: u32 = 0x82F6_3B78;

/// Exact ARM ARM reflected CRC-32 step over `bits` LSB-first bits of `data`.
fn crc32_step(mut acc: u32, data: u64, bits: u32, poly: u32) -> u32 {
    for i in 0..bits {
        let bit = ((u64::from(acc) ^ (data >> i)) & 1) != 0;
        acc >>= 1;
        if bit {
            acc ^= poly;
        }
    }
    acc
}

impl<A: Allocator + Clone> Run<'_, '_, A> {
    /// Target intrinsic `inst`: one of [`NO_EFFECT`] does nothing and gives no value;
    /// AArch64 `FEAT_CRC32` intrinsics (`blaze.a64.crc32{,c}{b,x}`) execute exact ARM ARM
    /// reflected CRC-32 semantics; any other name is refused.
    pub(super) fn target_intrinsic(&mut self, inst: usize) -> Result<Result<Option<Val>, Outcome<A>>, EvalError> {
        let mut o = self.view.operands(inst);
        let name = self.view.intrinsic_name(o.intrinsic());
        if NO_EFFECT.contains(&name) {
            // Its operand (the immediate) is read so an unset value is still the verifier's error
            // it always is.
            for value in o.values().iter() {
                self.get(inst, value)?;
            }
            return Ok(Ok(None));
        }

        let crc_spec = match name {
            b"blaze.a64.crc32b" | b"llvm.aarch64.crc32b" => Some((8u32, 32u32, CRC32_IEEE_POLY)),
            b"blaze.a64.crc32h" | b"llvm.aarch64.crc32h" => Some((16u32, 32u32, CRC32_IEEE_POLY)),
            b"blaze.a64.crc32w" | b"llvm.aarch64.crc32w" => Some((32u32, 32u32, CRC32_IEEE_POLY)),
            b"blaze.a64.crc32x" | b"llvm.aarch64.crc32x" => Some((64u32, 32u32, CRC32_IEEE_POLY)),
            b"blaze.a64.crc32cb" | b"llvm.aarch64.crc32cb" | b"llvm.x86.sse42.crc32.32.8" => Some((8u32, 32u32, CRC32_CASTAGNOLI_POLY)),
            b"blaze.a64.crc32ch" | b"llvm.aarch64.crc32ch" | b"llvm.x86.sse42.crc32.32.16" => Some((16u32, 32u32, CRC32_CASTAGNOLI_POLY)),
            b"blaze.a64.crc32cw" | b"llvm.aarch64.crc32cw" | b"llvm.x86.sse42.crc32.32.32" => Some((32u32, 32u32, CRC32_CASTAGNOLI_POLY)),
            b"blaze.a64.crc32cx" | b"llvm.aarch64.crc32cx" => Some((64u32, 32u32, CRC32_CASTAGNOLI_POLY)),
            b"llvm.x86.sse42.crc32.64.64" => Some((64u32, 64u32, CRC32_CASTAGNOLI_POLY)),
            _ => None,
        };
        if let Some((bits, acc_bits, poly)) = crc_spec {
            let mut vals = o.values().iter();
            let (Some(crc_v), Some(data_v), None) = (vals.next(), vals.next(), vals.next()) else {
                return Err(EvalError::Unsupported {
                    inst,
                    op: Op::TargetIntrinsic,
                    what: "a CRC32 target intrinsic without exactly 2 integer arguments",
                });
            };
            let (crc_raw, crc_bits) = self.int(inst, crc_v)?;
            let (data_raw, data_bits) = self.int(inst, data_v)?;
            let data_ok = match bits {
                8 => data_bits == 8 || data_bits == 32,
                16 => data_bits == 16 || data_bits == 32,
                32 => data_bits == 32,
                _ => data_bits == 64,
            };
            let res_ok = self.width(inst)? == acc_bits;
            if crc_bits != acc_bits || !data_ok || !res_ok {
                return Err(EvalError::Unsupported {
                    inst,
                    op: Op::TargetIntrinsic,
                    what: "a CRC32 target intrinsic with unsupported operand or result width",
                });
            }
            let acc = crate::arith::low_u32(crc_raw);
            let data_mask = match bits {
                8 => 0xffu128,
                16 => 0xffffu128,
                32 => u128::from(u32::MAX),
                _ => u128::from(u64::MAX),
            };
            let Ok(data) = u64::try_from(data_raw & data_mask) else {
                return Err(self.refuse(inst, "CRC input beyond u64"));
            };
            let res = crc32_step(acc, data, bits, poly);
            return Ok(Ok(Some(Val::Int(u128::from(res)))));
        }

        if name == b"llvm.x86.ssse3.pshuf.b.128" {
            let mut vals = o.values().iter();
            let (Some(tbl_v), Some(mask_v), None) = (vals.next(), vals.next(), vals.next()) else {
                return Err(EvalError::Unsupported {
                    inst,
                    op: Op::TargetIntrinsic,
                    what: "`llvm.x86.ssse3.pshuf.b.128` without exactly 2 vector arguments",
                });
            };
            let (tbl, tbl_ty) = self.vec(inst, Op::TargetIntrinsic, tbl_v)?;
            let (mask, mask_ty) = self.vec(inst, Op::TargetIntrinsic, mask_v)?;
            let res_ty = self.result_ty(inst)?;
            if tbl_ty.lanes() != 16 || tbl_ty.elem().bits(64) != 8 || mask_ty != tbl_ty || res_ty != tbl_ty {
                return Err(EvalError::Unsupported {
                    inst,
                    op: Op::TargetIntrinsic,
                    what: "`llvm.x86.ssse3.pshuf.b.128` with non-`<16 x i8>` operand or result",
                });
            }
            let tbl_bytes = tbl.to_le_bytes();
            let mask_bytes = mask.to_le_bytes();
            let mut out = [0u8; 16];
            for (dest, m) in out.iter_mut().zip(mask_bytes) {
                if m & 0x80 == 0 {
                    *dest = *tbl_bytes.get(usize::from(m & 0x0f))
                        .ok_or_else(|| self.refuse(inst, "a shuffle lane outside the table"))?;
                }
            }
            return Ok(Ok(Some(Val::Int(u128::from_le_bytes(out)))));
        }

        Err(EvalError::Unsupported {
            inst,
            op: Op::TargetIntrinsic,
            what: "a target intrinsic other than `llvm.aarch64.{isb,dmb,dsb,hint}` (the instruction's row names it)",
        })
    }
}
