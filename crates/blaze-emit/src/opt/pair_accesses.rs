//! Post-allocation AArch64 load/store pairing within one machine block.
//! Keep the first load or the last store in place. Only the other access moves.

use crate::scalar::set_at;

use super::mfunc::{AddrMode, MFunc, MInstFlags, MOp, MReg, MemSize, PReg};
use super::mopt::{
    MOptStats, byte_ranges_overlap, flags_at, inst_defines_reg, inst_touches_reg, is_pairable_size,
    is_protected, legal_pair_offset, mark_deleted, op_at, ordered_block_range,
};
use super::mra::visit_op_defs;

const MAX_GAP: usize = 12;
const FORWARDING_WINDOW: usize = 16;

#[derive(Clone, Copy)]
struct PairAccess {
    reg: MReg,
    base: MReg,
    off: i32,
    size: MemSize,
    store: bool,
}

impl PairAccess {
    fn decode(op: MOp, flags: MInstFlags) -> Option<Self> {
        let access = if let MOp::Ldr { dst, addr: AddrMode::BaseOff { base, off }, size, signed: false } = op {
            Self { reg: dst, base, off, size, store: false }
        } else if let MOp::Str { src, addr: AddrMode::BaseOff { base, off }, size } = op {
            Self { reg: src, base, off, size, store: true }
        } else {
            return None;
        };
        // The opcode supplies one effect even when its flag is absent. An
        // opposite flag therefore describes an access we cannot move.
        let opposite = if access.store { MInstFlags::MEM_READ } else { MInstFlags::MEM_WRITE };
        if flags.contains(opposite) || !is_pairable_size(access.size) {
            return None;
        }
        access.base.as_phys()?.gpr_or_sp_enc()?;
        let reg = access.reg.as_phys()?;
        if access.size.is_fp_or_vec() {
            reg.vec_enc()?;
        } else {
            reg.gpr_or_zr_enc()?;
        }
        Some(access)
    }

    fn pair(self, other: Self) -> Option<MOp> {
        // Check `self.reg == self.base` before sorting by offset: if the first executed load
        // overwrites `base`, the second load reads from the updated pointer.
        // Never pair two 16-byte stores (`str q + str q -> stp q`): 32-byte `stp q` stalls
        // partial 16-byte `ldr q` store-to-load forwarding and can split 64-byte cache lines
        // on Apple Silicon.
        if self.store != other.store
            || self.base != other.base
            || self.size != other.size
            || (self.store && self.size == MemSize::Q128)
            || (!self.store && (self.reg == other.reg || self.reg == self.base))
        {
            return None;
        }
        let elem = i32::try_from(self.size.byte_size()).ok()?;
        let (low, high) = if self.off.checked_add(elem) == Some(other.off) {
            (self, other)
        } else if other.off.checked_add(elem) == Some(self.off) {
            (other, self)
        } else {
            return None;
        };
        let off = legal_pair_offset(low.off, self.size)?;
        let base = self.base;
        let size = self.size;
        Some(if self.store {
            MOp::Stp {
                src0: low.reg, src1: high.reg, base, off, size, post_idx: false, pre_idx: false,
            }
        } else {
            MOp::Ldp {
                dst0: low.reg, dst1: high.reg, base, off, size, post_idx: false, pre_idx: false,
            }
        })
    }

    // The forward scan already checked memory effects and base stability.
    // Only now do we know which destination would be defined early.
    fn can_hoist(self, func: &MFunc<'_>, start: usize, i: usize, j: usize, pair: MOp) -> bool {
        let MOp::Ldp { base, off, size, .. } = pair else { return false };
        self.reg != MReg::P(PReg::FP)
            && !(i + 1..j).any(|k| inst_touches_reg(func, k, self.reg))
            && !partial_store(func, start, i, base, i32::from(off), 2 * size.byte_size())
    }
}

/// Classify effects even when an instruction has no memory flags. New opcodes
/// must explicitly opt into motion here.
fn can_cross(op: MOp) -> bool {
    match op {
        // Even a plain read can fault before the load we would hoist.
        MOp::Ldr { .. } | MOp::Ldp { .. } => false,
        MOp::Str { .. } | MOp::Stp { .. } | MOp::Ldar { .. } | MOp::Stlr { .. } | MOp::LseRmw { .. } | MOp::LseCas { .. }
        | MOp::Ldxr { .. } | MOp::Stxr { .. } | MOp::Prfm { .. } | MOp::RawWord { .. } | MOp::ParallelCopy { .. }
        | MOp::Bl | MOp::Blr { .. } | MOp::BExt | MOp::B { .. } | MOp::Br { .. } | MOp::BCond { .. } | MOp::Cbz { .. }
        | MOp::Cbnz { .. } | MOp::Tbz { .. } | MOp::Tbnz { .. } | MOp::Ret | MOp::Brk { .. } | MOp::Udf => false,
        MOp::Mov { .. } | MOp::MovImm { .. } | MOp::MovSp { .. } | MOp::AddImm { .. } | MOp::SubImm { .. }
        | MOp::AddReg { .. } | MOp::SubReg { .. } | MOp::AddExt { .. } | MOp::SubExt { .. } | MOp::LogicalImm { .. }
        | MOp::LogicalReg { .. } | MOp::Mvn { .. } | MOp::ShiftVar { .. } | MOp::Ubfm { .. } | MOp::Sbfm { .. }
        | MOp::Bfxil { .. } | MOp::Extr { .. } | MOp::Rbit { .. } | MOp::Clz { .. } | MOp::Rev { .. } | MOp::Mul { .. }
        | MOp::Madd { .. } | MOp::Msub { .. } | MOp::Umulh { .. } | MOp::Smulh { .. } | MOp::CarryAddSub { .. }
        | MOp::Udiv { .. } | MOp::Sdiv { .. } | MOp::Umin { .. } | MOp::Umax { .. } | MOp::Smin { .. } | MOp::Smax { .. }
        | MOp::CmpImm { .. } | MOp::CmpReg { .. } | MOp::TstImm { .. } | MOp::TstReg { .. } | MOp::CcmpImm { .. }
        | MOp::CcmpReg { .. } | MOp::Csel { .. } | MOp::Csinc { .. } | MOp::Csinv { .. } | MOp::Csneg { .. }
        | MOp::FpAlu { .. } | MOp::FpCmp { .. } | MOp::Fcsel { .. } | MOp::VecAlu { .. } | MOp::Adrp { .. }
        | MOp::AddLo12 { .. } | MOp::AdrTable { .. } | MOp::Crc32 { .. } | MOp::Sha256H { .. } | MOp::Sha256H2 { .. }
        | MOp::Sha256Su0 { .. } | MOp::Sha256Su1 { .. } | MOp::Nop => true,
    }
}

fn motion_barrier(func: &MFunc<'_>, i: usize) -> bool {
    let flags = flags_at(func, i);
    is_protected(func, i)
        || flags.contains(MInstFlags::CALL)
        || flags.contains(MInstFlags::TERMINATOR)
        || flags.contains(MInstFlags::MEM_BARRIER)
        || flags.contains(MInstFlags::MAY_TRAP)
        || flags.contains(MInstFlags::MEM_READ.union(MInstFlags::MEM_WRITE))
}

/// Apple cores can stall when only part of an LDP can forward from a recent
/// store. Register equality proves a common origin only until the next def.
/// Count surviving instructions so earlier fusions cannot hide a store.
fn partial_store(func: &MFunc<'_>, start: usize, i: usize, base: MReg, off: i32, bytes: u32) -> bool {
    let mut unchanged = true;
    let mut remaining = FORWARDING_WINDOW;
    for k in (start..i).rev() {
        let op = op_at(func, k);
        let flags = flags_at(func, k);
        if flags.contains(MInstFlags::CALL) || flags.contains(MInstFlags::MEM_BARRIER)
            || matches!(op, MOp::Bl | MOp::Blr { .. } | MOp::BExt | MOp::RawWord { is_mem_barrier: true, .. })
        {
            break;
        }
        if op == MOp::Nop && !is_protected(func, k) {
            continue;
        }
        let store = if let MOp::Str { addr: AddrMode::BaseOff { base, off }, size, .. } = op {
            Some((base, off, size.byte_size()))
        } else if let MOp::Stp { base, off, size, post_idx: false, pre_idx: false, .. } = op {
            Some((base, i32::from(off), 2 * size.byte_size()))
        } else if let MOp::Str { size, .. } = op {
            if size.byte_size() < bytes { return true; }
            None
        } else if let MOp::Stp { size, .. } = op {
            if 2 * size.byte_size() < bytes { return true; }
            None
        } else if flags.contains(MInstFlags::MEM_WRITE)
            || matches!(op, MOp::RawWord { .. } | MOp::Stlr { .. } | MOp::Stxr { .. }
                | MOp::LseRmw { .. } | MOp::LseCas { .. })
        {
            return true;
        } else {
            None
        };
        if let Some((other, at, width)) = store {
            let hazard = if unchanged && other == base {
                byte_ranges_overlap(at, width, off, bytes) && (width < bytes || at != off)
            } else {
                width < bytes
            };
            if hazard {
                return true;
            }
        }
        remaining -= 1;
        if remaining == 0 {
            break;
        }
        unchanged = unchanged && !inst_defines_reg(func, k, base);
    }
    false
}

pub(super) fn pair_accesses(func: &mut MFunc<'_>, stats: &mut MOptStats) {
    for bi in 0..func.block_order.len() {
        let Some((_, start, end)) = ordered_block_range(func, bi) else { continue };
        for i in start..end {
            let Some(first) = PairAccess::decode(op_at(func, i), flags_at(func, i)) else { continue };
            if (first.store && first.size == MemSize::Q128)
                || motion_barrier(func, i)
                || (!first.store && (first.reg == first.base || first.reg == MReg::P(PReg::FP)))
            {
                continue;
            }
            for j in (i + 1)..end.min(i.saturating_add(MAX_GAP + 2)) {
                let op = op_at(func, j);
                if motion_barrier(func, j) {
                    break;
                }
                let flags = flags_at(func, j);
                let candidate = PairAccess::decode(op, flags).and_then(|second| {
                    let pair = first.pair(second)?;
                    (first.store || second.can_hoist(func, start, i, j, pair)).then_some(pair)
                });
                if let Some(pair) = candidate {
                    let (keep, remove) = if first.store { (j, i) } else { (i, j) };
                    let access = if first.store { MInstFlags::MEM_WRITE } else { MInstFlags::MEM_READ };
                    let flags = access.union(flags_at(func, keep)).union(flags_at(func, remove));
                    set_at(&mut func.ops, keep, pair);
                    set_at(&mut func.flags, keep, flags);
                    mark_deleted(func, remove);
                    stats.pairs_formed = stats.pairs_formed.saturating_add(1);
                    break;
                }
                if !can_cross(op) || flags.contains(MInstFlags::MEM_WRITE)
                    || flags.contains(MInstFlags::MEM_READ)
                {
                    break;
                }
                let mut clobber = false;
                visit_op_defs(&op, &func.copy_pairs, |dst| {
                    clobber |= dst == first.base || dst == MReg::SP || dst == MReg::P(PReg::FP)
                        || (first.store && dst == first.reg && dst != MReg::XZR);
                });
                if clobber {
                    break;
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::test_support::must_ok_msg;
    use super::{AddrMode, MFunc, MInstFlags, MOp, MOptStats, MReg, MemSize, pair_accesses};
    use crate::opt::mfunc::{DEFAULT_RET_LIVE_GPRS, MFuncOpts, mencode, mverify};
    use crate::opt::mopt::optimize_mfunc;
    use blaze_tier::Os;

    const A: MReg = MReg::gpr(0);
    const B: MReg = MReg::gpr(1);
    const BASE: MReg = MReg::gpr(2);
    const TMP: MReg = MReg::gpr(3);

    fn block(ops: &[MOp]) -> MFunc<'static> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut func = MFunc::new(MFuncOpts {
            os: Os::MacOs, is_ssa: false, ret_live_gprs: DEFAULT_RET_LIVE_GPRS, alloc,
        });
        let entry = func.new_block(false);
        func.begin_block(entry);
        for &op in ops {
            let flags = if matches!(op, MOp::Ldr { .. } | MOp::Ldp { .. }) {
                MInstFlags::MEM_READ
            } else if matches!(op, MOp::Str { .. } | MOp::Stp { .. }) {
                MInstFlags::MEM_WRITE
            } else {
                MInstFlags::NONE
            };
            func.push_inst(op, flags);
        }
        func.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        func.end_block(entry);
        func.rebuild_cfg(alloc);
        func
    }

    #[test]
    fn pairs_encode_in_address_order() {
        let alloc = blaze_own::testing::heap().alloc();
        // STP r0, r1, [x2]. Bit 22 selects LDP. Single accesses bottom out at -256.
        for (size, width, opcode) in [
            (MemSize::W32, 4, 0x2900_0440u32),
            (MemSize::X64, 8, 0xa900_0440),
            (MemSize::S32, 4, 0x2d00_0440),
            (MemSize::D64, 8, 0x6d00_0440),
            (MemSize::Q128, 16, 0xad00_0440),
        ] {
            let negative = if width == 4 { (-256, 0x0020_0000) } else { (-width, 0x003f_8000) };
            for (off, bits) in [negative, (63 * width, 0x001f_8000)] {
                let modes: &[bool] = if size == MemSize::Q128 { &[true] } else { &[false, true] };
                for &load in modes {
                    let access = |r, off| {
                        let reg = if size.is_fp_or_vec() { MReg::vec(r) } else { MReg::gpr(r) };
                        let addr = AddrMode::BaseOff { base: BASE, off };
                        if load {
                            MOp::Ldr { dst: reg, addr, size, signed: false }
                        } else {
                            MOp::Str { src: reg, addr, size }
                        }
                    };
                    let lo = access(0, off);
                    let hi = access(1, off + width);
                    for ops in [[lo, hi], [hi, lo]] {
                        let mut func = block(&ops);
                        assert_eq!(mverify(&func), Ok(()));
                        assert_eq!(optimize_mfunc(&mut func, alloc).pairs_formed, 1);
                        assert_eq!(mverify(&func), Ok(()));
                        let code = must_ok_msg(mencode(&func, alloc), "encode pair and ret");
                        let word = opcode | bits | (u32::from(load) << 22);
                        assert_eq!(&code.words[..], &[word, 0xd65f_03c0]);
                    }
                }
            }
        }
    }

    fn load(dst: MReg, off: i32) -> MOp {
        MOp::Ldr { dst, addr: AddrMode::BaseOff { base: BASE, off }, size: MemSize::X64, signed: false }
    }

    fn store(src: MReg, off: i32) -> MOp {
        MOp::Str { src, addr: AddrMode::BaseOff { base: BASE, off }, size: MemSize::X64 }
    }

    fn mov(dst: MReg, src: MReg) -> MOp {
        MOp::Mov { dst, src, wide: true }
    }

    fn run(func: &mut MFunc<'_>) -> u32 {
        let mut stats = MOptStats::default();
        pair_accesses(func, &mut stats);
        stats.pairs_formed
    }

    fn pairs(ops: &[MOp]) -> u32 {
        run(&mut block(ops))
    }

    #[test]
    fn waits_for_allocation_and_preserves_block_boundaries() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut func = block(&[load(A, 0), load(B, 8)]);
        func.is_ssa = true;
        assert_eq!(optimize_mfunc(&mut func, alloc).pairs_formed, 0);

        let mut split = block(&[load(A, 0)]);
        split.ops[1] = mov(TMP, A);
        split.flags[1] = MInstFlags::NONE;
        let next = split.new_block(false);
        split.begin_block(next);
        split.push_inst(load(B, 8), MInstFlags::MEM_READ);
        split.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        split.end_block(next);
        split.rebuild_cfg(alloc);
        assert_eq!(run(&mut split), 0);
    }

    #[test]
    fn rejects_illegal_offsets_and_operands() {
        for off in [-520, 512, 1, -3, i32::MAX - 8] {
            assert_eq!(pairs(&[load(A, off), load(B, off + 8)]), 0);
            assert_eq!(pairs(&[store(B, off + 8), store(A, off)]), 0);
        }
        assert_eq!(pairs(&[load(A, 0), load(A, 8)]), 0);
        assert_eq!(pairs(&[load(A, 0), load(MReg::vec(1), 8)]), 0);
        assert_eq!(pairs(&[store(MReg::SP, 0), store(B, 8)]), 0);
        assert_eq!(pairs(&[load(BASE, 0), load(B, 8)]), 0);
        assert_eq!(pairs(&[load(BASE, 8), load(B, 0)]), 0);
        assert_eq!(pairs(&[load(A, 0), load(BASE, 8)]), 1);
        assert_eq!(pairs(&[store(A, 0), store(A, 8)]), 1);
        let vec_load = |off| MOp::Ldr {
            dst: MReg::vec(1), addr: AddrMode::BaseOff { base: BASE, off },
            size: MemSize::Q128, signed: false,
        };
        assert_eq!(pairs(&[vec_load(0), vec_load(16)]), 0);
        // Never pair two 16-byte `str q` stores into a 32-byte `stp q`.
        let vec_store = |r, off| MOp::Str {
            src: MReg::vec(r), addr: AddrMode::BaseOff { base: BASE, off },
            size: MemSize::Q128,
        };
        assert_eq!(pairs(&[vec_store(0, 0), vec_store(1, 16)]), 0);
        assert_eq!(pairs(&[vec_store(1, 16), vec_store(0, 0)]), 0);
        let signed = |off| MOp::Ldr {
            dst: if off == 0 { A } else { B }, addr: AddrMode::BaseOff { base: BASE, off },
            size: MemSize::W32, signed: true,
        };
        assert_eq!(pairs(&[signed(0), signed(4)]), 0);
    }

    #[test]
    fn motion_is_directional_and_bounded() {
        for (first, last) in [(load(A, 0), load(B, 8)), (store(A, 0), store(B, 8))] {
            let mut ops = [mov(TMP, A); 15];
            ops[0] = first;
            ops[14] = last;
            assert_eq!(pairs(&ops), 0);
            ops[13] = last;
            let mut func = block(&ops[..14]);
            assert_eq!(run(&mut func), 1);
            if matches!(first, MOp::Ldr { .. }) {
                assert!(matches!(func.ops[0], MOp::Ldp { .. }));
                assert_eq!(func.ops[13], MOp::Nop);
            } else {
                assert!(matches!(func.ops[13], MOp::Stp { .. }));
                assert_eq!(func.ops[0], MOp::Nop);
            }
        }
        for op in [mov(TMP, B), mov(B, TMP), mov(BASE, TMP)] {
            assert_eq!(pairs(&[load(A, 0), op, load(B, 8)]), 0);
        }
        assert_eq!(pairs(&[load(A, 0), load(TMP, 32), load(B, 8)]), 0);
        assert_eq!(pairs(&[store(A, 0), mov(A, TMP), store(B, 8)]), 0);
        assert_eq!(pairs(&[store(A, 0), mov(B, TMP), store(B, 8)]), 1);
        assert_eq!(pairs(&[store(A, 0), load(TMP, 32), store(B, 8)]), 0);
    }

    #[test]
    fn preserves_fault_order_across_an_unrelated_load() {
        let ldr = |dst, base, off| MOp::Ldr {
            dst: MReg::gpr(dst),
            addr: AddrMode::BaseOff { base: MReg::gpr(base), off },
            size: MemSize::X64,
            signed: false,
        };
        let ldp = MOp::Ldp {
            dst0: MReg::gpr(1), dst1: MReg::gpr(5), base: MReg::gpr(4), off: 0,
            size: MemSize::X64, post_idx: false, pre_idx: false,
        };
        for middle in [ldr(1, 4, 0), ldp] {
            let ops = [ldr(0, 3, 0), middle, ldr(2, 3, 8)];
            assert_eq!(pairs(&ops), 0);
            let mut func = block(&ops);
            func.flags[1] = MInstFlags::NONE;
            assert_eq!(run(&mut func), 0);
        }
    }

    #[test]
    fn refuses_memory_control_and_frame_hazards() {
        for idx in 0..2 {
            let mut loads = block(&[load(A, 0), load(B, 8)]);
            loads.flags[idx] = MInstFlags::MEM_WRITE;
            assert_eq!(run(&mut loads), 0);
            let mut stores = block(&[store(A, 0), store(B, 8)]);
            stores.flags[idx] = MInstFlags::MEM_READ;
            assert_eq!(run(&mut stores), 0);
        }
        for op in [
            store(TMP, 0), store(TMP, 64), MOp::Bl, MOp::Ldar { dst: TMP, base: BASE, size: MemSize::X64 },
            MOp::MovSp { dst: MReg::SP, src: TMP }, mov(MReg::gpr(29), TMP),
            MOp::RawWord {
                word: 0xd503_201f, defs_gpr: 0, uses_gpr: 0, defs_fp: 0, uses_fp: 0,
                writes_flags: false, reads_flags: false, is_mem_barrier: false,
            },
        ] {
            assert_eq!(pairs(&[load(A, 0), op, load(B, 8)]), 0);
            assert_eq!(pairs(&[store(A, 0), op, store(B, 8)]), 0);
        }
        for flag in [MInstFlags::VOLATILE, MInstFlags::MEM_BARRIER, MInstFlags::PINNED, MInstFlags::MAY_TRAP] {
            for idx in 0..3 {
                let mut func = block(&[load(A, 0), mov(TMP, A), load(B, 8)]);
                func.flags[idx] = func.flags[idx].union(flag);
                assert_eq!(run(&mut func), 0);
            }
        }
    }

    #[test]
    fn partial_stores_block_forwarding_but_exact_pairs_do_not() {
        let narrow = |base, off| MOp::Str {
            src: TMP, addr: AddrMode::BaseOff { base, off }, size: MemSize::W32,
        };
        for op in [
            narrow(BASE, -2), narrow(BASE, 12), narrow(TMP, 128), store(A, 0),
            MOp::Str {
                src: A, addr: AddrMode::ScaledIdx { base: BASE, idx: TMP, shift: 0 }, size: MemSize::W32,
            },
        ] {
            assert_eq!(pairs(&[op, load(B, 8), load(A, 0)]), 0);
        }
        for off in [-4, 16] {
            assert_eq!(pairs(&[narrow(BASE, off), load(A, 0), load(B, 8)]), 1);
        }
        assert_eq!(pairs(&[store(A, 64), mov(BASE, TMP), load(A, 0), load(B, 8)]), 0);
        assert_eq!(pairs(&[store(A, 0), store(B, 8), load(A, 0), load(B, 8)]), 2);
        let stp = |size, off| MOp::Stp {
            src0: A, src1: B, base: BASE, off, size, pre_idx: false, post_idx: false,
        };
        assert_eq!(pairs(&[stp(MemSize::X64, 0), load(A, 0), load(B, 8)]), 1);
        assert_eq!(pairs(&[stp(MemSize::X64, 16), load(A, 0), load(B, 8)]), 1);
        assert_eq!(pairs(&[stp(MemSize::X64, 8), load(A, 0), load(B, 8)]), 0);
        assert_eq!(pairs(&[stp(MemSize::W32, 0), load(A, 0), load(B, 8)]), 0);
    }

    #[test]
    fn forwarding_history_stops_at_calls_barriers_and_sixteen_instructions() {
        let mut ops = [mov(TMP, A); 19];
        ops[0] = store(A, 0);
        ops[17] = load(A, 0);
        ops[18] = load(B, 8);
        assert_eq!(pairs(&ops), 1);
        // Collapsing two intervening loads brings the store into the window.
        ops[1] = load(TMP, 32);
        ops[2] = load(MReg::gpr(4), 40);
        assert_eq!(pairs(&ops), 1);
        ops[1] = store(A, 0);
        assert_eq!(pairs(&ops[1..]), 0);
        ops[2] = MOp::Bl;
        assert_eq!(pairs(&ops), 1);
        ops[2] = mov(TMP, A);
        let mut func = block(&ops);
        func.flags[2] = MInstFlags::MEM_BARRIER;
        assert_eq!(run(&mut func), 1);
    }
}
