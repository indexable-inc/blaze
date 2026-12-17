//! Stack-guard policy and target instruction sequences.

use blaze_lir::{Op, View, func::SlotKind};
use blaze_own::{Alloc, cap::Vec};

use super::enc_x64 as x64;
use crate::{Arch, enc};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum StackProtectorMode {
    #[default]
    None,
    Strong,
    All,
}

impl StackProtectorMode {
    pub fn parse(mode: &str) -> Option<Self> {
        match mode {
            "none" => Some(Self::None),
            "strong" => Some(Self::Strong),
            "all" => Some(Self::All),
            _ => None,
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::None => "none",
            Self::Strong => "strong",
            Self::All => "all",
        }
    }
}

pub const STACK_CHK_FAIL: &str = "__stack_chk_fail";
pub const STACK_CHK_GUARD: &str = "__stack_chk_guard";
pub(super) const LINUX_X86_64_CANARY_OFFSET: i32 = 0x28;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CanarySource {
    Aarch64TpidrEl0 { offset: u32 },
    GotSymbol { name: &'static str },
    X86_64FsSegment { offset: i32 },
}

impl CanarySource {
    /// Host C runtime defaults. A TLS guard on AArch64 requires an explicit
    /// runtime contract establishing the register and offset.
    pub const fn for_target(arch: Arch, is_macos: bool) -> Option<Self> {
        match (arch, is_macos) {
            (Arch::Arm64, _) => Some(Self::GotSymbol { name: STACK_CHK_GUARD }),
            (Arch::X86_64, false) => Some(Self::X86_64FsSegment { offset: LINUX_X86_64_CANARY_OFFSET }),
            (Arch::X86_64, true) | (Arch::Nvptx64 | Arch::Amdgpu, _) => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StrongReason {
    AddressTakenSlot,
    StackBuffer { max_slot_bytes: u32 },
    DynamicAllocation,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct StackProtectPlan {
    pub needs_guard: bool,
    pub strong_reason: Option<StrongReason>,
    pub guard_slot_offset: u32,
    pub frame_delta: u32,
}

impl StackProtectPlan {
    /// Place the guard in the last eight bytes before the saved-register area.
    /// The input is the backend's final padded local frame, including spills.
    pub fn place(mut self, frame_bytes: u32) -> Option<Self> {
        if self.needs_guard {
            self.frame_delta = 16;
            self.guard_slot_offset = frame_bytes.checked_add(self.frame_delta)?.checked_sub(8)?;
        }
        Some(self)
    }
}

/// Analyze verified LIR and place the guard relative to the padded local frame.
pub fn analyze_stack_protector(view: &View<'_>, mode: StackProtectorMode, frame_bytes: u32) -> Option<StackProtectPlan> {
    stack_protector_policy(view, mode).place(frame_bytes)
}

pub(super) fn stack_protector_policy(view: &View<'_>, mode: StackProtectorMode) -> StackProtectPlan {
    let (needs_guard, strong_reason) = match mode {
        StackProtectorMode::None => (false, None),
        StackProtectorMode::All => (true, None),
        StackProtectorMode::Strong => {
            let mut max_slot_bytes = 0;
            let mut address_taken = false;
            for inst in 0..view.len() {
                let op = view.op(inst);
                if op == Op::DynAlloca {
                    return StackProtectPlan {
                        needs_guard: true,
                        strong_reason: Some(StrongReason::DynamicAllocation),
                        ..StackProtectPlan::default()
                    };
                }
                let mut operand = 0;
                view.each_value(inst, |value| {
                    let producer = blaze_own::blaze_int::idx(value);
                    if view.op(producer) == Op::SlotAddr {
                        let slot = view.slots.get(view.operands(producer).slot().index());
                        if let Some(slot) = slot.filter(|s| SlotKind::from_byte(s.kind) != Some(SlotKind::WorkgroupShared)) {
                            max_slot_bytes = max_slot_bytes.max(slot.size);
                            let direct_access = (operand == 0 && matches!(op, Op::Load | Op::AtomicLoad))
                                || (operand == 1 && matches!(op, Op::Store | Op::AtomicStore));
                            address_taken |= !direct_access;
                        }
                    }
                    operand += 1;
                });
            }
            let reason = if max_slot_bytes > 8 {
                Some(StrongReason::StackBuffer { max_slot_bytes })
            } else if address_taken {
                Some(StrongReason::AddressTakenSlot)
            } else {
                None
            };
            (reason.is_some(), reason)
        }
    };
    StackProtectPlan { needs_guard, strong_reason, ..StackProtectPlan::default() }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CanaryRelocKind {
    GotPage,
    GotPageOffset,
    Call,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CanaryReloc {
    pub byte_offset: usize,
    pub kind: CanaryRelocKind,
    pub symbol: &'static str,
}

const X17: enc::Reg = 17;
const X16: enc::Reg = enc::X16;

fn a64_load_guard(code: &mut Vec<u32>, relocs: &mut Vec<CanaryReloc>, source: CanarySource) -> Option<()> using alloc: Alloc<'_> {
    match source {
        CanarySource::Aarch64TpidrEl0 { offset } => {
            code.push(0xd53b_d050); // mrs x16, tpidr_el0
            a64_access(code, true, X16, X16, X17, offset);
        }
        CanarySource::GotSymbol { name } => {
            relocs.push(CanaryReloc { byte_offset: code.len() * 4, kind: CanaryRelocKind::GotPage, symbol: name });
            code.push(enc::adrp(X16, 0));
            relocs.push(CanaryReloc { byte_offset: code.len() * 4, kind: CanaryRelocKind::GotPageOffset, symbol: name });
            code.push(enc::ldr(enc::Size::X, X16, X16, 0));
            code.push(enc::ldr(enc::Size::X, X16, X16, 0));
        }
        CanarySource::X86_64FsSegment { .. } => return None,
    }
    Some(())
}

fn a64_access(code: &mut Vec<u32>, load: bool, reg: enc::Reg, base: enc::Reg, scratch: enc::Reg, offset: u32) using alloc: Alloc<'_> {
    if offset % 8 == 0 && offset / 8 < 4096 {
        code.push(if load {
            enc::ldr(enc::Size::X, reg, base, offset / 8)
        } else {
            enc::str(enc::Size::X, reg, base, offset / 8)
        });
    } else if offset <= 255 {
        code.push(if load {
            enc::ldur(enc::Size::X, reg, base, offset.cast_signed())
        } else {
            enc::stur(enc::Size::X, reg, base, offset.cast_signed())
        });
    } else {
        code.push(enc::movz(scratch, offset & 0xffff, 0));
        if offset >> 16 != 0 {
            code.push(enc::movk(scratch, offset >> 16, 1));
        }
        code.push(if load {
            enc::ldr_reg(enc::Size::X, reg, base, scratch)
        } else {
            enc::str_reg(enc::Size::X, reg, base, scratch)
        });
    }
}

pub fn emit_aarch64_prologue_canary(
    code: &mut Vec<u32>, relocs: &mut Vec<CanaryReloc>, source: CanarySource, guard_offset: u32,
) -> Option<()> using alloc: Alloc<'_> {
    a64_load_guard(code, relocs, source)?;
    a64_access(code, false, X16, enc::SP, X17, guard_offset);
    Some(())
}

/// Returns the index of the unconditional branch to patch once the cold block
/// is placed. The short conditional branch skips that branch on a matching guard.
pub fn emit_aarch64_epilogue_check(
    code: &mut Vec<u32>, relocs: &mut Vec<CanaryReloc>, source: CanarySource, guard_offset: u32,
) -> Option<usize> using alloc: Alloc<'_> {
    a64_load_guard(code, relocs, source)?;
    a64_access(code, true, X17, enc::SP, X17, guard_offset);
    code.push(enc::eor(X16, X16, X17));
    code.push(enc::cbz(X16, 2));
    let branch = code.len();
    code.push(enc::b(0));
    Some(branch)
}

pub fn emit_aarch64_fail_block(code: &mut Vec<u32>, relocs: &mut Vec<CanaryReloc>) using alloc: Alloc<'_> {
    relocs.push(CanaryReloc { byte_offset: code.len() * 4, kind: CanaryRelocKind::Call, symbol: STACK_CHK_FAIL });
    code.push(enc::bl(0));
    code.push(enc::brk(0xfffe));
}

/// Close the cold block for a machine-code stream whose caller owns the
/// prologue, stack layout, exits, and relocation translation.
pub fn finish_aarch64_canary_branches(
    code: &mut Vec<u32>, relocs: &mut Vec<CanaryReloc>, branches: &[usize],
) -> Option<()> using alloc: Alloc<'_> {
    if branches.is_empty() {
        return Some(());
    }
    let cold = code.len();
    for &branch in branches {
        if code.get(branch) != Some(&enc::b(0))
            || cold.checked_sub(branch).map_or(true, |delta| delta >= (1 << 25))
        {
            return None;
        }
    }
    for &branch in branches {
        *code.get_mut(branch)? = enc::b(i32::try_from(cold.checked_sub(branch)?).ok()?);
    }
    emit_aarch64_fail_block(code, relocs);
    Some(())
}

pub fn emit_x86_64_prologue_canary(code: &mut impl blaze_code::ByteSink, rbp_disp: i32, tls_offset: i32) {
    code.extend_from_slice(&[0x64, 0x4c, 0x8b, 0x1c, 0x25]);
    code.extend_from_slice(&tls_offset.to_le_bytes());
    x64::store_disp(code, 8, x64::R11, x64::RBP, rbp_disp);
}

pub fn emit_x86_64_epilogue_check(code: &mut impl blaze_code::ByteSink, rbp_disp: i32, tls_offset: i32) -> usize {
    x64::load_disp(code, 8, x64::R11, x64::RBP, rbp_disp);
    code.extend_from_slice(&[0x64, 0x4c, 0x33, 0x1c, 0x25]);
    code.extend_from_slice(&tls_offset.to_le_bytes());
    x64::jcc_rel32(code, x64::Cc::Ne)
}

pub fn emit_x86_64_fail_block(code: &mut impl blaze_code::ByteSink, got: bool) -> usize {
    let call = if got { x64::call_rip_got(code) } else { x64::call_rel32(code) };
    x64::ud2(code);
    call
}

#[cfg(test)]
mod tests {
    use crate::test_support::{must_ok, must_ok_msg, must_some};
    use super::{
        Alloc, Arch, CanaryReloc, CanaryRelocKind, CanarySource, STACK_CHK_FAIL, STACK_CHK_GUARD,
        SlotKind, StackProtectorMode, StrongReason, Vec, analyze_stack_protector,
        emit_aarch64_epilogue_check, emit_aarch64_prologue_canary, enc, finish_aarch64_canary_branches,
    };
    use blaze_lir::{
        Flags, Ty,
        builder::{Builder, Full, MemAttrs, Param, Variadic},
        func::{BlockKind, Conv, RefKind},
    };
    use crate::pass::scratch_vec;
    use blaze_tier::{Machine, Named, Names, Os, Outside, RelocKind, RoutinePlaces};

    fn alloc() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    fn leaf(bytes: u32) -> blaze_lir::Func<Alloc<'static>> {
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc());
        let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        if bytes != 0 {
            let align_log2 = 3;
            let slot = b.slot(bytes, align_log2, SlotKind::Named);
            let addr = b.slot_addr(slot);
            let value = b.iconst(Ty::I64, 42);
            b.store(Flags::NONE, value, addr, 0, MemAttrs::aligned(align_log2));
        }
        b.ret(&[]);
        must_ok_msg(b.finish_checked(), "stack slot LIR")
    }

    #[test]
    fn protection_policy() {
        use StackProtectorMode::{All, None, Strong};
        assert_eq!(StackProtectorMode::parse(Strong.as_str()), Some(Strong));
        assert_eq!(StackProtectorMode::default(), None);
        for bytes in [0, 8, 32] {
            let func = leaf(bytes);
            assert!(!must_some(analyze_stack_protector(&func.view(), None, bytes)).needs_guard);
            let plan = must_some(analyze_stack_protector(&func.view(), Strong, bytes));
            assert_eq!(plan.needs_guard, bytes == 32);
            if bytes == 32 {
                assert_eq!(plan.strong_reason, Some(StrongReason::StackBuffer { max_slot_bytes: 32 }));
                assert_eq!((plan.guard_slot_offset, plan.frame_delta), (40, 16));
            }
            assert!(must_some(analyze_stack_protector(&func.view(), All, bytes)).needs_guard);
        }

        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc());
        let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
        b.set_signature(sig);
        let callee = b.reference(RefKind::Func, 0);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        b.call(Flags::NONE, callee, sig, &[]);
        b.ret(&[]);
        let func = must_ok(b.finish_checked());
        assert!(must_some(analyze_stack_protector(&func.view(), All, 0)).needs_guard);

        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc());
        let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
        b.set_signature(sig);
        let callee_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
        let callee = b.reference(RefKind::Func, 0);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let slot = b.slot(8, 3, SlotKind::Named);
        let addr = b.slot_addr(slot);
        b.call(Flags::NONE, callee, callee_sig, &[addr]);
        b.ret(&[]);
        let func = must_ok(b.finish_checked());
        let plan = must_some(analyze_stack_protector(&func.view(), Strong, 16));
        assert_eq!(plan.strong_reason, Some(StrongReason::AddressTakenSlot));
    }

    #[test]
    fn aarch64_tls_and_got_encodings() {
        with alloc = alloc() { check_aarch64_encodings() }
    }

    fn check_aarch64_encodings() using alloc: Alloc<'_> {
        let mut words = scratch_vec(Vec::new());
        let mut relocs = scratch_vec(Vec::new());
        let tls = CanarySource::Aarch64TpidrEl0 { offset: 0x28 };
        must_some(emit_aarch64_prologue_canary(&mut words.0, &mut relocs.0, tls, 40));
        assert_eq!(words.as_slice(), &[0xd53b_d050, 0xf940_1610, 0xf900_17f0]);
        assert!(relocs.is_empty());
        let at = must_some(emit_aarch64_epilogue_check(&mut words.0, &mut relocs.0, tls, 40));
        words.0.push(enc::ret());
        must_some(finish_aarch64_canary_branches(&mut words.0, &mut relocs.0, &[at]));
        assert_eq!(&words.as_slice()[3..], &[
            0xd53b_d050, 0xf940_1610, 0xf940_17f1, 0xca11_0210, 0xb400_0050,
            0x1400_0002, 0xd65f_03c0, 0x9400_0000, 0xd43f_ffc0,
        ]);
        assert_eq!(relocs.as_slice(), &[CanaryReloc { byte_offset: 40, kind: CanaryRelocKind::Call, symbol: STACK_CHK_FAIL }]);

        words.0.clear();
        relocs.0.clear();
        let unscaled_tls = CanarySource::Aarch64TpidrEl0 { offset: 41 };
        must_some(emit_aarch64_prologue_canary(&mut words.0, &mut relocs.0, unscaled_tls, 43));
        assert_eq!(words.as_slice(), &[0xd53b_d050, 0xf842_9210, 0xf802_b3f0]);

        words.0.clear();
        relocs.0.clear();
        let mac = must_some(CanarySource::for_target(Arch::Arm64, true));
        assert_eq!(CanarySource::for_target(Arch::Arm64, false), Some(mac));
        must_some(emit_aarch64_prologue_canary(&mut words.0, &mut relocs.0, mac, 0x1_0008));
        assert_eq!(words.as_slice(), &[0x9000_0010, 0xf940_0210, 0xf940_0210, 0xd280_0111, 0xf2a0_0031, 0xf831_6bf0]);
        assert_eq!(relocs.as_slice(), &[
            CanaryReloc { byte_offset: 0, kind: CanaryRelocKind::GotPage, symbol: STACK_CHK_GUARD },
            CanaryReloc { byte_offset: 4, kind: CanaryRelocKind::GotPageOffset, symbol: STACK_CHK_GUARD },
        ]);
    }

    struct NoNames;
    impl Names for NoNames {
        fn name(&self, _: Outside) -> Option<Named<'_>> { None }
        fn routines(&self) -> RoutinePlaces { RoutinePlaces::NONE }
    }

    fn checked_return(code: &[u8], disp: u8, cold: usize) -> bool {
        let check = [0x4c, 0x8b, 0x5d, disp, 0x64, 0x4c, 0x33, 0x1c, 0x25, 0x28, 0, 0, 0, 0x0f, 0x85];
        code.windows(check.len() + 4).enumerate().any(|(at, bytes)| {
            let (prefix, delta) = bytes.split_at(check.len());
            let delta = i32::from_le_bytes(must_ok(delta.try_into()));
            prefix == check && (at + bytes.len()).checked_add_signed(must_ok_msg(isize::try_from(delta), "branch delta")) == Some(cold)
        })
    }

    #[test]
    fn x64_live_frame_and_failure_reloc() {
        use super::super::{OptRecordAbiOpts, emit_opt_record_with_stack_protector};

        let func = leaf(32);
        let alloc = alloc();
        let verified = must_ok(blaze_lir::VerifiedFunc::new(func));
        let opts = OptRecordAbiOpts::for_machine_fast(Machine { arch: Arch::X86_64, os: Os::Linux, features: 0 });
        assert_eq!(CanarySource::for_target(Arch::X86_64, false), Some(CanarySource::X86_64FsSegment { offset: 0x28 }));
        let mut emitted = must_ok(emit_opt_record_with_stack_protector(
            verified.verified(), &NoNames, &RoutinePlaces::NONE, opts, &[], StackProtectorMode::Strong, alloc,
        )).record;
        assert!(emitted.code.windows(13).any(|bytes| bytes == [0x64, 0x4c, 0x8b, 0x1c, 0x25, 0x28, 0, 0, 0, 0x4c, 0x89, 0x5d, 0xf8]));
        assert_eq!(emitted.relocs.len(), 1);
        let reloc = emitted.relocs[0];
        assert_eq!(reloc.kind, RelocKind::GotPc32);
        assert_eq!(emitted.targets[crate::scalar::to_idx(reloc.target)].symbol, blaze_code::record::Symbol::of_name(STACK_CHK_FAIL));
        let cold = crate::scalar::to_idx(reloc.at) - 2;
        assert_eq!(&emitted.code[cold..], &[0xff, 0x15, 0, 0, 0, 0, 0x0f, 0x0b]);
        assert!(checked_return(&emitted.code, 0xf8, cold));
        let at = must_some(emitted.code.windows(4).position(|bytes| bytes == [0x4c, 0x8b, 0x5d, 0xf8]));
        emitted.code[at + 3] = 0xf0;
        assert!(!checked_return(&emitted.code, 0xf8, cold));
    }
}
