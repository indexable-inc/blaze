//! Hardware execution oracle for the x86-64 optimizing emitter (`opt/x86_64.rs`) on x86-64 Linux.
//! Compiles LIR functions with `Optimizer::standalone()`, places them into executable memory via
//! `blaze_launch_rt::exec::Executable`, executes them on native x86-64 hardware, and compares
//! results against `blaze_lir::eval` and architecture models.

use blaze_code::record::{OWN_CODE, OWN_RELRO, Space, Symbol};
use blaze_launch_rt::exec::Executable;
use blaze_lir::{
    Block, Flags, Op, Ty, Value,
    builder::{Builder, Full, Param, Variadic},
    eval::{self, Outcome, Val},
    func::{BlockKind, Conv},
    verify,
};
use blaze_own::Alloc;
use blaze_own::cap::Vec;
use blaze_sim::{Broke, Config, Tape};
use blaze_tier::{Arch, Emitted, Machine, Names, Os, Outside, RelocKind, RoutinePlaces, Tier};

use super::tests::{must_ok, must_ok_msg, must_some, must_some_msg};
use super::{CallMode, OptTier, Optimizer, emit_with_opt_tier};
use crate::{POLL_PAGE, ScratchVecGuard, scratch_vec};
use crate::tests::{FUEL, addr_u64, low_u64, mask};

const LINUX_X64: Machine = Machine { arch: Arch::X86_64, os: Os::Linux, features: 0 };
const LINUX_AVX2: Machine = Machine { features: Machine::AVX2, ..LINUX_X64 };

fn test_alloc() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

struct NoNames;
impl Names for NoNames {
    fn name(&self, _of: Outside) -> Option<blaze_tier::Named<'_>> {
        None
    }

    fn routines(&self) -> RoutinePlaces {
        RoutinePlaces::NONE
    }
}

// SAFETY: Linux libc signatures, with byte pointers for void* and usize for size_t.
unsafe extern "C" {
    fn memcpy(dst: *mut u8, src: *const u8, n: usize) -> *mut u8;
    fn memmove(dst: *mut u8, src: *const u8, n: usize) -> *mut u8;
    fn memset(dst: *mut u8, byte: i32, n: usize) -> *mut u8;
    fn memcmp(a: *const u8, b: *const u8, n: usize) -> i32;
}

/// What an outside target's import word holds: the poll page, or one of the C routines.
fn outside(symbol: Symbol, poll: u64) -> Option<u64> {
    let memcpy_fn: unsafe extern "C" fn(*mut u8, *const u8, usize) -> *mut u8 = memcpy;
    let memmove_fn: unsafe extern "C" fn(*mut u8, *const u8, usize) -> *mut u8 = memmove;
    let memset_fn: unsafe extern "C" fn(*mut u8, i32, usize) -> *mut u8 = memset;
    let memcmp_fn: unsafe extern "C" fn(*const u8, *const u8, usize) -> i32 = memcmp;
    let routines: [(&str, u64); 4] = [
        ("memcpy", addr_u64(memcpy_fn as *const ())),
        ("memmove", addr_u64(memmove_fn as *const ())),
        ("memset", addr_u64(memset_fn as *const ())),
        ("memcmp", addr_u64(memcmp_fn as *const ())),
    ];
    if symbol == Symbol::of_name(POLL_PAGE) {
        return Some(poll);
    }
    routines.iter().find(|(name, _)| Symbol::of_name(name) == symbol).map(|&(_, at)| at)
}

/// Places a leaf record: own code, own relro, the poll page and the C memory routines are the
/// only targets bound.
fn place_x64(e: &Emitted<'_>) -> Option<Executable> {
    // Purity markers have target rows but no references. Only the relocations
    // need external bindings here, since words below must be local.
    let targets_ok = e.relocs.iter().all(|r| match r.target {
        OWN_CODE | OWN_RELRO => r.kind != RelocKind::GotPc32,
        index => e.targets.get(must_ok_msg(usize::try_from(index), "target index fits usize"))
            .is_some_and(|t| t.space == Space::Outside && outside(t.symbol, 0).is_some()),
    });
    let kinds_ok = e.relocs.iter().all(|r| {
        r.kind == RelocKind::Abs64 || (!r.in_relro && matches!(r.kind, RelocKind::Pc32 | RelocKind::GotPc32))
    });
    let words_ok = e.words.iter().all(|w| w.target == OWN_CODE || w.target == OWN_RELRO);
    if !(targets_ok && kinds_ok && words_ok) {
        return None;
    }
    assert!(!e.code.is_empty(), "cannot execute an empty code record");
    let relro_align = 8usize.max(must_some_msg(1usize.checked_shl(u32::from(e.relro_align)), "relro alignment"));
    let got_bytes = must_some_msg(8usize.checked_mul(e.targets.len()), "GOT size");
    let data_len = must_some_msg((2 * 4096 + 8usize).checked_add(relro_align)
        .and_then(|n| n.checked_add(e.relro.len()))
        .and_then(|n| n.checked_add(got_bytes)), "poll page, relro and GOT layout");
    // Executable owns the mapping through unwinding and sealing failures. Relocate
    // while RW, then let written seal the code RX and synchronize the icache.
    let exec = must_ok_msg(Executable::written(e.code.len(), data_len, |code, data| {
        code.copy_from_slice(&e.code);
        let code_at = addr_u64(code.as_mut_ptr());
        let poll_skip = (4096 - data.as_ptr().addr() % 4096) % 4096;
        let (poll_and_pad, after_poll) = data.split_at_mut(poll_skip + 4096);
        let poll = &mut poll_and_pad[poll_skip..];
        poll.fill(0);
        let poll_at = addr_u64(poll.as_ptr());
        let relro_skip = (relro_align - after_poll.as_ptr().addr() % relro_align) % relro_align;
        let (relro, rest) = after_poll[relro_skip..].split_at_mut(e.relro.len());
        relro.copy_from_slice(&e.relro);
        let relro_at = addr_u64(relro.as_mut_ptr());
        let got_skip = (8 - rest.as_ptr().addr() % 8) % 8;
        let got = &mut rest[got_skip..got_skip + got_bytes];
        let got_at = addr_u64(got.as_mut_ptr());
        let addr = |target: u32| match target {
            OWN_CODE => code_at,
            OWN_RELRO => relro_at,
            t => {
                let index = must_ok_msg(usize::try_from(t), "target index fits usize");
                let target = must_some_msg(e.targets.get(index), "checked target");
                must_some_msg(outside(target.symbol, poll_at), "checked outside symbol")
            }
        };
        for w in e.words.iter() {
            let at = must_ok_msg(usize::try_from(w.at), "word offset fits usize");
            relro[at..at + 8].copy_from_slice(&addr(w.target).wrapping_add_signed(w.addend).to_le_bytes());
        }
        for r in e.relocs.iter() {
            let symbol_at = addr(r.target);
            let target_at = if r.kind == RelocKind::GotPc32 {
                let index = must_ok_msg(usize::try_from(r.target), "target index fits usize");
                got[8 * index..8 * index + 8].copy_from_slice(&symbol_at.to_le_bytes());
                got_at + 8 * u64::from(r.target)
            } else {
                symbol_at
            };
            let at = must_ok_msg(usize::try_from(r.at), "reloc offset fits usize");
            if r.kind == RelocKind::Abs64 {
                let v = target_at.wrapping_add_signed(r.addend).to_le_bytes();
                if r.in_relro {
                    relro[at..at + 8].copy_from_slice(&v);
                } else {
                    code[at..at + 8].copy_from_slice(&v);
                }
            } else {
                let field_at = code_at + u64::from(r.at);
                let disp = target_at.wrapping_add_signed(r.addend).wrapping_sub(field_at).cast_signed();
                code[at..at + 4].copy_from_slice(&must_ok_msg(i32::try_from(disp), "rel32 reach").to_le_bytes());
            }
        }
    }), "exec mapping");
    Some(exec)
}

/// # Safety
/// The live mapping must implement a non-variadic SysV fixture with up to four
/// integer parameters (one GPR each), no external memory operands, and a u64 result.
unsafe fn call_regs(exec: &Executable, regs: [u64; 4]) -> u64 {
    let result: u64;
    // SAFETY: the caller supplies integer-only code. Set the raw argument registers
    // so narrow arguments can carry deliberate garbage in their high bits without
    // inventing a Rust function signature. Allow stack use, memory and all C clobbers.
    unsafe {
        core::arch::asm!(
            "call r11",
            in("r11") exec.code_address(),
            in("rdi") regs[0],
            in("rsi") regs[1],
            in("rdx") regs[2],
            in("rcx") regs[3],
            lateout("rax") result,
            clobber_abi("C"),
        );
    }
    result
}

#[test]
fn x64_add_runs_on_hardware() {
    let alloc = test_alloc();
    let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64), Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let x = b.param(Ty::I64);
    let y = b.param(Ty::I64);
    let s = b.binary(Op::Add, Flags::NONE, x, y);
    b.ret(&[s]);
    let f = must_ok(b.finish_checked());
    let emitted = must_ok_msg(Optimizer::standalone().emit(must_ok(verify(f.view())), &NoNames, LINUX_X64, alloc), "emit");
    let exec = must_some_msg(place_x64(&emitted), "place");
    // SAFETY: the live add fixture takes two i64s and returns an i64.
    let run: extern "C" fn(u64, u64) -> u64 = unsafe { exec.as_fn() };
    assert_eq!(run(40, 2), 42);
    assert_eq!(run(u64::MAX, 2), 1);
}

#[test]
fn x64_fast_tier_streams_parallel_phi_swaps() {
    let alloc = test_alloc();
    let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64); 3], &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    let header = b.create_block(BlockKind::Normal);
    let exit = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let x = b.param(Ty::I64);
    let y = b.param(Ty::I64);
    let count = b.param(Ty::I64);
    b.jump((header, &[x, y, count]));
    b.begin(header);
    let lhs = b.param(Ty::I64);
    let rhs = b.param(Ty::I64);
    let left = b.param(Ty::I64);
    let zero = b.iconst(Ty::I64, 0);
    let one = b.iconst(Ty::I64, 1);
    let done = b.icmp(blaze_lir::IntCond::Eq, left, zero);
    let next = b.binary(Op::Sub, Flags::NONE, left, one);
    b.br(Flags::NONE, done, (exit, &[]), (header, &[rhs, lhs, next]));
    b.begin(exit);
    b.ret(&[lhs]);
    let f = must_ok(b.finish_checked());
    for tier in [OptTier::FastDev, OptTier::Balanced, OptTier::Release] {
        let (code, stats) = must_ok(emit_with_opt_tier(
            must_ok(verify(f.view())), &NoNames, LINUX_X64, tier, CallMode::GotSlot, alloc,
        ));
        assert_eq!(stats.tpde_stream, tier == OptTier::FastDev);
        if stats.tpde_stream {
            assert_eq!(stats.midend_passes_run, 0);
        }
        let exec = must_some(place_x64(&code));
        // SAFETY: the placed SysV function has exactly three integer arguments and one result.
        let run: extern "C" fn(u64, u64, u64) -> u64 = unsafe { exec.as_fn() };
        for (count, expected) in [(0, 40), (1, 2), (2, 40), (7, 2)] {
            assert_eq!(run(40, 2, count), expected, "{tier:?} count={count}");
        }
    }
}

#[test]
fn x64_fast_switch_selects_edge_arguments_and_exact_bulk_tails() {
    use blaze_lir::builder::MemAttrs;
    let alloc = test_alloc();
    let mut b = Builder::<_, Full>::new_in(64, alloc);
    let params = [Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::I64)];
    let sig = b.sig(Conv::SysV64, Variadic::No, &params, &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    let [entry, exit] = [(); 2].map(|_| b.create_block(BlockKind::Normal));
    b.begin(entry);
    let dst = b.param(Ty::PTR);
    let src = b.param(Ty::PTR);
    let key = b.param(Ty::I64);
    let byte = b.iconst(Ty::I8, 0xaa);
    let fill = b.iconst(Ty::I64, 15);
    let copy = b.iconst(Ty::I64, 13);
    b.bulk(Op::Memset, Flags::NONE, dst, byte, fill, MemAttrs::default());
    b.bulk(Op::Memcpy, Flags::NONE, dst, src, copy, MemAttrs::default());
    b.switch(key, (exit, &[key]), &[(1, (exit, &[copy])), (0x1_0000_0001, (exit, &[fill]))]);
    b.begin(exit);
    let result = b.param(Ty::I64);
    b.ret(&[result]);
    let func = must_ok(b.finish_verified());
    let (body, stats) = must_ok(emit_with_opt_tier(
        func.verified(), &NoNames, LINUX_X64, OptTier::FastDev, CallMode::GotSlot, alloc,
    ));
    assert!(stats.tpde_stream);
    let exec = must_some(place_x64(&body));
    // SAFETY: the generated SysV function copies 13 bytes and fills 15.
    // Both arrays have 16 bytes and remain disjoint throughout the call.
    let run: unsafe extern "C" fn(*mut u8, *const u8, u64) -> u64 = unsafe { exec.as_fn() };
    let src = [0x37u8; 16];
    for (key, expected) in [(1, 13), (0x1_0000_0001, 15), (9, 9)] {
        let mut dst = [0u8; 16];
        // SAFETY: both buffers satisfy the signature and bounds above.
        assert_eq!(unsafe { run(dst.as_mut_ptr(), src.as_ptr(), key) }, expected);
        assert_eq!(&dst[..13], &src[..13]);
        assert_eq!(&dst[13..], &[0xaa, 0xaa, 0]);
    }
}

#[test]
fn x64_ptr_add_sign_extends_after_narrow_shifts() {
    use blaze_lir::builder::MemAttrs;
    let alloc = test_alloc();
    let mut b = Builder::<_, Full>::new_in(64, alloc);
    let sig = b.sig(Conv::SysV64, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::I8)], &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let base = b.param(Ty::PTR);
    let index = b.param(Ty::I8);
    let minus_one = b.iconst(Ty::I8, 255);
    let one = b.iconst(Ty::I8, 1);
    let doubled = b.binary(Op::Shl, Flags::NONE, index, one);
    let mut sum = b.iconst(Ty::I64, 0);
    for offset in [minus_one, index, doubled] {
        let at = b.ptr_add(Flags::NONE, base, offset);
        let byte = b.load(Ty::I8, Flags::NONE, at, 0, MemAttrs::default());
        let value = b.convert(Op::Zext, Flags::NONE, Ty::I64, byte);
        sum = b.binary(Op::Add, Flags::NONE, sum, value);
    }
    b.ret(&[sum]);
    let f = must_ok(b.finish_verified());
    // Leave room for incorrect zero extension or scaling to read a distinct sentinel.
    let mut data = [0u8; 640];
    data[127] = 1;
    data[64] = 2;
    data[0] = 4;
    data[192] = 8;
    for tier in [OptTier::FastDev, OptTier::Release] {
        let (code, stats) = must_ok(emit_with_opt_tier(
            f.verified(), &NoNames, LINUX_X64, tier, CallMode::GotSlot, alloc,
        ));
        assert_eq!(stats.tpde_stream, tier == OptTier::FastDev);
        let exec = must_some(place_x64(&code));
        // SAFETY: SysV pointer and byte parameters, with every indexed load in data.
        let run: unsafe extern "C" fn(*const u8, u8) -> u64 = unsafe { exec.as_fn() };
        let base = data.as_ptr().wrapping_add(128);
        // SAFETY: the three signed byte offsets are -1, -64 and -128.
        assert_eq!(unsafe { run(base, 192) }, 7, "{tier:?}");
        // SAFETY: 64 doubled wraps to -128 at i8 width before pointer addition.
        assert_eq!(unsafe { run(base, 64) }, 13, "{tier:?}");
    }
}

#[test]
fn x64_tbl_idioms_require_byte_shuffle_and_a_single_table() {
    use blaze_lir::{IntCond, builder::MemAttrs};
    let alloc = test_alloc();
    for mask in [15u128, 63] {
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let params = [Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::I64)];
        let sig = b.sig(Conv::C, Variadic::No, &params, &[]);
        b.set_signature(sig);
        let [entry, header, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let dst = b.param(Ty::PTR);
        let src = b.param(Ty::PTR);
        let table = b.param(Ty::PTR);
        let len = b.param(Ty::I64);
        let zero = b.iconst(Ty::I64, 0);
        b.jump((header, &[zero]));
        b.begin(header);
        let i = b.param(Ty::I64);
        let more = b.icmp(IntCond::Ult, i, len);
        b.br(Flags::NONE, more, (body, &[]), (exit, &[]));
        b.begin(body);
        let p = b.ptr_add(Flags::NONE, src, i);
        let byte = b.load(Ty::I8, Flags::NONE, p, 0, MemAttrs::default());
        let index_mask = b.iconst(Ty::I8, mask);
        let index = b.binary(Op::And, Flags::NONE, byte, index_mask);
        let offset = b.convert(Op::Zext, Flags::NONE, Ty::I64, index);
        let at = b.ptr_add(Flags::NONE, table, offset);
        let value = b.load(Ty::I8, Flags::NONE, at, 0, MemAttrs::default());
        let out = b.ptr_add(Flags::NONE, dst, i);
        b.store(Flags::NONE, value, out, 0, MemAttrs::default());
        let one = b.iconst(Ty::I64, 1);
        let next = b.binary(Op::Add, Flags::NONE, i, one);
        b.jump((header, &[next]));
        b.begin(exit);
        b.ret(&[]);
        let f = must_ok(b.finish_checked());
        for features in [0, Machine::FMA, Machine::AVX2] {
            let machine = Machine { features, ..LINUX_X64 };
            assert_eq!(super::enable_tbl(machine, f.view()), features == Machine::AVX2 && mask == 15);
            let code = must_ok(Optimizer::standalone().emit(must_ok(verify(f.view())), &NoNames, machine, alloc));
            if (features == Machine::AVX2 && !host_has_avx2())
                || (features == Machine::FMA && !is_x86_feature_detected!("fma"))
            {
                continue;
            }
            let exec = must_some(place_x64(&code));
            // SAFETY: matches the generated C signature. Buffers are disjoint and in bounds
            // for one full 64-byte group followed by a scalar tail.
            let run: unsafe extern "C" fn(*mut u8, *const u8, *const u8, u64) = unsafe { exec.as_fn() };
            let input: [u8; 67] = core::array::from_fn(|i| must_ok(u8::try_from(i)) ^ 0xab);
            let lut: [u8; 64] = core::array::from_fn(|i| must_ok(u8::try_from(i)).wrapping_mul(7));
            let mut output = [0u8; 67];
            // SAFETY: the masked index is at most 63 and both streams contain 67 bytes.
            unsafe { run(output.as_mut_ptr(), input.as_ptr(), lut.as_ptr(), 67) };
            let m = must_ok(u8::try_from(mask));
            assert_eq!(output, input.map(|x| lut[usize::from(x & m)]));
        }
    }
}

#[test]
fn x64_leaf_guard_returns_before_saving_registers() {
    use blaze_lir::{IntCond, builder::MemAttrs, func::SlotKind};
    let alloc = test_alloc();
    let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
    let sig = b.sig(Conv::SysV64, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    let slot = b.slot(8, 3, SlotKind::Named);
    let entry = b.create_block(BlockKind::Normal);
    let early = b.create_block(BlockKind::Normal);
    let slow = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let x = b.param(Ty::I64);
    let zero = b.iconst(Ty::I64, 0);
    let done = b.icmp(IntCond::Eq, x, zero);
    b.br(Flags::NONE, done, (early, &[]), (slow, &[]));
    b.begin(early);
    b.ret(&[x]);
    b.begin(slow);
    let p = b.slot_addr(slot);
    b.store(Flags::VOLATILE, x, p, 0, MemAttrs::aligned(3));
    // Force values live simultaneously in the slow arm, including nonvolatile registers.
    let loads: [Value; 10] = core::array::from_fn(|_| b.load(Ty::I64, Flags::VOLATILE, p, 0, MemAttrs::aligned(3)));
    let sum = must_some(loads.into_iter().reduce(|a, v| b.binary(Op::Add, Flags::NONE, a, v)));
    b.ret(&[sum]);
    let f = must_ok(b.finish_checked());
    let code = must_ok(super::x86_64::emit_opt_x64(f.view(), &NoNames, CallMode::GotSlot, 0, false, alloc));
    let prologue = must_some_msg(code.code.windows(4).position(|w| w == [0x55, 0x48, 0x89, 0xe5]), "slow frame");
    assert!(code.code[..prologue].contains(&0xc3), "ret before push rbp");
    assert_eq!(code.code[prologue + 4], 0x53, "slow path saves rbx");
    assert!(code.frame > 0);
    assert_eq!(code.unwind_frame, None);
    let exec = must_some(place_x64(&code));
    // SAFETY: both paths implement the same one-argument SysV signature.
    let run: extern "C" fn(u64) -> u64 = unsafe { exec.as_fn() };
    assert_eq!(run(0), 0);
    assert_eq!(run(7), 70);
}

#[test]
fn x64_float_predicates_match_lir_on_ordered_and_unordered_inputs() {
    let alloc = test_alloc();
    for ty in [Ty::F32, Ty::F64] {
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::SysV64, Variadic::No, &[Param::of(ty); 2], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let lhs = b.param(ty);
        let rhs = b.param(ty);
        let mut predicates = b.iconst(Ty::I64, 0);
        for (bit, cond) in blaze_lir::FloatCond::ALL.into_iter().enumerate() {
            let yes = b.fcmp(cond, lhs, rhs);
            let value = b.convert(Op::Zext, Flags::NONE, Ty::I64, yes);
            let shift = b.iconst(Ty::I64, must_ok(u128::try_from(bit)));
            let shifted = b.binary(Op::Shl, Flags::NONE, value, shift);
            predicates = b.binary(Op::Or, Flags::NONE, predicates, shifted);
        }
        b.ret(&[predicates]);
        let f = must_ok(b.finish_verified());
        for tier in [OptTier::FastDev, OptTier::Release] {
            let (code, stats) = must_ok(emit_with_opt_tier(
                f.verified(), &NoNames, LINUX_X64, tier, CallMode::GotSlot, alloc,
            ));
            assert_eq!(stats.tpde_stream, tier == OptTier::FastDev);
            let exec = must_some(place_x64(&code));
            let values = [f32::NEG_INFINITY, -0.0, 0.0, 1.0, f32::INFINITY, f32::NAN];
            for x in values {
                for y in values {
                    let (got, args) = if ty == Ty::F32 {
                        // SAFETY: this instance takes two SysV single-precision arguments.
                        let run: extern "C" fn(f32, f32) -> u64 = unsafe { exec.as_fn() };
                        (run(x, y), [x, y].map(|v| Val::Int(u128::from(v.to_bits()))))
                    } else {
                        let (x, y) = (f64::from(x), f64::from(y));
                        // SAFETY: this instance takes two SysV double-precision arguments.
                        let run: extern "C" fn(f64, f64) -> u64 = unsafe { exec.as_fn() };
                        (run(x, y), [x, y].map(|v| Val::Int(u128::from(v.to_bits()))))
                    };
                    let Outcome::Returned(vals) = must_ok(eval::run_in(f.view(), &args, FUEL, alloc))
                    else { panic!("expected comparison result") };
                    assert_eq!(vals.as_slice(), &[Val::Int(u128::from(got))], "{tier:?} {ty:?} {x:?} {y:?}");
                }
            }
        }
    }
}

#[test]
fn x64_scalar_minmax_quiets_signaling_nans() {
    fn exercise<F: Copy + From<f32>, B: Eq + core::fmt::Debug>(
        run: extern "C" fn(F, F) -> F,
        op: Op,
        tier: OptTier,
        snan: F,
        bits: fn(F) -> B,
        quiet: fn(F) -> bool,
    ) {
        let ty = core::any::type_name::<F>();
        for rhs in [snan, F::from(f32::NAN)] {
            assert!(quiet(run(snan, rhs)), "{op:?} {ty} {tier:?}");
        }
        let (zero, neg_zero) = (F::from(0.0), F::from(-0.0));
        for result in [run(snan, neg_zero), run(neg_zero, snan)] {
            if matches!(op, Op::FminNum | Op::FmaxNum) {
                assert_eq!(bits(result), bits(neg_zero));
            } else {
                assert!(quiet(result));
            }
        }
        let expected = if matches!(op, Op::Fminimum | Op::FminNum) { neg_zero } else { zero };
        for result in [run(zero, neg_zero), run(neg_zero, zero)] {
            assert_eq!(bits(result), bits(expected), "{op:?} {ty} {tier:?}");
        }
    }

    let alloc = test_alloc();
    for ty in [Ty::F32, Ty::F64] {
        for op in [Op::FminNum, Op::FmaxNum, Op::Fminimum, Op::Fmaximum] {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::SysV64, Variadic::No, &[Param::of(ty); 2], &[Param::of(ty)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let lhs = b.param(ty);
            let rhs = b.param(ty);
            let result = b.binary(op, Flags::NONE, lhs, rhs);
            b.ret(&[result]);
            let f = must_ok(b.finish_verified());
            for tier in [OptTier::FastDev, OptTier::Release] {
                let (code, _) = must_ok(emit_with_opt_tier(
                    f.verified(), &NoNames, LINUX_X64, tier, CallMode::GotSlot, alloc,
                ));
                let exec = must_some(place_x64(&code));
                // SAFETY: the SysV signature has two parameters and a result of exactly ty.
                if ty == Ty::F32 {
                    let run: extern "C" fn(f32, f32) -> f32 = unsafe { exec.as_fn() };
                    exercise(run, op, tier, f32::from_bits(f32::INFINITY.to_bits() | 1),
                        f32::to_bits, |v| v.is_nan() && v.to_bits() & (1 << 22) != 0);
                } else {
                    let run: extern "C" fn(f64, f64) -> f64 = unsafe { exec.as_fn() };
                    exercise(run, op, tier, f64::from_bits(f64::INFINITY.to_bits() | 1),
                        f64::to_bits, |v| v.is_nan() && v.to_bits() & (1 << 51) != 0);
                }
            }
        }
    }
}

#[test]
fn x64_unary_rounding_matches_ieee_at_ties_and_adjacent_values() {
    fn check<F: Copy + core::ops::Neg<Output = F> + core::fmt::LowerExp, B: Eq>(
        run: extern "C" fn(F) -> F,
        round: fn(F) -> F,
        op: Op,
        features: u64,
        bits: fn(F) -> B,
        is_nan: fn(F) -> bool,
        magnitudes: [F; 13],
    ) {
        let ty = core::any::type_name::<F>();
        for magnitude in magnitudes {
            for v in [magnitude, -magnitude] {
                let want = round(v);
                let got = run(v);
                assert!(
                    bits(got) == bits(want) || (is_nan(got) && is_nan(want)),
                    "{op:?}({v:e}) {ty} features={features:#x}: {got:e} vs {want:e}",
                );
            }
        }
    }

    let ops: [(Op, fn(f32) -> f32, fn(f64) -> f64); 5] = [
        (Op::Fround, f32::round, f64::round),
        (Op::Floor, f32::floor, f64::floor),
        (Op::Ceil, f32::ceil, f64::ceil),
        (Op::Ftrunc, f32::trunc, f64::trunc),
        (Op::Nearest, f32::round_ties_even, f64::round_ties_even),
    ];
    let alloc = test_alloc();
    for features in [0, Machine::AVX2] {
        let machine = Machine { features, ..LINUX_X64 };
        for ty in [Ty::F32, Ty::F64] {
            for (op, round32, round64) in ops {
                let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
                let sig = b.sig(Conv::C, Variadic::No, &[Param::of(ty)], &[Param::of(ty)]);
                b.set_signature(sig);
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                let x = b.param(ty);
                let rounded = b.unary(op, Flags::NONE, x);
                b.ret(&[rounded]);
                let f = must_ok(b.finish_checked());
                for tier in [OptTier::FastDev, OptTier::Release] {
                    let (code, stats) = must_ok(emit_with_opt_tier(
                        must_ok(verify(f.view())), &NoNames, machine, tier, CallMode::GotSlot, alloc,
                    ));
                    assert_eq!(stats.tpde_stream, tier == OptTier::FastDev);
                    let opcode = if ty == Ty::F64 { 0x0b } else { 0x0a };
                    let has_round = code.code.windows(3).any(|w| w == [0x0f, 0x3a, opcode]);
                    assert_eq!(has_round, features != 0, "{op:?} {ty:?}");
                    if features != 0 && !host_has_avx2() {
                        continue;
                    }
                    let exec = must_some(place_x64(&code));
                    // SAFETY: the placed SysV function takes and returns exactly ty.
                    if ty == Ty::F64 {
                        let run: extern "C" fn(f64) -> f64 = unsafe { exec.as_fn() };
                        let half = 0.5_f64;
                        let integral = 4503599627370496.0_f64;
                        check(run, round64, op, features, f64::to_bits, f64::is_nan, [
                            0.0, f64::from_bits(1), half.next_down(), half, half.next_up(),
                            1.5, 2.5, 3.75, integral.next_down(), integral, f64::MAX,
                            f64::INFINITY, f64::NAN,
                        ]);
                    } else {
                        let run: extern "C" fn(f32) -> f32 = unsafe { exec.as_fn() };
                        let half = 0.5_f32;
                        let integral = 8388608.0_f32;
                        check(run, round32, op, features, f32::to_bits, f32::is_nan, [
                            0.0, f32::from_bits(1), half.next_down(), half, half.next_up(),
                            1.5, 2.5, 3.75, integral.next_down(), integral, f32::MAX,
                            f32::INFINITY, f32::NAN,
                        ]);
                    }
                }
            }
        }
    }
}

/// One named GPR and one named double. Read five GPRs and seven XMM slots, then a
/// stack integer and double. XMM7 lives at byte 160 of the 176-byte save area.
#[test]
fn x64_sysv_va_start_and_va_arg_cross_both_register_limits() {
    use blaze_lir::{IntCond, builder::MemAttrs, func::SlotKind};
    let alloc = test_alloc();
    let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
    let sig = b.sig(Conv::C, Variadic::Yes, &[Param::of(Ty::PTR), Param::of(Ty::F64)], &[]);
    b.set_signature(sig);
    let va_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
    let start = b.intrinsic("blaze.va_start_sysv64", va_sig);
    let slot = b.slot(24, 3, SlotKind::Named);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let out = b.param(Ty::PTR);
    let _named_fp = b.param(Ty::F64);
    let va = b.slot_addr(slot);
    let _ = b.target_intrinsic(start, &[va]);
    let word = MemAttrs::aligned(3);
    let field = MemAttrs::aligned(2);
    let area = b.load(Ty::PTR, Flags::NONE, va, 16, word);
    let mut stack = b.load(Ty::PTR, Flags::NONE, va, 8, word);
    let eight = b.iconst(Ty::I64, 8);
    let mut gp = b.load(Ty::I32, Flags::NONE, va, 0, field);
    let mut fp = b.load(Ty::I32, Flags::NONE, va, 4, field);
    // Select the address before loading, exactly as the scalar va_arg expansion does.
    for i in 0..14 {
        let (offset, limit, stride) = if i < 5 || i == 12 { (&mut gp, 48, 8) } else { (&mut fp, 176, 16) };
        let end = b.iconst(Ty::I32, limit);
        let step = b.iconst(Ty::I32, stride);
        let in_reg = b.icmp(IntCond::Ult, *offset, end);
        let index = b.convert(Op::Zext, Flags::NONE, Ty::I64, *offset);
        let reg = b.ptr_add(Flags::NONE, area, index);
        let from = b.select(Flags::NONE, in_reg, reg, stack);
        let bits = b.load(Ty::I64, Flags::NONE, from, 0, word);
        b.store(Flags::NONE, bits, out, i * 8, word);
        let next_offset = b.binary(Op::Add, Flags::NONE, *offset, step);
        *offset = b.select(Flags::NONE, in_reg, next_offset, *offset);
        let next_stack = b.ptr_add(Flags::NONE, stack, eight);
        stack = b.select(Flags::NONE, in_reg, stack, next_stack);
    }
    b.ret(&[]);
    let f = must_ok(b.finish_checked());
    for tier in [OptTier::FastDev, OptTier::Release] {
        let (code, stats) = must_ok(emit_with_opt_tier(
            must_ok(verify(f.view())), &NoNames, LINUX_X64, tier, CallMode::GotSlot, alloc,
        ));
        assert!(!stats.tpde_stream, "variadic definitions require full lowering");
        assert!(code.frame >= 176 + 24);
        let exec = must_some(place_x64(&code));
        // SAFETY: the generated C-variadic function has this exact named prefix and void result.
        let run: unsafe extern "C" fn(*mut u64, f64, ...) = unsafe { exec.as_fn() };
        let mut out = [0u64; 14];
        // SAFETY: each argument matches its consumed class, out holds all fourteen words.
        unsafe {
            run(
                out.as_mut_ptr(), -1.0, 1u64, 2u64, 3u64, 4u64, 5u64,
                6.0f64, 7.0f64, 8.0f64, 9.0f64, 10.0f64, 11.0f64, 12.0f64, 13u64, 14.0f64,
            );
        }
        for (i, got) in out.into_iter().enumerate() {
            let value = must_ok(u32::try_from(i + 1));
            let want = if i < 5 || i == 12 { u64::from(value) } else { f64::from(value).to_bits() };
            assert_eq!(got, want, "{tier:?} va_arg {i}");
        }
    }
}

/// `memset`, `memcpy`, `memmove` and `memcmp` of a runtime length (C routine calls) against
/// the evaluator: two words copied through a stack slot, their xor plus the compare.
#[test]
fn x64_bulk_memory_calls_match_evaluator() {
    let alloc = test_alloc();
    let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    let s1 = b.slot(16, 3, blaze_lir::func::SlotKind::Named);
    let s2 = b.slot(16, 3, blaze_lir::func::SlotKind::Named);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let x = b.param(Ty::I64);
    let y = b.param(Ty::I64);
    let n = b.param(Ty::I64);
    let p1 = b.slot_addr(s1);
    let p2 = b.slot_addr(s2);
    let attrs = blaze_lir::builder::MemAttrs::aligned(3);
    b.store(Flags::NONE, x, p1, 0, attrs);
    b.store(Flags::NONE, y, p1, 8, attrs);
    let fill = b.iconst(Ty::I8, 0x5a);
    let whole = b.iconst(Ty::I64, 16);
    b.bulk(Op::Memset, Flags::NONE, p2, fill, whole, blaze_lir::builder::MemAttrs::aligned(0));
    b.bulk(Op::Memcpy, Flags::NONE, p2, p1, n, blaze_lir::builder::MemAttrs::aligned(0));
    b.bulk(Op::Memmove, Flags::NONE, p2, p1, n, blaze_lir::builder::MemAttrs::aligned(0));
    let c = b.memcmp(p1, p2, n, blaze_lir::builder::MemAttrs::aligned(0));
    let w0 = b.load(Ty::I64, Flags::NONE, p2, 0, attrs);
    let w1 = b.load(Ty::I64, Flags::NONE, p2, 8, attrs);
    let xr = b.binary(Op::Xor, Flags::NONE, w0, w1);
    let cz = b.convert(Op::Zext, Flags::NONE, Ty::I64, c);
    let r = b.binary(Op::Add, Flags::NONE, xr, cz);
    b.ret(&[r]);
    let f = must_ok(b.finish_checked());
    let emitted = must_ok_msg(Optimizer::standalone().emit(must_ok(verify(f.view())), &NoNames, LINUX_X64, alloc), "emit");
    let exec = must_some_msg(place_x64(&emitted), "place");
    for (xv, yv, nv) in [(0x1122_3344_5566_7788u64, 0x99aa_bbcc_ddee_ff00u64, 16u64), (7, 9, 8), (1, 2, 0)] {
        let args = [Val::Int(u128::from(xv)), Val::Int(u128::from(yv)), Val::Int(u128::from(nv))];
        let want = match eval::run_in(f.view(), &args, FUEL, alloc) {
            Ok(Outcome::Returned(vals)) => match vals.as_slice() {
                [Val::Int(v)] => low_u64(*v),
                other @ ([] | [Val::Ptr { .. } | Val::Pair(..) | Val::Uninit | Val::Tuple { .. }] | [_, _, ..]) => {
                    panic!("eval returned {other:?}")
                }
            },
            other @ (Ok(Outcome::Trapped(_) | Outcome::Undefined { .. } | Outcome::OutOfFuel) | Err(_)) => {
                panic!("eval: {other:?}")
            }
        };
        // SAFETY: three i64 parameters and an i64 result.
        let run: unsafe extern "C" fn(u64, u64, u64) -> u64 = unsafe { exec.as_fn() };
        // SAFETY: all lengths fit both disjoint 16-byte slots.
        assert_eq!(unsafe { run(xv, yv, nv) }, want, "x={xv:#x} y={yv:#x} n={nv}");
    }
}

/// Runs `f(x, y) -> i64` on x86-64 and in the evaluator for each pair, asserting they agree.
fn agrees_on(f: &blaze_lir::Func<Alloc<'static>>, what: &str, pairs: &[(u64, u64)], width: u32) {
    let alloc = test_alloc();
    let emitted = Optimizer::standalone()
        .emit(must_ok(verify(f.view())), &NoNames, LINUX_X64, alloc)
        .unwrap_or_else(|e| panic!("{what}: emit: {e:?}"));
    let exec = place_x64(&emitted).unwrap_or_else(|| panic!("{what}: place"));
    for &(x, y) in pairs {
        let (x, y) = (x & mask(width), y & mask(width));
        let args = [Val::Int(u128::from(x)), Val::Int(u128::from(y))];
        let want = match eval::run_in(f.view(), &args, FUEL, alloc) {
            Ok(Outcome::Returned(vals)) => match vals.as_slice() {
                [Val::Int(v)] => low_u64(*v),
                other @ ([] | [Val::Ptr { .. } | Val::Pair(..) | Val::Uninit | Val::Tuple { .. }] | [_, _, ..]) => {
                    panic!("{what}: eval returned {other:?}")
                }
            },
            other @ (Ok(Outcome::Trapped(_) | Outcome::Undefined { .. } | Outcome::OutOfFuel) | Err(_)) => {
                panic!("{what}: eval: {other:?}")
            }
        };
        // SAFETY: the fixture takes two integers of the selected width and returns i64.
        assert_eq!(unsafe { call_regs(&exec, [x, y, 0, 0]) }, want, "{what} width {width} x={x:#x} y={y:#x}");
    }
}

/// Edge values of each width, as pairs.
fn edge_pairs(width: u32, alloc: Alloc<'static>) -> ScratchVecGuard<'static, (u64, u64)> {
    let m = mask(width);
    let min = 1u64 << (width - 1);
    let vals = [0, 1, 2, 3, m, m - 1, min, min - 1, min + 1, 0x5a5a_5a5a_5a5a_5a5a & m, m >> 1];
    let mut out = with alloc = alloc { scratch_vec(Vec::with_capacity(vals.len() * vals.len())) };
    for &a in &vals {
        for &b in &vals {
            with alloc = alloc { out.0.push((a, b)); }
        }
    }
    out
}

/// Every overflow op at 8, 16, 32 and 64 bits: both members, as `zext(value) * 2 + flag`
/// would lose the top bit, so the value xor (flag ? a constant : 0).
#[test]
fn x64_overflow_ops_match_evaluator() {
    let alloc = test_alloc();
    let ops = [Op::UaddOverflow, Op::SaddOverflow, Op::UsubOverflow, Op::SsubOverflow, Op::UmulOverflow, Op::SmulOverflow];
    for (width, ty) in [(8u32, Ty::I8), (16, Ty::I16), (32, Ty::I32), (64, Ty::I64)] {
        let pairs = edge_pairs(width, alloc);
        for op in ops {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(ty), Param::of(ty)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(ty);
            let y = b.param(ty);
            let pair = b.overflow(op, x, y);
            let v = b.project(pair, 0);
            let o = b.project(pair, 1);
            let vz = if width < 64 { b.convert(Op::Zext, Flags::NONE, Ty::I64, v) } else { v };
            let k = b.iconst(Ty::I64, 0x8000_0000_0000_0001);
            let zero = b.iconst(Ty::I64, 0);
            let s = b.select(Flags::NONE, o, k, zero);
            let r = b.binary(Op::Xor, Flags::NONE, vz, s);
            b.ret(&[r]);
            let f = must_ok(b.finish_checked());
            agrees_on(&f, op.name(), pairs.as_slice(), width);
        }
    }
}

/// The saturating ops at each width against the evaluator, on edge values.
#[test]
fn x64_saturating_ops_match_evaluator() {
    let alloc = test_alloc();
    for (width, ty) in [(8u32, Ty::I8), (16, Ty::I16), (32, Ty::I32), (64, Ty::I64)] {
        let pairs = edge_pairs(width, alloc);
        for op in [Op::UaddSat, Op::SaddSat, Op::UsubSat, Op::SsubSat] {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(ty), Param::of(ty)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(ty);
            let y = b.param(ty);
            let r = b.binary(op, Flags::NONE, x, y);
            let rz = if width < 64 { b.convert(Op::Zext, Flags::NONE, Ty::I64, r) } else { r };
            b.ret(&[rz]);
            let f = must_ok(b.finish_checked());
            agrees_on(&f, op.name(), pairs.as_slice(), width);
        }
    }
}

/// Nine integer parameters: the last three come from the caller's stack (`[rbp + 16 + 8k]`).
#[test]
fn x64_stack_parameters_are_read() {
    let alloc = test_alloc();
    let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
    let params = [Param::of(Ty::I64); 9];
    let sig = b.sig(Conv::C, Variadic::No, &params, &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let ps: [Value; 9] = core::array::from_fn(|_| b.param(Ty::I64));
    let mut acc = ps[0];
    for (k, &p) in ps.iter().enumerate().skip(1) {
        let w = b.iconst(Ty::I64, 1u128 << (4 * k));
        let t = b.binary(Op::Mul, Flags::NONE, p, w);
        acc = b.binary(Op::Add, Flags::NONE, acc, t);
    }
    b.ret(&[acc]);
    let f = must_ok(b.finish_checked());
    let emitted = must_ok_msg(Optimizer::standalone().emit(must_ok(verify(f.view())), &NoNames, LINUX_X64, alloc), "emit");
    let exec = must_some_msg(place_x64(&emitted), "place");
    // SAFETY: a System V function of nine integer parameters and one integer result.
    let g: extern "C" fn(u64, u64, u64, u64, u64, u64, u64, u64, u64) -> u64 = unsafe { exec.as_fn() };
    let want: u64 = (0..9u64).map(|k| (k + 1) << (4 * k)).sum();
    assert_eq!(g(1, 2, 3, 4, 5, 6, 7, 8, 9), want);
}

/// What an `atomic_rmw` of `kind` leaves in memory, of `width` bits, from `old` and `v`.
fn rmw_model(kind: blaze_lir::AtomicRmw, old: u64, v: u64, width: u32) -> u64 {
    use blaze_lir::AtomicRmw;
    let m = mask(width);
    let sx = |n: u64| (n << (64 - width)).cast_signed() >> (64 - width);
    let r = match kind {
        AtomicRmw::Xchg => v,
        AtomicRmw::Add => old.wrapping_add(v),
        AtomicRmw::Sub => old.wrapping_sub(v),
        AtomicRmw::And => old & v,
        AtomicRmw::Nand => !(old & v),
        AtomicRmw::Or => old | v,
        AtomicRmw::Xor => old ^ v,
        AtomicRmw::Max => if sx(old) >= sx(v) { old } else { v },
        AtomicRmw::Min => if sx(old) <= sx(v) { old } else { v },
        AtomicRmw::Umax => old.max(v),
        AtomicRmw::Umin => old.min(v),
    };
    r & m
}

/// Every `atomic_rmw` kind and a matching and a failing `cmpxchg`, at each width, against a
/// model (the evaluator runs no atomics): the value returned xor the value left in memory
/// times a constant.
#[test]
fn x64_atomics_match_model() {
    use blaze_lir::{AtomicRmw, Ordering};
    let alloc = test_alloc();
    let seq = Flags::NONE.with_ordering(Ordering::SeqCst);
    for (width, ty) in [(1u32, Ty::I1), (8, Ty::I8), (16, Ty::I16), (32, Ty::I32), (64, Ty::I64)] {
        let attrs = blaze_lir::builder::MemAttrs::aligned(3);
        let made = |b: &mut Builder<Alloc<'static>, Full>| -> (Value, Value, Value) {
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(ty), Param::of(ty)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let slot = b.slot(8, 3, blaze_lir::func::SlotKind::Named);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(ty);
            let y = b.param(ty);
            let p = b.slot_addr(slot);
            let byte = if ty == Ty::I1 {
                let bit = b.convert(Op::Zext, Flags::NONE, Ty::I8, x);
                let padding = b.iconst(Ty::I8, 0xfe);
                b.binary(Op::Or, Flags::NONE, bit, padding)
            } else {
                x
            };
            b.store(Flags::NONE, byte, p, 0, attrs);
            (p, x, y)
        };
        let widen = |b: &mut Builder<Alloc<'static>, Full>, value: Value| {
            if width < 64 { b.convert(Op::Zext, Flags::NONE, Ty::I64, value) } else { value }
        };
        let finish = |b: &mut Builder<Alloc<'static>, Full>, p: Value, got: Value| {
            let left = b.load(if ty == Ty::I1 { Ty::I8 } else { ty }, Flags::NONE, p, 0, attrs);
            let l = widen(b, left);
            let k = b.iconst(Ty::I64, 0x9e37_79b9_7f4a_7c15);
            let lk = b.binary(Op::Mul, Flags::NONE, l, k);
            let r = b.binary(Op::Xor, Flags::NONE, got, lk);
            b.ret(&[r]);
        };
        let k = 0x9e37_79b9_7f4a_7c15u64;
        let pairs = edge_pairs(width, alloc);
        let run = |f: &blaze_lir::Func<Alloc<'static>>, what: &dyn core::fmt::Display, model: &dyn Fn(u64, u64) -> (u64, u64)| {
            let emitted = Optimizer::standalone()
                .emit(must_ok(verify(f.view())), &NoNames, LINUX_X64, alloc)
                .unwrap_or_else(|e| panic!("{what}: emit: {e:?}"));
            let exec = place_x64(&emitted).unwrap_or_else(|| panic!("{what}: place"));
            for &(x, y) in pairs.as_slice() {
                let (got, left) = model(x & mask(width), y & mask(width));
                let want = got ^ left.wrapping_mul(k);
                // SAFETY: two integer arguments, one i64 result and only a private aligned stack slot.
                assert_eq!(unsafe { call_regs(&exec, [x, y, 0, 0]) }, want, "{what} width {width} x={x:#x} y={y:#x}");
            }
        };
        for kind in AtomicRmw::ALL {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let (p, _, y) = made(&mut b);
            let got = b.atomic_rmw(kind, seq, p, y, attrs);
            let got = widen(&mut b, got);
            finish(&mut b, p, got);
            let f = must_ok(b.finish_checked());
            run(&f, &format_args!("atomic_rmw {kind:?}"), &|x, y| (x, rmw_model(kind, x, y, width)));
        }
        for matching in [true, false] {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let (p, x, y) = made(&mut b);
            let expected = if matching { x } else { b.binary(Op::Xor, Flags::NONE, x, y) };
            let pair = b.cmpxchg(seq.with_failure(Ordering::SeqCst), p, expected, y, attrs);
            let old = b.project(pair, 0);
            let ok = b.project(pair, 1);
            // Preserve both i1 results. Adding in i1 loses simultaneous old/flag inversions.
            let old = widen(&mut b, old);
            let success = b.iconst(Ty::I64, 1 << 63);
            let zero = b.iconst(Ty::I64, 0);
            let okv = b.select(Flags::NONE, ok, success, zero);
            let got = b.binary(Op::Xor, Flags::NONE, old, okv);
            finish(&mut b, p, got);
            let f = must_ok(b.finish_checked());
            run(&f, &format_args!("cmpxchg matching={matching}"), &|x, y| {
                let expected = if matching { x } else { x ^ y };
                let ok = x == expected;
                let unchanged = if width == 1 { x | 0xfe } else { x };
                (x ^ (u64::from(ok) << 63), if ok { y } else { unchanged })
            });
        }
    }
}

#[test]
fn x64_opt_matches_evaluator_across_random_lir_programs() {
    let alloc = test_alloc();
    let compared = core::cell::Cell::new(0u32);
    let skipped = core::cell::Cell::new(0u32);

    blaze_sim::check(Config::cases(300), |tape: &Tape| {
        let program = blaze_lir::random::flat(tape, &blaze_lir::random::BASELINE, alloc)
            .map_err(|why| Broke::Harness(format!("build: {why:?}")))?;
        let view = program.func().view();
        let args = program.args();
        let v = verify(view).map_err(|why| Broke::Harness(format!("verify: {why:?}")))?;
        let vals = match eval::run_in(view, args, FUEL, alloc) {
            Ok(Outcome::Returned(vals)) => vals,
            Ok(Outcome::Trapped(_) | Outcome::Undefined { .. } | Outcome::OutOfFuel) => return Ok(()),
            Err(why) => return Err(Broke::Harness(format!("eval: {why:?}"))),
        };
        let [Val::Int(n)] = vals.as_slice() else {
            return Err(Broke::Harness(format!("unexpected BASELINE result: {vals:?}")));
        };
        let want = low_u64(*n);
        let garbage = tape.next_u64("garbage above arg widths");
        let mut regs = [0u64; 4];
        for (at, (inst, arg)) in view.params(Block(0)).zip(args).enumerate() {
            let Val::Int(bits) = *arg else {
                return Err(Broke::Harness(format!("unexpected BASELINE argument: {arg:?}")));
            };
            let inst_u32 = must_ok_msg(u32::try_from(inst), "inst fits u32");
            let width = view.ty(Value(inst_u32)).bits(64);
            regs[at] = low_u64(bits) | (garbage & !mask(width));
        }
        let emitted = match Optimizer::standalone().emit(v, &NoNames, LINUX_X64, alloc) {
            Ok(emitted) => emitted,
            Err(blaze_tier::TierError::Refused { .. }) => {
                skipped.set(skipped.get() + 1);
                return Ok(());
            }
            Err(why) => return Err(Broke::Harness(format!("emit: {why:?}"))),
        };
        let exec = place_x64(&emitted)
            .ok_or_else(|| Broke::Harness(format!("unsupported placement: {:?}", emitted.relocs.as_slice())))?;
        // SAFETY: BASELINE draws zero to four integers (at most 64 bits), uses private stack slots and returns i64.
        let got = unsafe { call_regs(&exec, regs) };
        if got != want {
            return Err(Broke::Oracle(format!(
                "x86-64 got {got:#x}, eval {want:#x} on {args:x?}\n{}",
                blaze_lir::print(view)
            )));
        }
        compared.set(compared.get() + 1);
        Ok(())
    });

    eprintln!("x86-64 vs eval: {} agreed, {} skipped", compared.get(), skipped.get());
    assert!(compared.get() >= 5);
}

/// Native 2-GPR `i128` operations on hardware against the evaluator on the function as built:
/// `a = x | y << 64`, `b = y | x << 64` (for a shift, `b = y`, taken modulo 128), the result
/// folded to one `i64` as `lo ^ hi.rotate_left(1)` (a comparison zero-extended).
#[test]
fn x64_i128_ops_match_evaluator() {
    use blaze_lir::flags::IntCond;
    let alloc = test_alloc();
    enum Kind {
        Op(Op),
        Cmp(IntCond),
    }
    impl core::fmt::Display for Kind {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            match self {
                Self::Cmp(cond) => write!(f, "icmp {cond:?}"),
                Self::Op(op) => f.write_str(op.name()),
            }
        }
    }
    let kinds = [
        Kind::Cmp(IntCond::Eq),
        Kind::Cmp(IntCond::Ne),
        Kind::Cmp(IntCond::Ult),
        Kind::Cmp(IntCond::Sge),
        Kind::Op(Op::Add),
        Kind::Op(Op::Sub),
        Kind::Op(Op::Mul),
        Kind::Op(Op::Shl),
        Kind::Op(Op::Lshr),
        Kind::Op(Op::Ashr),
        Kind::Op(Op::Rotl),
        Kind::Op(Op::Rotr),
    ];
    let mut pairs = edge_pairs(64, alloc);
    for p in [(0, 64), (u64::MAX, 63), (1, 127), (0x8000_0000_0000_0001, 65), (7, 128), (u64::MAX, 200)] {
        with alloc = alloc { pairs.0.push(p); }
    }
    for kind in &kinds {
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64), Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let (x, y) = (b.param(Ty::I64), b.param(Ty::I64));
        let (wx, wy) = (b.convert(Op::Zext, Flags::NONE, Ty::I128, x), b.convert(Op::Zext, Flags::NONE, Ty::I128, y));
        let sixty_four = b.iconst(Ty::I128, 64);
        let (hx, hy) = (b.binary(Op::Shl, Flags::NONE, wx, sixty_four), b.binary(Op::Shl, Flags::NONE, wy, sixty_four));
        let a = b.binary(Op::Or, Flags::NONE, wx, hy);
        let c = b.binary(Op::Or, Flags::NONE, wy, hx);
        let what = kind;
        let r = match *kind {
            Kind::Cmp(cond) => {
                let hit = b.icmp(cond, a, c);
                b.convert(Op::Zext, Flags::NONE, Ty::I64, hit)
            }
            Kind::Op(op) => {
                let amount = if matches!(op, Op::Shl | Op::Lshr | Op::Ashr | Op::Rotl | Op::Rotr) { wy } else { c };
                let r = b.binary(op, Flags::NONE, a, amount);
                let lo = b.convert(Op::Trunc, Flags::NONE, Ty::I64, r);
                let hi = b.binary(Op::Lshr, Flags::NONE, r, sixty_four);
                let hi = b.convert(Op::Trunc, Flags::NONE, Ty::I64, hi);
                let one = b.iconst(Ty::I64, 1);
                let hi = b.binary(Op::Rotl, Flags::NONE, hi, one);
                b.binary(Op::Xor, Flags::NONE, lo, hi)
            }
        };
        b.ret(&[r]);
        let f = must_ok(b.finish_checked());
        let emitted = Optimizer::standalone()
            .emit(must_ok(verify(f.view())), &NoNames, LINUX_X64, alloc)
            .unwrap_or_else(|e| panic!("{what}: emit: {e:?}"));
        let exec = place_x64(&emitted).unwrap_or_else(|| panic!("{what}: place"));
        for &(xv, yv) in pairs.as_slice() {
            let args = [Val::Int(u128::from(xv)), Val::Int(u128::from(yv))];
            let want = match eval::run_in(f.view(), &args, FUEL, alloc) {
                Ok(Outcome::Returned(vals)) => match vals.as_slice() {
                    [Val::Int(v)] => low_u64(*v),
                    other @ ([] | [Val::Ptr { .. } | Val::Pair(..) | Val::Uninit | Val::Tuple { .. }] | [_, _, ..]) => {
                        panic!("{what}: eval returned {other:?}")
                    }
                },
                other @ (Ok(Outcome::Trapped(_) | Outcome::Undefined { .. } | Outcome::OutOfFuel) | Err(_)) => {
                    panic!("{what}: eval: {other:?}")
                }
            };
            // SAFETY: both inputs and the folded result are i64.
            let run: extern "C" fn(u64, u64) -> u64 = unsafe { exec.as_fn() };
            assert_eq!(run(xv, yv), want, "{what} x={xv:#x} y={yv:#x}");
        }
    }
}

#[test]
fn x64_i128_switch_compares_both_words() {
    let alloc = test_alloc();
    let low = 0x0123_4567_89ab_cdef_u64;
    let high = 0xfedc_ba98_7654_3210_u64;
    let combined = (u128::from(high) << 64) | u128::from(low);
    for pass_edge_args in [false, true] {
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I128); 7], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let [entry, default, zero, low_only, high_only, full] =
            [(); 6].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let live = [(); 6].map(|_| b.param(Ty::I128));
        let scrutinee = b.param(Ty::I128);
        // All six earlier pairs are live at the switch when forwarding edge arguments.
        // They fill the allocator's twelve allocatable SysV registers before the scrutinee.
        let default_args = if pass_edge_args { live.as_slice() } else { &[] };
        let full_args = [scrutinee];
        let full_args = if pass_edge_args { full_args.as_slice() } else { &[] };
        b.switch(
            scrutinee,
            (default, default_args),
            &[
                (0, (zero, &[])),
                (u128::from(low), (low_only, &[])),
                (u128::from(high) << 64, (high_only, &[])),
                (combined, (full, full_args)),
            ],
        );
        b.begin(default);
        let params = pass_edge_args.then(|| [(); 6].map(|_| b.param(Ty::I128)));
        let mut result = b.iconst(Ty::I64, 90);
        if let Some(params) = params {
            for param in params {
                let part = b.convert(Op::Trunc, Flags::NONE, Ty::I64, param);
                result = b.binary(Op::Add, Flags::NONE, result, part);
            }
        }
        b.ret(&[result]);
        for (block, result) in [(zero, 10), (low_only, 20), (high_only, 30)] {
            b.begin(block);
            let result = b.iconst(Ty::I64, result);
            b.ret(&[result]);
        }
        b.begin(full);
        let result = if pass_edge_args {
            let arg = b.param(Ty::I128);
            let shift = b.iconst(Ty::I128, 64);
            let high_arg = b.binary(Op::Lshr, Flags::NONE, arg, shift);
            b.convert(Op::Trunc, Flags::NONE, Ty::I64, high_arg)
        } else {
            b.iconst(Ty::I64, 40)
        };
        b.ret(&[result]);
        let func = must_ok(b.finish_checked());
        let emitted = must_ok_msg(super::x86_64::emit_opt_x64(
            func.view(),
            &NoNames,
            super::CallMode::GotSlot,
            LINUX_X64.features,
            false,
            alloc,
        ), "emit the switch with its original CFG");
        let exec = must_some_msg(place_x64(&emitted), "place i128 switch");
        // SAFETY: this is the SysV signature declared in LIR, with `exec` held live.
        let run: extern "C" fn(u128, u128, u128, u128, u128, u128, u128) -> u64 =
            unsafe { exec.as_fn() };
        let miss = if pass_edge_args { 111 } else { 90 };
        let full_hit = if pass_edge_args { high } else { 40 };
        for (input, expected) in [
            (0, 10),
            (u128::from(low), 20),
            (u128::from(high) << 64, 30),
            (combined, full_hit),
            (combined ^ (1u128 << 96), miss),
            (combined ^ (1u128 << 32), miss),
            (1, miss),
        ] {
            assert_eq!(
                run(1, 2, 3, 4, 5, 6, input),
                expected,
                "edge args={pass_edge_args}, input={input:#034x}"
            );
        }
    }
}

#[test]
fn x64_i128_load_store_across_disp32_limit() {
    use blaze_lir::builder::MemAttrs;

    let alloc = test_alloc();
    let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR)], &[]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let (src, dst) = (b.param(Ty::PTR), b.param(Ty::PTR));
    let value = b.load(Ty::I128, Flags::NONE, src, i32::MAX, MemAttrs::aligned(0));
    b.store(Flags::NONE, value, dst, i32::MAX, MemAttrs::aligned(0));
    b.ret(&[]);
    let func = must_ok(b.finish_checked());
    let emitted = must_ok_msg(super::x86_64::emit_opt_x64(
        func.view(),
        &NoNames,
        super::CallMode::GotSlot,
        LINUX_X64.features,
        false,
        alloc,
    ), "emit both i128 accesses with maximum signed displacements");
    let exec = must_some_msg(place_x64(&emitted), "place i128 copy");
    // SAFETY: this is the SysV signature declared in LIR, with `exec` held live.
    let run: unsafe extern "C" fn(*const u128, *mut u128) = unsafe { exec.as_fn() };
    let input = 0xfedc_ba98_7654_3210_0123_4567_89ab_cdef_u128;
    let mut output = 0_u128;
    let bias = must_ok(usize::try_from(i32::MAX));
    // SAFETY: wrapping subtraction retains provenance. The fixture adds the
    // bias back before loading and storing disjoint, live u128 objects.
    unsafe { run((&raw const input).wrapping_byte_sub(bias), (&raw mut output).wrapping_byte_sub(bias)) };
    assert_eq!(output, input);
}

/// `shuffle` of two 128-bit vectors at each lane width, with identity, broadcast, reversed,
/// interleaved and both-operand masks, run on x86-64 against LIR's rule: lane `i` of the
/// result is lane `mask[i]` of `a ++ b`.
#[test]
fn x64_shuffle_matches_rule() {
    use blaze_lir::Scalar;
    use blaze_lir::builder::MemAttrs;
    let alloc = test_alloc();
    for (elem, lanes) in [(Scalar::I8, 16u32), (Scalar::I16, 8), (Scalar::I32, 4), (Scalar::I64, 2)] {
        let ty = must_some(Ty::vector(elem, lanes));
        let n = lanes;
        let n_usize = must_ok_msg(usize::try_from(n), "lanes fit usize");
        let mut masks: [ScratchVecGuard<'_, u32>; 5] =
            core::array::from_fn(|_| with alloc = alloc { scratch_vec(Vec::with_capacity(n_usize)) });
        for i in 0..n {
            with alloc = alloc {
                masks[0].0.push(i);
                masks[1].0.push(1);
                masks[2].0.push(n - 1 - i);
                masks[3].0.push(if i % 2 == 0 { i } else { n + i });
                masks[4].0.push((i * 3 + 1) % (2 * n));
            }
        }
        for mask in &masks {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let pa = b.param(Ty::PTR);
            let pb = b.param(Ty::PTR);
            let pout = b.param(Ty::PTR);
            let va = b.load(ty, Flags::NONE, pa, 0, MemAttrs::aligned(0));
            let vb = b.load(ty, Flags::NONE, pb, 0, MemAttrs::aligned(0));
            let s = b.shuffle(ty, va, vb, mask.as_slice());
            b.store(Flags::NONE, s, pout, 0, MemAttrs::aligned(0));
            let zero = b.iconst(Ty::I64, 0);
            b.ret(&[zero]);
            let f = must_ok(b.finish_checked());
            let emitted = must_ok(Optimizer::standalone().emit(must_ok(verify(f.view())), &NoNames, LINUX_X64, alloc));
            let exec = must_some(place_x64(&emitted));
            let a: [u8; 16] = core::array::from_fn(|i| 0x10 + must_ok_msg(u8::try_from(i), "0..16 fits u8"));
            let bb: [u8; 16] = core::array::from_fn(|i| 0xa0 + must_ok_msg(u8::try_from(i), "0..16 fits u8"));
            let mut out = [0u8; 16];
            // SAFETY: matches the placed SysV signature.
            let run: unsafe extern "C" fn(*const u8, *const u8, *mut u8) -> u64 = unsafe { exec.as_fn() };
            // SAFETY: Each input and the disjoint output hold a full 16-byte vector.
            unsafe { run(a.as_ptr(), bb.as_ptr(), out.as_mut_ptr()) };
            let w = 16 / n_usize;
            let mut both = [0u8; 32];
            both[..16].copy_from_slice(&a);
            both[16..].copy_from_slice(&bb);
            let mut want = with alloc = alloc { scratch_vec(Vec::with_capacity(16)) };
            for &k in mask.as_slice() {
                let ki = must_ok_msg(usize::try_from(k), "lane fits usize");
                with alloc = alloc { want.0.extend_from_slice(&both[ki * w..(ki + 1) * w]); }
            }
            assert_eq!(out.as_slice(), want.as_slice(), "{lanes} lanes, mask {:?}", mask.as_slice());
        }
    }
}

#[test]
fn x64_pshufd_uses_lir_element_indices() {
    use super::x86_64::single_source_pshufd;
    use blaze_lir::Scalar;

    let words = must_some(Ty::vector(Scalar::I16, 8));
    let dwords = must_some(Ty::vector(Scalar::F32, 4));
    let qwords = must_some(Ty::vector(Scalar::I64, 2));
    assert_eq!(single_source_pshufd(words, 1, 2, &[6, 7, 4, 5, 2, 3, 0, 1]), Some((1, 0x1b)));
    assert_eq!(single_source_pshufd(dwords, 1, 2, &[5, 7, 4, 6]), Some((2, 0x8d)));
    assert_eq!(single_source_pshufd(qwords, 1, 2, &[1, 0]), Some((1, 0x4e)));
    assert_eq!(single_source_pshufd(words, 1, 2, &[0, 1, 2, 3]), None);
    let bytes = must_some(Ty::vector(Scalar::I8, 16));
    let mut indices: [u32; 16] = core::array::from_fn(|i| must_ok(u32::try_from(i)));
    indices[15] = 32;
    assert_eq!(single_source_pshufd(bytes, 1, 1, &indices), None);
}

#[test]
fn x64_pshufd_encoding_and_byte_results() {
    use blaze_lir::Scalar;
    use blaze_lir::builder::MemAttrs;
    let alloc = test_alloc();
    let ty = must_some(Ty::vector(Scalar::I8, 16));
    let lanes = |bases: [u32; 4]| -> [u32; 16] {
        core::array::from_fn(|i| bases[i / 4] + must_ok(u32::try_from(i % 4)))
    };
    let mut split = lanes([4, 28, 0, 24]);
    split[1] += 16;
    let mut broken = lanes([0, 4, 8, 12]);
    broken.swap(13, 14);
    for (indices, same, expected) in [
        (lanes([0, 4, 8, 12]), false, Some(0xe4)),
        (lanes([12, 8, 4, 0]), false, Some(0x1b)),
        (lanes([8, 8, 8, 8]), false, Some(0xaa)),
        (lanes([4, 12, 0, 8]), false, Some(0x8d)),
        (lanes([20, 28, 16, 24]), false, Some(0x8d)),
        (split, true, Some(0x8d)),
        (lanes([4, 28, 0, 24]), false, None),
        (lanes([1, 4, 8, 12]), false, None),
        (broken, false, None),
        (split, false, None),
    ] {
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR); 3], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let pa = b.param(Ty::PTR);
        let pb = b.param(Ty::PTR);
        let pout = b.param(Ty::PTR);
        let va = b.load(ty, Flags::NONE, pa, 0, MemAttrs::aligned(0));
        let vb = if same { va } else { b.load(ty, Flags::NONE, pb, 0, MemAttrs::aligned(0)) };
        let result = b.shuffle(ty, va, vb, &indices);
        b.store(Flags::NONE, result, pout, 0, MemAttrs::aligned(0));
        let zero = b.iconst(Ty::I64, 0);
        b.ret(&[zero]);
        let f = must_ok(b.finish_checked());
        let emitted = must_ok(super::x86_64::emit_opt_x64(f.view(), &NoNames, CallMode::GotSlot, 0, false, alloc));
        let code = emitted.code.as_slice();
        let mut shuffles = code.windows(4).enumerate().filter(|(_, w)| w[..2] == [0x0f, 0x70]);
        let actual = shuffles.next().map(|(i, w)| {
            assert!(matches!(&code[..i], [.., 0x66] | [.., 0x66, 0x40..=0x4f]));
            assert_eq!(w[2] & 0xc0, 0xc0, "register source");
            w[3]
        });
        assert_eq!(actual, expected, "{indices:?}, same={same}, {code:02x?}");
        assert!(shuffles.next().is_none());
        // The fallback stages both inputs with MOVDQU [rsp + disp], xmm.
        let scratch = code.windows(5).any(|w| {
            w[..2] == [0x0f, 0x7f] && w[2] & 0xc7 == 0x44 && w[3..] == [0x24, 0xd0]
        });
        assert_eq!(scratch, expected.is_none(), "{code:02x?}");

        let exec = must_some(place_x64(&emitted));
        let input: [u8; 32] = core::array::from_fn(|i| must_ok(u8::try_from(i)));
        let mut out = [0u8; 16];
        // SAFETY: matches the placed SysV signature.
        let run: unsafe extern "C" fn(*const u8, *const u8, *mut u8) -> u64 = unsafe { exec.as_fn() };
        // SAFETY: Each input half holds 16 bytes and the 16-byte result is separate.
        unsafe { run(input.as_ptr(), input[16..].as_ptr(), out.as_mut_ptr()) };
        let want = indices.map(|i| input[must_ok(usize::try_from(if same { i % 16 } else { i }))]);
        assert_eq!(out, want, "{indices:?}, same={same}");
    }
}

/// A `shuffle` of two `<16 x i8>` into an `<8 x i8>` (the low half, as core's `simd_shuffle!`
/// takes it), stored: the store writes exactly its 8 bytes.
#[test]
fn x64_shuffle_to_64_bit_vector_stores_8_bytes() {
    use blaze_lir::Scalar;
    use blaze_lir::builder::MemAttrs;
    let alloc = test_alloc();
    let v16 = must_some(Ty::vector(Scalar::I8, 16));
    let v8 = must_some(Ty::vector(Scalar::I8, 8));
    let mask = [0u32, 17, 2, 19, 4, 21, 30, 7];
    let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let pa = b.param(Ty::PTR);
    let pb = b.param(Ty::PTR);
    let pout = b.param(Ty::PTR);
    let va = b.load(v16, Flags::NONE, pa, 0, MemAttrs::aligned(0));
    let vb = b.load(v16, Flags::NONE, pb, 0, MemAttrs::aligned(0));
    let s = b.shuffle(v8, va, vb, &mask);
    b.store(Flags::NONE, s, pout, 0, MemAttrs::aligned(0));
    let zero = b.iconst(Ty::I64, 0);
    b.ret(&[zero]);
    let f = must_ok(b.finish_checked());
    let emitted = must_ok(Optimizer::standalone().emit(must_ok(verify(f.view())), &NoNames, LINUX_X64, alloc));
    let exec = must_some(place_x64(&emitted));
    let a: [u8; 16] = core::array::from_fn(|i| 0x10 + must_ok_msg(u8::try_from(i), "0..16 fits u8"));
    let bb: [u8; 16] = core::array::from_fn(|i| 0xa0 + must_ok_msg(u8::try_from(i), "0..16 fits u8"));
    let mut out = [0xeeu8; 16];
    // SAFETY: matches the placed SysV signature.
    let run: unsafe extern "C" fn(*const u8, *const u8, *mut u8) -> u64 = unsafe { exec.as_fn() };
    // SAFETY: The two reads span 16 bytes each and the separate output holds the 8-byte store.
    unsafe { run(a.as_ptr(), bb.as_ptr(), out.as_mut_ptr()) };
    let mut both = [0u8; 32];
    both[..16].copy_from_slice(&a);
    both[16..].copy_from_slice(&bb);
    let mut want = [0xeeu8; 16];
    for (slot, &k) in want[..8].iter_mut().zip(mask.iter()) {
        *slot = both[must_ok_msg(usize::try_from(k), "lane fits usize")];
    }
    assert_eq!(out, want);
}

/// stdarch's `__cpuid_count` block on x86-64 (`mov {0:r}, rbx; cpuid; xchg {0:r}, rbx`,
/// `out(reg)`, `inout("eax")`, `inout("ecx")`, `out("edx")`), its four outputs stored, run on
/// this host against `core::arch::x86_64::__cpuid_count`.
#[test]
fn x64_cpuid_asm_matches_core() {
    use blaze_lir::builder::{AsmOperand, AsmPiece, MemAttrs, RegKind};
    use blaze_lir::func::{AsmOperandKind, AsmRec};
    let alloc = test_alloc();
    let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I32), Param::of(Ty::I32), Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let leaf = b.param(Ty::I32);
    let sub_leaf = b.param(Ty::I32);
    let out = b.param(Ty::PTR);
    let op = |kind, reg, reg_kind| AsmOperand { kind, reg, reg_kind, aux: 0 };
    let id = b.asm_block(
        &[
            AsmPiece::Text("mov "),
            AsmPiece::Operand { index: 0, modifier: Some('r') },
            AsmPiece::Text(", rbx\ncpuid\nxchg "),
            AsmPiece::Operand { index: 0, modifier: Some('r') },
            AsmPiece::Text(", rbx"),
        ],
        &[
            op(AsmOperandKind::Out, "reg", RegKind::Class),
            op(AsmOperandKind::InOut, "eax", RegKind::Reg),
            op(AsmOperandKind::InOut, "ecx", RegKind::Reg),
            op(AsmOperandKind::Out, "edx", RegKind::Reg),
        ],
        AsmRec::NOSTACK | AsmRec::PRESERVES_FLAGS,
        "",
    );
    let ty = b.compound(&[Ty::I32; 4]);
    let r = b.asm(id, ty, &[leaf, sub_leaf]);
    // `CpuidResult`'s order: eax, ebx, ecx, edx; the block's members: ebx, eax, ecx, edx.
    for (member, at) in [(1u32, 0i32), (0, 4), (2, 8), (3, 12)] {
        let x = b.project(r, member);
        b.store(Flags::NONE, x, out, at, MemAttrs::aligned(2));
    }
    let zero = b.iconst(Ty::I64, 0);
    b.ret(&[zero]);
    let f = must_ok(b.finish_checked());
    let emitted = must_ok_msg(Optimizer::standalone().emit(must_ok(verify(f.view())), &NoNames, LINUX_X64, alloc), "emit");
    let exec = must_some_msg(place_x64(&emitted), "place");
    for (leaf, sub_leaf) in [(0u32, 0u32), (1, 0), (7, 0), (0xb, 1)] {
        let mut got = [0u32; 4];
        // SAFETY: matches the placed SysV signature.
        let run: unsafe extern "C" fn(u32, u32, *mut u32) -> u64 = unsafe { exec.as_fn() };
        // SAFETY: The CPUID fixture stores four aligned words in got.
        unsafe { run(leaf, sub_leaf, got.as_mut_ptr()) };
        let want = core::arch::x86_64::__cpuid_count(leaf, sub_leaf);
        // Leaf 0xb's edx is the running core's x2APIC id: compare the rest.
        let want = [want.eax, want.ebx, want.ecx, if leaf == 0xb { got[3] } else { want.edx }];
        assert_eq!(got, want, "leaf {leaf:#x}.{sub_leaf}");
    }
}

/// An `asm!` block of one class operand, an explicit input and an `inout` with a split output
/// (`mov {0}, rax; xchg {0}, rcx`), with an input live across it and a second block of one
/// output: the parallel input move, the outputs and the value kept across both.
#[test]
fn x64_asm_moves_inputs_and_outputs() {
    use blaze_lir::builder::{AsmOperand, AsmPiece, RegKind};
    use blaze_lir::func::{AsmOperandKind, AsmRec};
    let alloc = test_alloc();
    let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64), Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let a = b.param(Ty::I64);
    let c = b.param(Ty::I64);
    let op = |kind, reg, reg_kind| AsmOperand { kind, reg, reg_kind, aux: 0 };
    let swap = b.asm_block(
        &[
            AsmPiece::Text("mov "),
            AsmPiece::Operand { index: 0, modifier: None },
            AsmPiece::Text(", rax\nxchg "),
            AsmPiece::Operand { index: 0, modifier: None },
            AsmPiece::Text(", rcx"),
        ],
        &[op(AsmOperandKind::Out, "reg", RegKind::Class), op(AsmOperandKind::In, "rax", RegKind::Reg), op(AsmOperandKind::InOut, "rcx", RegKind::Reg)],
        0,
        "",
    );
    let ty = b.compound(&[Ty::I64, Ty::I64]);
    // rcx's input is `a`, rax's `c`: the inputs cross the registers they come in.
    let r = b.asm(swap, ty, &[c, a]);
    let x = b.project(r, 0);
    let y = b.project(r, 1);
    // `mov {0:e}, {1:e}` of one class input and one class output: the low half, zero-extended.
    let low = b.asm_block(
        &[AsmPiece::Text("mov "), AsmPiece::Operand { index: 0, modifier: Some('e') }, AsmPiece::Text(", "), AsmPiece::Operand { index: 1, modifier: Some('e') }],
        &[op(AsmOperandKind::LateOut, "reg", RegKind::Class), op(AsmOperandKind::In, "reg", RegKind::Class)],
        AsmRec::PURE | AsmRec::NOMEM | AsmRec::NOSTACK,
        "",
    );
    let z = b.asm(low, Ty::I64, &[a]);
    let eight = b.iconst(Ty::I64, 8);
    let sixteen = b.iconst(Ty::I64, 16);
    let xs = b.binary(Op::Shl, Flags::NONE, x, sixteen);
    let ys = b.binary(Op::Shl, Flags::NONE, y, eight);
    let s = b.binary(Op::Xor, Flags::NONE, xs, ys);
    let s = b.binary(Op::Xor, Flags::NONE, s, z);
    let s = b.binary(Op::Add, Flags::NONE, s, c);
    b.ret(&[s]);
    let f = must_ok(b.finish_checked());
    let emitted = must_ok_msg(Optimizer::standalone().emit(must_ok(verify(f.view())), &NoNames, LINUX_X64, alloc), "emit");
    let exec = must_some_msg(place_x64(&emitted), "place");
    for (a, c) in [(1u64, 2u64), (0x1_0000_0003, 5), (u64::MAX, 0x77)] {
        // {0} = rax = c, then xchg with rcx = a: x = a, y (rcx) = c.
        let want = ((a << 16) ^ (c << 8) ^ (a & 0xffff_ffff)).wrapping_add(c);
        // SAFETY: two i64 arguments and one i64 result.
        let run: extern "C" fn(u64, u64) -> u64 = unsafe { exec.as_fn() };
        assert_eq!(run(a, c), want, "a {a:#x} c {c:#x}");
    }
}

/// `bitrev` at 8, 16, 32 and 64 bits against the evaluator, on edge values.
#[test]
fn x64_bitrev_matches_evaluator() {
    let alloc = test_alloc();
    for (width, ty) in [(8u32, Ty::I8), (16, Ty::I16), (32, Ty::I32), (64, Ty::I64)] {
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(ty), Param::of(ty)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(ty);
        let _y = b.param(ty);
        let r = b.unary(Op::Bitrev, Flags::NONE, x);
        let rz = if width < 64 { b.convert(Op::Zext, Flags::NONE, Ty::I64, r) } else { r };
        b.ret(&[rz]);
        let f = must_ok(b.finish_checked());
        let pairs = edge_pairs(width, alloc);
        agrees_on(&f, "bitrev", pairs.as_slice(), width);
    }
}

/// The integer reduces of a 64-bit vector made by a `shuffle` (so its register's upper 8 bytes
/// hold other lanes) read only its own lanes.
#[test]
fn x64_reduce_of_64_bit_vector_reads_its_lanes() {
    use blaze_lir::Scalar;
    use blaze_lir::builder::MemAttrs;
    let alloc = test_alloc();
    for (elem, bits) in [(Scalar::I8, 8u32), (Scalar::I16, 16), (Scalar::I32, 32)] {
        let full = must_some(Ty::vector(elem, 128 / bits));
        let half = must_some(Ty::vector(elem, 64 / bits));
        let lane_ty = must_some(Ty::int(bits));
        let n = 64 / bits;
        let mut mask = with alloc = alloc { scratch_vec(Vec::with_capacity(must_ok_msg(usize::try_from(n), "n fits usize"))) };
        for i in 0..n {
            with alloc = alloc { mask.0.push(2 * i); }
        }
        // `reduce_umax` is built for byte lanes only (`pmaxub`).
        let umax: &[Op] = if bits == 8 { &[Op::ReduceUmax] } else { &[] };
        for &op in [Op::ReduceAdd, Op::ReduceAnd, Op::ReduceOr, Op::ReduceXor].iter().chain(umax) {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let pa = b.param(Ty::PTR);
            let pb = b.param(Ty::PTR);
            let va = b.load(full, Flags::NONE, pa, 0, MemAttrs::aligned(0));
            let vb = b.load(full, Flags::NONE, pb, 0, MemAttrs::aligned(0));
            let s = b.shuffle(half, va, vb, mask.as_slice());
            let r = b.convert(op, Flags::NONE, lane_ty, s);
            let rz = b.convert(Op::Zext, Flags::NONE, Ty::I64, r);
            b.ret(&[rz]);
            let f = must_ok(b.finish_checked());
            let emitted = must_ok(Optimizer::standalone().emit(must_ok(verify(f.view())), &NoNames, LINUX_X64, alloc));
            let exec = must_some(place_x64(&emitted));
            let a: [u8; 16] = [0x81, 0x7f, 0x13, 0xf0, 0x55, 0xaa, 0x01, 0xfe, 0x33, 0xcc, 0x0f, 0xf1, 0x80, 0x02, 0x44, 0xbb];
            let bb = [0xffu8; 16];
            let w = must_ok_msg(usize::try_from(bits / 8), "lane width fits usize");
            let mut lanes = with alloc = alloc { scratch_vec(Vec::with_capacity(mask.len())) };
            for &k in mask.as_slice() {
                let ki = must_ok_msg(usize::try_from(k), "lane index fits usize");
                let val = a[ki * w..(ki + 1) * w].iter().rev().fold(0u64, |v, &x| (v << 8) | u64::from(x));
                with alloc = alloc { lanes.0.push(val); }
            }
            let m = (1u64 << bits) - 1;
            let lanes = lanes.as_slice();
            let want = if op == Op::ReduceAdd {
                lanes.iter().fold(0u64, |v, &x| v.wrapping_add(x)) & m
            } else if op == Op::ReduceAnd {
                lanes.iter().fold(m, |v, &x| v & x)
            } else if op == Op::ReduceOr {
                lanes.iter().fold(0, |v, &x| v | x)
            } else if op == Op::ReduceXor {
                lanes.iter().fold(0, |v, &x| v ^ x)
            } else {
                assert_eq!(op, Op::ReduceUmax);
                must_some(lanes.iter().copied().max())
            };
            // SAFETY: matches the placed SysV signature.
            let run: unsafe extern "C" fn(*const u8, *const u8) -> u64 = unsafe { exec.as_fn() };
            // SAFETY: The reduction only reads the two live 16-byte vectors.
            assert_eq!(unsafe { run(a.as_ptr(), bb.as_ptr()) }, want, "{} at {bits} bits", op.name());
        }
    }
}

/// A function of 512-bit vectors on a machine without AVX-512 is taken to its lanes before the
/// selector: `<64 x i8>` loads, an add and a store give the bytes' wrapping sums.
#[test]
fn x64_vectors_past_the_machine_are_taken_to_lanes() {
    use blaze_lir::Scalar;
    use blaze_lir::builder::MemAttrs;
    let alloc = test_alloc();
    let v64 = must_some(Ty::vector(Scalar::I8, 64));
    let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let pa = b.param(Ty::PTR);
    let pb = b.param(Ty::PTR);
    let pout = b.param(Ty::PTR);
    let va = b.load(v64, Flags::NONE, pa, 0, MemAttrs::aligned(0));
    let vb = b.load(v64, Flags::NONE, pb, 0, MemAttrs::aligned(0));
    let s = b.binary(Op::Add, Flags::NONE, va, vb);
    b.store(Flags::NONE, s, pout, 0, MemAttrs::aligned(0));
    let zero = b.iconst(Ty::I64, 0);
    b.ret(&[zero]);
    let f = must_ok(b.finish_checked());
    let emitted = must_ok(Optimizer::standalone().emit(must_ok(verify(f.view())), &NoNames, LINUX_X64, alloc));
    let exec = must_some(place_x64(&emitted));
    let a: [u8; 64] = core::array::from_fn(|i| must_ok_msg(u8::try_from((i * 7 + 3) & 0xff), "masked to u8"));
    let bb: [u8; 64] = core::array::from_fn(|i| must_ok_msg(u8::try_from(250usize.wrapping_sub(i * 5) & 0xff), "masked to u8"));
    let mut out = [0u8; 64];
    // SAFETY: matches the placed SysV signature.
    let run: unsafe extern "C" fn(*const u8, *const u8, *mut u8) -> u64 = unsafe { exec.as_fn() };
    // SAFETY: Each disjoint buffer holds all 64 lanes.
    unsafe { run(a.as_ptr(), bb.as_ptr(), out.as_mut_ptr()) };
    let want: [u8; 64] = core::array::from_fn(|i| a[i].wrapping_add(bb[i]));
    assert_eq!(out, want);
}

/// `bitmask` of an `eq` compare's mask at each lane width (and 32 byte lanes in AVX2's 256
/// bits): lane `k`'s bit at bit `k`.
#[test]
fn x64_bitmask_of_a_compare_has_each_lanes_bit() {
    use blaze_lir::builder::MemAttrs;
    use blaze_lir::{IntCond, Scalar};
    let alloc = test_alloc();
    for (elem, lanes) in [(Scalar::I8, 16u32), (Scalar::I16, 8), (Scalar::I32, 4), (Scalar::I64, 2), (Scalar::I8, 32)] {
        let ty = must_some(Ty::vector(elem, lanes));
        let out = if lanes > 16 { Ty::I32 } else { must_some(Ty::int(lanes.max(8).next_power_of_two())) };
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let pa = b.param(Ty::PTR);
        let pb = b.param(Ty::PTR);
        let va = b.load(ty, Flags::NONE, pa, 0, MemAttrs::aligned(0));
        let vb = b.load(ty, Flags::NONE, pb, 0, MemAttrs::aligned(0));
        let m = b.icmp(IntCond::Eq, va, vb);
        let bits = b.convert(Op::Bitmask, Flags::NONE, out, m);
        let r = b.convert(Op::Zext, Flags::NONE, Ty::I64, bits);
        b.ret(&[r]);
        let f = must_ok(b.finish_checked());
        let machine = if lanes == 32 && host_has_avx2() { LINUX_AVX2 } else { LINUX_X64 };
        let emitted = must_ok(Optimizer::standalone().emit(must_ok(verify(f.view())), &NoNames, machine, alloc));
        let exec = must_some(place_x64(&emitted));
        let lanes_usize = must_ok_msg(usize::try_from(lanes), "lanes fit usize");
        let w = if lanes == 32 { 1 } else { 16 / lanes_usize };
        let a: [u8; 32] = core::array::from_fn(|i| must_ok_msg(u8::try_from(i), "0..32 fits u8"));
        // Lanes 0, 2, 3 and every fourth from 5 equal; the rest differ in their last byte.
        let equal = |k: usize| k == 0 || k == 2 || k == 3 || (k >= 5 && k % 4 == 1);
        let bb: [u8; 32] = core::array::from_fn(|i| if equal(i / w) || i % w != w - 1 { a[i] } else { a[i] ^ 0x40 });
        let want = (0..lanes_usize).filter(|&k| equal(k)).fold(0u64, |v, k| v | (1u64 << k));
        // SAFETY: matches the placed SysV signature.
        let run: unsafe extern "C" fn(*const u8, *const u8) -> u64 = unsafe { exec.as_fn() };
        // SAFETY: The compare reads at most 32 bytes from each array.
        assert_eq!(unsafe { run(a.as_ptr(), bb.as_ptr()) }, want, "{lanes} lanes");
    }
}

/// An op not built for a 64-bit vector (`add` of two `<8 x i8>`) takes its function to lanes.
#[test]
fn x64_64_bit_vector_add_is_taken_to_lanes() {
    use blaze_lir::Scalar;
    use blaze_lir::builder::MemAttrs;
    let alloc = test_alloc();
    let v8 = must_some(Ty::vector(Scalar::I8, 8));
    let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let pa = b.param(Ty::PTR);
    let pb = b.param(Ty::PTR);
    let pout = b.param(Ty::PTR);
    let va = b.load(v8, Flags::NONE, pa, 0, MemAttrs::aligned(0));
    let vb = b.load(v8, Flags::NONE, pb, 0, MemAttrs::aligned(0));
    let s = b.binary(Op::Add, Flags::NONE, va, vb);
    b.store(Flags::NONE, s, pout, 0, MemAttrs::aligned(0));
    let zero = b.iconst(Ty::I64, 0);
    b.ret(&[zero]);
    let f = must_ok(b.finish_checked());
    let emitted = must_ok(Optimizer::standalone().emit(must_ok(verify(f.view())), &NoNames, LINUX_X64, alloc));
    let exec = must_some(place_x64(&emitted));
    let a: [u8; 8] = [1, 2, 3, 250, 128, 0, 77, 255];
    let bb: [u8; 8] = [9, 254, 7, 10, 128, 0, 1, 1];
    let mut out = [0xeeu8; 16];
    // SAFETY: matches the placed SysV signature.
    let run: unsafe extern "C" fn(*const u8, *const u8, *mut u8) -> u64 = unsafe { exec.as_fn() };
    // SAFETY: Each input spans eight lanes and the output has space for all eight.
    unsafe { run(a.as_ptr(), bb.as_ptr(), out.as_mut_ptr()) };
    let mut want = [0xeeu8; 16];
    for i in 0..8 {
        want[i] = a[i].wrapping_add(bb[i]);
    }
    assert_eq!(out, want);
}

/// `bitcast` between vectors as wide is the same bits: `<16 x i8>` loaded, read as `<4 x i32>`
/// and added lane-wise.
#[test]
fn x64_vector_bitcast_keeps_the_bits() {
    use blaze_lir::Scalar;
    use blaze_lir::builder::MemAttrs;
    let alloc = test_alloc();
    let (v16, v4) = (must_some(Ty::vector(Scalar::I8, 16)), must_some(Ty::vector(Scalar::I32, 4)));
    let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let pa = b.param(Ty::PTR);
    let pout = b.param(Ty::PTR);
    let va = b.load(v16, Flags::NONE, pa, 0, MemAttrs::aligned(0));
    let words = b.convert(Op::Bitcast, Flags::NONE, v4, va);
    let sum = b.binary(Op::Add, Flags::NONE, words, words);
    b.store(Flags::NONE, sum, pout, 0, MemAttrs::aligned(0));
    let zero = b.iconst(Ty::I64, 0);
    b.ret(&[zero]);
    let f = must_ok(b.finish_checked());
    let emitted = must_ok(Optimizer::standalone().emit(must_ok(verify(f.view())), &NoNames, LINUX_X64, alloc));
    let exec = must_some(place_x64(&emitted));
    let a: [u8; 16] = core::array::from_fn(|i| must_ok_msg(u8::try_from((i * 37 + 11) & 0xff), "masked to u8"));
    let mut out = [0u8; 16];
    // SAFETY: matches the placed SysV signature.
    let run: unsafe extern "C" fn(*const u8, *mut u8) -> u64 = unsafe { exec.as_fn() };
    // SAFETY: The input and separate output span 16 bytes each.
    unsafe { run(a.as_ptr(), out.as_mut_ptr()) };
    let mut want = [0u8; 16];
    for (src, dst) in a.chunks_exact(4).zip(want.chunks_exact_mut(4)) {
        let word = u32::from_le_bytes([src[0], src[1], src[2], src[3]]).wrapping_mul(2);
        dst.copy_from_slice(&word.to_le_bytes());
    }
    assert_eq!(out, want);
}

/// Hardware oracle for x86-64 vector `Shl`, `Lshr`, `Ashr`, `Not`, and `Neg` on both baseline SSE2
/// and AVX2 (`vpsllvd`/`vpsrlvd`/`vpsravd`/`vpsllvq`/`vpsrlvq`), including modulo shift counts.
fn host_has_avx2() -> bool {
    is_x86_feature_detected!("avx2")
}

#[test]
fn x64_vector_shifts_not_neg_match_oracle() {
    use blaze_lir::Scalar;
    use blaze_lir::builder::MemAttrs;
    let alloc = test_alloc();
    let machines = [LINUX_X64, LINUX_AVX2];
    let n_machines = if host_has_avx2() { 2 } else { 1 };
    let v4 = must_some(Ty::vector(Scalar::I32, 4));
    let a: [u32; 4] = [0x8000_0001, 0xdead_beef, 0x1234_5678, 0xffff_ff00];
    let counts: [u32; 4] = [0, 7, 12, 37]; // 37 mod 32 == 5
    for &machine in &machines[..n_machines] {
        for op in [Op::Shl, Op::Lshr, Op::Ashr] {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let pa = b.param(Ty::PTR);
            let pb = b.param(Ty::PTR);
            let pout = b.param(Ty::PTR);
            let va = b.load(v4, Flags::NONE, pa, 0, MemAttrs::aligned(0));
            let vb = b.load(v4, Flags::NONE, pb, 0, MemAttrs::aligned(0));
            let res = b.binary(op, Flags::NONE, va, vb);
            b.store(Flags::NONE, res, pout, 0, MemAttrs::aligned(0));
            let zero = b.iconst(Ty::I64, 0);
            b.ret(&[zero]);
            let f = must_ok(b.finish_checked());
            let emitted = must_ok(Optimizer::standalone().emit(must_ok(verify(f.view())), &NoNames, machine, alloc));
            let exec = must_some(place_x64(&emitted));
            let mut out = [0u32; 4];
            // SAFETY: matches the placed SysV signature.
            let run: unsafe extern "C" fn(*const u32, *const u32, *mut u32) -> u64 = unsafe { exec.as_fn() };
            // SAFETY: The two inputs and separate result each hold four words.
            unsafe { run(a.as_ptr(), counts.as_ptr(), out.as_mut_ptr()) };
            let want: [u32; 4] = core::array::from_fn(|i| {
                if op == Op::Shl {
                    a[i].wrapping_shl(counts[i])
                } else if op == Op::Lshr {
                    a[i].wrapping_shr(counts[i])
                } else {
                    assert_eq!(op, Op::Ashr);
                    a[i].cast_signed().wrapping_shr(counts[i]).cast_unsigned()
                }
            });
            assert_eq!(out, want, "{op:?} features={:#x}", machine.features);
        }

        // Verify vector `Not` and `Neg` on `<4 x i32>`.
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let pa = b.param(Ty::PTR);
        let pout = b.param(Ty::PTR);
        let va = b.load(v4, Flags::NONE, pa, 0, MemAttrs::aligned(0));
        let inv = b.unary(Op::Not, Flags::NONE, va);
        let neg = b.unary(Op::Neg, Flags::NONE, inv);
        b.store(Flags::NONE, neg, pout, 0, MemAttrs::aligned(0));
        let zero = b.iconst(Ty::I64, 0);
        b.ret(&[zero]);
        let f = must_ok(b.finish_checked());
        let emitted = must_ok(Optimizer::standalone().emit(must_ok(verify(f.view())), &NoNames, machine, alloc));
        let exec = must_some(place_x64(&emitted));
        let mut out = [0u32; 4];
        // SAFETY: matches the placed SysV signature.
        let run: unsafe extern "C" fn(*const u32, *mut u32) -> u64 = unsafe { exec.as_fn() };
        // SAFETY: Both disjoint buffers span four words.
        unsafe { run(a.as_ptr(), out.as_mut_ptr()) };
        let want: [u32; 4] = core::array::from_fn(|i| (!a[i]).wrapping_neg());
        assert_eq!(out, want, "not+neg features={:#x}", machine.features);
    }
}

#[test]
fn x64_runs_i128_overflow_and_bitrev_oracle() {
    use blaze_lir::builder::MemAttrs;
    let alloc = test_alloc();

    let edges: [u128; 12] = [
        0,
        1,
        2,
        u128::MAX,             // -1i128
        u128::MAX - 1,         // -2i128
        1u128 << 63,
        (1u128 << 64) - 1,
        1u128 << 64,
        1u128 << 127,          // i128::MIN
        (1u128 << 127) - 1,    // i128::MAX
        0x0123_4567_89ab_cdef_fedc_ba98_7654_3210,
        0xffff_ffff_0000_0000_8000_0000_0000_0001,
    ];

    for op in [
        Op::UaddOverflow,
        Op::SaddOverflow,
        Op::UsubOverflow,
        Op::SsubOverflow,
        Op::UmulOverflow,
        Op::SmulOverflow,
    ] {
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let pa = b.param(Ty::PTR);
        let pb = b.param(Ty::PTR);
        let pout = b.param(Ty::PTR);
        let a = b.load(Ty::I128, Flags::NONE, pa, 0, MemAttrs::aligned(4));
        let bv = b.load(Ty::I128, Flags::NONE, pb, 0, MemAttrs::aligned(4));
        let pair = b.overflow(op, a, bv);
        let res = b.project(pair, 0);
        let ovf = b.project(pair, 1);
        b.store(Flags::NONE, res, pout, 0, MemAttrs::aligned(4));
        let ovf64 = b.convert(Op::Zext, Flags::NONE, Ty::I64, ovf);
        b.ret(&[ovf64]);
        let f = must_ok(b.finish_checked());
        let emitted = must_ok(Optimizer::standalone().emit(must_ok(verify(f.view())), &NoNames, LINUX_X64, alloc));
        let exec = must_some(place_x64(&emitted));

        for &lhs in &edges {
            for &rhs in &edges {
                let mut out: u128 = 0;
                // SAFETY: matches the placed SysV signature.
                let run: unsafe extern "C" fn(*const u128, *const u128, *mut u128) -> u64 = unsafe { exec.as_fn() };
                // SAFETY: The three disjoint u128 objects are 16-byte aligned.
                let got_ovf = unsafe { run(&lhs, &rhs, &mut out) };
                let (want_val, want_ovf) = if op == Op::UaddOverflow {
                    lhs.overflowing_add(rhs)
                } else if op == Op::UsubOverflow {
                    lhs.overflowing_sub(rhs)
                } else if op == Op::UmulOverflow {
                    lhs.overflowing_mul(rhs)
                } else {
                    let (a, b) = (lhs.cast_signed(), rhs.cast_signed());
                    let (v, o) = if op == Op::SaddOverflow {
                        a.overflowing_add(b)
                    } else if op == Op::SsubOverflow {
                        a.overflowing_sub(b)
                    } else {
                        assert_eq!(op, Op::SmulOverflow);
                        a.overflowing_mul(b)
                    };
                    (v.cast_unsigned(), o)
                };
                assert_eq!(out, want_val, "{op:?} value mismatch for ({lhs:#x}, {rhs:#x})");
                assert_eq!(got_ovf, u64::from(want_ovf), "{op:?} overflow mismatch for ({lhs:#x}, {rhs:#x})");
            }
        }
    }

    // Verify 128-bit `Op::Bitrev` on real x86-64 hardware.
    let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::PTR), Param::of(Ty::PTR)],
        &[Param::of(Ty::I64)],
    );
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let pin = b.param(Ty::PTR);
    let pout = b.param(Ty::PTR);
    let x = b.load(Ty::I128, Flags::NONE, pin, 0, MemAttrs::aligned(4));
    let r = b.unary(Op::Bitrev, Flags::NONE, x);
    b.store(Flags::NONE, r, pout, 0, MemAttrs::aligned(4));
    let zero = b.iconst(Ty::I64, 0);
    b.ret(&[zero]);
    let f = must_ok(b.finish_checked());
    let emitted = must_ok(Optimizer::standalone().emit(must_ok(verify(f.view())), &NoNames, LINUX_X64, alloc));
    let exec = must_some(place_x64(&emitted));
    for &x in &edges {
        let mut out: u128 = 0;
        // SAFETY: matches the placed SysV signature.
        let run: unsafe extern "C" fn(*const u128, *mut u128) -> u64 = unsafe { exec.as_fn() };
        // SAFETY: Both u128 objects are distinct and 16-byte aligned.
        unsafe { run(&x, &mut out) };
        assert_eq!(out, x.reverse_bits(), "i128 bitrev mismatch for {x:#x}");
    }
}

/// Hardware oracle for SSE4.2 `llvm.x86.sse42.crc32.{32.8,32.16,32.32,64.64}`, SSSE3
/// `llvm.x86.ssse3.pshuf.b.128`, and AVX2 `llvm.x86.avx2.pshuf.b` on real x86-64 silicon.
#[test]
fn x64_crc32_and_pshufb_match_hardware_oracle() {
    use blaze_lir::Scalar;
    use blaze_lir::builder::MemAttrs;

    let alloc = test_alloc();
    let ref_crc32c = |mut crc: u32, mut data: u64, bits: u32| -> u32 {
        for _ in 0..bits {
            let bit = (crc ^ blaze_own::low_u32(data)) & 1;
            crc >>= 1;
            if bit != 0 {
                crc ^= 0x82F6_3B78;
            }
            data >>= 1;
        }
        crc
    };

    if is_x86_feature_detected!("sse4.2") {
        for (name, crc_ty, data_ty, bits) in [
            ("llvm.x86.sse42.crc32.32.8", Ty::I32, Ty::I8, 8u32),
            ("llvm.x86.sse42.crc32.32.16", Ty::I32, Ty::I16, 16),
            ("llvm.x86.sse42.crc32.32.32", Ty::I32, Ty::I32, 32),
            ("llvm.x86.sse42.crc32.64.64", Ty::I64, Ty::I64, 64),
        ] {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64), Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let p_crc = b.param(Ty::I64);
            let p_data = b.param(Ty::I64);
            let v_crc = if crc_ty == Ty::I64 { p_crc } else { b.convert(Op::Trunc, Flags::NONE, crc_ty, p_crc) };
            let v_data = if data_ty == Ty::I64 { p_data } else { b.convert(Op::Trunc, Flags::NONE, data_ty, p_data) };
            let isig = b.sig(Conv::C, Variadic::No, &[Param::of(crc_ty), Param::of(data_ty)], &[Param::of(crc_ty)]);
            let iid = b.intrinsic(name, isig);
            let res = b.target_intrinsic(iid, &[v_crc, v_data]);
            let out = if crc_ty == Ty::I64 { res } else { b.convert(Op::Zext, Flags::NONE, Ty::I64, res) };
            b.ret(&[out]);
            let f = must_ok_msg(b.finish_checked(), "crc32 LIR");
            let emitted = must_ok(Optimizer::standalone().emit(must_ok(verify(f.view())), &NoNames, LINUX_X64, alloc));
            let exec = must_some(place_x64(&emitted));
            for (crc, data) in [
                (0u64, 0u64),
                (0x1234_5678_ffff_ffff, 0x0123_4567_89ab_cdef),
                (0xabcd_0000_dead_beef, 0xfedc_ba98_7654_3210),
            ] {
                // SAFETY: the CRC fixture wraps the narrow intrinsic in an i64 binary function.
                let run: extern "C" fn(u64, u64) -> u64 = unsafe { exec.as_fn() };
                let got = run(crc, data);
                let want = u64::from(ref_crc32c(blaze_own::low_u32(crc), data, bits));
                assert_eq!(got, want, "{name}({crc:#x}, {data:#x})");
            }
        }
    }

    if is_x86_feature_detected!("ssse3") {
        let v16 = must_some(Ty::vector(Scalar::I8, 16));
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let pa = b.param(Ty::PTR);
        let pm = b.param(Ty::PTR);
        let pout = b.param(Ty::PTR);
        let va = b.load(v16, Flags::NONE, pa, 0, MemAttrs::aligned(0));
        let vm = b.load(v16, Flags::NONE, pm, 0, MemAttrs::aligned(0));
        let isig = b.sig(Conv::C, Variadic::No, &[Param::of(v16), Param::of(v16)], &[Param::of(v16)]);
        let iid = b.intrinsic("llvm.x86.ssse3.pshuf.b.128", isig);
        let vr = b.target_intrinsic(iid, &[va, vm]);
        b.store(Flags::NONE, vr, pout, 0, MemAttrs::aligned(0));
        let zero = b.iconst(Ty::I64, 0);
        b.ret(&[zero]);
        let f = must_ok(b.finish_checked());
        let emitted = must_ok(Optimizer::standalone().emit(must_ok(verify(f.view())), &NoNames, LINUX_X64, alloc));
        let exec = must_some(place_x64(&emitted));
        let tbl: [u8; 16] = core::array::from_fn(|i| must_ok(u8::try_from(0xa0 + i)));
        let mask: [u8; 16] = [15, 0, 0x80, 7, 0x13, 0xff, 4, 2, 0x81, 14, 1, 0x25, 0x90, 8, 9, 10];
        let mut out = [0u8; 16];
        // SAFETY: matches the placed SysV signature.
        let run: unsafe extern "C" fn(*const u8, *const u8, *mut u8) -> u64 = unsafe { exec.as_fn() };
        // SAFETY: Both inputs and the separate result span 16 bytes each.
        unsafe { run(tbl.as_ptr(), mask.as_ptr(), out.as_mut_ptr()) };
        let want: [u8; 16] = core::array::from_fn(|i| if mask[i] & 0x80 != 0 { 0 } else { tbl[usize::from(mask[i] & 0x0f)] });
        assert_eq!(out, want, "ssse3 pshufb mismatch");
    }

    if host_has_avx2() {
        let v32 = must_some(Ty::vector(Scalar::I8, 32));
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let pa = b.param(Ty::PTR);
        let pm = b.param(Ty::PTR);
        let pout = b.param(Ty::PTR);
        let va = b.load(v32, Flags::NONE, pa, 0, MemAttrs::aligned(0));
        let vm = b.load(v32, Flags::NONE, pm, 0, MemAttrs::aligned(0));
        let isig = b.sig(Conv::C, Variadic::No, &[Param::of(v32), Param::of(v32)], &[Param::of(v32)]);
        let iid = b.intrinsic("llvm.x86.avx2.pshuf.b", isig);
        let vr = b.target_intrinsic(iid, &[va, vm]);
        b.store(Flags::NONE, vr, pout, 0, MemAttrs::aligned(0));
        let zero = b.iconst(Ty::I64, 0);
        b.ret(&[zero]);
        let f = must_ok(b.finish_checked());
        let emitted = must_ok(Optimizer::standalone().emit(must_ok(verify(f.view())), &NoNames, LINUX_AVX2, alloc));
        let exec = must_some(place_x64(&emitted));
        let tbl: [u8; 32] = core::array::from_fn(|i| must_ok(u8::try_from(0x40 + i)));
        let mask: [u8; 32] = core::array::from_fn(|i| match i % 5 {
            0 => 0x80,
            1 => must_ok(u8::try_from((15 - (i & 15)) | 0x30)),
            2 => must_ok(u8::try_from(i & 15)),
            3 => 0xff,
            4 => must_ok(u8::try_from((i * 7 + 3) & 15)),
            5.. => unreachable!(),
        });
        let mut out = [0u8; 32];
        // SAFETY: matches the placed SysV signature.
        let run: unsafe extern "C" fn(*const u8, *const u8, *mut u8) -> u64 = unsafe { exec.as_fn() };
        // SAFETY: Both inputs and the separate result span 32 bytes each.
        unsafe { run(tbl.as_ptr(), mask.as_ptr(), out.as_mut_ptr()) };
        let want: [u8; 32] = core::array::from_fn(|i| {
            let base = i & !15;
            if mask[i] & 0x80 != 0 { 0 } else { tbl[base + usize::from(mask[i] & 0x0f)] }
        });
        assert_eq!(out, want, "avx2 pshufb mismatch");
    }
}

/// Hardware oracle for x86-64 `#[unsafe(naked)]` (`naked_asm!` with local numeric label `jz 2f`,
/// `lea`, `xor`, `ret`), `rdtsc`, and `mov {}, qword ptr fs:[0]`.
#[test]
fn x64_naked_asm_and_rdtsc_and_fs_zero_match_hardware() {
    use blaze_lir::builder::{AsmOperand, AsmPiece, RegKind};
    use blaze_lir::func::{AsmOperandKind, AsmRec, FnAttrs};

    let alloc = test_alloc();

    // 1. Naked function: if `rdi == 0` return `0xdead`, else return `rdi + 16`.
    {
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        b.set_attrs(FnAttrs(FnAttrs::NAKED));
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let asm_id = b.asm_block(
            &[AsmPiece::Text(
                "test rdi, rdi\njz 2f\nlea rax, [rdi + 16]\nret\n2:\nmov eax, 0xdead\nret",
            )],
            &[],
            AsmRec::NAKED | AsmRec::NORETURN,
            "",
        );
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let _p0 = b.param(Ty::I64);
        b.asm(asm_id, Ty::NONE, &[]);
        b.unreachable();
        let f = must_ok(b.finish_checked());
        let emitted = must_ok(Optimizer::standalone().emit(must_ok(verify(f.view())), &NoNames, LINUX_X64, alloc));
        let exec = must_some(place_x64(&emitted));
        // SAFETY: both naked return paths take RDI and set RAX.
        let run: extern "C" fn(u64) -> u64 = unsafe { exec.as_fn() };
        assert_eq!(run(0), 0xdead);
        assert_eq!(run(100), 116);
    }

    // 2. `rdtsc`: two consecutive calls are monotonic (t2 >= t1 and t1 > 0).
    {
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let pair = b.compound(&[Ty::I32, Ty::I32]);
        let asm_id = b.asm_block(
            &[AsmPiece::Text("rdtsc")],
            &[
                AsmOperand { kind: AsmOperandKind::Out, reg: "eax", reg_kind: RegKind::Reg, aux: 0 },
                AsmOperand { kind: AsmOperandKind::Out, reg: "edx", reg_kind: RegKind::Reg, aux: 0 },
            ],
            AsmRec::NOMEM | AsmRec::NOSTACK | AsmRec::PRESERVES_FLAGS,
            "",
        );
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let out = b.asm(asm_id, pair, &[]);
        let p0 = b.project(out, 0);
        let p1 = b.project(out, 1);
        let lo = b.convert(Op::Zext, Flags::NONE, Ty::I64, p0);
        let hi = b.convert(Op::Zext, Flags::NONE, Ty::I64, p1);
        let sh = b.iconst(Ty::I64, 32);
        let hi_sh = b.binary(Op::Shl, Flags::NONE, hi, sh);
        let ts = b.binary(Op::Or, Flags::NONE, lo, hi_sh);
        b.ret(&[ts]);
        let f = must_ok(b.finish_checked());
        let emitted = must_ok(Optimizer::standalone().emit(must_ok(verify(f.view())), &NoNames, LINUX_X64, alloc));
        let exec = must_some(place_x64(&emitted));
        // SAFETY: the timestamp fixture has no parameters and returns i64.
        let run: extern "C" fn() -> u64 = unsafe { exec.as_fn() };
        let t1 = run();
        let t2 = run();
        assert!(t1 > 0 && t2 >= t1, "rdtsc must be non-zero and monotonic: t1={t1} t2={t2}");
    }

    // 3. `mov {}, qword ptr fs:[0]` matches native host TLS pointer.
    {
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let asm_id = b.asm_block(
            &[
                AsmPiece::Text("mov "),
                AsmPiece::Operand { index: 0, modifier: None },
                AsmPiece::Text(", qword ptr fs:[0]"),
            ],
            &[AsmOperand { kind: AsmOperandKind::Out, reg: "reg", reg_kind: RegKind::Class, aux: 0 }],
            AsmRec::NOSTACK | AsmRec::PRESERVES_FLAGS,
            "",
        );
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let tp = b.asm(asm_id, Ty::I64, &[]);
        b.ret(&[tp]);
        let f = must_ok(b.finish_checked());
        let emitted = must_ok(Optimizer::standalone().emit(must_ok(verify(f.view())), &NoNames, LINUX_X64, alloc));
        let exec = must_some(place_x64(&emitted));
        // SAFETY: the TLS fixture has no parameters and returns i64.
        let run: extern "C" fn() -> u64 = unsafe { exec.as_fn() };
        let got = run();
        let want: u64;
        // SAFETY: reading `fs:[0]` on x86-64 Linux returns the current thread's TCB self-pointer.
        unsafe { core::arch::asm!("mov {}, qword ptr fs:[0]", out(reg) want, options(nostack, preserves_flags, readonly)) };
        assert_eq!(got, want, "fs:[0] thread pointer mismatch");
    }
}

/// Hardware oracle on x86-64 for saturating integer vectors (`UaddSat`/`SaddSat`/`UsubSat`/`SsubSat`),
/// `Op::Insert`, vector FP (`Fdiv`/`Sqrt`/`Fneg`/`Fabs`), and min/max vector reductions.
#[test]
fn x64_vector_sat_insert_fp_and_reduces_match_oracle() {
    use blaze_lir::Scalar;
    use blaze_lir::builder::MemAttrs;
    let alloc = test_alloc();
    let avx2_ok = host_has_avx2();

    // 1. `<16 x i8>` saturating add/sub on SSE2 and (when host supports) AVX2.
    let a8: [u8; 16] = [0, 1, 127, 128, 255, 200, 50, 10, 0x7f, 0x80, 0x81, 0xfe, 42, 99, 1, 250];
    let b8: [u8; 16] = [0, 255, 1, 128, 1, 100, 60, 20, 0x7f, 0x80, 0x7f, 0x05, 42, 100, 2, 10];
    let v16i8 = must_some_msg(Ty::vector(Scalar::I8, 16), "v16i8");
    for op in [Op::UaddSat, Op::SaddSat, Op::UsubSat, Op::SsubSat] {
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let pa = b.param(Ty::PTR);
        let pb = b.param(Ty::PTR);
        let po = b.param(Ty::PTR);
        let va = b.load(v16i8, Flags::NONE, pa, 0, MemAttrs::aligned(0));
        let vb = b.load(v16i8, Flags::NONE, pb, 0, MemAttrs::aligned(0));
        let r = b.binary(op, Flags::NONE, va, vb);
        b.store(Flags::NONE, r, po, 0, MemAttrs::aligned(0));
        let zero = b.iconst(Ty::I64, 0);
        b.ret(&[zero]);
        let f = must_ok_msg(b.finish_checked(), "sat8 verifies");
        let want: [u8; 16] = core::array::from_fn(|i| {
            if op == Op::UaddSat {
                a8[i].saturating_add(b8[i])
            } else if op == Op::UsubSat {
                a8[i].saturating_sub(b8[i])
            } else if op == Op::SaddSat {
                a8[i].cast_signed().saturating_add(b8[i].cast_signed()).cast_unsigned()
            } else {
                assert_eq!(op, Op::SsubSat);
                a8[i].cast_signed().saturating_sub(b8[i].cast_signed()).cast_unsigned()
            }
        });
        let machines = [LINUX_X64, LINUX_AVX2];
        let n_machines = if avx2_ok { 2 } else { 1 };
        for &mach in &machines[..n_machines] {
            let emitted = must_ok_msg(Optimizer::standalone().emit(must_ok_msg(verify(f.view()), "verify"), &NoNames, mach, alloc), "emit");
            let exec = must_some_msg(place_x64(&emitted), "place");
            let mut out = [0u8; 16];
            // SAFETY: matches the placed SysV signature.
            let run: unsafe extern "C" fn(*const u8, *const u8, *mut u8) -> u64 = unsafe { exec.as_fn() };
            // SAFETY: Each disjoint array holds all 16 byte lanes.
            unsafe { run(a8.as_ptr(), b8.as_ptr(), out.as_mut_ptr()) };
            assert_eq!(out, want, "{op:?} mismatch on features={:#x}", mach.features);
        }
    }

    // 2. AVX2 `<4 x u32>` `UaddSat` / `UsubSat` + `Op::Insert` + `ReduceSmin`/`ReduceUmax`.
    if avx2_ok {
        let a32: [u32; 4] = [0, 100, u32::MAX - 5, 0x8000_0000];
        let b32: [u32; 4] = [1, 200, 10, 0x8000_0000];
        let v4i32 = must_some_msg(Ty::vector(Scalar::I32, 4), "v4i32");
        for op in [Op::UaddSat, Op::UsubSat] {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let pa = b.param(Ty::PTR);
            let pb = b.param(Ty::PTR);
            let po = b.param(Ty::PTR);
            let va = b.load(v4i32, Flags::NONE, pa, 0, MemAttrs::aligned(0));
            let vb = b.load(v4i32, Flags::NONE, pb, 0, MemAttrs::aligned(0));
            let r = b.binary(op, Flags::NONE, va, vb);
            b.store(Flags::NONE, r, po, 0, MemAttrs::aligned(0));
            let zero = b.iconst(Ty::I64, 0);
            b.ret(&[zero]);
            let f = must_ok_msg(b.finish_checked(), "sat32 verifies");
            let emitted = must_ok_msg(Optimizer::standalone().emit(must_ok_msg(verify(f.view()), "verify"), &NoNames, LINUX_AVX2, alloc), "emit");
            let exec = must_some_msg(place_x64(&emitted), "place");
            let mut out = [0u32; 4];
            // SAFETY: matches the placed SysV signature.
            let run: unsafe extern "C" fn(*const u32, *const u32, *mut u32) -> u64 = unsafe { exec.as_fn() };
            // SAFETY: Each disjoint array holds all four words.
            unsafe { run(a32.as_ptr(), b32.as_ptr(), out.as_mut_ptr()) };
            let want: [u32; 4] = core::array::from_fn(|i| {
                if op == Op::UaddSat {
                    a32[i].saturating_add(b32[i])
                } else {
                    assert_eq!(op, Op::UsubSat);
                    a32[i].saturating_sub(b32[i])
                }
            });
            assert_eq!(out, want, "AVX2 i32 {op:?} mismatch");
        }

        // `Op::Insert` into `<4 x i32>` lane 2.
        {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::I32), Param::of(Ty::PTR)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let pa = b.param(Ty::PTR);
            let val = b.param(Ty::I32);
            let po = b.param(Ty::PTR);
            let va = b.load(v4i32, Flags::NONE, pa, 0, MemAttrs::aligned(0));
            let ins = b.insert(va, val, 2);
            b.store(Flags::NONE, ins, po, 0, MemAttrs::aligned(0));
            let zero = b.iconst(Ty::I64, 0);
            b.ret(&[zero]);
            let f = must_ok_msg(b.finish_checked(), "insert verifies");
            let emitted = must_ok_msg(Optimizer::standalone().emit(must_ok_msg(verify(f.view()), "verify"), &NoNames, LINUX_AVX2, alloc), "emit");
            let exec = must_some_msg(place_x64(&emitted), "place");
            let mut out = [0u32; 4];
            // SAFETY: matches the placed SysV signature.
            let run: unsafe extern "C" fn(*const u32, u32, *mut u32) -> u64 = unsafe { exec.as_fn() };
            // SAFETY: The middle operand is i32 and both disjoint vectors span four words.
            unsafe { run(a32.as_ptr(), 0x1234_5678, out.as_mut_ptr()) };
            assert_eq!(out, [a32[0], a32[1], 0x1234_5678, a32[3]]);
        }

        // Vector FP `Fdiv` -> `Fabs` -> `Sqrt` -> `Fneg` on `<4 x f32>`.
        {
            let v4f32 = must_some_msg(Ty::vector(Scalar::F32, 4), "v4f32");
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let pa = b.param(Ty::PTR);
            let pb = b.param(Ty::PTR);
            let po = b.param(Ty::PTR);
            let va = b.load(v4f32, Flags::NONE, pa, 0, MemAttrs::aligned(0));
            let vb = b.load(v4f32, Flags::NONE, pb, 0, MemAttrs::aligned(0));
            let q = b.binary(Op::Fdiv, Flags::NONE, va, vb);
            let abs = b.unary(Op::Fabs, Flags::NONE, q);
            let sq = b.unary(Op::Sqrt, Flags::NONE, abs);
            let neg = b.unary(Op::Fneg, Flags::NONE, sq);
            b.store(Flags::NONE, neg, po, 0, MemAttrs::aligned(0));
            let zero = b.iconst(Ty::I64, 0);
            b.ret(&[zero]);
            let f = must_ok_msg(b.finish_checked(), "vfp verifies");
            let emitted = must_ok_msg(Optimizer::standalone().emit(must_ok_msg(verify(f.view()), "verify"), &NoNames, LINUX_AVX2, alloc), "emit");
            let exec = must_some_msg(place_x64(&emitted), "place");
            let af: [f32; 4] = [-16.0, 81.0, -100.0, 36.0];
            let bf: [f32; 4] = [4.0, -9.0, -4.0, 9.0];
            let mut out = [0.0f32; 4];
            // SAFETY: matches the placed SysV signature.
            let run: unsafe extern "C" fn(*const f32, *const f32, *mut f32) -> u64 = unsafe { exec.as_fn() };
            // SAFETY: The two inputs and separate output each hold four floats.
            unsafe { run(af.as_ptr(), bf.as_ptr(), out.as_mut_ptr()) };
            assert_eq!(out, [-2.0, -3.0, -5.0, -2.0]);
        }

        // `ReduceSmin` / `ReduceSmax` / `ReduceUmin` / `ReduceUmax` on `<4 x i32>`.
        let s32: [i32; 4] = [-10, 5, i32::MIN, 42];
        for (op, want) in [
            (Op::ReduceSmin, i32::MIN.cast_unsigned()),
            (Op::ReduceSmax, 42u32),
            (Op::ReduceUmin, 5u32),
            (Op::ReduceUmax, (-10i32).cast_unsigned()),
        ] {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let pa = b.param(Ty::PTR);
            let va = b.load(v4i32, Flags::NONE, pa, 0, MemAttrs::aligned(0));
            let red = b.convert(op, Flags::NONE, Ty::I32, va);
            let ext = b.convert(Op::Zext, Flags::NONE, Ty::I64, red);
            b.ret(&[ext]);
            let f = must_ok_msg(b.finish_checked(), "reduce32 verifies");
            let emitted = must_ok_msg(Optimizer::standalone().emit(must_ok_msg(verify(f.view()), "verify"), &NoNames, LINUX_AVX2, alloc), "emit");
            let exec = must_some_msg(place_x64(&emitted), "place");
            // SAFETY: matches the placed SysV signature.
            let run: unsafe extern "C" fn(*const i32) -> u64 = unsafe { exec.as_fn() };
            // SAFETY: The reduction reads exactly four i32 lanes.
            let got = unsafe { run(s32.as_ptr()) };
            assert_eq!(got, u64::from(want), "AVX2 {op:?} mismatch");
        }
    }
}

#[test]
fn x64_conversion_lanes_and_aliased_spills_run_on_hardware() {
    use super::{tests::conversion_runs::probes, x86_64::emit_opt_x64};
    use crate::lower_shared::{X64VecConvKind as Kind, X64VecConvPlan as Plan};

    let alloc = test_alloc();
    for (machine, wide) in [(LINUX_X64, false), (LINUX_AVX2, true)] {
        if wide && !host_has_avx2() {
            return;
        }
        for probe in probes(wide) {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            probe.build(&mut b, Conv::SysV64);
            let function = must_ok(b.finish_verified());
            let emitted = must_ok(emit_opt_x64(
                function.view(), &NoNames, CallMode::GotSlot, machine.features, false, alloc,
            ));
            if let Plan::Packed(kind) = must_some(Plan::plan_op(probe.op, probe.src, probe.dst, probe.flags, wide)) {
                // ModRM 0xf6 with REX.RB proves both sides used the XMM14 spill scratch.
                let opcode: &[u8] = match kind {
                    Kind::DqToPs => &[0x45, 0x0f, 0x5b, 0xf6],
                    Kind::PsToDq => &[0xf3, 0x45, 0x0f, 0x5b, 0xf6],
                    Kind::PsToPd => &[0x45, 0x0f, 0x5a, 0xf6],
                    Kind::PdToPs => &[0x66, 0x45, 0x0f, 0x5a, 0xf6],
                    Kind::DqToPd => &[0xf3, 0x45, 0x0f, 0xe6, 0xf6],
                };
                assert!(emitted.code.windows(opcode.len()).any(|bytes| bytes == opcode), "{probe:?}");
            }
            let exec = must_some(place_x64(&emitted));
            // SAFETY: this mapping implements the verified SysV two-pointer probe.
            unsafe { probe.check(&exec) };
        }
    }
}
