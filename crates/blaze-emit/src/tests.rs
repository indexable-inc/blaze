//! Baseline tests run emitted machine code in this process and compare its results with
//! the reference evaluator (`blaze_lir::eval`) on the same hand-built and random inputs.
//! The assembler word comparisons live in `blaze-enc-a64/src/enc_tests.rs`.

use std::alloc::Global;

use crate::test_support::{must_ok, must_ok_msg};

use blaze_lir::{
    Block, Builder, Flags, Full, IntCond, Op, Ty, Value, View,
    builder::{MemAttrs, Param, Variadic},
    eval::{self, Outcome, Val},
    func::{BlockKind, Conv, Ext, Func, RefKind, SlotKind},
};

use crate::{
    Code, EmitError, Isa, Os, Via, emit,
    enc::{self, Size},
};

/// The host OS the tests emit and run on (`Os::MacOs` on macOS, `Os::Linux` on Linux).
pub(crate) const HOST_OS: Os = if cfg!(target_os = "macos") { Os::MacOs } else { Os::Linux };

/// What the tests emit for: this host (Armv8.1+ with FEAT_LSE).
pub(crate) const ISA: Isa = Isa { arch: crate::Arch::Arm64, lse: true, os: HOST_OS };

mod tpde_production {
    use super::{
        BlockKind, Builder, Conv, Flags, Full, Func, Global, IntCond, MemAttrs, Op, Param,
        RefKind, Size, SlotKind, Ty, Variadic, View, enc, one, sum_func,
    };
    #[cfg(target_arch = "aarch64")]
    use super::{FUEL, Outcome, Val, eval, run};
    use crate::test_support::{must_ok, must_some};
    use blaze_code::{a64::read32, record::{OWN_RELRO, Space, Symbol}, unwind::Frame};
    use blaze_own::Alloc;
    use blaze_tier::{Machine, Named, Names, Outside, RoutinePlaces};
    use blaze_tier::record::{BasicDeclares, RelocKind, Sealed, declare, encode, read, seal};
    use crate::{CallMode, EmitProfile, OptTier, emit_with_opt_tier, tpde_stream_stats};

    struct Symbols;

    impl Names for Symbols {
        fn name(&self, of: Outside) -> Option<Named<'_>> {
            match of {
                Outside::Func(0) => Some(Named::Symbol(Symbol::of_name("callee"))),
                Outside::Static(0) => Some(Named::Symbol(Symbol::of_name("global"))),
                Outside::Func(_) | Outside::Static(_) | Outside::Vtable(_) | Outside::Tls(_)
                | Outside::TlsDesc | Outside::TlsGetter => None,
            }
        }

        fn routines(&self) -> RoutinePlaces { RoutinePlaces::NONE }
    }

    fn machine(os: blaze_tier::Os) -> Machine {
        Machine { arch: crate::Arch::Arm64, os, features: Machine::LSE }
    }

    fn streamed(func: View<'_>, target: Machine, mode: CallMode) -> Sealed<'static> {
        let alloc = Alloc::global();
        assert!(crate::tpde_a64::supports_tpde_stream(func));
        let verified = must_ok(blaze_lir::verify(func));
        let before = tpde_stream_stats();
        let tier = crate::opt::PgoTierClass::Cold.opt_tier();
        let (mut record, stats) = must_ok(emit_with_opt_tier(verified, &Symbols, target, tier, mode, alloc));
        // The per-emission flag proves this invocation hit, even with concurrent emitters.
        assert!(stats.tpde_stream);
        assert_eq!(stats.midend_passes_run, 0);
        assert!(tpde_stream_stats().hits > before.hits);
        if mode == CallMode::GotSlot {
            let before_record = tpde_stream_stats();
            let (live, _, _) = must_ok(crate::emit_opt_record_with_profile(
                verified, &Symbols, &RoutinePlaces::NONE, target, EmitProfile::Fast, &[], alloc,
            ));
            assert!(tpde_stream_stats().hits > before_record.hits);
            assert_eq!(live.code.as_slice(), record.code.as_slice());
            assert_eq!(live.relocs.as_slice(), record.relocs.as_slice());
        }
        must_ok(declare(&mut record, &BasicDeclares));
        let sealed = must_ok(seal(record));
        let mut bytes = blaze_own::Vec::new_in(alloc);
        encode(&sealed, &mut bytes);
        let decoded = must_ok(read(bytes.as_slice()));
        let record = sealed.record();
        assert_eq!(decoded.code(), record.code.as_slice());
        assert_eq!(decoded.relro(), record.relro.as_slice());
        assert_eq!(decoded.frame(), record.frame);
        assert_eq!(decoded.frame() % 16, 0);
        assert_eq!(decoded.unwind_frame(), Some(Frame::PLAIN));
        assert_eq!(decoded.relocs(), record.relocs.len());
        for (i, &reloc) in record.relocs.iter().enumerate() {
            assert_eq!(decoded.reloc(i), reloc);
            assert!(!reloc.in_relro);
            assert_eq!(reloc.at % 4, 0);
            if reloc.target != OWN_RELRO {
                assert_eq!(reloc.addend, 0);
            }
        }
        sealed
    }

    #[test]
    fn call_and_address_relocations_point_to_their_instructions() {
        let caller = one(&[Ty::I64], Ty::I64, |b, v| {
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            let callee = b.reference(RefKind::Func, 0);
            let result = b.call(Flags::NONE, callee, sig, v);
            b.binary(Op::Add, Flags::NONE, result, v[0])
        });
        let addresses = one(&[], Ty::I64, |b, _| {
            let global = b.reference(RefKind::Static, 0);
            let callee = b.reference(RefKind::Func, 0);
            let data = b.data_addr(global);
            let code = b.func_addr(callee);
            let bytes = b.data(&[4, 3, 2, 1], 2, &[]);
            let local = b.data_addr(bytes);
            let more = b.data(&[5, 6, 7], 4, &[]);
            let aligned = b.data_addr(more);
            let a = b.convert(Op::PtrAddr, Flags::NONE, Ty::I64, data);
            let bptr = b.convert(Op::PtrAddr, Flags::NONE, Ty::I64, code);
            let local = b.convert(Op::PtrAddr, Flags::NONE, Ty::I64, local);
            let aligned = b.convert(Op::PtrAddr, Flags::NONE, Ty::I64, aligned);
            let both = b.binary(Op::Xor, Flags::NONE, a, bptr);
            let locals = b.binary(Op::Xor, Flags::NONE, local, aligned);
            b.binary(Op::Xor, Flags::NONE, both, locals)
        });
        for os in [blaze_tier::Os::Linux, blaze_tier::Os::MacOs] {
            for mode in [CallMode::DirectBl, CallMode::GotSlot] {
                let sealed = streamed(caller.view(), machine(os), mode);
                let record = sealed.record();
                let word = |at: u32| read32(&record.code, u64::from(at));
                let first = record.relocs[0];
                assert_eq!(first.target, 0);
                assert_eq!(record.targets[0].space, Space::Func);
                match mode {
                    CallMode::DirectBl => {
                        assert_eq!(record.relocs.len(), 1);
                        assert_eq!(first.kind, RelocKind::Branch26);
                        assert_eq!(word(first.at), enc::bl(0));
                    }
                    CallMode::GotSlot => {
                        assert_eq!(record.relocs.len(), 2);
                        assert_eq!(first.kind, RelocKind::GotPage21);
                        assert_eq!(record.relocs[1].kind, RelocKind::GotPageOff12);
                        assert_eq!(record.relocs[1].at, first.at + 4);
                        assert_eq!(record.relocs[1].target, first.target);
                        assert_eq!(word(first.at), enc::adrp(16, 0));
                        assert_eq!(word(first.at + 4), enc::ldr(Size::X, 16, 16, 0));
                        assert_eq!(word(first.at + 8), enc::blr(16));
                    }
                }
            }
            for mode in [CallMode::DirectBl, CallMode::GotSlot] {
                let sealed = streamed(addresses.view(), machine(os), mode);
                let record = sealed.record();
                let word = |at: u32| read32(&record.code, u64::from(at));
                assert_eq!(record.relocs.len(), 8);
                for (pair, space) in record.relocs[..4].chunks_exact(2).zip([Space::Static, Space::Func]) {
                    assert_eq!(pair[0].kind, RelocKind::GotPage21);
                    assert_eq!(pair[1].kind, RelocKind::GotPageOff12);
                    assert_eq!(pair[1].at, pair[0].at + 4);
                    assert_eq!(pair[1].target, pair[0].target);
                    assert_eq!(record.targets[must_ok(usize::try_from(pair[0].target))].space, space);
                    assert_eq!(word(pair[0].at), enc::adrp(17, 0));
                    assert_eq!(word(pair[1].at) & !31, enc::ldr(Size::X, 0, 17, 0));
                }
                assert_eq!(&record.relro[..4], &[4, 3, 2, 1]);
                assert_eq!(&record.relro[16..19], &[5, 6, 7]);
                assert!(record.relro_align >= 4);
                for (pair, offset) in record.relocs[4..].chunks_exact(2).zip([0i64, 16]) {
                    assert_eq!(pair[0].kind, RelocKind::Page21);
                    assert_eq!(pair[1].kind, RelocKind::PageOff12 { scale: 0 });
                    assert_eq!(pair[1].at, pair[0].at + 4);
                    for reloc in pair {
                        assert_eq!(reloc.target, OWN_RELRO);
                        assert_eq!(reloc.addend, offset);
                    }
                    assert_eq!(word(pair[0].at), enc::adrp(17, 0));
                    assert_eq!(word(pair[1].at) & !31, enc::add_imm(0, 17, 0, false));
                }
            }
        }
    }

    #[test]
    fn missing_call_symbol_reports_the_fast_tier() {
        let func = one(&[], Ty::I64, |b, _| {
            let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I64)]);
            let missing = b.reference(RefKind::Func, 1);
            b.call(Flags::NONE, missing, sig, &[])
        });
        let verified = must_ok(blaze_lir::verify(func.view()));
        let abi = crate::OptRecordAbiOpts::for_machine_fast(machine(blaze_tier::Os::Linux));
        for mode in [CallMode::DirectBl, CallMode::GotSlot] {
            let attempt = crate::opt::try_tpde_stream_a64(verified, &Symbols, abi, mode, Alloc::global());
            assert!(matches!(attempt, Err(blaze_tier::TierError::NoName {
                tier: blaze_tier::TierName::Fast, of: Outside::Func(1),
            })));
        }
    }

    #[test]
    fn switch_edges_stack_and_indirect_call() {
        let mut b = Builder::<Global, Full>::new_in(64, Global);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let dispatch = b.create_block(BlockKind::Normal);
        let exit = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I64);
        let zero = b.iconst(Ty::I64, 0);
        let empty = b.icmp(IntCond::Eq, x, zero);
        b.br(Flags::NONE, empty, (exit, &[zero]), (dispatch, &[]));
        b.begin(dispatch);
        let big = b.iconst(Ty::I64, 0x1234_5678_9abc_def0);
        let bits = b.binary(Op::Xor, Flags::NONE, x, big);
        let below = b.icmp(IntCond::Ult, x, big);
        let selected = b.select(Flags::NONE, below, bits, x);
        b.switch(x, (exit, &[selected]), &[
            (5, (exit, &[big])), (0x1234_5678_9abc_def0, (exit, &[bits])),
        ]);
        b.begin(exit);
        let out = b.param(Ty::I64);
        b.ret(&[out]);
        let switch = must_ok(b.finish_checked());
        let stack = one(&[Ty::I64], Ty::I64, |b, v| {
            let a = b.slot(8, 3, SlotKind::Temp);
            let d = b.slot(8, 3, SlotKind::Temp);
            let src = b.slot_addr(a);
            let dst = b.slot_addr(d);
            let byte = b.iconst(Ty::I8, 0xa5);
            let eight = b.iconst(Ty::I64, 8);
            let five = b.iconst(Ty::I64, 5);
            b.store(Flags::NONE, v[0], src, 0, MemAttrs::aligned(3));
            b.bulk(Op::Memset, Flags::NONE, dst, byte, eight, MemAttrs::default());
            b.bulk(Op::Memcpy, Flags::NONE, dst, src, five, MemAttrs::default());
            let got = b.load(Ty::I64, Flags::NONE, dst, 0, MemAttrs::aligned(3));
            b.unary(Op::Popcnt, Flags::NONE, got)
        });
        let indirect = one(&[Ty::PTR, Ty::I64], Ty::I64, |b, v| {
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            // x0 holds the target on entry, then the argument. x1 must survive the call.
            let result = b.call_indirect(Flags::NONE, v[0], sig, &[v[1]]);
            b.binary(Op::Add, Flags::NONE, result, v[1])
        });
        let target = machine(if cfg!(target_os = "macos") { blaze_tier::Os::MacOs } else { blaze_tier::Os::Linux });
        let dispatch = streamed(switch.view(), target, CallMode::GotSlot);
        let memory = streamed(stack.view(), target, CallMode::GotSlot);
        let call = streamed(indirect.view(), target, CallMode::GotSlot);
        assert!(memory.record().frame >= 16);
        for body in [&dispatch, &memory, &call] {
            assert!(body.record().relocs.is_empty());
        }
        #[cfg(target_arch = "aarch64")]
        {
            use blaze_launch_rt::exec::Executable;
            extern "C" fn triple(x: u64) -> u64 { x.wrapping_mul(3) }
            let exec = |body: &Sealed<'_>| must_ok(Executable::new(&body.record().code, 0));
            let dispatch = exec(&dispatch);
            let memory = exec(&memory);
            let call = exec(&call);
            // SAFETY: verified C ABI (function pointer, u64) -> u64, with no unpatched sites.
            let apply: extern "C" fn(extern "C" fn(u64) -> u64, u64) -> u64 = unsafe { call.as_fn() };
            for x in [0u64, 5, 17, 0x1234_5678_9abc_def0, u64::MAX] {
                let args = [x, 0, 0, 0];
                let reference = must_ok(eval::run_in(switch.view(), &[Val::Int(u128::from(x))], FUEL, Global));
                let Outcome::Returned(values) = reference else { panic!("switch must return") };
                let Val::Int(expected) = values[0] else { panic!("switch must return i64") };
                assert_eq!(u128::from(run::call(&dispatch, args)), expected);
                let bytes = (x & 0x0000_00ff_ffff_ffff) | 0xa5a5_a500_0000_0000;
                assert_eq!(run::call(&memory, args), u64::from(bytes.count_ones()));
                assert_eq!(apply(triple, x), x.wrapping_mul(4));
            }
        }
    }

    #[test]
    fn narrow_popcnt_ignores_high_argument_bits() {
        let func = one(&[Ty::I32], Ty::I64, |b, v| {
            let count = b.unary(Op::Popcnt, Flags::NONE, v[0]);
            b.convert(Op::Zext, Flags::NONE, Ty::I64, count)
        });
        let sealed = streamed(func.view(), machine(blaze_tier::Os::Linux), CallMode::GotSlot);
        let code = &sealed.record().code;
        assert!(code.chunks_exact(4).any(|word| {
            read32(word, 0) & !(31 << 5) == enc::fmov_to_s(30, 0)
        }));
        #[cfg(target_arch = "aarch64")]
        {
            let exec = must_ok(blaze_launch_rt::exec::Executable::new(code, 0));
            assert_eq!(run::call(&exec, [0xffff_ffff_8000_0001, 0, 0, 0]), 2);
        }
    }

    #[test]
    fn projected_overflow_and_overlapping_move() {
        let target = machine(if cfg!(target_os = "macos") { blaze_tier::Os::MacOs } else { blaze_tier::Os::Linux });
        for op in [Op::UaddOverflow, Op::UsubOverflow, Op::SaddOverflow, Op::SsubOverflow] {
            let func = one(&[Ty::I64, Ty::I64], Ty::I64, |b, v| {
                let pair = b.overflow(op, v[0], v[1]);
                let low = b.project(pair, 0);
                let overflow = b.project(pair, 1);
                let complement = b.unary(Op::Not, Flags::NONE, low);
                b.select(Flags::NONE, overflow, complement, low)
            });
            let sealed = streamed(func.view(), target, CallMode::GotSlot);
            assert!(sealed.record().relocs.is_empty());
            #[cfg(target_arch = "aarch64")]
            {
                let exec = must_ok(blaze_launch_rt::exec::Executable::new(&sealed.record().code, 0));
                for x in [0u64, 1, (1 << 63) - 1, 1 << 63, u64::MAX] {
                    let args = [Val::Int(u128::from(x)), Val::Int(1)];
                    let result = must_ok(eval::run_in(func.view(), &args, FUEL, Global));
                    let Outcome::Returned(values) = result else { panic!("overflow must return") };
                    let Val::Int(expected) = values[0] else { panic!("expected integer") };
                    assert_eq!(u128::from(run::call(&exec, [x, 1, 0, 0])), expected);
                }
            }
        }

        // 63 bytes needs all ten pieces live before the first store.
        for len in 0u8..=64 {
            let moved = one(&[Ty::PTR, Ty::PTR], Ty::PTR, |b, v| {
                let count = b.iconst(Ty::I64, u128::from(len));
                b.bulk(Op::Memmove, Flags::NONE, v[0], v[1], count, MemAttrs::default());
                v[0]
            });
            let sealed = streamed(moved.view(), target, CallMode::GotSlot);
            assert!(sealed.record().relocs.is_empty());
            #[cfg(target_arch = "aarch64")]
            {
                let exec = must_ok(blaze_launch_rt::exec::Executable::new(&sealed.record().code, 0));
                // SAFETY: the sealed C memmove fixture takes two pointers and returns dst.
                let mv: unsafe extern "C" fn(*mut u8, *const u8) -> *mut u8 = unsafe { exec.as_fn() };
                for (dst, src) in [(2, 1), (1, 2), (1, 1)] {
                    let mut bytes: [u8; 67] = core::array::from_fn(|i| must_ok(u8::try_from(i)));
                    let mut expected = bytes;
                    expected.copy_within(src..src + usize::from(len), dst);
                    let base = bytes.as_mut_ptr();
                    let to = base.wrapping_add(dst);
                    // SAFETY: both ranges span len bytes of bytes, and memmove permits overlap.
                    assert_eq!(unsafe { mv(to, base.wrapping_add(src)) }, to);
                    assert_eq!(bytes, expected, "len={len} dst={dst} src={src}");
                }
            }
        }
    }

    #[test]
    fn trap_codes_and_unreachable_site() {
        for unreachable in [false, true] {
            let mut b = Builder::<Global, Full>::new_in(64, Global);
            let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            if unreachable {
                b.unreachable();
            } else {
                b.trap(37);
            }
            let func = must_ok(b.finish_checked());
            let sealed = streamed(func.view(), machine(blaze_tier::Os::Linux), CallMode::DirectBl);
            let record = sealed.record();
            let code = if unreachable { crate::pass::BRK_UNREACHABLE } else { 37 };
            assert!(record.code.ends_with(&enc::brk(code).to_le_bytes()));
            assert!(record.traps.is_empty());
            if unreachable {
                let (raw, _) = must_ok(crate::opt::misel::emit_tpde_stream_a64(
                    must_ok(blaze_lir::verify(func.view())), &Symbols, machine(blaze_tier::Os::Linux),
                    CallMode::DirectBl, Alloc::global(),
                ));
                assert_eq!(raw.traps.len(), 1);
                let trap = must_some(raw.traps.first());
                assert_eq!(trap.site, Some((0, 0)));
                assert_eq!(must_ok(usize::try_from(trap.at)) + 4, record.code.len());
            }
        }
    }

    #[test]
    fn sole_switch_default_holds_the_scrutinee_at_unreachable() {
        let mut b = Builder::<Global, Full>::new_in(64, Global);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let valid = b.create_block(BlockKind::Normal);
        let invalid = b.create_block(BlockKind::Cold);
        b.begin(entry);
        let tag = b.param(Ty::I64);
        b.switch(tag, (invalid, &[]), &[(7, (valid, &[]))]);
        b.begin(valid);
        let result = b.iconst(Ty::I64, 42);
        b.ret(&[result]);
        b.begin(invalid);
        b.unreachable();
        let func = must_ok(b.finish_checked());
        let target = machine(blaze_tier::Os::Linux);
        let sealed = streamed(func.view(), target, CallMode::GotSlot);
        assert!(sealed.record().traps.is_empty());
        let source = blaze_code::record::TrapSource {
            ordinal: 0, kind: blaze_code::record::TrapKind::Discriminant, site: Some((42, 23)), subject: None,
        };
        let (record, _, _) = must_ok(crate::emit_opt_record_with_profile(
            must_ok(blaze_lir::verify(func.view())), &Symbols, &RoutinePlaces::NONE, target,
            EmitProfile::Fast, &[source], Alloc::global(),
        ));
        assert_eq!(record.traps.len(), 1);
        let trap = must_some(record.traps.first());
        assert_eq!(trap.site, source.site);
        assert_eq!(trap.held, blaze_code::record::Held::Reg(9));
        let at = u64::from(trap.at);
        assert_eq!(read32(&record.code, at), enc::brk(crate::pass::BRK_UNREACHABLE));
        // The only spill is the incoming tag. The reload may target x9 directly.
        let last = read32(&record.code, at - 4);
        if last != enc::ldr(Size::X, 9, enc::SP, 0) {
            let src = (last >> 16) & 31;
            assert_eq!(last, enc::mov(9, src));
            assert_eq!(read32(&record.code, at - 8), enc::ldr(Size::X, src, enc::SP, 0));
        }
    }

    #[test]
    fn indirect_result_uses_x8_without_shifting_integer_arguments() {
        use blaze_lir::func::ParamKind;
        let mut b = Builder::<Global, Full>::new_in(64, Global);
        let sret = Param { kind: ParamKind::Sret, ..Param::of(Ty::PTR) };
        let sig = b.sig(Conv::C, Variadic::No, &[sret, Param::of(Ty::PTR), Param::of(Ty::I64)], &[]);
        let mut params = [Param::of(Ty::I64); 9];
        params[0] = sret;
        let callee_sig = b.sig(Conv::C, Variadic::No, &params, &[]);
        b.set_signature(sig);
        let slot = b.slot(8208, 4, SlotKind::Temp);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let out = b.param(Ty::PTR);
        let target = b.param(Ty::PTR);
        let x = b.param(Ty::I64);
        // The incoming x8 must survive probing and a call that uses a different x8.
        // The target starts in x0, which must carry x for the nested call.
        let tmp = b.slot_addr(slot);
        let mut args = [x; 9];
        args[0] = tmp;
        for i in 2u8..=8 {
            args[usize::from(i)] = b.iconst(Ty::I64, u128::from(i));
        }
        let _ = b.call_indirect(Flags::NONE, target, callee_sig, &args);
        for off in [0, 8, 16] {
            let part = b.load(Ty::I64, Flags::NONE, tmp, off, MemAttrs::aligned(3));
            b.store(Flags::NONE, part, out, off, MemAttrs::aligned(3));
        }
        b.ret(&[]);
        let func = must_ok(b.finish_checked());
        let target = machine(if cfg!(target_os = "macos") { blaze_tier::Os::MacOs } else { blaze_tier::Os::Linux });
        let sealed = streamed(func.view(), target, CallMode::GotSlot);
        assert!(sealed.record().relocs.is_empty());
        assert!(sealed.record().frame >= 8208);
        #[cfg(target_arch = "aarch64")]
        {
            #[repr(C)]
            #[derive(Debug, PartialEq)]
            struct Triple(u64, u64, u64);
            type Callee = extern "C" fn(u64, u64, u64, u64, u64, u64, u64, u64) -> Triple;
            extern "C" fn pack(a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64, h: u64) -> Triple {
                Triple(a, b | (c << 8) | (d << 16) | (e << 24), f | (g << 8) | (h << 16))
            }
            let exec = must_ok(blaze_launch_rt::exec::Executable::new(&sealed.record().code, 0));
            // SAFETY: AAPCS64 passes the 24-byte C result buffer in x8 and inputs in x0/x1.
            let make: extern "C" fn(Callee, u64) -> Triple = unsafe { exec.as_fn() };
            assert_eq!(make(pack, u64::MAX), Triple(u64::MAX, 0x0504_0302, 0x0008_0706));
        }
    }

    #[test]
    fn stream_past_old_size_limit_and_preserve_jit_loop_polls() {
        let long = one(&[Ty::I64], Ty::I64, |b, v| {
            let step = b.iconst(Ty::I64, 1);
            let mut value = v[0];
            for _ in 0..1536 {
                value = b.binary(Op::Add, Flags::NONE, value, step);
            }
            value
        });
        let target = machine(blaze_tier::Os::Linux);
        let sealed = streamed(long.view(), target, CallMode::GotSlot);
        assert!(sealed.record().code.len() >= 1536 * 4);
        let sum = sum_func();
        let verified = must_ok(blaze_lir::verify(sum.view()));
        let abi = crate::OptRecordAbiOpts::for_machine_fast(target);
        let before = tpde_stream_stats();
        let attempt = must_ok(crate::opt::try_tpde_stream_a64(
            verified, &Symbols, abi, CallMode::GotSlot, Alloc::global(),
        ));
        assert!(attempt.is_none());
        assert!(tpde_stream_stats().incompatible_options > before.incompatible_options);
        let (body, stats) = must_ok(emit_with_opt_tier(
            verified, &Symbols, target, OptTier::FastDev, CallMode::DirectBl, Alloc::global(),
        ));
        assert!(stats.tpde_stream);
        assert!(must_some(body.unwind_frame).x_pairs != 0);
    }

    #[test]
    fn unsupported_fp_falls_back_and_hot_tiers_skip_streaming() {
        let float = one(&[Ty::F64, Ty::F64], Ty::F64, |b, v| b.binary(Op::Fadd, Flags::NONE, v[0], v[1]));
        assert!(!crate::tpde_a64::supports_tpde_stream(float.view()));
        let compile = |view, tier| must_ok(emit_with_opt_tier(
            must_ok(blaze_lir::verify(view)), &Symbols, machine(blaze_tier::Os::Linux),
            tier, CallMode::GotSlot, Alloc::global(),
        ));
        let before = tpde_stream_stats();
        let (body, stats) = compile(float.view(), OptTier::FastDev);
        assert!(!stats.tpde_stream);
        assert!(tpde_stream_stats().fallbacks > before.fallbacks);
        assert!(!body.code.is_empty());
        #[cfg(target_arch = "aarch64")]
        {
            let exec = must_ok(blaze_launch_rt::exec::Executable::new(&body.code, 0));
            // SAFETY: verified C ABI (f64, f64) -> f64 with no external references.
            let add: extern "C" fn(f64, f64) -> f64 = unsafe { exec.as_fn() };
            assert_eq!(add(1.5, 2.75), 4.25);
        }
        let integer = sum_func();
        for tier in [OptTier::Balanced, OptTier::Release] {
            let (_, stats) = compile(integer.view(), tier);
            assert!(!stats.tpde_stream);
            assert!(stats.midend_passes_run > 0);
        }
    }
}

#[cfg(target_arch = "aarch64")]
#[test]
fn tbi_aarch64_zero_mask_deref_lsr56_and_canonical_cmp() {
    use blaze_launch_rt::exec::Executable;
    use blaze_own::Alloc;
    use blaze_tier::{Machine, Named, Names, Outside, RoutinePlaces};
    use crate::{EmitProfile, emit_opt_record_with_profile};

    struct Nameless;
    impl Names for Nameless {
        fn name(&self, _: Outside) -> Option<Named<'_>> { None }
        fn routines(&self) -> RoutinePlaces { RoutinePlaces::NONE }
    }

    const MASK: u64 = 0x00ff_ffff_ffff_ffff;
    let alloc = Alloc::global();
    let mut b = Builder::<_, Full>::new_in(64, alloc);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let raw = b.param(Ty::I64);
    let shift = b.iconst(Ty::I64, 56);
    let tag = b.binary(Op::Lshr, Flags::NONE, raw, shift);
    let mask = b.iconst(Ty::I64, MASK.into());
    let masked = b.binary(Op::And, Flags::NONE, raw, mask);
    let ptr = b.convert(Op::FromExposed, Flags::NONE, Ty::PTR, masked);
    let value = b.load(Ty::I64, Flags::NONE, ptr, 0, MemAttrs::aligned(3));
    let offset = b.iconst(Ty::I64, u128::from((-8i64).cast_unsigned()));
    let next = b.ptr_add(Flags::NONE, ptr, offset);
    b.store(Flags::NONE, tag, next, 16, MemAttrs::aligned(3));
    b.ret(&[value]);
    let deref = must_ok(b.finish_checked());

    let mut b = Builder::<_, Full>::new_in(64, alloc);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR)],
        &[Param::of(Ty::I64)],
    );
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let raw = b.param(Ty::PTR);
    let want = b.param(Ty::PTR);
    let out = b.param(Ty::PTR);
    let bits = b.convert(Op::PtrAddr, Flags::NONE, Ty::I64, raw);
    let mask = b.iconst(Ty::I64, MASK.into());
    let masked = b.binary(Op::And, Flags::NONE, mask, bits);
    let ptr = b.convert(Op::FromExposed, Flags::NONE, Ty::PTR, masked);
    let value = b.load(Ty::I64, Flags::NONE, ptr, 0, MemAttrs::aligned(3));
    b.store(Flags::NONE, ptr, out, 0, MemAttrs::aligned(3));
    let same = b.icmp(IntCond::Eq, ptr, want);
    let result = b.convert(Op::Zext, Flags::NONE, Ty::I64, same);
    let result = b.binary(Op::Add, Flags::NONE, result, value);
    b.ret(&[result]);
    let compare = must_ok(b.finish_checked());

    let machine = Machine {
        arch: crate::Arch::Arm64,
        os: if cfg!(target_os = "macos") { blaze_tier::Os::MacOs } else { blaze_tier::Os::Linux },
        features: Machine::LSE,
    };
    assert!(crate::tpde_a64::supports_tpde_stream(deref.view()));
    assert!(crate::tpde_a64::supports_tpde_stream(compare.view()));
    let count = |code: &[u8], encoding| {
        code.chunks_exact(4).filter(|word| {
            u32::from_le_bytes(must_ok((*word).try_into())) & !0x3ff == encoding
        }).count()
    };
    let deref = must_ok(blaze_lir::verify(deref.view()));
    let compare = must_ok(blaze_lir::verify(compare.view()));
    let profiled = |func, profile| {
        must_ok(emit_opt_record_with_profile(func, &Nameless, &RoutinePlaces::NONE, machine, profile, &[], alloc)).0
    };
    let tpde = |func| {
        must_ok(crate::opt::misel::emit_tpde_stream_a64(func, &Nameless, machine, crate::CallMode::GotSlot, alloc)).0
    };
    let cell = |func| must_ok(crate::emit_record(func, &Nameless, &RoutinePlaces::NONE, ISA, alloc)).0;
    for (tier, deref, compare) in [
        ("TPDE", tpde(deref), tpde(compare)),
        ("Fast", profiled(deref, EmitProfile::Fast), profiled(compare, EmitProfile::Fast)),
        ("Opt", profiled(deref, EmitProfile::Opt), profiled(compare, EmitProfile::Opt)),
        ("Cell", cell(deref), cell(compare)),
    ] {
        for record in [&deref, &compare] {
            assert!(record.relocs.is_empty() && record.words.is_empty() && record.relro.is_empty(), "{tier}");
        }
        assert_eq!(count(&deref.code, enc::lsr_imm(0, 0, 56)), 1, "{tier} LSR");
        assert_eq!(count(&deref.code, enc::and_imm(0, 0, 1, 0, 55)), 0, "{tier} dereference mask");
        assert_eq!(count(&compare.code, enc::and_imm(0, 0, 1, 0, 55)), 1, "{tier} comparison mask");
        let deref = must_ok(Executable::new(&deref.code, 0));
        let compare = must_ok(Executable::new(&compare.code, 0));
        // SAFETY: these are the verified AAPCS64 bodies above, with no external relocations.
        // Both pointer and integer arguments occupy one 64-bit AAPCS64 general register.
        let deref: unsafe extern "C" fn(u64) -> u64 = unsafe { deref.as_fn() };
        let compare: unsafe extern "C" fn(*const u64, *const u64, *mut *const u64) -> u64 = unsafe { compare.as_fn() };
        let mut words = [42u64, 0];
        let base = words.as_mut_ptr();
        let tagged = addr_u64(base) | (17 << 56);
        // SAFETY: clearing the tag recovers the exposed address of two live writable words.
        assert_eq!(unsafe { deref(tagged) }, 42);
        assert_eq!(words, [42, 17]);
        let mut out = core::ptr::null();
        let tag_offset = must_ok(usize::try_from(tagged)).wrapping_sub(base.addr());
        let tagged_ptr = base.cast::<u8>().wrapping_add(tag_offset).cast::<u64>().cast_const();
        // SAFETY: the untagged first word is readable and out is writable. The second
        // argument is only compared, so the null control is valid.
        unsafe {
            assert_eq!(compare(tagged_ptr, base, &raw mut out), 43);
            assert_eq!(out, base.cast_const());
            assert_eq!(compare(tagged_ptr, core::ptr::null(), &raw mut out), 42);
        }
    }
}

/// Emitting refuses what is outside the subset, naming the instruction.
#[test]
fn refuses_what_it_does_not_emit() {
    // `i128` division and `frem` are not refused: each is a call of the runtime's routine
    // (pass/runtime.rs), named by the one literal word placement fills.
    let calls = |code: &Code<Global>, r: crate::Routine| code.relocs.iter().any(|it| it.to == crate::RelocTo::Routine(r));
    let wide = one(&[Ty::I128, Ty::I128], Ty::I128, |b, v| b.binary(Op::Udiv, Flags::NONE, v[0], v[1]));
    let code = emitted(wide.view(), &[]).unwrap_or_else(|e| panic!("{e}"));
    assert!(calls(&code, crate::Routine::Udivti3), "`udiv` at `i128` calls `__udivti3`");
    let float = one(&[Ty::F64, Ty::F64], Ty::F64, |b, v| b.binary(Op::Frem, Flags::NONE, v[0], v[1]));
    let code = emitted(float.view(), &[]).unwrap_or_else(|e| panic!("{e}"));
    assert!(calls(&code, crate::Routine::Fmod), "`frem` at `f64` calls `fmod`");

    // `fminnum` is emitted since INTRINSICS P7b (pass/float/math.rs: one `fminnm`). Judge-changed
    // 2026-11-16 by the builder integrator: it was "still refused by name" before P7b-2.
    let min = one(&[Ty::F64, Ty::F64], Ty::F64, |b, v| b.binary(Op::FminNum, Flags::NONE, v[0], v[1]));
    let emitted_min = emitted(min.view(), &[]);
    assert!(emitted_min.is_ok(), "{:?}", emitted_min.err());

    let (caller, _) = caller_of(Ty::I32);
    assert_eq!(emitted(caller.view(), &[]).err(), Some(EmitError::NoVia { place: 0 }));
    assert_eq!(func_addr(Via::Slot), None, "a slot function's address is its slot stub's");
}

fn func_addr(via: Via) -> Option<EmitError> {
    let mut b = Builder::<Global, Full>::new_in(64, Global);
    let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::PTR)]);
    b.set_signature(sig);
    let callee = b.reference(RefKind::Func, 0);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let at = b.func_addr(callee);
    b.ret(&[at]);
    let func = must_ok_msg(b.finish_checked(), "a hand-built function builds");
    emitted(func.view(), &[via]).err()
}

// Running emitted code.

/// Instructions an evaluated run may take.
pub(crate) const FUEL: u64 = 1_000_000;

pub(crate) fn emitted(view: View<'_>, via: &[Via]) -> Result<Code<Global>, EmitError> {
    emitted_for(view, via, ISA)
}

pub(crate) fn emitted_for(view: View<'_>, via: &[Via], isa: Isa) -> Result<Code<Global>, EmitError> {
    let mut code = Code::new_in(Global);
    emit(must_ok_msg(blaze_lir::verify(view), "the test's function is LIR"), via, isa, &mut code)?;
    // Every function the tests emit is also built as a code record and checked: no literal
    // word left, a round trip, equal bytes twice (record_tests.rs).
    #[cfg(target_arch = "aarch64")]
    crate::record_tests::holds(view, isa);
    Ok(code)
}

/// `f(params) = body(params)`, returning the one value `body` gives, of type `ret`.
pub(crate) trait IntoRet {
    fn into_ret(self) -> Param;
}

impl IntoRet for Ty {
    fn into_ret(self) -> Param {
        Param::of(self)
    }
}

impl IntoRet for Param {
    fn into_ret(self) -> Param {
        self
    }
}

pub(crate) fn one(
    params: &[Ty],
    ret: impl IntoRet,
    body: impl FnOnce(&mut Builder<Global, Full>, &[Value]) -> Value,
) -> Func<Global> {
    let mut b = Builder::<Global, Full>::new_in(64, Global);
    let sig_params: Vec<Param> = params.iter().map(|&ty| Param::of(ty)).collect();
    let sig = b.sig(Conv::C, Variadic::No, &sig_params, &[ret.into_ret()]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let values: Vec<Value> = params.iter().map(|&ty| b.param(ty)).collect();
    let value = body(&mut b, &values);
    b.ret(&[value]);
    must_ok_msg(b.finish_checked(), "a hand-built function builds")
}

/// Expose a live address for a JIT argument or relocation.
pub(crate) fn addr_u64<T>(ptr: *const T) -> u64 {
    must_ok_msg(u64::try_from(ptr.expose_provenance()), "64-bit address")
}

/// The low machine word of an evaluator integer, including negative bit patterns.
pub(crate) fn low_u64(v: u128) -> u64 {
    must_ok(u64::try_from(v & u128::from(u64::MAX)))
}

pub(crate) const fn mask(bits: u32) -> u64 {
    match bits {
        64.. => u64::MAX,
        bits => (1 << bits) - 1,
    }
}

#[cfg(target_arch = "aarch64")]
pub(crate) mod run {
    use std::alloc::Global;

    use blaze_launch_rt::exec::Executable;

    use crate::{Code, Fixup, RelocTo};
    use crate::test_support::{must_ok, must_ok_msg};

    /// `code` placed, each literal word filled by `fill`.
    pub(crate) fn place(code: &Code<Global>, fill: impl Fn(Fixup) -> u64) -> Executable {
        place_all(code, fill, |to| panic!("an unexpected relocation {to:?}"))
    }

    /// `code` placed, each fixup's word filled by `fill`, each relocation's by `reloc` (but
    /// `Code`, its own bytes) plus its addend.
    pub(crate) fn place_all(
        code: &Code<Global>,
        fill: impl Fn(Fixup) -> u64,
        reloc: impl Fn(RelocTo) -> u64,
    ) -> Executable {
        must_ok_msg(Executable::written(code.bytes.len(), 0, |out, _| {
            let base = crate::tests::addr_u64(out.as_ptr());
            out.copy_from_slice(&code.bytes);
            for &fixup in code.fixups.iter() {
                let at = must_ok(usize::try_from(fixup.at));
                out[at..at + 8].copy_from_slice(&fill(fixup).to_le_bytes());
            }
            for r in code.relocs.iter() {
                let to = match r.to {
                    RelocTo::Code(off) => base + u64::from(off),
                    other @ (RelocTo::Static(_)
                        | RelocTo::Vtable(_)
                        | RelocTo::Func(_)
                        | RelocTo::SlotStub(_)
                        | RelocTo::Routine(_)
                        | RelocTo::TlsDesc
                        | RelocTo::TlsGetter
                        | RelocTo::TlsIndex(_)) => reloc(other),
                };
                let at = must_ok(usize::try_from(r.at));
                out[at..at + 8].copy_from_slice(&to.wrapping_add_signed(r.addend).to_le_bytes());
            }
        })
        .map(|exec| {
            // Placement honours what the code asks (lib.rs `Code::align`): the mapping starts
            // on a page, which is at least the most a code asks (4 KiB).
            let align = 1u64 << code.align;
            assert_eq!(exec.code_address() % align, 0, "the code placed off the 2^{} it asks", code.align);
            exec
        }), "the code maps")
    }

    /// Exercise AAPCS64 register bits directly. Fixtures vary in arity and width, and
    /// some deliberately supply garbage in the high bits of narrow arguments.
    pub(crate) fn call(exec: &Executable, args: [u64; 4]) -> u64 {
        let result: u64;
        // SAFETY: the live RX fixtures take inputs in x0..x3 and return at most one
        // register in x0. Their pointers and patched targets stay live through the call.
        // They restore SP and callee-saved registers and never unwind. Declare all C
        // call clobbers (including LR) and permit memory and stack accesses.
        unsafe {
            core::arch::asm!(
                "blr x16",
                in("x16") exec.code_address(),
                inlateout("x0") args[0] => result,
                in("x1") args[1],
                in("x2") args[2],
                in("x3") args[3],
                clobber_abi("C"),
            );
        }
        result
    }
}

/// `func` run as machine code and in the evaluator on `args` (each its parameter's bits): the
/// machine's return (of width `ret_bits`) and the evaluator's, or `None` where the evaluator
/// traps or calls the run undefined. `garbage` goes in the arguments' bits above their widths.
#[cfg(target_arch = "aarch64")]
pub(crate) fn both(func: &Func<Global>, args: &[u128], garbage: u64) -> Option<(u64, u64)> {
    let view = func.view();
    let vals: Vec<Val> = args.iter().map(|&it| Val::Int(it)).collect();
    let reference = must_ok_msg(eval::run_in(view, &vals, FUEL, Global), "the evaluator runs it");
    let want = match reference {
        Outcome::Returned(values) => match values.first() {
            Some(Val::Int(it)) => low_u64(*it),
            other @ (Some(Val::Ptr { .. } | Val::Pair(..) | Val::Uninit | Val::Tuple { .. }) | None) => {
                panic!("a return the tests do not compare: {other:?}")
            }
        },
        Outcome::Trapped(_) | Outcome::Undefined { .. } | Outcome::OutOfFuel => return None,
    };
    let code = emitted(view, &[]).unwrap_or_else(|why| panic!("{why}\n{}", blaze_lir::print(view)));
    let exec = run::place(&code, |_| unreachable!("no literal words"));
    let entry = view.params(Block(0));
    let mut machine = [0u64; 4];
    for (at, (inst, &arg)) in entry.zip(args).enumerate() {
        let bits = view.ty(Value(must_ok(u32::try_from(inst)))).bits(64);
        machine[at] = low_u64(arg) | (garbage & !mask(bits));
    }
    let ret_bits = view.sig(blaze_lir::func::SigId(view.head.sig)).rets[0].ty;
    let got = run::call(&exec, machine) & mask(Ty(ret_bits).bits(64));
    Some((got, want))
}

#[cfg(target_arch = "aarch64")]
pub(crate) fn agrees(func: &Func<Global>, args: &[u128]) {
    for garbage in [0, u64::MAX, 0x5a5a_a5a5_0f0f_f0f0] {
        if let Some((got, want)) = both(func, args, garbage) {
            assert_eq!(got, want, "args {args:x?} (garbage {garbage:#x})\n{}", blaze_lir::print(func.view()));
        }
    }
}

/// Edge values of a width, as unsigned bits.
pub(crate) fn edges(bits: u32) -> Vec<u128> {
    let m = u128::from(mask(bits));
    let mut out: Vec<u128> =
        [0, 1, 2, 3, 7, m, m - 1, m >> 1, (m >> 1) + 1, 0x5a5a_5a5a_5a5a_5a5a, 0x8000, 100].map(|it| it & m).into();
    out.sort();
    out.dedup();
    out
}

pub(crate) const WIDTHS: [Ty; 5] = [Ty::I1, Ty::I8, Ty::I16, Ty::I32, Ty::I64];

#[cfg(target_arch = "aarch64")]
#[test]
fn arithmetic_agrees_with_the_evaluator() {
    let binary = [
        Op::Add,
        Op::Sub,
        Op::Mul,
        Op::Udiv,
        Op::Sdiv,
        Op::Urem,
        Op::Srem,
        Op::And,
        Op::Or,
        Op::Xor,
        Op::Shl,
        Op::Lshr,
        Op::Ashr,
    ];
    for ty in WIDTHS {
        let values = edges(ty.bits(64));
        for op in binary {
            let func = one(&[ty, ty], ty, |b, v| b.binary(op, Flags::NONE, v[0], v[1]));
            for &a in &values {
                for &b in &values {
                    agrees(&func, &[a, b]);
                }
            }
        }
        for op in [Op::Neg, Op::Not, Op::Freeze] {
            let func = one(&[ty], ty, |b, v| b.unary(op, Flags::NONE, v[0]));
            for &a in &values {
                agrees(&func, &[a]);
            }
        }
        for cond in IntCond::ALL {
            let func = one(&[ty, ty], Ty::I1, |b, v| b.icmp(cond, v[0], v[1]));
            for &a in &values {
                for &b in &values {
                    agrees(&func, &[a, b]);
                }
            }
        }
        let func = one(&[Ty::I1, ty, ty], ty, |b, v| b.select(Flags::NONE, v[0], v[1], v[2]));
        for &a in &values {
            agrees(&func, &[0, a, 3 & u128::from(mask(ty.bits(64)))]);
            agrees(&func, &[1, a, 0]);
        }
        for to in WIDTHS {
            let (from_bits, to_bits) = (ty.bits(64), to.bits(64));
            let ops: &[Op] = match to_bits.cmp(&from_bits) {
                core::cmp::Ordering::Less => &[Op::Trunc],
                core::cmp::Ordering::Equal => &[],
                core::cmp::Ordering::Greater => &[Op::Zext, Op::Sext],
            };
            for &op in ops {
                let func = one(&[ty], to, |b, v| b.convert(op, Flags::NONE, to, v[0]));
                for &a in &values {
                    agrees(&func, &[a]);
                }
            }
        }
        // Constants of every shape `mov_imm` takes.
        for value in [0u128, 1, 0xffff, 0x1_0000, 0xffff_0000_ffff, u128::from(u64::MAX), 0x8000_0000_0000_0001, 0x1234_5678_9abc_def0] {
            let value = value & u128::from(mask(ty.bits(64)));
            let func = one(&[], ty, |b, _| b.iconst(ty, value));
            agrees(&func, &[]);
        }
    }
}

/// `uninit` is no code: its cell is left as it is (the walk makes one for a match arm with no
/// value, as in `from_residual`'s uninhabited `Ok(Infallible)`).
#[cfg(target_arch = "aarch64")]
#[test]
fn uninit_emits_nothing() {
    let with = one(&[Ty::I64], Ty::I64, |b, v| {
        let _ = b.uninit(Ty::I64);
        let _ = b.uninit(Ty::I8);
        let one = b.iconst(Ty::I64, 1);
        b.binary(Op::Add, Flags::NONE, v[0], one)
    });
    let without = one(&[Ty::I64], Ty::I64, |b, v| {
        let one = b.iconst(Ty::I64, 1);
        b.binary(Op::Add, Flags::NONE, v[0], one)
    });
    let a = must_ok_msg(emitted(with.view(), &[]), "uninit emits");
    let b = must_ok_msg(emitted(without.view(), &[]), "emits");
    // The frame differs by the two cells only: compare the code after the prologue's size.
    assert_eq!(a.bytes.len(), b.bytes.len(), "no instruction for either `uninit`");
    let exec = run::place(&a, |_| unreachable!("no literal words"));
    assert_eq!(run::call(&exec, [41, 0, 0, 0]), 42);
}

/// `sum(n) = 1 + 2 + .. + n`, a loop through block parameters.
#[cfg(target_arch = "aarch64")]
#[test]
fn a_loop_sums() {
    let func = sum_func();
    for n in [0u128, 1, 2, 10, 1000] {
        agrees(&func, &[n]);
    }
    let code = must_ok_msg(emitted(func.view(), &[]), "emits");
    let exec = run::place(&code, |_| unreachable!());
    assert_eq!(run::call(&exec, [100, 0, 0, 0]), 5050);
}

/// The cost of a stack cell per value (codegen.md, "The baseline's cost"): `sum(n)` as this
/// tier emits it against the same loop with every value in a register (the floor a register
/// allocator reaches: `cmp; b.hi; add; add; b`, five instructions an iteration). Prints the
/// code size and the time an iteration of each; asserts only that both agree.
#[cfg(target_arch = "aarch64")]
#[test]
fn the_cell_baseline_against_registers() {
    let code = must_ok_msg(emitted(sum_func().view(), &[]), "emits");
    let exec = run::place(&code, |_| unreachable!());
    let n: u64 = 100_000_000;
    let floor = |n: u64| -> u64 {
        let (mut i, mut acc) = (1u64, 0u64);
        // SAFETY: register arithmetic and branches within the block only; no memory.
        unsafe {
            core::arch::asm!(
                "2:", "cmp {i}, {n}", "b.hi 3f", "add {acc}, {acc}, {i}", "add {i}, {i}, #1", "b 2b", "3:",
                i = inout(reg) i, acc = inout(reg) acc, n = in(reg) n, options(nomem, nostack),
            );
        }
        let _ = i;
        acc
    };
    let time = |f: &dyn Fn() -> u64| {
        let mut best = std::time::Duration::MAX;
        let mut out = 0;
        for _ in 0..3 {
            let start = std::time::Instant::now();
            out = core::hint::black_box(f());
            best = best.min(start.elapsed());
        }
        (out, best.as_secs_f64() * 1e9)
    };
    let (cells, cells_ns) = time(&|| run::call(&exec, [core::hint::black_box(n), 0, 0, 0]));
    let (regs, regs_ns) = time(&|| floor(core::hint::black_box(n)));
    assert_eq!(cells, regs);
    let iterations = f64::from(must_ok(u32::try_from(n)));
    println!(
        "cell baseline: sum({n}) code {} bytes ({} instructions); cells {:.3} ns/iter, registers {:.3} ns/iter, ratio {:.2}",
        code.bytes.len(),
        code.bytes.len() / 4,
        cells_ns / iterations,
        regs_ns / iterations,
        cells_ns / regs_ns,
    );
}

/// `sum(n) = 1 + 2 + .. + n` through block parameters: entry, a head testing `i > n`, a body
/// adding, the exit returning.
pub(crate) fn sum_func() -> Func<Global> {
    let mut b = Builder::<Global, Full>::new_in(64, Global);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    let (entry, head, body, exit) = (
        b.create_block(BlockKind::Normal),
        b.create_block(BlockKind::Normal),
        b.create_block(BlockKind::Normal),
        b.create_block(BlockKind::Normal),
    );
    b.begin(entry);
    let n = b.param(Ty::I64);
    let (one_, zero) = (b.iconst(Ty::I64, 1), b.iconst(Ty::I64, 0));
    b.jump((head, &[one_, zero]));
    b.begin(head);
    let (i, acc) = (b.param(Ty::I64), b.param(Ty::I64));
    let done = b.icmp(IntCond::Ugt, i, n);
    b.br(Flags::NONE, done, (exit, &[acc]), (body, &[]));
    b.begin(body);
    let acc2 = b.binary(Op::Add, Flags::NONE, acc, i);
    let one_ = b.iconst(Ty::I64, 1);
    let i2 = b.binary(Op::Add, Flags::NONE, i, one_);
    b.jump((head, &[i2, acc2]));
    b.begin(exit);
    let out = b.param(Ty::I64);
    b.ret(&[out]);
    must_ok_msg(b.finish_checked(), "builds")
}

/// A loop whose back edge swaps its parameters: the arguments are all read before any
/// parameter is written.
#[cfg(target_arch = "aarch64")]
#[test]
fn a_back_edge_swaps_its_parameters() {
    let mut b = Builder::<Global, Full>::new_in(64, Global);
    let params = [Param::of(Ty::I32), Param::of(Ty::I32), Param::of(Ty::I8)];
    let sig = b.sig(Conv::C, Variadic::No, &params, &[Param::of(Ty::I32)]);
    b.set_signature(sig);
    let (entry, head, exit) =
        (b.create_block(BlockKind::Normal), b.create_block(BlockKind::Normal), b.create_block(BlockKind::Normal));
    b.begin(entry);
    let (x, y, n) = (b.param(Ty::I32), b.param(Ty::I32), b.param(Ty::I8));
    b.jump((head, &[x, y, n]));
    b.begin(head);
    let (p, q, k) = (b.param(Ty::I32), b.param(Ty::I32), b.param(Ty::I8));
    let zero = b.iconst(Ty::I8, 0);
    let more = b.icmp(IntCond::Ne, k, zero);
    let one_ = b.iconst(Ty::I8, 1);
    let k1 = b.binary(Op::Sub, Flags::NONE, k, one_);
    // (p, q) <- (q + p, p): reads p after p is the first parameter written.
    let sum = b.binary(Op::Add, Flags::NONE, q, p);
    b.br(Flags::NONE, more, (head, &[q, p, k1]), (exit, &[sum]));
    b.begin(exit);
    let out = b.param(Ty::I32);
    b.ret(&[out]);
    let func = must_ok_msg(b.finish_checked(), "builds");
    for (x, y, n) in [(1u128, 2u128, 0u128), (1, 2, 1), (1, 2, 2), (5, 1000, 7), (0xffff_ffff, 3, 255)] {
        agrees(&func, &[x, y, n]);
    }
}

/// A `switch` with small and large case values, one case passing an argument.
#[cfg(target_arch = "aarch64")]
#[test]
fn a_switch_picks_its_case() {
    for ty in [Ty::I8, Ty::I32, Ty::I64] {
        let mut b = Builder::<Global, Full>::new_in(64, Global);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(ty)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let blocks: Vec<Block> = (0..5).map(|_| b.create_block(BlockKind::Normal)).collect();
        b.begin(blocks[0]);
        let x = b.param(ty);
        let wide = match ty.bits(64) {
            64 => x,
            _ => b.convert(Op::Zext, Flags::NONE, Ty::I64, x),
        };
        let big = match ty.bits(64) {
            8 => 200,
            32 => 0xdead_beef,
            _ => 0x1234_5678_9abc_def0,
        };
        let cases = [(0u128, (blocks[1], &[][..])), (5, (blocks[2], &[][..])), (big, (blocks[3], &[wide][..]))];
        b.switch(x, (blocks[4], &[]), &cases);
        for (at, value) in [(1usize, 10u128), (2, 20)] {
            b.begin(blocks[at]);
            let value = b.iconst(Ty::I64, value);
            b.ret(&[value]);
        }
        b.begin(blocks[3]);
        let got = b.param(Ty::I64);
        let one_ = b.iconst(Ty::I64, 1);
        let out = b.binary(Op::Add, Flags::NONE, got, one_);
        b.ret(&[out]);
        b.begin(blocks[4]);
        let value = b.iconst(Ty::I64, 40);
        b.ret(&[value]);
        let func = must_ok_msg(b.finish_checked(), "builds");
        for x in [0u128, 5, big, 1, 6, 4096] {
            agrees(&func, &[x & u128::from(mask(ty.bits(64)))]);
        }
    }
}

/// Values stored to a stack slot at offsets of every access form come back.
#[cfg(target_arch = "aarch64")]
#[test]
fn a_stack_slot_round_trips() {
    let func = one(&[Ty::I64, Ty::I32, Ty::I8, Ty::I16], Ty::I64, |b, v| {
        let slot = b.slot(8400, 4, SlotKind::Temp);
        let at = b.slot_addr(slot);
        let none = MemAttrs::default();
        // Unscaled, scaled and materialized offsets.
        b.store(Flags::NONE, v[0], at, 0, none);
        b.store(Flags::NONE, v[1], at, 8, none);
        b.store(Flags::NONE, v[2], at, 13, none);
        b.store(Flags::NONE, v[3], at, 1000, none);
        b.store(Flags::NONE, v[0], at, 8192, none);
        b.store(Flags::NONE, v[1], at, 8196 + 3, none);
        let a = b.load(Ty::I64, Flags::NONE, at, 0, none);
        let c = b.load(Ty::I32, Flags::NONE, at, 8, none);
        let d = b.load(Ty::I8, Flags::NONE, at, 13, none);
        let e = b.load(Ty::I16, Flags::NONE, at, 1000, none);
        let f = b.load(Ty::I64, Flags::NONE, at, 8192, none);
        let g = b.load(Ty::I32, Flags::NONE, at, 8199, none);
        // Through `ptr_add` with a negative `i8` offset too.
        let further = b.iconst(Ty::I64, 20);
        let p = b.ptr_add(Flags::NONE, at, further);
        let back = b.iconst(Ty::I8, 0xf4);
        let p = b.ptr_add(Flags::NONE, p, back);
        let h = b.load(Ty::I32, Flags::NONE, p, 0, none);
        let mut acc = a;
        for value in [c, d, e, g, h] {
            let wide = b.convert(Op::Zext, Flags::NONE, Ty::I64, value);
            let shift = b.iconst(Ty::I64, 7);
            let rolled = b.binary(Op::Shl, Flags::NONE, acc, shift);
            acc = b.binary(Op::Xor, Flags::NONE, rolled, wide);
        }
        b.binary(Op::Sub, Flags::NONE, acc, f)
    });
    for args in [[1u128, 2, 3, 4], [u128::from(u64::MAX), 0xffff_ffff, 0xff, 0xffff], [0x0123_4567_89ab_cdef, 0x8000_0001, 0x80, 0x7fff]] {
        agrees(&func, &args);
    }
}

/// `data_addr` reaches the function's own data after the code.
#[cfg(target_arch = "aarch64")]
#[test]
fn data_addr_reads_its_data() {
    let mut b = Builder::<Global, Full>::new_in(64, Global);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I8)]);
    b.set_signature(sig);
    let small = b.data(&[1, 2, 3, 0xfe, 9], 0, &[]);
    let aligned = b.data(&[0x11; 32], 4, &[]);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let i = b.param(Ty::I64);
    let at = b.data_addr(small);
    let at = b.ptr_add(Flags::NONE, at, i);
    let byte = b.load(Ty::I8, Flags::NONE, at, 0, MemAttrs::default());
    let other = b.data_addr(aligned);
    let other = b.load(Ty::I8, Flags::NONE, other, 31, MemAttrs::default());
    let sum = b.binary(Op::Add, Flags::NONE, byte, other);
    b.ret(&[sum]);
    let func = must_ok_msg(b.finish_checked(), "builds");
    let code = must_ok_msg(emitted(func.view(), &[]), "emits");
    let exec = run::place(&code, |_| unreachable!());
    for (i, want) in [(0u64, 0x12u64), (3, 0x0f), (4, 0x1a)] {
        assert_eq!(run::call(&exec, [i, 0, 0, 0]) & 0xff, want, "byte {i}");
    }
    let data = code.bytes.len() - 32;
    assert_eq!(data % 16, 0, "the 16-aligned row is placed 16-aligned");
}

/// More values than an `ldr`'s scaled offset reaches from `sp`: cells far up the frame.
#[cfg(target_arch = "aarch64")]
#[test]
fn a_frame_past_the_scaled_offsets() {
    let func = one(&[Ty::I64], Ty::I64, |b, v| {
        let mut acc = v[0];
        let three = b.iconst(Ty::I64, 3);
        for _ in 0..3000 {
            acc = b.binary(Op::Mul, Flags::NONE, acc, three);
            acc = b.binary(Op::Add, Flags::NONE, acc, v[0]);
        }
        acc
    });
    agrees(&func, &[7]);
    agrees(&func, &[u128::from(u64::MAX)]);
}

/// A slot aligned past 16 bytes is aligned at run time.
#[cfg(target_arch = "aarch64")]
#[test]
fn a_slot_aligned_past_the_stack() {
    let func = one(&[], Ty::I64, |b, _| {
        let _small = b.slot(3, 0, SlotKind::Temp);
        let slot = b.slot(64, 6, SlotKind::Temp);
        let at = b.slot_addr(slot);
        b.convert(Op::PtrAddr, Flags::NONE, Ty::I64, at)
    });
    let code = must_ok_msg(emitted(func.view(), &[]), "emits");
    let exec = run::place(&code, |_| unreachable!());
    for _ in 0..3 {
        assert_eq!(run::call(&exec, [0; 4]) % 64, 0);
    }
}

// Calls.

/// `callee(a: i32, b: i8 signext) -> i32 = a * 3 + sext(b)`.
pub(crate) fn callee() -> Func<Global> {
    let mut b = Builder::<Global, Full>::new_in(64, Global);
    let params = [Param::of(Ty::I32), Param { ext: Ext::Sext, ..Param::of(Ty::I8) }];
    let sig = b.sig(Conv::C, Variadic::No, &params, &[Param::of(Ty::I32)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let (a, c) = (b.param(Ty::I32), b.param(Ty::I8));
    let three = b.iconst(Ty::I32, 3);
    let a3 = b.binary(Op::Mul, Flags::NONE, a, three);
    let c = b.convert(Op::Sext, Flags::NONE, Ty::I32, c);
    let out = b.binary(Op::Add, Flags::NONE, a3, c);
    b.ret(&[out]);
    must_ok_msg(b.finish_checked(), "builds")
}

/// `caller(x: i32, y: i8) -> i32 = callee(x, y) + 1`, the callee at place 0; returns `ret`.
pub(crate) fn caller_of(ret: Ty) -> (Func<Global>, ()) {
    let mut b = Builder::<Global, Full>::new_in(64, Global);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I32), Param::of(Ty::I8)], &[Param::of(ret)]);
    b.set_signature(sig);
    let params = [Param::of(Ty::I32), Param { ext: Ext::Sext, ..Param::of(Ty::I8) }];
    let callee_sig = b.sig(Conv::C, Variadic::No, &params, &[Param::of(Ty::I32)]);
    let callee = b.reference(RefKind::Func, 0);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let (x, y) = (b.param(Ty::I32), b.param(Ty::I8));
    let got = b.call(Flags::NONE, callee, callee_sig, &[x, y]);
    let one_ = b.iconst(Ty::I32, 1);
    let out = b.binary(Op::Add, Flags::NONE, got, one_);
    b.ret(&[out]);
    (must_ok_msg(b.finish_checked(), "builds"), ())
}

#[cfg(target_arch = "aarch64")]
#[test]
fn calls_through_an_address_and_a_slot() {
    let callee_code = must_ok_msg(emitted(callee().view(), &[]), "the callee emits");
    let callee_exec = run::place(&callee_code, |_| unreachable!());
    let callee_at = callee_exec.code_address();
    let (caller, ()) = caller_of(Ty::I32);
    let want = |x: u32, y: u8| (x.wrapping_mul(3).wrapping_add(i32::from(y.cast_signed()).cast_unsigned())).wrapping_add(1);
    let cases = [(5u32, 2u8), (5, 0xfe), (0xffff_ffff, 0x80), (1000, 0x7f)];

    let direct = must_ok_msg(emitted(caller.view(), &[Via::Address]), "the caller emits");
    assert_eq!(direct.fixups.len(), 1);
    assert_eq!(direct.fixups[0].place, 0);
    assert_eq!(direct.fixups[0].at % 8, 0);
    let exec = run::place(&direct, |_| callee_at);
    for (x, y) in cases {
        let got = blaze_own::low_u32(run::call(&exec, [u64::from(x) | 0xabcd << 40, u64::from(y) | 0xff00, 0, 0]));
        assert_eq!(got, want(x, y), "direct: {x:#x}, {y:#x}");
    }

    let slot_word = Box::new_in(callee_at, Global);
    let slot_at = addr_u64(&raw const *slot_word);
    let through_slot = must_ok_msg(emitted(caller.view(), &[Via::Slot]), "the caller emits");
    let exec = run::place(&through_slot, |_| slot_at);
    for (x, y) in cases {
        let got = blaze_own::low_u32(run::call(&exec, [u64::from(x), u64::from(y), 0, 0]));
        assert_eq!(got, want(x, y), "through a slot: {x:#x}, {y:#x}");
    }
    drop(slot_word);

    // `func_addr` of a directly called function is its literal's value.
    let mut b = Builder::<Global, Full>::new_in(64, Global);
    let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::PTR)]);
    b.set_signature(sig);
    let reference = b.reference(RefKind::Func, 0);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let at = b.func_addr(reference);
    b.ret(&[at]);
    let func = must_ok_msg(b.finish_checked(), "builds");
    let code = must_ok_msg(emitted(func.view(), &[Via::Address]), "emits");
    let exec = run::place(&code, |_| callee_at);
    assert_eq!(run::call(&exec, [0; 4]), callee_at);
}

// Traps: run in a child process of this test binary, which the `brk` stops with SIGTRAP.

const TRAP_CHILD: &str = "BLAZE_EMIT_TRAP_CHILD";

/// The function that traps for `which`, and its arguments.
fn trapping(which: &str) -> (Func<Global>, [u64; 4]) {
    let divide = |op: Op, ty: Ty| one(&[ty, ty], ty, |b, v| b.binary(op, Flags::NONE, v[0], v[1]));
    match which {
        "udiv by zero" => (divide(Op::Udiv, Ty::I32), [7, 0, 0, 0]),
        "srem by zero" => (divide(Op::Srem, Ty::I8), [7, 0x100, 0, 0]),
        "sdiv i64 MIN by -1" => (divide(Op::Sdiv, Ty::I64), [1 << 63, u64::MAX, 0, 0]),
        "sdiv i16 MIN by -1" => (divide(Op::Sdiv, Ty::I16), [0x8000, 0xffff, 0, 0]),
        "trap" => {
            let mut b = Builder::<Global, Full>::new_in(64, Global);
            let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            b.trap(3);
            (must_ok_msg(b.finish_checked(), "builds"), [0; 4])
        }
        _ => panic!("no trapping case {which}"),
    }
}

const TRAPS: [&str; 5] = ["udiv by zero", "srem by zero", "sdiv i64 MIN by -1", "sdiv i16 MIN by -1", "trap"];

#[cfg(all(target_arch = "aarch64", unix))]
#[test]
fn traps_stop_with_sigtrap() {
    use std::os::unix::process::ExitStatusExt;
    use std::process::{Command, Stdio};
    use std::time::{Duration, Instant};

    if let Ok(which) = std::env::var(TRAP_CHILD) {
        let (func, args) = trapping(&which);
        let code = must_ok_msg(emitted(func.view(), &[]), "emits");
        let exec = run::place(&code, |_| unreachable!());
        run::call(&exec, args);
        panic!("{which} returned instead of trapping");
    }
    let exe = must_ok_msg(std::env::current_exe(), "the test binary's path");
    for which in TRAPS {
        let (func, args) = trapping(which);
        let view = func.view();
        let vals: Vec<Val> = view
            .params(Block(0))
            .zip(args)
            .map(|(inst, it)| Val::Int(u128::from(it & mask(view.ty(Value(must_ok(u32::try_from(inst)))).bits(64)))))
            .collect();
        let reference = must_ok_msg(eval::run_in(func.view(), &vals, FUEL, Global), "the evaluator runs it");
        assert!(matches!(reference, Outcome::Trapped(_)), "{which}: the evaluator says {reference:?}");
        let mut child = must_ok_msg(Command::new(&exe)
            .args(["--exact", "tests::traps_stop_with_sigtrap", "--test-threads=1"])
            .env(TRAP_CHILD, which)
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn(), "the child starts");
        let deadline = Instant::now() + Duration::from_secs(60);
        let status = loop {
            if let Some(status) = must_ok_msg(child.try_wait(), "the child is waited on") {
                break status;
            }
            if Instant::now() > deadline {
                let _ = child.kill();
                panic!("{which}: the child ran past its deadline");
            }
            std::thread::sleep(Duration::from_millis(10));
        };
        assert_eq!(status.signal(), Some(5), "{which}: the child ended {status:?}, not by SIGTRAP");
    }
}

// Random programs: blaze-lir's one generator (`blaze_lir::random::flat`) cut to the
// baseline tier's subset (`random::BASELINE`).

/// Random programs of the subset run as machine code as the evaluator runs them, their
/// arguments' bits above their widths garbage (the callee zero-extends what it is given).
#[cfg(target_arch = "aarch64")]
fn machine_agrees(tape: &blaze_sim::Tape) -> Result<(), blaze_sim::Broke> {
    use blaze_sim::Broke;

    let program = blaze_lir::random::flat(tape, &blaze_lir::random::BASELINE, Global)
        .map_err(|why| Broke::Harness(format!("a generated program does not build: {why:?}")))?;
    let view = program.func().view();
    let args = program.args();
    blaze_lir::verify(view).map_err(|why| Broke::Harness(format!("a generated program does not verify: {why}")))?;
    let reference = eval::run_in(view, args, FUEL, Global)
        .map_err(|why| Broke::Harness(format!("the evaluator refused a generated program: {why}")))?;
    let code = emitted(view, &[])
        .map_err(|why| Broke::Oracle(format!("the emitter refused a program of its subset: {why}\n{}", blaze_lir::print(view))))?;
    let want = match reference {
        Outcome::Returned(values) => match values.first() {
            Some(Val::Int(it)) => low_u64(*it),
            other @ (Some(Val::Ptr { .. } | Val::Pair(..) | Val::Uninit | Val::Tuple { .. }) | None) => {
                return Err(Broke::Harness(format!("a return of other than an integer: {other:?}")));
            }
        },
        // A trap stops this process; traps are run in a child (`traps_stop_with_sigtrap`).
        Outcome::Trapped(_) | Outcome::Undefined { .. } | Outcome::OutOfFuel => return Ok(()),
    };
    let garbage = tape.next_u64("garbage above the arguments' widths");
    let mut machine = [0u64; 4];
    for (at, (inst, arg)) in view.params(Block(0)).zip(args).enumerate() {
        let Val::Int(bits) = *arg else { return Err(Broke::Harness("a pointer argument".to_owned())) };
        let width = view.ty(Value(must_ok(u32::try_from(inst)))).bits(64);
        machine[at] = low_u64(bits) | (garbage & !mask(width));
    }
    let exec = run::place(&code, |_| unreachable!("no literal words"));
    let got = run::call(&exec, machine);
    match got == want {
        true => Ok(()),
        false => Err(Broke::Oracle(format!(
            "the machine code returned {got:#x}, the evaluator {want:#x}, on {args:x?}\n{}",
            blaze_lir::print(view)
        ))),
    }
}

#[cfg(target_arch = "aarch64")]
#[test]
fn random_programs_agree_with_the_evaluator() {
    blaze_sim::check(blaze_sim::Config::cases(1000), machine_agrees);
}
