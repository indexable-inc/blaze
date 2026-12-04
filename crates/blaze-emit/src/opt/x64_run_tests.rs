use std::alloc::Global;

use blaze_code::record::{OWN_CODE, OWN_RELRO, Space, Symbol};
use blaze_inproc::exec::Executable;
use blaze_lir::{
    Block, Flags, Op, Ty, Value,
    builder::{Builder, Full, Param, Variadic},
    eval::{self, Outcome, Val},
    func::{BlockKind, Conv},
    verify,
};
use blaze_own::Alloc;
use blaze_sim::{Broke, Config, Tape};
use blaze_tier::{Arch, Emitted, Machine, Names, Os, Outside, RelocKind, RoutinePlaces, Tier};

use super::Optimizer;
use crate::compose::emit::POLL_PAGE;
use crate::tests::{FUEL, mask};

const LINUX_X64: Machine = Machine { arch: Arch::X86_64, os: Os::Linux, features: Machine::X64_LEVEL };

struct NoNames;
impl Names for NoNames {
    fn name(&self, _of: Outside) -> Option<blaze_tier::Named<'_>> {
        None
    }

    fn routines(&self) -> RoutinePlaces {
        RoutinePlaces::NONE
    }
}

unsafe extern "C" {
    fn memcpy(dst: *mut u8, src: *const u8, n: usize) -> *mut u8;
    fn memmove(dst: *mut u8, src: *const u8, n: usize) -> *mut u8;
    fn memset(dst: *mut u8, byte: i32, n: usize) -> *mut u8;
    fn memcmp(a: *const u8, b: *const u8, n: usize) -> i32;
}

/// What an outside target's import word holds: the poll page, or one of the C routines.
fn outside(symbol: Symbol, poll: u64) -> Option<u64> {
    let routines: [(&str, u64); 4] =
        [("memcpy", memcpy as usize as u64), ("memmove", memmove as usize as u64), ("memset", memset as usize as u64), ("memcmp", memcmp as usize as u64)];
    if symbol == Symbol::of_name(POLL_PAGE) {
        return Some(poll);
    }
    routines.iter().find(|(name, _)| Symbol::of_name(name) == symbol).map(|&(_, at)| at)
}

/// Places a leaf record: own code, own relro, the poll page and the C memory routines are the
/// only targets bound.
fn place_x64(e: &Emitted<'_>) -> Option<Executable> {
    let poll_only = e.targets.iter().all(|t| t.space == Space::Outside && outside(t.symbol, 0).is_some());
    let kinds_ok = e.relocs.iter().all(|r| matches!(r.kind, RelocKind::Pc32 | RelocKind::GotPc32 | RelocKind::Abs64));
    let words_ok = e.words.iter().all(|w| w.target == OWN_CODE || w.target == OWN_RELRO);
    if !(poll_only && kinds_ok && words_ok) {
        return None;
    }
    let relro_align = 8usize.max(1usize << e.relro_align);
    let got_bytes = 8 * e.targets.len();
    let data_len = 2 * 4096 + relro_align + e.relro.len() + 8 + got_bytes;
    let exec = Executable::written(e.code.len(), data_len, |code, data| {
        let code_at = code.as_ptr() as u64;
        code.copy_from_slice(&e.code);
        let poll_skip = (4096 - data.as_ptr() as usize % 4096) % 4096;
        let (poll_and_pad, after_poll) = data.split_at_mut(poll_skip + 4096);
        let poll = &mut poll_and_pad[poll_skip..];
        poll.fill(0);
        let poll_at = poll.as_ptr() as u64;
        let relro_skip = (relro_align - after_poll.as_ptr() as usize % relro_align) % relro_align;
        let (relro, rest) = after_poll[relro_skip..].split_at_mut(e.relro.len());
        relro.copy_from_slice(&e.relro);
        let relro_at = relro.as_ptr() as u64;
        let got_skip = (8 - rest.as_ptr() as usize % 8) % 8;
        let got = &mut rest[got_skip..got_skip + got_bytes];
        let got_at = got.as_ptr() as u64;
        for (slot, t) in got.chunks_exact_mut(8).zip(e.targets.iter()) {
            let word = outside(t.symbol, poll_at).expect("checked above");
            slot.copy_from_slice(&word.to_le_bytes());
        }
        let addr = |target: u32| match target {
            OWN_CODE => code_at,
            OWN_RELRO => relro_at,
            t => got_at + 8 * u64::from(t),
        };
        for w in e.words.iter() {
            let at = w.at as usize;
            relro[at..at + 8].copy_from_slice(&addr(w.target).wrapping_add_signed(w.addend).to_le_bytes());
        }
        for r in e.relocs.iter() {
            let at = r.at as usize;
            if r.kind == RelocKind::Abs64 {
                let v = addr(r.target).wrapping_add_signed(r.addend).to_le_bytes();
                if r.in_relro { relro[at..at + 8].copy_from_slice(&v) } else { code[at..at + 8].copy_from_slice(&v) }
            } else {
                let field_at = code_at + u64::from(r.at);
                let disp = addr(r.target).wrapping_add_signed(r.addend).wrapping_sub(field_at) as i64;
                code[at..at + 4].copy_from_slice(&i32::try_from(disp).expect("rel32 reach").to_le_bytes());
            }
        }
    })
    .expect("exec mapping");
    Some(exec)
}

fn call(exec: &Executable, regs: [u64; 4]) -> u64 {
    // SAFETY: a whole System V function of at most four integer parameters and one integer
    // result, placed by `place_x64` and live while `exec` is.
    let f: extern "C" fn(u64, u64, u64, u64) -> u64 = unsafe { exec.as_fn() };
    f(regs[0], regs[1], regs[2], regs[3])
}

#[test]
fn x64_add_runs_on_hardware() {
    let mut b = Builder::<Global, Full>::new_in(64, Global);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64), Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let x = b.param(Ty::I64);
    let y = b.param(Ty::I64);
    let s = b.binary(Op::Add, Flags::NONE, x, y);
    b.ret(&[s]);
    let f = b.finish_checked().unwrap();
    let emitted = Optimizer::standalone().emit(verify(f.view()).unwrap(), &NoNames, LINUX_X64, Alloc::global()).expect("emit");
    let exec = place_x64(&emitted).expect("place");
    assert_eq!(call(&exec, [40, 2, 0, 0]), 42);
    assert_eq!(call(&exec, [u64::MAX, 2, 0, 0]), 1);
}

/// `memset`, `memcpy`, `memmove` and `memcmp` of a runtime length (C routine calls) against
/// the evaluator: two words copied through a stack slot, their xor plus the compare.
#[test]
fn x64_bulk_memory_calls_match_evaluator() {
    let mut b = Builder::<Global, Full>::new_in(64, Global);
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
    let f = b.finish_checked().unwrap();
    let emitted = Optimizer::standalone().emit(verify(f.view()).unwrap(), &NoNames, LINUX_X64, Alloc::global()).expect("emit");
    let exec = place_x64(&emitted).expect("place");
    for (xv, yv, nv) in [(0x1122_3344_5566_7788u64, 0x99aa_bbcc_ddee_ff00u64, 16u64), (7, 9, 8), (1, 2, 0)] {
        let args = [Val::Int(u128::from(xv)), Val::Int(u128::from(yv)), Val::Int(u128::from(nv))];
        let want = match eval::run_in(f.view(), &args, FUEL, Global) {
            Ok(Outcome::Returned(vals)) => match vals.as_slice() {
                [Val::Int(v)] => *v as u64,
                other => panic!("eval returned {other:?}"),
            },
            other => panic!("eval: {other:?}"),
        };
        assert_eq!(call(&exec, [xv, yv, nv, 0]), want, "x={xv:#x} y={yv:#x} n={nv}");
    }
}

/// Runs `f(x, y) -> i64` on x86-64 and in the evaluator for each pair, asserting they agree.
fn agrees_on(f: &blaze_lir::Func<Global>, what: &str, pairs: &[(u64, u64)], width: u32) {
    let emitted = Optimizer::standalone().emit(verify(f.view()).unwrap(), &NoNames, LINUX_X64, Alloc::global()).unwrap_or_else(|e| panic!("{what}: emit: {e:?}"));
    let exec = place_x64(&emitted).unwrap_or_else(|| panic!("{what}: place"));
    for &(x, y) in pairs {
        let (x, y) = (x & mask(width), y & mask(width));
        let args = [Val::Int(u128::from(x)), Val::Int(u128::from(y))];
        let want = match eval::run_in(f.view(), &args, FUEL, Global) {
            Ok(Outcome::Returned(vals)) => match vals.as_slice() {
                [Val::Int(v)] => *v as u64,
                other => panic!("{what}: eval returned {other:?}"),
            },
            other => panic!("{what}: eval: {other:?}"),
        };
        assert_eq!(call(&exec, [x, y, 0, 0]), want, "{what} width {width} x={x:#x} y={y:#x}");
    }
}

/// Edge values of each width, as pairs.
fn edge_pairs(width: u32) -> std::vec::Vec<(u64, u64)> {
    let m = mask(width);
    let min = 1u64 << (width - 1);
    let vals = [0, 1, 2, 3, m, m - 1, min, min - 1, min + 1, 0x5a5a_5a5a_5a5a_5a5a & m, m >> 1];
    let mut out = std::vec::Vec::new();
    for &a in &vals {
        for &b in &vals {
            out.push((a, b));
        }
    }
    out
}

/// Every overflow op at 8, 16, 32 and 64 bits: both members, as `zext(value) * 2 + flag`
/// would lose the top bit, so the value xor (flag ? a constant : 0).
#[test]
fn x64_overflow_ops_match_evaluator() {
    let ops = [Op::UaddOverflow, Op::SaddOverflow, Op::UsubOverflow, Op::SsubOverflow, Op::UmulOverflow, Op::SmulOverflow];
    for width in [8u32, 16, 32, 64] {
        let ty = match width {
            8 => Ty::I8,
            16 => Ty::I16,
            32 => Ty::I32,
            _ => Ty::I64,
        };
        for op in ops {
            let mut b = Builder::<Global, Full>::new_in(64, Global);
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
            let f = b.finish_checked().unwrap();
            agrees_on(&f, op.name(), &edge_pairs(width), width);
        }
    }
}

/// The saturating ops at each width against the evaluator, on edge values.
#[test]
fn x64_saturating_ops_match_evaluator() {
    for width in [8u32, 16, 32, 64] {
        let ty = match width {
            8 => Ty::I8,
            16 => Ty::I16,
            32 => Ty::I32,
            _ => Ty::I64,
        };
        for op in [Op::UaddSat, Op::SaddSat, Op::UsubSat, Op::SsubSat] {
            let mut b = Builder::<Global, Full>::new_in(64, Global);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(ty), Param::of(ty)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(ty);
            let y = b.param(ty);
            let r = b.binary(op, Flags::NONE, x, y);
            let rz = if width < 64 { b.convert(Op::Zext, Flags::NONE, Ty::I64, r) } else { r };
            b.ret(&[rz]);
            let f = b.finish_checked().unwrap();
            agrees_on(&f, op.name(), &edge_pairs(width), width);
        }
    }
}

/// Nine integer parameters: the last three come from the caller's stack (`[rbp + 16 + 8k]`).
#[test]
fn x64_stack_parameters_are_read() {
    let mut b = Builder::<Global, Full>::new_in(64, Global);
    let params = [Param::of(Ty::I64); 9];
    let sig = b.sig(Conv::C, Variadic::No, &params, &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let ps: std::vec::Vec<Value> = (0..9).map(|_| b.param(Ty::I64)).collect();
    let mut acc = ps[0];
    for (k, &p) in ps.iter().enumerate().skip(1) {
        let w = b.iconst(Ty::I64, 1u128 << (4 * k));
        let t = b.binary(Op::Mul, Flags::NONE, p, w);
        acc = b.binary(Op::Add, Flags::NONE, acc, t);
    }
    b.ret(&[acc]);
    let f = b.finish_checked().unwrap();
    let emitted = Optimizer::standalone().emit(verify(f.view()).unwrap(), &NoNames, LINUX_X64, Alloc::global()).expect("emit");
    let exec = place_x64(&emitted).expect("place");
    // SAFETY: a System V function of nine integer parameters and one integer result.
    let g: extern "C" fn(u64, u64, u64, u64, u64, u64, u64, u64, u64) -> u64 = unsafe { exec.as_fn() };
    let want: u64 = (0..9u64).map(|k| (k + 1) << (4 * k)).sum();
    assert_eq!(g(1, 2, 3, 4, 5, 6, 7, 8, 9), want);
}

/// What an `atomic_rmw` of `kind` leaves in memory, of `width` bits, from `old` and `v`.
fn rmw_model(kind: blaze_lir::AtomicRmw, old: u64, v: u64, width: u32) -> u64 {
    use blaze_lir::AtomicRmw;
    let m = mask(width);
    let sx = |n: u64| ((n << (64 - width)) as i64) >> (64 - width);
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
    let seq = Flags::NONE.with_ordering(Ordering::SeqCst);
    for width in [8u32, 16, 32, 64] {
        let ty = match width {
            8 => Ty::I8,
            16 => Ty::I16,
            32 => Ty::I32,
            _ => Ty::I64,
        };
        let attrs = blaze_lir::builder::MemAttrs::aligned(3);
        let made = |b: &mut Builder<Global, Full>| -> (Value, Value, Value) {
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(ty), Param::of(ty)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let slot = b.slot(8, 3, blaze_lir::func::SlotKind::Named);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(ty);
            let y = b.param(ty);
            let p = b.slot_addr(slot);
            b.store(Flags::NONE, x, p, 0, attrs);
            (p, x, y)
        };
        let finish = |b: &mut Builder<Global, Full>, p: Value, got: Value| {
            let left = b.load(ty, Flags::NONE, p, 0, attrs);
            let g = if width < 64 { b.convert(Op::Zext, Flags::NONE, Ty::I64, got) } else { got };
            let l = if width < 64 { b.convert(Op::Zext, Flags::NONE, Ty::I64, left) } else { left };
            let k = b.iconst(Ty::I64, 0x9e37_79b9_7f4a_7c15);
            let lk = b.binary(Op::Mul, Flags::NONE, l, k);
            let r = b.binary(Op::Xor, Flags::NONE, g, lk);
            b.ret(&[r]);
        };
        let k = 0x9e37_79b9_7f4a_7c15u64;
        let run = |f: &blaze_lir::Func<Global>, what: &str, model: &dyn Fn(u64, u64) -> (u64, u64)| {
            let emitted = Optimizer::standalone().emit(verify(f.view()).unwrap(), &NoNames, LINUX_X64, Alloc::global()).unwrap_or_else(|e| panic!("{what}: emit: {e:?}"));
            let exec = place_x64(&emitted).unwrap_or_else(|| panic!("{what}: place"));
            for (x, y) in edge_pairs(width) {
                let (got, left) = model(x, y);
                let want = got ^ left.wrapping_mul(k);
                assert_eq!(call(&exec, [x, y, 0, 0]), want, "{what} width {width} x={x:#x} y={y:#x}");
            }
        };
        for kind in AtomicRmw::ALL {
            let mut b = Builder::<Global, Full>::new_in(64, Global);
            let (p, _, y) = made(&mut b);
            let got = b.atomic_rmw(kind, seq, p, y, attrs);
            finish(&mut b, p, got);
            let f = b.finish_checked().unwrap();
            run(&f, &format!("atomic_rmw {kind:?}"), &|x, y| (x, rmw_model(kind, x, y, width)));
        }
        for matching in [true, false] {
            let mut b = Builder::<Global, Full>::new_in(64, Global);
            let (p, x, y) = made(&mut b);
            let expected = if matching { x } else { b.binary(Op::Xor, Flags::NONE, x, y) };
            let pair = b.cmpxchg(seq.with_failure(Ordering::SeqCst), p, expected, y, attrs);
            let old = b.project(pair, 0);
            let ok = b.project(pair, 1);
            let k = b.iconst(ty, 1);
            let zero = b.iconst(ty, 0);
            let okv = b.select(Flags::NONE, ok, k, zero);
            let got = b.binary(Op::Add, Flags::NONE, old, okv);
            finish(&mut b, p, got);
            let f = b.finish_checked().unwrap();
            let m = mask(width);
            run(&f, &format!("cmpxchg matching={matching}"), &|x, y| {
                let expected = if matching { x } else { x ^ y };
                let ok = x == expected;
                (x.wrapping_add(u64::from(ok)) & m, if ok { y } else { x })
            });
        }
    }
}

#[test]
fn x64_opt_matches_evaluator_across_random_lir_programs() {
    let compared = core::cell::Cell::new(0u32);
    let skipped = core::cell::Cell::new(0u32);

    blaze_sim::check(Config::cases(300), |tape: &Tape| {
        let (func, args) = blaze_lir::random::flat(tape, &blaze_lir::random::BASELINE, Global).map_err(|why| Broke::Harness(format!("build: {why:?}")))?;
        let view = func.view();
        let v = verify(view).map_err(|why| Broke::Harness(format!("verify: {why:?}")))?;
        let want = match eval::run_in(view, &args, FUEL, Global) {
            Ok(Outcome::Returned(vals)) => match vals.as_slice() {
                [Val::Int(n)] => *n as u64,
                _ => return Ok(()),
            },
            _ => return Ok(()),
        };
        let garbage = tape.next_u64("garbage above arg widths");
        let mut regs = [0u64; 4];
        for (at, (inst, arg)) in view.params(Block(0)).zip(&args).enumerate() {
            let Val::Int(bits) = *arg else { return Ok(()) };
            let width = view.ty(Value(inst as u32)).bits(64);
            regs[at] = bits as u64 | (garbage & !mask(width));
        }
        let Some(exec) = Optimizer::standalone().emit(v, &NoNames, LINUX_X64, Alloc::global()).ok().and_then(|e| place_x64(&e)) else {
            skipped.set(skipped.get() + 1);
            return Ok(());
        };
        let got = call(&exec, regs);
        if got != want {
            return Err(Broke::Oracle(format!("x86-64 got {got:#x}, eval {want:#x} on {args:x?}\n{}", blaze_lir::print(view))));
        }
        compared.set(compared.get() + 1);
        Ok(())
    });

    std::eprintln!("x86-64 vs eval: {} agreed, {} skipped", compared.get(), skipped.get());
    assert!(compared.get() >= 5);
}

/// `i128` operations through `emit_x64` (each `i128` split into two `i64`s before the selector)
/// on hardware against the evaluator on the function as built: `a = x | y << 64`,
/// `b = y | x << 64` (for a shift, `b = y`, taken modulo 128), the result folded to one
/// `i64` as `lo ^ hi` (a comparison zero-extended).
#[test]
fn x64_i128_ops_match_evaluator() {
    use blaze_lir::flags::IntCond;
    enum Kind {
        Op(Op),
        Cmp(IntCond),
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
    ];
    let mut pairs = edge_pairs(64);
    pairs.extend([(0, 64), (u64::MAX, 63), (1, 127), (0x8000_0000_0000_0001, 65), (7, 128), (u64::MAX, 200)]);
    for kind in &kinds {
        let mut b = Builder::<Global, Full>::new_in(64, Global);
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
        let (what, r) = match *kind {
            Kind::Cmp(cond) => {
                let hit = b.icmp(cond, a, c);
                (format!("icmp {cond:?}"), b.convert(Op::Zext, Flags::NONE, Ty::I64, hit))
            }
            Kind::Op(op) => {
                let amount = if matches!(op, Op::Shl | Op::Lshr | Op::Ashr) { wy } else { c };
                let r = b.binary(op, Flags::NONE, a, amount);
                let hi = b.binary(Op::Lshr, Flags::NONE, r, sixty_four);
                let (lo, hi) = (b.convert(Op::Trunc, Flags::NONE, Ty::I64, r), b.convert(Op::Trunc, Flags::NONE, Ty::I64, hi));
                (op.name().to_string(), b.binary(Op::Xor, Flags::NONE, lo, hi))
            }
        };
        b.ret(&[r]);
        let f = b.finish_checked().unwrap();
        let emitted = super::emit_x64(verify(f.view()).unwrap(), &NoNames, LINUX_X64, Alloc::global()).unwrap_or_else(|e| panic!("{what}: emit: {e:?}"));
        let exec = place_x64(&emitted).unwrap_or_else(|| panic!("{what}: place"));
        for &(xv, yv) in &pairs {
            let args = [Val::Int(u128::from(xv)), Val::Int(u128::from(yv))];
            let want = match eval::run_in(f.view(), &args, FUEL, Global) {
                Ok(Outcome::Returned(vals)) => match vals.as_slice() {
                    [Val::Int(v)] => *v as u64,
                    other => panic!("{what}: eval returned {other:?}"),
                },
                other => panic!("{what}: eval: {other:?}"),
            };
            assert_eq!(call(&exec, [xv, yv, 0, 0]), want, "{what} x={xv:#x} y={yv:#x}");
        }
    }
}

/// `shuffle` of two 128-bit vectors at each lane width, with identity, broadcast, reversed,
/// interleaved and both-operand masks, run on x86-64 against LIR's rule: lane `i` of the
/// result is lane `mask[i]` of `a ++ b`.
#[test]
fn x64_shuffle_matches_rule() {
    use blaze_lir::Scalar;
    use blaze_lir::builder::MemAttrs;
    for (elem, lanes) in [(Scalar::I8, 16u32), (Scalar::I16, 8), (Scalar::I32, 4), (Scalar::I64, 2)] {
        let ty = Ty::vector(elem, lanes).unwrap();
        let n = lanes;
        let masks: [std::vec::Vec<u32>; 5] = [
            (0..n).collect(),
            std::vec![1; n as usize],
            (0..n).rev().collect(),
            (0..n).map(|i| if i % 2 == 0 { i } else { n + i }).collect(),
            (0..n).map(|i| (i * 3 + 1) % (2 * n)).collect(),
        ];
        for mask in &masks {
            let mut b = Builder::<Global, Full>::new_in(64, Global);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let pa = b.param(Ty::PTR);
            let pb = b.param(Ty::PTR);
            let pout = b.param(Ty::PTR);
            let va = b.load(ty, Flags::NONE, pa, 0, MemAttrs::aligned(0));
            let vb = b.load(ty, Flags::NONE, pb, 0, MemAttrs::aligned(0));
            let s = b.shuffle(ty, va, vb, mask);
            b.store(Flags::NONE, s, pout, 0, MemAttrs::aligned(0));
            let zero = b.iconst(Ty::I64, 0);
            b.ret(&[zero]);
            let f = b.finish_checked().unwrap();
            let emitted = Optimizer::standalone().emit(verify(f.view()).unwrap(), &NoNames, LINUX_X64, Alloc::global()).unwrap();
            let exec = place_x64(&emitted).unwrap();
            let a: [u8; 16] = core::array::from_fn(|i| 0x10 + i as u8);
            let bb: [u8; 16] = core::array::from_fn(|i| 0xa0 + i as u8);
            let mut out = [0u8; 16];
            call(&exec, [a.as_ptr() as u64, bb.as_ptr() as u64, out.as_mut_ptr() as u64, 0]);
            let w = 16 / n as usize;
            let both: std::vec::Vec<u8> = a.iter().chain(bb.iter()).copied().collect();
            let want: std::vec::Vec<u8> = mask.iter().flat_map(|&k| both[k as usize * w..(k as usize + 1) * w].iter().copied()).collect();
            assert_eq!(out.as_slice(), want.as_slice(), "{lanes} lanes, mask {mask:?}");
        }
    }
}

/// A `shuffle` of two `<16 x i8>` into an `<8 x i8>` (the low half, as core's `simd_shuffle!`
/// takes it), stored: the store writes exactly its 8 bytes.
#[test]
fn x64_shuffle_to_64_bit_vector_stores_8_bytes() {
    use blaze_lir::Scalar;
    use blaze_lir::builder::MemAttrs;
    let v16 = Ty::vector(Scalar::I8, 16).unwrap();
    let v8 = Ty::vector(Scalar::I8, 8).unwrap();
    let mask = [0u32, 17, 2, 19, 4, 21, 30, 7];
    let mut b = Builder::<Global, Full>::new_in(64, Global);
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
    let f = b.finish_checked().unwrap();
    let emitted = Optimizer::standalone().emit(verify(f.view()).unwrap(), &NoNames, LINUX_X64, Alloc::global()).unwrap();
    let exec = place_x64(&emitted).unwrap();
    let a: [u8; 16] = core::array::from_fn(|i| 0x10 + i as u8);
    let bb: [u8; 16] = core::array::from_fn(|i| 0xa0 + i as u8);
    let mut out = [0xeeu8; 16];
    call(&exec, [a.as_ptr() as u64, bb.as_ptr() as u64, out.as_mut_ptr() as u64, 0]);
    let both: std::vec::Vec<u8> = a.iter().chain(bb.iter()).copied().collect();
    let want: std::vec::Vec<u8> = mask.iter().map(|&k| both[k as usize]).chain([0xee; 8]).collect();
    assert_eq!(out.as_slice(), want.as_slice());
}

/// stdarch's `__cpuid_count` block on x86-64 (`mov {0:r}, rbx; cpuid; xchg {0:r}, rbx`,
/// `out(reg)`, `inout("eax")`, `inout("ecx")`, `out("edx")`), its four outputs stored, run on
/// this host against `core::arch::x86_64::__cpuid_count`.
#[test]
fn x64_cpuid_asm_matches_core() {
    use blaze_lir::builder::{AsmOperand, AsmPiece, MemAttrs, RegKind};
    use blaze_lir::func::{AsmOperandKind, AsmRec};
    let mut b = Builder::<Global, Full>::new_in(64, Global);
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
    let f = b.finish_checked().unwrap();
    let emitted = Optimizer::standalone().emit(verify(f.view()).unwrap(), &NoNames, LINUX_X64, Alloc::global()).expect("emit");
    let exec = place_x64(&emitted).expect("place");
    for (leaf, sub_leaf) in [(0u32, 0u32), (1, 0), (7, 0), (0xb, 1)] {
        let mut got = [0u32; 4];
        call(&exec, [u64::from(leaf), u64::from(sub_leaf), got.as_mut_ptr() as u64, 0]);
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
    let mut b = Builder::<Global, Full>::new_in(64, Global);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64), Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let a = b.param(Ty::I64);
    let c = b.param(Ty::I64);
    let op = |kind, reg, reg_kind| AsmOperand { kind, reg, reg_kind, aux: 0 };
    let swap = b.asm_block(
        &[AsmPiece::Text("mov "), AsmPiece::Operand { index: 0, modifier: None }, AsmPiece::Text(", rax\nxchg "), AsmPiece::Operand { index: 0, modifier: None }, AsmPiece::Text(", rcx")],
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
    let f = b.finish_checked().unwrap();
    let emitted = Optimizer::standalone().emit(verify(f.view()).unwrap(), &NoNames, LINUX_X64, Alloc::global()).expect("emit");
    let exec = place_x64(&emitted).expect("place");
    for (a, c) in [(1u64, 2u64), (0x1_0000_0003, 5), (u64::MAX, 0x77)] {
        // {0} = rax = c, then xchg with rcx = a: x = a, y (rcx) = c.
        let want = ((a << 16) ^ (c << 8) ^ (a & 0xffff_ffff)).wrapping_add(c);
        assert_eq!(call(&exec, [a, c, 0, 0]), want, "a {a:#x} c {c:#x}");
    }
}

/// `bitrev` at 8, 16, 32 and 64 bits against the evaluator, on edge values.
#[test]
fn x64_bitrev_matches_evaluator() {
    for (width, ty) in [(8u32, Ty::I8), (16, Ty::I16), (32, Ty::I32), (64, Ty::I64)] {
        let mut b = Builder::<Global, Full>::new_in(64, Global);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(ty), Param::of(ty)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(ty);
        let _y = b.param(ty);
        let r = b.unary(Op::Bitrev, Flags::NONE, x);
        let rz = if width < 64 { b.convert(Op::Zext, Flags::NONE, Ty::I64, r) } else { r };
        b.ret(&[rz]);
        let f = b.finish_checked().unwrap();
        agrees_on(&f, "bitrev", &edge_pairs(width), width);
    }
}

/// The integer reduces of a 64-bit vector made by a `shuffle` (so its register's upper 8 bytes
/// hold other lanes) read only its own lanes.
#[test]
fn x64_reduce_of_64_bit_vector_reads_its_lanes() {
    use blaze_lir::Scalar;
    use blaze_lir::builder::MemAttrs;
    for (elem, bits) in [(Scalar::I8, 8u32), (Scalar::I16, 16), (Scalar::I32, 32)] {
        let full = Ty::vector(elem, 128 / bits).unwrap();
        let half = Ty::vector(elem, 64 / bits).unwrap();
        let lane_ty = Ty::int(bits).unwrap();
        let n = 64 / bits;
        let mask: std::vec::Vec<u32> = (0..n).map(|i| 2 * i).collect();
        // `reduce_umax` is built for byte lanes only (`pmaxub`).
        let umax: &[Op] = if bits == 8 { &[Op::ReduceUmax] } else { &[] };
        for &op in [Op::ReduceAdd, Op::ReduceAnd, Op::ReduceOr, Op::ReduceXor].iter().chain(umax) {
            let mut b = Builder::<Global, Full>::new_in(64, Global);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let pa = b.param(Ty::PTR);
            let pb = b.param(Ty::PTR);
            let va = b.load(full, Flags::NONE, pa, 0, MemAttrs::aligned(0));
            let vb = b.load(full, Flags::NONE, pb, 0, MemAttrs::aligned(0));
            let s = b.shuffle(half, va, vb, &mask);
            let r = b.convert(op, Flags::NONE, lane_ty, s);
            let rz = b.convert(Op::Zext, Flags::NONE, Ty::I64, r);
            b.ret(&[rz]);
            let f = b.finish_checked().unwrap();
            let emitted = Optimizer::standalone().emit(verify(f.view()).unwrap(), &NoNames, LINUX_X64, Alloc::global()).unwrap();
            let exec = place_x64(&emitted).unwrap();
            let a: [u8; 16] = [0x81, 0x7f, 0x13, 0xf0, 0x55, 0xaa, 0x01, 0xfe, 0x33, 0xcc, 0x0f, 0xf1, 0x80, 0x02, 0x44, 0xbb];
            let bb = [0xffu8; 16];
            let lanes: std::vec::Vec<u64> = mask
                .iter()
                .map(|&k| {
                    let w = (bits / 8) as usize;
                    a[k as usize * w..(k as usize + 1) * w].iter().rev().fold(0u64, |v, &x| (v << 8) | u64::from(x))
                })
                .collect();
            let m = (1u64 << bits) - 1;
            let want = match op {
                Op::ReduceAdd => lanes.iter().fold(0u64, |v, &x| v.wrapping_add(x)) & m,
                Op::ReduceAnd => lanes.iter().fold(m, |v, &x| v & x),
                Op::ReduceOr => lanes.iter().fold(0, |v, &x| v | x),
                Op::ReduceXor => lanes.iter().fold(0, |v, &x| v ^ x),
                _ => lanes.iter().copied().max().unwrap(),
            };
            assert_eq!(call(&exec, [a.as_ptr() as u64, bb.as_ptr() as u64, 0, 0]), want, "{} at {bits} bits", op.name());
        }
    }
}

/// A function of 512-bit vectors on a machine without AVX-512 is taken to its lanes before the
/// selector: `<64 x i8>` loads, an add and a store give the bytes' wrapping sums.
#[test]
fn x64_vectors_past_the_machine_are_taken_to_lanes() {
    use blaze_lir::Scalar;
    use blaze_lir::builder::MemAttrs;
    let v64 = Ty::vector(Scalar::I8, 64).unwrap();
    let mut b = Builder::<Global, Full>::new_in(64, Global);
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
    let f = b.finish_checked().unwrap();
    let emitted = super::emit_x64(verify(f.view()).unwrap(), &NoNames, LINUX_X64, Alloc::global()).unwrap();
    let exec = place_x64(&emitted).unwrap();
    let a: [u8; 64] = core::array::from_fn(|i| (i * 7 + 3) as u8);
    let bb: [u8; 64] = core::array::from_fn(|i| 250usize.wrapping_sub(i * 5) as u8);
    let mut out = [0u8; 64];
    call(&exec, [a.as_ptr() as u64, bb.as_ptr() as u64, out.as_mut_ptr() as u64, 0]);
    let want: [u8; 64] = core::array::from_fn(|i| a[i].wrapping_add(bb[i]));
    assert_eq!(out, want);
}

/// `bitmask` of an `eq` compare's mask at each lane width (and 32 byte lanes in AVX2's 256
/// bits): lane `k`'s bit at bit `k`.
#[test]
fn x64_bitmask_of_a_compare_has_each_lanes_bit() {
    use blaze_lir::builder::MemAttrs;
    use blaze_lir::{IntCond, Scalar};
    for (elem, lanes) in [(Scalar::I8, 16u32), (Scalar::I16, 8), (Scalar::I32, 4), (Scalar::I64, 2), (Scalar::I8, 32)] {
        let ty = Ty::vector(elem, lanes).unwrap();
        let out = if lanes > 16 { Ty::I32 } else { Ty::int(lanes.max(8).next_power_of_two()).unwrap() };
        let mut b = Builder::<Global, Full>::new_in(64, Global);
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
        let f = b.finish_checked().unwrap();
        let emitted = super::emit_x64(verify(f.view()).unwrap(), &NoNames, LINUX_X64, Alloc::global()).unwrap();
        let exec = place_x64(&emitted).unwrap();
        let w = if lanes == 32 { 1 } else { 16 / lanes as usize };
        let a: [u8; 32] = core::array::from_fn(|i| i as u8);
        // Lanes 0, 2, 3 and every fourth from 5 equal; the rest differ in their last byte.
        let equal = |k: usize| k == 0 || k == 2 || k == 3 || (k >= 5 && k % 4 == 1);
        let bb: [u8; 32] = core::array::from_fn(|i| if equal(i / w) || i % w != w - 1 { a[i] } else { a[i] ^ 0x40 });
        let want = (0..lanes as usize).filter(|&k| equal(k)).fold(0u64, |v, k| v | 1 << k);
        assert_eq!(call(&exec, [a.as_ptr() as u64, bb.as_ptr() as u64, 0, 0]), want, "{lanes} lanes");
    }
}

/// An op not built for a 64-bit vector (`add` of two `<8 x i8>`) takes its function to lanes.
#[test]
fn x64_64_bit_vector_add_is_taken_to_lanes() {
    use blaze_lir::Scalar;
    use blaze_lir::builder::MemAttrs;
    let v8 = Ty::vector(Scalar::I8, 8).unwrap();
    let mut b = Builder::<Global, Full>::new_in(64, Global);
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
    let f = b.finish_checked().unwrap();
    let emitted = super::emit_x64(verify(f.view()).unwrap(), &NoNames, LINUX_X64, Alloc::global()).unwrap();
    let exec = place_x64(&emitted).unwrap();
    let a: [u8; 8] = [1, 2, 3, 250, 128, 0, 77, 255];
    let bb: [u8; 8] = [9, 254, 7, 10, 128, 0, 1, 1];
    let mut out = [0xeeu8; 16];
    call(&exec, [a.as_ptr() as u64, bb.as_ptr() as u64, out.as_mut_ptr() as u64, 0]);
    let want: std::vec::Vec<u8> = (0..8).map(|i| a[i].wrapping_add(bb[i])).chain([0xee; 8]).collect();
    assert_eq!(out.as_slice(), want.as_slice());
}

/// `bitcast` between vectors as wide is the same bits: `<16 x i8>` loaded, read as `<4 x i32>`
/// and added lane-wise.
#[test]
fn x64_vector_bitcast_keeps_the_bits() {
    use blaze_lir::Scalar;
    use blaze_lir::builder::MemAttrs;
    let (v16, v4) = (Ty::vector(Scalar::I8, 16).unwrap(), Ty::vector(Scalar::I32, 4).unwrap());
    let mut b = Builder::<Global, Full>::new_in(64, Global);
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
    let f = b.finish_checked().unwrap();
    let emitted = super::emit_x64(verify(f.view()).unwrap(), &NoNames, LINUX_X64, Alloc::global()).unwrap();
    let exec = place_x64(&emitted).unwrap();
    let a: [u8; 16] = core::array::from_fn(|i| (i * 37 + 11) as u8);
    let mut out = [0u8; 16];
    call(&exec, [a.as_ptr() as u64, out.as_mut_ptr() as u64, 0, 0]);
    let want: std::vec::Vec<u8> = a.chunks(4).flat_map(|c| u32::from_le_bytes(c.try_into().unwrap()).wrapping_mul(2).to_le_bytes()).collect();
    assert_eq!(out.as_slice(), want.as_slice());
}
