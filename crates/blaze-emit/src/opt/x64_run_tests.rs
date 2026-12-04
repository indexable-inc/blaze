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

const LINUX_X64: Machine = Machine { arch: Arch::X86_64, os: Os::Linux, features: 0 };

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
