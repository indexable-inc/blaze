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

/// Places a leaf record: own code, own relro and the poll page are the only targets bound.
fn place_x64(e: &Emitted<'_>) -> Option<Executable> {
    let poll_only = e.targets.iter().all(|t| t.space == Space::Outside && t.symbol == Symbol::of_name(POLL_PAGE));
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
        for slot in got.chunks_exact_mut(8) {
            slot.copy_from_slice(&poll_at.to_le_bytes());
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
