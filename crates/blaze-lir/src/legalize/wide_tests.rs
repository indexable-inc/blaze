//! [`legalize_wide`] against the evaluator: each function is run as built (the evaluator has
//! `i128`) and as split (no `i128` left), on edge and pseudo-random inputs, and the two must
//! give the same results (an `i128` result rejoined from its halves) or the same trap.

use blaze_own::Alloc;
use blaze_own::testing::{TestHeap, heap};

use super::{LegalizeError, WideRoutine, WideRoutines, legalize, legalize_wide};
use crate::{
    BlockKind, Builder, Flags, Full, Func, Op, Ty, Value, View,
    body::{Bodies, BodyId},
    builder::{MemAttrs, Param, Variadic},
    eval::{Outcome, Val, run_calls_in},
    flags::IntCond,
    func::{Conv, RefId, RefKind, RefRec, SlotKind},
    print,
};

type F = Func<Alloc<'static>>;
type B = Builder<Alloc<'static>, Full>;

const FUEL: u64 = 100_000;

/// The routine rows a test binds: appended to the split copy, places past any it holds.
struct Rows([RefId; 4]);

impl WideRoutines for Rows {
    fn routine(&self, r: WideRoutine) -> Option<RefId> {
        Some(self.0[r as usize])
    }
}

/// Binds none.
struct Unbound;

impl WideRoutines for Unbound {
    fn routine(&self, _: WideRoutine) -> Option<RefId> {
        None
    }
}

fn next(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

const EDGES: [u128; 16] = [
    0,
    1,
    2,
    63,
    64,
    127,
    128,
    1 << 63,
    u64::MAX as u128,
    1 << 64,
    (1 << 64) + 1,
    i128::MIN as u128,
    i128::MAX as u128,
    u128::MAX,
    u128::MAX - 1,
    0x0123_4567_89ab_cdef_fedc_ba98_7654_3210,
];

/// Every pair of edge values, then `random` pseudo-random pairs (some with small seconds, for
/// shift amounts).
fn pairs(random: usize) -> std::vec::Vec<[u128; 2]> {
    let mut all = std::vec::Vec::new();
    for &a in &EDGES {
        for &b in &EDGES {
            all.push([a, b]);
        }
    }
    let mut state = 0x5eed_u64;
    for k in 0..random {
        let a = (u128::from(next(&mut state)) << 64) | u128::from(next(&mut state));
        let b = (u128::from(next(&mut state)) << 64) | u128::from(next(&mut state));
        all.push([a, if k % 2 == 0 { b } else { b % 300 }]);
    }
    all
}

/// A function of `params` returning `rets`, its one block made by `body`.
fn build(params: &[Ty], rets: &[Ty], body: impl FnOnce(&mut B, &[Value]) -> std::vec::Vec<Value>) -> F {
    let mut b = B::new_in(64, heap().alloc());
    let ps: std::vec::Vec<Param> = params.iter().map(|&t| Param::of(t)).collect();
    let rs: std::vec::Vec<Param> = rets.iter().map(|&t| Param::of(t)).collect();
    let sig = b.sig(Conv::C, Variadic::No, &ps, &rs);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let args: std::vec::Vec<Value> = params.iter().map(|&t| b.param(t)).collect();
    let out = body(&mut b, &args);
    b.ret(&out);
    b.finish_checked().expect("the test function is valid LIR")
}

/// `routine`'s body with the split signature `(i64, i64, i64, i64) -> (i64, i64)`, done in
/// `i128` by the evaluator.
fn routine_body(r: WideRoutine) -> F {
    let op = match r {
        WideRoutine::Udivti3 => Op::Udiv,
        WideRoutine::Divti3 => Op::Sdiv,
        WideRoutine::Umodti3 => Op::Urem,
        WideRoutine::Modti3 => Op::Srem,
    };
    build(&[Ty::I64; 4], &[Ty::I64, Ty::I64], |b, p| {
        let join = |b: &mut B, lo: Value, hi: Value| {
            let lo = b.convert(Op::Zext, Flags::NONE, Ty::I128, lo);
            let hi = b.convert(Op::Zext, Flags::NONE, Ty::I128, hi);
            let sixty_four = b.iconst(Ty::I128, 64);
            let hi = b.binary(Op::Shl, Flags::NONE, hi, sixty_four);
            b.binary(Op::Or, Flags::NONE, lo, hi)
        };
        let (n, d) = (join(b, p[0], p[1]), join(b, p[2], p[3]));
        let r = b.binary(op, Flags::NONE, n, d);
        let sixty_four = b.iconst(Ty::I128, 64);
        let hi = b.binary(Op::Lshr, Flags::NONE, r, sixty_four);
        vec![b.convert(Op::Trunc, Flags::NONE, Ty::I64, r), b.convert(Op::Trunc, Flags::NONE, Ty::I64, hi)]
    })
}

/// `func` split, with the routine rows bound; checked to hold no `i128`.
fn split(func: &F) -> (F, Rows) {
    let mut out = func.view().to_func_in(heap().alloc());
    let first = out.refs.len() as u32;
    for k in 0..4 {
        out.refs.push(RefRec { place: 1000 + k, kind: RefKind::Func as u32 });
    }
    let rows = Rows(core::array::from_fn(|k| RefId(first + k as u32)));
    let stats = legalize_wide(&mut out, &rows, heap().alloc()).unwrap_or_else(|e| panic!("{e}:\n{}", print(func.view())));
    assert!(stats.split > 0, "{stats:?}");
    let left = out.tys.iter().any(|&t| Ty(t) == Ty::I128 || out.view().members(Ty(t)).contains(&Ty::I128.0))
        || out.sig_params.iter().any(|p| Ty(p.ty) == Ty::I128);
    assert!(!left, "an i128 is left:\n{}", print(out.view()));
    (out, rows)
}

/// What a run's calls reach: the routine rows, and one callee (as built or as split).
struct Callees<'f> {
    routines: &'f [(RefId, F)],
    callee: Option<(RefId, &'f F)>,
}

impl Bodies for Callees<'_> {
    fn callee(&self, _from: BodyId, reference: RefId) -> Option<(BodyId, View<'_>)> {
        if let Some((r, f)) = self.callee
            && r == reference
        {
            return Some((BodyId([0xc0; 32]), f.view()));
        }
        let k = self.routines.iter().position(|(r, _)| *r == reference)?;
        Some((BodyId([k as u8 + 1; 32]), self.routines[k].1.view()))
    }
}

fn run(view: View<'_>, args: &[Val], bodies: &dyn Bodies) -> Outcome<TestHeap> {
    run_calls_in(view, BodyId([0; 32]), args, FUEL, bodies, TestHeap).unwrap_or_else(|e| panic!("{e}:\n{}", print(view)))
}

/// Runs `func` as built and as split on each input row (one `u128` per parameter, masked to
/// its width), with `callee` (the function's reference `RefId`) followed in both: they agree.
fn agree(what: &str, func: &F, callee: Option<(RefId, &F)>, inputs: &[std::vec::Vec<u128>]) {
    let (wide, rows) = split(func);
    let callee_split = callee.map(|(r, f)| (r, split(f).0));
    let routines: std::vec::Vec<(RefId, F)> = WideRoutine::ALL.iter().map(|&r| (rows.0[r as usize], routine_body(r))).collect();
    let as_built = Callees { routines: &[], callee };
    let as_split = Callees { routines: &routines, callee: callee_split.as_ref().map(|(r, f)| (*r, f)) };
    let view = func.view();
    let own = view.sig(crate::func::SigId(view.head.sig));
    let params: std::vec::Vec<Ty> = own.params.iter().map(|p| Ty(p.ty)).collect();
    let rets: std::vec::Vec<Ty> = own.rets.iter().map(|p| Ty(p.ty)).collect();
    for row in inputs {
        let mut args = std::vec::Vec::new();
        let mut halves = std::vec::Vec::new();
        for (&ty, &x) in params.iter().zip(row) {
            let x = match ty.bits(64) {
                128 => x,
                bits => x & ((1u128 << bits) - 1),
            };
            args.push(Val::Int(x));
            match ty == Ty::I128 {
                true => halves.extend([Val::Int(x as u64 as u128), Val::Int(x >> 64)]),
                false => halves.push(Val::Int(x)),
            }
        }
        let want = run(view, &args, &as_built);
        let got = run(wide.view(), &halves, &as_split);
        match (&want, &got) {
            (Outcome::Returned(want), Outcome::Returned(got)) => {
                let mut joined = std::vec::Vec::new();
                let mut at = 0;
                for &ty in &rets {
                    match (ty == Ty::I128, got.get(at), got.get(at + 1)) {
                        (true, Some(Val::Int(lo)), Some(Val::Int(hi))) => {
                            joined.push(Val::Int(lo | (hi << 64)));
                            at += 2;
                        }
                        (true, ..) => panic!("{what} {row:x?}: halves {got:?}"),
                        (false, Some(&it), _) => {
                            joined.push(it);
                            at += 1;
                        }
                        (false, None, _) => panic!("{what} {row:x?}: {got:?}"),
                    }
                }
                assert_eq!(&want[..], &joined[..], "{what} {row:x?}");
            }
            (Outcome::Trapped(a), Outcome::Trapped(b)) => assert_eq!(a, b, "{what} {row:x?}"),
            _ => panic!("{what} {row:x?}: as built {want:?}, split {got:?}\n{}", print(wide.view())),
        }
    }
}

fn rows2(pairs: &[[u128; 2]]) -> std::vec::Vec<std::vec::Vec<u128>> {
    pairs.iter().map(|p| p.to_vec()).collect()
}

/// Every split two-operand operation, its division by the routines (and LIR's traps before
/// them: a zero divisor, `MIN / -1`).
///
/// Expected line: `test legalize::wide_tests::binary_ops_agree ... ok`.
#[test]
fn binary_ops_agree() {
    let inputs = rows2(&pairs(64));
    for op in [
        Op::Add,
        Op::Sub,
        Op::Mul,
        Op::And,
        Op::Or,
        Op::Xor,
        Op::Shl,
        Op::Lshr,
        Op::Ashr,
        Op::Rotl,
        Op::Rotr,
        Op::Umin,
        Op::Umax,
        Op::Smin,
        Op::Smax,
        Op::Udiv,
        Op::Sdiv,
        Op::Urem,
        Op::Srem,
    ] {
        let f = build(&[Ty::I128, Ty::I128], &[Ty::I128], |b, p| vec![b.binary(op, Flags::NONE, p[0], p[1])]);
        agree(op.name(), &f, None, &inputs);
    }
}

/// Expected line: `test legalize::wide_tests::unary_ops_agree ... ok`.
#[test]
fn unary_ops_agree() {
    let inputs: std::vec::Vec<std::vec::Vec<u128>> = pairs(32).iter().map(|p| vec![p[0]]).collect();
    for op in [Op::Neg, Op::Not, Op::Clz, Op::Ctz, Op::Popcnt, Op::Bswap, Op::Bitrev, Op::Freeze] {
        let f = build(&[Ty::I128], &[Ty::I128], |b, p| vec![b.unary(op, Flags::NONE, p[0])]);
        agree(op.name(), &f, None, &inputs);
    }
}

/// Every integer condition, and `select` on one.
///
/// Expected line: `test legalize::wide_tests::compares_and_select_agree ... ok`.
#[test]
fn compares_and_select_agree() {
    let inputs = rows2(&pairs(64));
    for cond in IntCond::ALL {
        let f = build(&[Ty::I128, Ty::I128], &[Ty::I1, Ty::I128], |b, p| {
            let c = b.icmp(cond, p[0], p[1]);
            vec![c, b.select(Flags::NONE, c, p[1], p[0])]
        });
        agree(&format!("icmp {cond:?}"), &f, None, &inputs);
    }
}

/// `zext`/`sext` into `i128`, `trunc` out of it, constants of every shape.
///
/// Expected line: `test legalize::wide_tests::conversions_and_constants_agree ... ok`.
#[test]
fn conversions_and_constants_agree() {
    let f = build(
        &[Ty::I64, Ty::I32, Ty::I1, Ty::I128],
        &[Ty::I128, Ty::I128, Ty::I128, Ty::I128, Ty::I64, Ty::I8, Ty::I128, Ty::I128, Ty::I128],
        |b, p| {
            vec![
                b.convert(Op::Zext, Flags::NONE, Ty::I128, p[0]),
                b.convert(Op::Sext, Flags::NONE, Ty::I128, p[0]),
                b.convert(Op::Sext, Flags::NONE, Ty::I128, p[1]),
                b.convert(Op::Sext, Flags::NONE, Ty::I128, p[2]),
                b.convert(Op::Trunc, Flags::NONE, Ty::I64, p[3]),
                b.convert(Op::Trunc, Flags::NONE, Ty::I8, p[3]),
                b.iconst(Ty::I128, i128::MIN as u128),
                b.iconst(Ty::I128, u128::MAX),
                b.iconst(Ty::I128, 1 << 64),
            ]
        },
    );
    let inputs: std::vec::Vec<std::vec::Vec<u128>> =
        pairs(16).iter().map(|p| vec![p[0], p[0] >> 7, p[1] & 1, p[1]]).collect();
    agree("conversions", &f, None, &inputs);
}

/// Stores and loads through a slot: the low half at the offset, the high at offset + 8.
///
/// Expected line: `test legalize::wide_tests::memory_agrees ... ok`.
#[test]
fn memory_agrees() {
    let f = build(&[Ty::I128, Ty::I128], &[Ty::I128, Ty::I64, Ty::I64, Ty::I128], |b, p| {
        let slot = b.slot(48, 4, SlotKind::Temp);
        let at = b.slot_addr(slot);
        let attrs = MemAttrs::aligned(3);
        b.store(Flags::NONE, p[0], at, 0, attrs);
        b.store(Flags::NONE, p[1], at, 24, attrs);
        let back = b.iconst(Ty::I128, (-8i128) as u128);
        let moved = b.ptr_add(Flags::NONE, at, back);
        vec![
            b.load(Ty::I128, Flags::NONE, at, 0, attrs),
            b.load(Ty::I64, Flags::NONE, at, 8, attrs),
            b.load(Ty::I64, Flags::NONE, moved, 32, attrs),
            b.load(Ty::I128, Flags::NONE, at, 24, attrs),
        ]
    });
    agree("memory", &f, None, &rows2(&pairs(8)));
}

/// An `i128` through a loop's block parameter, a call's arguments and returns (one `i128`,
/// and one among several, projected).
///
/// Expected line: `test legalize::wide_tests::blocks_and_calls_agree ... ok`.
#[test]
fn blocks_and_calls_agree() {
    // g(a: i128, k: i64) -> (i64, i128): (k, a * k + 1)
    let g = build(&[Ty::I128, Ty::I64], &[Ty::I64, Ty::I128], |b, p| {
        let k = b.convert(Op::Zext, Flags::NONE, Ty::I128, p[1]);
        let m = b.binary(Op::Mul, Flags::NONE, p[0], k);
        let one = b.iconst(Ty::I128, 1);
        vec![p[1], b.binary(Op::Add, Flags::NONE, m, one)]
    });
    let mut b = B::new_in(64, heap().alloc());
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I128), Param::of(Ty::I64)], &[Param::of(Ty::I128)]);
    let g_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I128), Param::of(Ty::I64)], &[Param::of(Ty::I64), Param::of(Ty::I128)]);
    b.set_signature(sig);
    let g_ref = b.reference(RefKind::Func, 7);
    let (entry, head, body, done) = (
        b.create_block(BlockKind::Normal),
        b.create_block(BlockKind::Normal),
        b.create_block(BlockKind::Normal),
        b.create_block(BlockKind::Normal),
    );
    b.begin(entry);
    let (a, n) = (b.param(Ty::I128), b.param(Ty::I64));
    b.jump((head, &[a, n]));
    b.begin(head);
    let (acc, left) = (b.param(Ty::I128), b.param(Ty::I64));
    let zero = b.iconst(Ty::I64, 0);
    let end = b.icmp(IntCond::Eq, left, zero);
    b.br(Flags::NONE, end, (done, &[acc]), (body, &[]));
    b.begin(body);
    let pair = b.call(Flags::NONE, g_ref, g_sig, &[acc, left]);
    let (k, next_acc) = (b.project(pair, 0), b.project(pair, 1));
    let one = b.iconst(Ty::I64, 1);
    let next_left = b.binary(Op::Sub, Flags::NONE, k, one);
    b.jump((head, &[next_acc, next_left]));
    b.begin(done);
    let result = b.param(Ty::I128);
    b.ret(&[result]);
    let f = b.finish_checked().expect("the loop is valid LIR");
    let inputs: std::vec::Vec<std::vec::Vec<u128>> = EDGES.iter().flat_map(|&a| (0..4).map(move |n| vec![a, n])).collect();
    agree("loop of calls", &f, Some((g_ref, &g)), &inputs);
}

/// `switch` on an `i128`, cases differing only in one half.
///
/// Expected line: `test legalize::wide_tests::switch_agrees ... ok`.
#[test]
fn switch_agrees() {
    let mut b = B::new_in(64, heap().alloc());
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I128)], &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    let out = b.create_block(BlockKind::Normal);
    let arms: std::vec::Vec<_> = (0..5).map(|_| b.create_block(BlockKind::Normal)).collect();
    b.begin(entry);
    let x = b.param(Ty::I128);
    let values = [0u128, 1, 1 << 64, u128::MAX, i128::MIN as u128];
    let cases: std::vec::Vec<(u128, (crate::Block, &[Value]))> = values.iter().zip(&arms).map(|(&v, &arm)| (v, (arm, &[][..]))).collect();
    let ninety_nine = b.iconst(Ty::I64, 99);
    b.switch(x, (out, &[ninety_nine]), &cases);
    for (k, &arm) in arms.iter().enumerate() {
        b.begin(arm);
        let it = b.iconst(Ty::I64, k as u128);
        b.jump((out, &[it]));
    }
    b.begin(out);
    let r = b.param(Ty::I64);
    b.ret(&[r]);
    let f = b.finish_checked().expect("the switch is valid LIR");
    let inputs: std::vec::Vec<std::vec::Vec<u128>> = EDGES.iter().map(|&e| vec![e]).collect();
    agree("switch", &f, None, &inputs);
}

/// What is not split is refused by name; the narrow legalize leaves `i128` alone.
///
/// Expected line: `test legalize::wide_tests::refusals_name_the_form ... ok`.
#[test]
fn refusals_name_the_form() {
    let refused = |f: &F, routines: &dyn WideRoutines| -> &'static str {
        let mut copy = f.view().to_func_in(heap().alloc());
        match legalize_wide(&mut copy, routines, heap().alloc()) {
            Err(LegalizeError::Refused { what, .. }) => what,
            other => panic!("not refused: {other:?}"),
        }
    };
    let overflow = build(&[Ty::I128, Ty::I128], &[Ty::I128], |b, p| {
        let pair = b.overflow(Op::UaddOverflow, p[0], p[1]);
        vec![b.project(pair, 0)]
    });
    assert!(refused(&overflow, &Unbound).contains("overflow"));
    let divide = build(&[Ty::I128, Ty::I128], &[Ty::I128], |b, p| vec![b.binary(Op::Udiv, Flags::NONE, p[0], p[1])]);
    assert!(refused(&divide, &Unbound).contains("__udivti3"));
    let late = build(&[Ty::I64, Ty::I64, Ty::I64, Ty::I64, Ty::I64, Ty::I128], &[Ty::I64], |_, p| vec![p[0]]);
    assert!(refused(&late, &Unbound).contains("six integer registers"));
    let float = build(&[Ty::I128], &[Ty::F64], |b, p| vec![b.convert(Op::UitoFp, Flags::NONE, Ty::F64, p[0])]);
    assert!(refused(&float, &Unbound).contains("float"));

    let mut narrow = divide.view().to_func_in(heap().alloc());
    let before = narrow.view().to_func_in(heap().alloc());
    struct NoQuad;
    impl super::QuadRoutines for NoQuad {
        fn routine(&self, _: super::SoftFloat) -> Option<RefId> {
            None
        }
    }
    assert_eq!(legalize(&mut narrow, &NoQuad, heap().alloc()), Ok(super::Legalized::default()));
    assert_eq!(narrow.view(), before.view());
}
