//! The trivial inliner against the evaluator (C1): on random callers and callees (scalar
//! integers, branches, small loops), the inlined function passes `verify` and runs to what the
//! caller does when the evaluator follows its calls; a planted bug (the first spliced call's
//! arguments swapped) is caught. Units pin the bound: an `#[inline(always)]` callee with a loop
//! is spliced, a 17-instruction one is not (and a 16-instruction one is), a cycle ends, and
//! `read` is exactly the spliced bodies, sorted.

use blaze_own::{DropWith, LinearGuard, testing::TestHeap};

use blaze_sim::{Broke, Config, Tape, control};

use crate::{
    Flags, IntCond, Op, Ty, Value,
    builder::{BuildError, Builder, Full, Param, Variadic},
    eval::{Bodies, BodyId, Outcome, Val, run_calls_in, run_in},
    func::{BlockKind, Conv, FnAttrs, Func, Inline, RefId, RefKind, SigId, View},
    inline::{Bound, TRIVIAL, inline_swapping_first_args, inline_trivial},
    print, verify,
    tests::{must_ok, must_ok_msg, must_some_msg},
};

/// What the oracle says when the inlined function runs to another outcome.
const DIFFERS: &str = "differs after inlining";

/// Fuel for one run: the random programs' loops run at most three times, nested at most four
/// calls deep.
const FUEL: u64 = 1 << 20;

/// Bodies by id, and which body each body's call reference names.
struct Bank {
    bodies: Vec<(BodyId, Func<TestHeap>)>,
    links: Vec<(BodyId, RefId, BodyId)>,
}

impl Bodies for Bank {
    fn callee(&self, from: BodyId, reference: RefId) -> Option<(BodyId, View<'_>)> {
        let &(_, _, to) = self.links.iter().find(|link| link.0 == from && link.1 == reference)?;
        let (_, func) = self.bodies.iter().find(|body| body.0 == to)?;
        Some((to, func.view()))
    }
}

fn id(n: u8) -> BodyId {
    BodyId([n; 32])
}

/// `(i64, i64) -> i64`, every function's signature here.
fn two_to_one(b: &mut Builder<TestHeap, Full>) -> SigId {
    b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64), Param::of(Ty::I64)], &[Param::of(Ty::I64)])
}

/// A function `(x, y) -> body(x, y)`, `#[inline(always)]` if `always`.
fn build(
    always: bool,
    body: impl FnOnce(&mut Builder<TestHeap, Full>, SigId, Value, Value) -> Value,
) -> Result<Func<TestHeap>, BuildError> {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = two_to_one(&mut b);
    b.set_signature(sig);
    if always {
        b.set_attrs(FnAttrs::default().with_inline(Inline::Always));
    }
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let (x, y) = (b.param(Ty::I64), b.param(Ty::I64));
    let result = body(&mut b, sig, x, y);
    b.ret(&[result]);
    b.finish_checked()
}

/// `acc = start; for _ in 0..trips { acc = op(acc, step) }`, as a loop of two blocks.
fn counted_loop(b: &mut Builder<TestHeap, Full>, op: Op, start: Value, step: Value, trips: u128) -> Value {
    let (head, exit) = (b.create_block(BlockKind::Normal), b.create_block(BlockKind::Normal));
    let zero = b.iconst(Ty::I64, 0);
    b.jump((head, &[zero, start]));
    b.begin(head);
    let (i, acc) = (b.param(Ty::I64), b.param(Ty::I64));
    let next = b.binary(op, Flags::NONE, acc, step);
    let one = b.iconst(Ty::I64, 1);
    let i_next = b.binary(Op::Add, Flags::NONE, i, one);
    let limit = b.iconst(Ty::I64, trips);
    let more = b.icmp(IntCond::Ult, i_next, limit);
    b.br(Flags::NONE, more, (head, &[i_next, next]), (exit, &[next]));
    b.begin(exit);
    b.param(Ty::I64)
}

fn calls_left(view: View<'_>) -> usize {
    (0..view.len()).filter(|&at| view.op(at) == Op::Call).count()
}

fn returned(outcome: Outcome<TestHeap>) -> Vec<Val, TestHeap> {
    match outcome {
        Outcome::Returned(values) => values,
        other @ (Outcome::Trapped(_) | Outcome::Undefined { .. } | Outcome::OutOfFuel) => {
            panic!("expected a return, got {other:?}")
        }
    }
}

// The random programs.

const OPS: [Op; 4] = [Op::Add, Op::Sub, Op::Mul, Op::Xor];

struct Gen<'t> {
    t: &'t Tape,
    b: Builder<TestHeap, Full>,
    sig: SigId,
    /// The values usable here: each dominates the current point.
    ints: Vec<Value>,
    /// This function's index and how many there are: it calls only higher ones, so every run
    /// ends.
    me: usize,
    count: usize,
    /// Each call reference made, with the function it names.
    calls: Vec<(RefId, usize)>,
}

impl Gen<'_> {
    fn pick(&self) -> Value {
        self.ints[self.t.index(self.ints.len(), "operand")]
    }

    fn statement(&mut self) {
        match self.t.below(5, "statement") {
            0 => {
                let (x, y) = (self.pick(), self.pick());
                let op = OPS[self.t.index(OPS.len(), "op")];
                let made = self.b.binary(op, Flags::NONE, x, y);
                self.ints.push(made);
            }
            2 if self.me + 1 < self.count => {
                let to = self.me + 1 + self.t.index(self.count - self.me - 1, "callee");
                let reference = self.b.reference(RefKind::Func, must_ok_msg(u32::try_from(to), "small bank"));
                self.calls.push((reference, to));
                let (x, y) = (self.pick(), self.pick());
                let made = self.b.call(Flags::NONE, reference, self.sig, &[x, y]);
                self.ints.push(made);
            }
            3 => {
                // A diamond: each arm one operation of values from before it; the join's
                // parameter is what comes out.
                let (x, y) = (self.pick(), self.pick());
                let cond = self.b.icmp(IntCond::Slt, x, y);
                let then = self.b.create_block(BlockKind::Normal);
                let other = self.b.create_block(BlockKind::Normal);
                let join = self.b.create_block(BlockKind::Normal);
                self.b.br(Flags::NONE, cond, (then, &[]), (other, &[]));
                self.b.begin(then);
                let (p, q) = (self.pick(), self.pick());
                let left = self.b.binary(Op::Add, Flags::NONE, p, q);
                self.b.jump((join, &[left]));
                self.b.begin(other);
                let (p, q) = (self.pick(), self.pick());
                let right = self.b.binary(Op::Sub, Flags::NONE, p, q);
                self.b.jump((join, &[right]));
                self.b.begin(join);
                let joined = self.b.param(Ty::I64);
                self.ints.push(joined);
            }
            4 => {
                let (start, step) = (self.pick(), self.pick());
                let op = OPS[self.t.index(OPS.len(), "loop op")];
                let trips = 1 + u128::from(self.t.below(3, "trips"));
                let made = counted_loop(&mut self.b, op, start, step, trips);
                self.ints.push(made);
            }
            _ => {
                let made = self.b.iconst(Ty::I64, u128::from(self.t.below(16, "constant")));
                self.ints.push(made);
            }
        }
    }
}

/// Function `me` of `count`, and its calls.
fn random_func(t: &Tape, me: usize, count: usize) -> Result<(Func<TestHeap>, Vec<(RefId, usize)>), BuildError> {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = two_to_one(&mut b);
    b.set_signature(sig);
    if t.one_in(3, "always") {
        b.set_attrs(FnAttrs::default().with_inline(Inline::Always));
    }
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let ints = vec![b.param(Ty::I64), b.param(Ty::I64)];
    let mut g = Gen { t, b, sig, ints, me, count, calls: Vec::new() };
    for _ in 0..t.below(7, "statements") {
        g.statement();
    }
    let result = g.pick();
    g.b.ret(&[result]);
    let func = g.b.finish_checked()?;
    Ok((func, g.calls))
}

/// Two to four functions; function 0 (id 1) is the root.
fn random_bank(t: &Tape) -> Result<Bank, BuildError> {
    let count = 2 + t.index(3, "functions");
    let mut bank = Bank { bodies: Vec::new(), links: Vec::new() };
    for me in 0..count {
        let (func, calls) = random_func(t, me, count)?;
        let caller = id(must_ok_msg(u8::try_from(me + 1), "small bank"));
        for (reference, to) in calls {
            bank.links.push((caller, reference, id(must_ok_msg(u8::try_from(to + 1), "small bank"))));
        }
        bank.bodies.push((caller, func));
    }
    Ok(bank)
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Plant {
    None,
    /// The first spliced call's first two arguments swapped.
    SwapArgs,
}

/// The oracle: the output is LIR, `read` is sorted and unique, and the output runs (by
/// `run_in` when no call is left, else following the root's remaining calls) to what the
/// caller runs to with its calls followed.
fn inline_agrees(t: &Tape, plant: Plant) -> Result<(), Broke> {
    let bank = random_bank(t).map_err(|e| Broke::Harness(format!("the generator: {e}")))?;
    let (root_id, root) = (bank.bodies[0].0, bank.bodies[0].1.view());
    let args = [Val::Int(u128::from(t.below(1 << 20, "x"))), Val::Int(u128::from(t.below(1 << 20, "y")))];
    let before = run_calls_in(root, root_id, &args, FUEL, &bank, TestHeap)
        .map_err(|e| Broke::Harness(format!("the caller does not run: {e:?}\n{}", print(root))))?;
    if !matches!(before, Outcome::Returned(_) | Outcome::Trapped(_)) {
        return Err(Broke::Harness(format!("the caller ends as {before:?}\n{}", print(root))));
    }
    let made = match plant {
        Plant::None => inline_trivial(root, root_id, &bank, TRIVIAL, TestHeap),
        Plant::SwapArgs => inline_swapping_first_args(root, root_id, &bank, TRIVIAL, TestHeap),
    };
    let inlined = made.map_err(|e| Broke::Oracle(format!("the inliner failed: {e}\n{}", print(root))))?;
    let read = inlined.read();
    let out = inlined.func().view();
    verify(out).map_err(|e| Broke::Oracle(format!("the output is not LIR: {e}\n{}", print(out))))?;
    if read.windows(2).any(|pair| pair[0] >= pair[1]) {
        return Err(Broke::Oracle(format!("`read` is not sorted and unique: {read:?}")));
    }
    let after = match calls_left(out) {
        0 => run_in(out, &args, FUEL, TestHeap),
        _ => run_calls_in(out, root_id, &args, FUEL, &bank, TestHeap),
    }
    .map_err(|e| Broke::Oracle(format!("{DIFFERS}: the output does not run: {e:?}\n{}", print(out))))?;
    if after != before {
        return Err(Broke::Oracle(format!(
            "{DIFFERS}: {before:?} became {after:?}\nbefore:\n{}\nafter:\n{}",
            print(root),
            print(out)
        )));
    }
    Ok(())
}

/// Random callers and callees agree with the evaluator before and after inlining, and the
/// control catches the planted argument swap. Expected on stderr: "plant SwapArgs: caught at
/// case k of 512".
#[test]
fn inlining_keeps_what_the_caller_computes() {
    control(Config::cases(512), Plant::None, Plant::SwapArgs, DIFFERS, inline_agrees);
}

/// An `#[inline(always)]` callee with a loop is spliced: the bound's size and acyclicity yield
/// to the attribute (backend-next.md, C2). `g(x, y)` adds `y` to `x` three times, so
/// `f(5, 7) = g(5, 7) = 26`. Expected: passes, `read == [g]`, no call left.
#[test]
fn an_always_callee_with_a_loop_is_spliced() {
    let g = must_ok_msg(build(true, |b, _, x, y| counted_loop(b, Op::Add, x, y, 3)), "g builds");
    let f = must_ok_msg(build(false, |b, sig, x, y| {
        let reference = b.reference(RefKind::Func, 0);
        b.call(Flags::NONE, reference, sig, &[x, y])
    }), "f builds");
    let bank = Bank { bodies: vec![(id(1), f), (id(2), g)], links: vec![(id(1), RefId(0), id(2))] };
    let root = bank.bodies[0].1.view();
    let inlined = must_ok_msg(inline_trivial(root, id(1), &bank, TRIVIAL, TestHeap), "f inlines");
    assert_eq!(inlined.read()[..], [id(2)]);
    let out = inlined.func().view();
    assert_eq!(calls_left(out), 0, "no call is left:\n{}", print(out));
    let ran = must_ok_msg(run_in(out, &[Val::Int(5), Val::Int(7)], FUEL, TestHeap), "the output runs");
    assert_eq!(returned(ran)[..], [Val::Int(26)]);
}

/// `x + y + y + ..` with `adds` additions: `2 + adds + 1` instructions (two parameters, the
/// additions, the return).
fn chain(adds: usize) -> Func<TestHeap> {
    must_ok_msg(build(false, |b, _, x, y| {
        let mut acc = x;
        for _ in 0..adds {
            acc = b.binary(Op::Add, Flags::NONE, acc, y);
        }
        acc
    }), "the chain builds")
}

fn calling_place_zero() -> Func<TestHeap> {
    must_ok_msg(build(false, |b, sig, x, y| {
        let reference = b.reference(RefKind::Func, 0);
        b.call(Flags::NONE, reference, sig, &[x, y])
    }), "the caller builds")
}

/// `TRIVIAL.insts` is 16: a loop-free callee of 17 instructions is not spliced, one of 16 is.
/// Expected: passes; the first `read` empty with its call left, the second `read == [g]`.
#[test]
fn a_seventeen_instruction_callee_is_not_spliced() {
    let big = chain(14);
    assert_eq!(big.view().len(), 17, "the callee has 17 instructions");
    let bank = Bank { bodies: vec![(id(1), calling_place_zero()), (id(2), big)], links: vec![(id(1), RefId(0), id(2))] };
    let inlined = must_ok_msg(inline_trivial(bank.bodies[0].1.view(), id(1), &bank, TRIVIAL, TestHeap), "f inlines");
    assert!(inlined.read().is_empty(), "nothing spliced: {:?}", inlined.read());
    assert_eq!(calls_left(inlined.func().view()), 1);

    let small = chain(13);
    assert_eq!(small.view().len(), 16, "the callee has 16 instructions");
    let bank = Bank { bodies: vec![(id(1), calling_place_zero()), (id(2), small)], links: vec![(id(1), RefId(0), id(2))] };
    let inlined = must_ok_msg(inline_trivial(bank.bodies[0].1.view(), id(1), &bank, TRIVIAL, TestHeap), "f inlines");
    assert_eq!(inlined.read()[..], [id(2)]);
    assert_eq!(calls_left(inlined.func().view()), 0);
}

/// `f -> g -> f`, both `#[inline(always)]`: the inliner ends. `f` is on the inlining stack, so
/// `g`'s call to it stays, which `f`'s references cannot name, so `g` is not spliced either.
/// Expected: passes, `read` empty, `f`'s one call left, the output verified.
#[test]
fn a_cycle_ends() {
    let f = must_ok_msg(build(true, |b, sig, x, y| {
        let reference = b.reference(RefKind::Func, 0);
        b.call(Flags::NONE, reference, sig, &[x, y])
    }), "f builds");
    let g = must_ok_msg(build(true, |b, sig, x, y| {
        let reference = b.reference(RefKind::Func, 0);
        b.call(Flags::NONE, reference, sig, &[y, x])
    }), "g builds");
    let bank = Bank {
        bodies: vec![(id(1), f), (id(2), g)],
        links: vec![(id(1), RefId(0), id(2)), (id(2), RefId(0), id(1))],
    };
    let inlined = must_ok_msg(inline_trivial(bank.bodies[0].1.view(), id(1), &bank, TRIVIAL, TestHeap), "f inlines");
    assert!(inlined.read().is_empty(), "nothing spliced: {:?}", inlined.read());
    let out = inlined.func().view();
    must_ok_msg(verify(out), "the output is LIR");
    assert_eq!(calls_left(out), 1);
}

/// `read` is exactly the spliced bodies, sorted by id and unique: `f` calls `g` twice and `h`
/// once, `g` calls `k`, `h` has 17 instructions. `g` (id 9) and `k` (id 3) are spliced, `g`
/// twice; `h` (id 5) is not. Expected: passes, `read == [k, g]`, `h`'s one call left, and the
/// output computes what `f` does.
#[test]
fn read_is_exactly_the_spliced_bodies() {
    let f = must_ok_msg(build(false, |b, sig, x, y| {
        let (g, h) = (b.reference(RefKind::Func, 0), b.reference(RefKind::Func, 1));
        let first = b.call(Flags::NONE, g, sig, &[x, y]);
        let second = b.call(Flags::NONE, g, sig, &[first, x]);
        b.call(Flags::NONE, h, sig, &[second, y])
    }), "f builds");
    let g = must_ok_msg(build(false, |b, sig, x, y| {
        let k = b.reference(RefKind::Func, 0);
        let made = b.call(Flags::NONE, k, sig, &[x, y]);
        b.binary(Op::Mul, Flags::NONE, made, y)
    }), "g builds");
    let k = must_ok_msg(build(false, |b, _, x, y| b.binary(Op::Sub, Flags::NONE, x, y)), "k builds");
    let bank = Bank {
        bodies: vec![(id(1), f), (id(9), g), (id(3), k), (id(5), chain(14))],
        links: vec![(id(1), RefId(0), id(9)), (id(1), RefId(1), id(5)), (id(9), RefId(0), id(3))],
    };
    let root = bank.bodies[0].1.view();
    let inlined = must_ok_msg(inline_trivial(root, id(1), &bank, TRIVIAL, TestHeap), "f inlines");
    assert_eq!(inlined.read()[..], [id(3), id(9)]);
    let out = inlined.func().view();
    assert_eq!(calls_left(out), 1, "only the call of h is left:\n{}", print(out));
    let args = [Val::Int(11), Val::Int(4)];
    let before = must_ok_msg(run_calls_in(root, id(1), &args, FUEL, &bank, TestHeap), "f runs");
    let after = must_ok_msg(run_calls_in(out, id(1), &args, FUEL, &bank, TestHeap), "the output runs");
    assert_eq!(after, before);
}

/// The bound is a plain value: a zero growth splices nothing. Expected: passes, `read` empty.
#[test]
fn no_growth_splices_nothing() {
    let bank = Bank { bodies: vec![(id(1), calling_place_zero()), (id(2), chain(1))], links: vec![(id(1), RefId(0), id(2))] };
    let bound = Bound { growth: 0, ..TRIVIAL };
    let inlined = must_ok_msg(inline_trivial(bank.bodies[0].1.view(), id(1), &bank, bound, TestHeap), "f inlines");
    assert!(inlined.read().is_empty());
    assert_eq!(calls_left(inlined.func().view()), 1);
}

#[test]
fn fn_summary_and_guided_pgo_priority_and_external_refs() {
    use crate::inline::{GuidedInlined, InlinePolicy, NoWeights, SiteWeights, WithImported, inline_guided};
    use crate::summary::FnSummary;

    // 1. FnSummary deterministic hash & loop detection.
    let pure = chain(4);
    let s1 = FnSummary::compute(pure.view(), &TestHeap);
    let s2 = FnSummary::compute(pure.view(), &TestHeap);
    assert_eq!(s1, s2);
    assert!(!s1.has_loops);
    assert!(s1.is_closed);
    assert!(s1.has_return);

    let looped = must_ok_msg(build(false, |b, _, x, y| counted_loop(b, Op::Add, x, y, 3)), "looped builds");
    let sl = FnSummary::compute(looped.view(), &TestHeap);
    assert!(sl.has_loops);
    assert_ne!(s1.summary_hash, sl.summary_hash);

    // 2. PGO hot-site priority under tight growth budget: caller calls g (site A) then h (site B).
    // Both g and h have 12 insts (chain(9)), growth budget = 14 fits only ONE; PGO marks site B hot.
    let g = chain(9);
    let h = chain(9);
    let caller = must_ok_msg(build(false, |b, sig, x, y| {
        let rg = b.reference(RefKind::Func, 0);
        let rh = b.reference(RefKind::Func, 1);
        let a = b.call(Flags::NONE, rg, sig, &[x, y]);
        b.call(Flags::NONE, rh, sig, &[a, y])
    }), "caller builds");
    // Find the two call instruction indices in `caller`.
    let call_sites: Vec<u32> = (0..caller.view().len())
        .filter(|&i| caller.view().op(i) == Op::Call)
        .map(|i| must_ok_msg(u32::try_from(i), "call index"))
        .collect();
    assert_eq!(call_sites.len(), 2);

    struct HotSecond(u32);
    impl SiteWeights for HotSecond {
        fn weight(&self, _caller: BodyId, site_inst: u32) -> u64 {
            if site_inst == self.0 { 1000 } else { 1 }
        }
    }

    let bank = Bank {
        bodies: vec![(id(1), caller), (id(2), g), (id(3), h)],
        links: vec![(id(1), RefId(0), id(2)), (id(1), RefId(1), id(3))],
    };
    let root = bank.bodies[0].1.view();
    let policy = InlinePolicy { max_growth: 14, ..InlinePolicy::default() };
    let GuidedInlined { func, read, .. } =
        must_ok_msg(inline_guided(root, id(1), &bank, &HotSecond(call_sites[1]), policy, TestHeap), "guided inlines");
    // Hot second call (`id(3)`) was prioritized over cold first call (`id(2)`).
    assert_eq!(read[..], [id(3)], "expected hot callee id(3) to win tight budget, got {read:?}");
    let args = [Val::Int(5), Val::Int(3)];
    let before = must_ok_msg(run_calls_in(root, id(1), &args, FUEL, &bank, TestHeap), "before runs");
    let after = must_ok_msg(run_calls_in(func.view(), id(1), &args, FUEL, &bank, TestHeap), "after runs");
    assert_eq!(after, before);

    // 3. Lifting CLOSED barrier: mid calls un-inlinable leaf (missing from bank or too large),
    // yet mid itself inlines into main and imports the external Func RefRec cleanly.
    let huge = chain(100);
    let mid = must_ok_msg(build(false, |b, sig, x, y| {
        let rleaf = b.reference(RefKind::Func, 0);
        let v = b.call(Flags::NONE, rleaf, sig, &[x, y]);
        b.binary(Op::Add, Flags::NONE, v, y)
    }), "mid builds");
    let main_fn = calling_place_zero();
    let bank2 = Bank {
        bodies: vec![(id(1), main_fn), (id(2), mid), (id(3), huge)],
        links: vec![(id(1), RefId(0), id(2)), (id(2), RefId(0), id(3))],
    };
    let root2 = bank2.bodies[0].1.view();
    let GuidedInlined { func: out2, read: read2, imported_refs } =
        must_ok_msg(
            inline_guided(root2, id(1), &bank2, &NoWeights, InlinePolicy {
                max_callee_insts: 32,
                allow_external_refs: true,
                ..InlinePolicy::default()
            }, TestHeap),
            "open callee inlines",
        );
    assert_eq!(read2[..], [id(2)], "mid should inline even though it calls un-inlined huge");
    assert!(!imported_refs.is_empty(), "external ref to huge should be imported");
    let adapted = WithImported { root: id(1), imported: &imported_refs, inner: &bank2 };
    let before2 = must_ok_msg(run_calls_in(root2, id(1), &args, FUEL, &bank2, TestHeap), "before2 runs");
    let after2 = must_ok_msg(run_calls_in(out2.view(), id(1), &args, FUEL, &adapted, TestHeap), "after2 runs");
    assert_eq!(after2, before2);
}

#[test]
fn tarjan_distinguishes_empty_graph_from_invalid_partial_traversal() {
    use blaze_own::{Erased, testing::Counting};
    use crate::lto::{checked_sccs, tarjan_sccs};

    let counting = Counting::new(TestHeap);
    let arena = Erased::new(&counting);
    let alloc = arena.handle();
    assert!(checked_sccs(0, &[0], &[], alloc).is_some());
    assert!(checked_sccs(2, &[0, 0, 1], &[2], alloc).is_none());
    must_ok(counting.check());
    {
        let empty = LinearGuard::new(tarjan_sccs(0, &[0], &[], alloc), |s| s.drop_with(alloc));
        assert!(empty.nodes.is_empty());
        assert_eq!(empty.offsets.as_slice(), &[0]);
    }
    must_ok(counting.check());
    {
        // Node 0 completes before node 1 reaches an out-of-range successor.
        let invalid = LinearGuard::new(
            tarjan_sccs(2, &[0, 0, 1], &[2], alloc),
            |s| s.drop_with(alloc),
        );
        assert!(invalid.nodes.is_empty());
        assert!(invalid.offsets.is_empty());
    }
    must_ok(counting.check());
}

#[test]
fn lto_bottom_up_scc_and_jit_tier_up() {
    use blaze_own::Vec as OwnVec;
    use crate::{
        inline::InlinePolicy,
        lto::{ModuleBody, advise_jit_tier_up, lto_optimize_module, tarjan_sccs},
        pgo::{BodyWeight, PgoSiteTable, SiteEntry},
    };

    // 1. Tarjan SCC: 0 -> 1 -> {2 <-> 3}. Callee SCC {2, 3} comes first, then {1}, then {0}.
    let adj_offsets = [0u32, 1, 2, 3, 4];
    let adj = [1u32, 2, 3, 2];
    let alloc = blaze_own::testing::heap().alloc();
    {
        let sccs = LinearGuard::new(
            tarjan_sccs(4, &adj_offsets, &adj, alloc),
            |order| order.drop_with(alloc),
        );
        assert_eq!(sccs.len(), 3);
        assert_eq!(sccs.component(0), &[2, 3]);
        assert_eq!(sccs.component(1), &[1]);
        assert_eq!(sccs.component(2), &[0]);
    }

    // 2. End-to-end 3-function chain `main (id 1) -> mid (id 2) -> leaf (id 3)` with PGO weights:
    // leaf(x, y) = (x + y) * 3; mid(x, y) = leaf(x, y) + 7; main(x, y) = mid(x, y) ^ y.
    let leaf = must_ok_msg(build(false, |b, _sig, x, y| {
        let sum = b.binary(Op::Add, Flags::NONE, x, y);
        let three = b.iconst(Ty::I64, 3);
        b.binary(Op::Mul, Flags::NONE, sum, three)
    }), "leaf");
    let mid = must_ok_msg(build(false, |b, sig, x, y| {
        let r = b.reference(RefKind::Func, 0);
        let v = b.call(Flags::NONE, r, sig, &[x, y]);
        let seven = b.iconst(Ty::I64, 7);
        b.binary(Op::Add, Flags::NONE, v, seven)
    }), "mid");
    let main_fn = must_ok_msg(build(false, |b, sig, x, y| {
        let r = b.reference(RefKind::Func, 0);
        let v = b.call(Flags::NONE, r, sig, &[x, y]);
        b.binary(Op::Xor, Flags::NONE, v, y)
    }), "main");

    // Also include a hot looping function `hot_loop (id 4)` to test JIT tier-up priority.
    let hot_loop = must_ok_msg(build(false, |b, _sig, x, y| counted_loop(b, Op::Add, x, y, 8)), "loop");

    // Baseline evaluation before LTO.
    let ref_bank = Bank {
        bodies: vec![
            (id(1), must_ok(build(false, |b, sig, x, y| {
                let r = b.reference(RefKind::Func, 0);
                let v = b.call(Flags::NONE, r, sig, &[x, y]);
                b.binary(Op::Xor, Flags::NONE, v, y)
            }))),
            (id(2), must_ok(build(false, |b, sig, x, y| {
                let r = b.reference(RefKind::Func, 0);
                let v = b.call(Flags::NONE, r, sig, &[x, y]);
                let seven = b.iconst(Ty::I64, 7);
                b.binary(Op::Add, Flags::NONE, v, seven)
            }))),
            (id(3), must_ok(build(false, |b, _sig, x, y| {
                let sum = b.binary(Op::Add, Flags::NONE, x, y);
                let three = b.iconst(Ty::I64, 3);
                b.binary(Op::Mul, Flags::NONE, sum, three)
            }))),
            (id(4), must_ok(build(false, |b, _sig, x, y| counted_loop(b, Op::Add, x, y, 8)))),
        ],
        links: vec![(id(1), RefId(0), id(2)), (id(2), RefId(0), id(3))],
    };

    let first_call = |v: View<'_>| {
        let at = must_some_msg((0..v.len()).find(|&i| v.op(i) == Op::Call), "caller has a call");
        must_ok_msg(u32::try_from(at), "call index")
    };
    let main_call = first_call(main_fn.view());
    let mid_call = first_call(mid.view());
    let pgo = PgoSiteTable::new_in(
        &[
            SiteEntry { caller: id(1), site_inst: main_call, weight: 500 },
            SiteEntry { caller: id(2), site_inst: mid_call, weight: 500 },
        ],
        &[
            BodyWeight { body: id(1), weight: 500 },
            BodyWeight { body: id(4), weight: 300 },
            BodyWeight { body: id(3), weight: 5 },
        ],
        1,
        TestHeap,
    );

    let mut module = OwnVec::new_in(TestHeap);
    module.push(ModuleBody { id: id(1), func: main_fn });
    module.push(ModuleBody { id: id(2), func: mid });
    module.push(ModuleBody { id: id(3), func: leaf });
    module.push(ModuleBody { id: id(4), func: hot_loop });

    let lto = must_ok_msg(
        lto_optimize_module(module, &ref_bank, &pgo, InlinePolicy::default(), TestHeap),
        "lto succeeds",
    );
    assert_eq!(lto.scc_count, 4);
    assert!(lto.total_inlined_bodies >= 2, "expected leaf->mid and mid->main inlining");

    // Verify optimized `main` has 0 remaining calls and evaluates bit-identically across inputs!
    let opt_main = &lto.bodies[0];
    assert!(verify(opt_main.func.view()).is_ok());
    assert_eq!(calls_left(opt_main.func.view()), 0, "main should have collapsed all calls bottom-up");
    assert!(opt_main.summary_changed);

    for (a, b) in [(0u128, 0u128), (5, 3), (17, 42), (1000, 999), (u128::from(u64::MAX), 7)] {
        let args = [Val::Int(a), Val::Int(b)];
        let expected = must_ok_msg(
            run_calls_in(ref_bank.bodies[0].1.view(), id(1), &args, FUEL, &ref_bank, TestHeap),
            "baseline runs",
        );
        let got = must_ok_msg(run_in(opt_main.func.view(), &args, FUEL, TestHeap), "opt main runs");
        assert_eq!(returned(got), returned(expected), "mismatch for ({a}, {b})");
    }

    // 3. JIT tier-up planner: `hot_loop` (weight 300 * 4x loop boost = 1200) ranks above `main` (500)
    // and `mid` (500 via call-site sum), while `leaf` (weight 5 < threshold 100) is excluded.
    let tier_up = crate::guard_vec(must_ok(advise_jit_tier_up(&lto.bodies, &pgo, 100, alloc)), alloc);
    assert_eq!(tier_up.len(), 3);
    assert_eq!(tier_up[0].body, id(4));
    assert!(tier_up[0].has_loops);
    assert_eq!(tier_up[0].priority, 1200);
    assert_eq!(tier_up[1].priority, 500);
    assert_eq!(tier_up[2].priority, 500);
    assert!(!tier_up.iter().any(|c| c.body == id(3)), "cold leaf must be excluded");

    // 4. Cross-run BPG1 encode/decode round-trip + corruption refusal + exponential decay + static cold-start estimate.
    let mut encoded = pgo.encode(TestHeap);
    let decoded = must_ok_msg(PgoSiteTable::decode(&encoded, TestHeap), "valid BPG1 decodes");
    assert_eq!(decoded.site_entries(), pgo.site_entries());
    assert_eq!(decoded.body_entries(), pgo.body_entries());
    assert_eq!(decoded.tier_of(id(1)), crate::pgo::PgoTier::Hot);
    assert_eq!(decoded.tier_of(id(3)), crate::pgo::PgoTier::Warm);
    assert_eq!(decoded.tier_of(id(99)), crate::pgo::PgoTier::Cold);
    // Single-bit corruption is refused by BLAKE3 digest check.
    encoded[10] ^= 0x01;
    assert_eq!(PgoSiteTable::decode(&encoded, TestHeap).err(), Some(crate::pgo::PgoRecordError::BadDigest));

    // Decayed cross-run merge: 50% of old (500 -> 250) + fresh (100) = 350.
    let fresh = PgoSiteTable::new_in(&[], &[BodyWeight { body: id(1), weight: 100 }], 1, TestHeap);
    let merged = pgo.merge_decayed(&fresh, 1, 2, TestHeap);
    assert_eq!(merged.body_weight(id(1)), 350);

    // Cold-start static estimate assigns higher weight to looping bodies than straight-line bodies.
    let est_mod = [
        ModuleBody { id: id(10), func: must_ok(build(false, |b, _sig, x, y| b.binary(Op::Add, Flags::NONE, x, y))) },
        ModuleBody { id: id(11), func: must_ok(build(false, |b, _sig, x, y| counted_loop(b, Op::Add, x, y, 4))) },
    ];
    let est = PgoSiteTable::estimate_static(&est_mod, TestHeap);
    assert!(est.body_weight(id(11)) > est.body_weight(id(10)));
    assert_eq!(est.tier_of(id(11)), crate::pgo::PgoTier::Hot);
}

#[test]
fn bpg1_v2_indirect_site_round_trip_decay_and_previous_version_magic_rejection() {
    use crate::pgo::{
        BodyWeight, IndirectSiteEntry, IndirectTargetCount, MAX_PGO_INDIRECT_SITES, PGO_MAGIC,
        PGO_VERSION, PgoRecordError, PgoSiteTable, SiteEntry,
    };

    let caller_a = id(10);
    let caller_b = id(11);
    let impl_a = id(20);
    let impl_b = id(21);
    let impl_c = id(22);

    // Build with duplicate (caller_a, site 7) observations to verify deterministic coalescing & top-2 ranking.
    let e_mono = IndirectSiteEntry::monomorphic(caller_a, 7, impl_a, 90, 95);
    let e_extra = IndirectSiteEntry::bimorphic(caller_a, 7, impl_b, 5, impl_a, 5, 10);
    let e_bi = IndirectSiteEntry::bimorphic(caller_b, 12, impl_c, 35, impl_b, 60, 100);

    let table = PgoSiteTable::new_with_indirect_in(
        &[SiteEntry { caller: caller_a, site_inst: 3, weight: 400 }],
        &[BodyWeight { body: caller_a, weight: 500 }],
        &[e_bi, e_mono, e_extra],
        1,
        TestHeap,
    );
    assert_eq!(table.indirect_site_entries().len(), 2);

    let merged_a = must_some_msg(table.indirect_site(caller_a, 7), "caller_a site 7");
    assert_eq!(merged_a.top_targets[0], IndirectTargetCount { target: impl_a, count: 95 });
    assert_eq!(merged_a.top_targets[1], IndirectTargetCount { target: impl_b, count: 5 });
    assert_eq!(merged_a.total_count, 105);
    assert_eq!(merged_a.hit_percent(0), 90);

    let site_b = must_some_msg(table.indirect_site(caller_b, 12), "caller_b site 12");
    assert_eq!(site_b.top_targets[0], IndirectTargetCount { target: impl_b, count: 60 });
    assert_eq!(site_b.top_targets[1], IndirectTargetCount { target: impl_c, count: 35 });
    assert_eq!(site_b.total_count, 100);

    // 1. Round-trip encode/decode preserves sites, bodies, and indirect_sites byte-identically.
    let encoded = table.encode(TestHeap);
    let decoded = must_ok_msg(PgoSiteTable::decode(&encoded, TestHeap), "valid BPG1 v2 decodes");
    assert_eq!(decoded.site_entries(), table.site_entries());
    assert_eq!(decoded.body_entries(), table.body_entries());
    assert_eq!(decoded.indirect_site_entries(), table.indirect_site_entries());
    assert_eq!(decoded.encode(TestHeap).as_slice(), encoded.as_slice());

    // 2. Exponential decay merges indirect-site observations and drops zeroed entries.
    let fresh = PgoSiteTable::new_with_indirect_in(
        &[],
        &[],
        &[IndirectSiteEntry::monomorphic(caller_a, 7, impl_a, 10, 10)],
        1,
        TestHeap,
    );
    let decayed = decoded.merge_decayed(&fresh, 1, 2, TestHeap);
    let after_a = must_some_msg(decayed.indirect_site(caller_a, 7), "decayed caller_a site 7");
    assert_eq!(after_a.top_targets[0].count, 95 / 2 + 10);
    assert_eq!(after_a.top_targets[1].count, 5 / 2);
    assert_eq!(after_a.total_count, 105 / 2 + 10);
    let dropped_all = decayed.merge_decayed(&PgoSiteTable::new_in(&[], &[], 1, TestHeap), 0, 1, TestHeap);
    assert!(dropped_all.indirect_site_entries().is_empty());

    // 3. Strict rejection of truncated, bad magic, old v1 version, limit exceeded, length mismatch, bad digest.
    assert_eq!(PgoSiteTable::decode(&encoded[..10], TestHeap).err(), Some(PgoRecordError::TooShort));
    let mut bad_magic = encoded.clone();
    bad_magic[0] = b'X';
    assert_eq!(PgoSiteTable::decode(&bad_magic, TestHeap).err(), Some(PgoRecordError::BadMagic));

    let mut old_ver = encoded.clone();
    old_ver[4..8].copy_from_slice(&1u32.to_le_bytes());
    assert_eq!(PgoSiteTable::decode(&old_ver, TestHeap).err(), Some(PgoRecordError::BadVersion(1)));

    let mut over_cap = encoded.clone();
    let too_many = must_ok_msg(u32::try_from(MAX_PGO_INDIRECT_SITES), "site cap fits") + 1;
    over_cap[24..28].copy_from_slice(&too_many.to_le_bytes());
    assert_eq!(PgoSiteTable::decode(&over_cap, TestHeap).err(), Some(PgoRecordError::LimitExceeded));

    assert_eq!(
        PgoSiteTable::decode(&encoded[..encoded.len() - 1], TestHeap).err(),
        Some(PgoRecordError::LengthMismatch)
    );

    let mut bad_digest = encoded.clone();
    bad_digest[16] ^= 0x01;
    // Restore header count mismatch by flipping a payload byte inside the body section instead.
    let mut bad_payload = encoded.clone();
    let payload_idx = 28 + 44 + 8;
    bad_payload[payload_idx] ^= 0x80;
    assert_eq!(PgoSiteTable::decode(&bad_payload, TestHeap).err(), Some(PgoRecordError::BadDigest));

    // 4. Valid BLAKE3 digest over a non-canonical IndirectSiteEntry (total_count < count0 + count1)
    //    must be rejected with `MalformedEntry` (Rule 3: never silently repair corrupt records).
    let alloc = blaze_own::testing::heap().alloc();
    let mut crafted = crate::guard_vec(blaze_own::cap::Vec::new(), alloc);
    crafted.extend_from_slice(&PGO_MAGIC);
    crafted.extend_from_slice(&PGO_VERSION.to_le_bytes());
    crafted.extend_from_slice(&1u64.to_le_bytes()); // default_weight
    crafted.extend_from_slice(&0u32.to_le_bytes()); // nsites
    crafted.extend_from_slice(&0u32.to_le_bytes()); // nbodies
    crafted.extend_from_slice(&1u32.to_le_bytes()); // nindirect
    crafted.extend_from_slice(&0u32.to_le_bytes()); // nidentities
    crafted.extend_from_slice(&caller_a.0);
    crafted.extend_from_slice(&7u32.to_le_bytes());
    crafted.extend_from_slice(&impl_a.0);
    crafted.extend_from_slice(&80u64.to_le_bytes());
    crafted.extend_from_slice(&impl_b.0);
    crafted.extend_from_slice(&30u64.to_le_bytes());
    crafted.extend_from_slice(&50u64.to_le_bytes()); // INVALID: 50 < 80 + 30!
    let mut hasher = blaze_ids::Hasher::new("blaze v2 lir pgo record 3");
    hasher.update(&crafted);
    crafted.extend_from_slice(&hasher.finish().0);
    assert_eq!(PgoSiteTable::decode(&crafted, TestHeap).err(), Some(PgoRecordError::MalformedEntry));
}

#[test]
fn guided_inliner_hot_loop_medium_callee_and_tiny_always_growth_exemption() {
    use crate::inline::{GuidedInlined, InlinePolicy, NoWeights, inline_guided};

    // 1. Bug 2A: Hot-loop `#[inline]` (`Inline::Hint`) callee with `256 < insts <= 1024`
    //    must NOT be prematurely rejected by `policy.max_callee_insts` (256): the hot-loop
    //    `Inline::Hint` threshold (`45 * 2 * 4 = 360`) and `max_hot` (`256 * 4 = 1024`) accept it.
    let mut b_hint = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig1 = b_hint.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
    b_hint.set_signature(sig1);
    b_hint.set_attrs(FnAttrs(0).with_inline(Inline::Hint));
    let hb = b_hint.create_block(BlockKind::Normal);
    b_hint.begin(hb);
    let mut acc = b_hint.param(Ty::I64);
    let one = b_hint.iconst(Ty::I64, 1);
    for _ in 0..290 {
        acc = b_hint.binary(Op::Add, Flags::NONE, acc, one);
    }
    b_hint.ret(&[acc]);
    let medium_hint = must_ok_msg(b_hint.finish_checked(), "builds 293-inst hinted callee");
    assert!(medium_hint.view().len() > 256 && medium_hint.view().len() <= 360);

    // Caller calls `medium_hint` inside a loop (`loop_depth == 1`).
    let mut b_loop = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig_loop = b_loop.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::I64), Param::of(Ty::I64)],
        &[Param::of(Ty::I64)],
    );
    let sig_cal = b_loop.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
    b_loop.set_signature(sig_loop);
    let fref = b_loop.reference(RefKind::Func, 0);
    let entry = b_loop.create_block(BlockKind::Normal);
    let header = b_loop.create_block(BlockKind::Normal);
    let body = b_loop.create_block(BlockKind::Normal);
    let exit = b_loop.create_block(BlockKind::Normal);
    b_loop.begin(entry);
    let init = b_loop.param(Ty::I64);
    let count = b_loop.param(Ty::I64);
    let z = b_loop.iconst(Ty::I64, 0);
    b_loop.jump((header, &[z, init]));
    b_loop.begin(header);
    let i = b_loop.param(Ty::I64);
    let sum = b_loop.param(Ty::I64);
    let cond = b_loop.icmp(crate::IntCond::Ult, i, count);
    b_loop.br(Flags::NONE, cond, (body, &[]), (exit, &[sum]));
    b_loop.begin(body);
    let next_sum = b_loop.call(Flags::NONE, fref, sig_cal, &[sum]);
    let c1 = b_loop.iconst(Ty::I64, 1);
    let next_i = b_loop.binary(Op::Add, Flags::NONE, i, c1);
    b_loop.jump((header, &[next_i, next_sum]));
    b_loop.begin(exit);
    let res = b_loop.param(Ty::I64);
    b_loop.ret(&[res]);
    let loop_caller = must_ok_msg(b_loop.finish_checked(), "builds loop caller");

    let bank_hot = Bank {
        bodies: vec![(id(1), loop_caller), (id(2), medium_hint)],
        links: vec![(id(1), RefId(0), id(2))],
    };
    let policy_hot = InlinePolicy {
        cost_threshold: 45,
        max_callee_insts: 256,
        hot_multiplier: 4,
        max_growth: 1024,
        ..InlinePolicy::default()
    };
    let GuidedInlined { func: out_hot, read: read_hot, .. } =
        must_ok_msg(
            inline_guided(bank_hot.bodies[0].1.view(), id(1), &bank_hot, &NoWeights, policy_hot, TestHeap),
            "guided hot-loop inline",
        );
    assert_eq!(read_hot[..], [id(2)], "hot-loop Inline::Hint callee (293 insts) must inline");
    let before_hot = must_ok_msg(run_calls_in(
        bank_hot.bodies[0].1.view(),
        id(1),
        &[Val::Int(10), Val::Int(3)],
        FUEL,
        &bank_hot,
        TestHeap,
    ), "eval before");
    let after_hot = must_ok_msg(run_calls_in(
        out_hot.view(),
        id(1),
        &[Val::Int(10), Val::Int(3)],
        FUEL,
        &bank_hot,
        TestHeap,
    ), "eval after");
    assert_eq!(after_hot, before_hot);

    // 2. Bug 2B: Tiny `#[inline(always)]` leaf (<= 32 insts, like `wrapping_mul`) must STILL
    //    inline even when `policy.max_growth` is already exhausted by an earlier inline.
    let tiny_always = must_ok_msg(
        build(true, |b, _sig, x, y| b.binary(Op::Mul, Flags::NONE, x, y)),
        "builds tiny always leaf",
    );
    assert!(tiny_always.view().len() <= 32);

    // Outer helper (~40 insts) calls `tiny_always` at depth 2; `max_growth` equals outer's size,
    // so `used == max_growth` before `tiny_always` is even enqueued!
    let mut b_outer = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig2 = b_outer.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::I64), Param::of(Ty::I64)],
        &[Param::of(Ty::I64)],
    );
    b_outer.set_signature(sig2);
    let r_tiny = b_outer.reference(RefKind::Func, 0);
    let ob = b_outer.create_block(BlockKind::Normal);
    b_outer.begin(ob);
    let mut x = b_outer.param(Ty::I64);
    let y = b_outer.param(Ty::I64);
    let c1 = b_outer.iconst(Ty::I64, 1);
    for _ in 0..35 {
        x = b_outer.binary(Op::Add, Flags::NONE, x, c1);
    }
    let prod = b_outer.call(Flags::NONE, r_tiny, sig2, &[x, y]);
    b_outer.ret(&[prod]);
    let outer_helper = must_ok_msg(b_outer.finish_checked(), "builds outer helper");
    let outer_len = u32::try_from(outer_helper.view().len()).unwrap_or(0);

    let root_fn = calling_place_zero();
    let bank_cap = Bank {
        bodies: vec![(id(1), root_fn), (id(2), outer_helper), (id(3), tiny_always)],
        links: vec![(id(1), RefId(0), id(2)), (id(2), RefId(0), id(3))],
    };
    let policy_tight = InlinePolicy {
        cost_threshold: 64,
        max_callee_insts: 64,
        max_growth: outer_len,
        ..InlinePolicy::default()
    };
    let GuidedInlined { func: out_cap, read: read_cap, .. } = must_ok_msg(inline_guided(
        bank_cap.bodies[0].1.view(),
        id(1),
        &bank_cap,
        &NoWeights,
        policy_tight,
        TestHeap,
    ), "guided tight inline");
    assert_eq!(
        read_cap[..],
        [id(2), id(3)],
        "tiny #[inline(always)] leaf must still inline even when max_growth is full"
    );
    assert!(
        !(0..out_cap.view().len()).any(|i| out_cap.view().op(i) == Op::Call),
        "zero calls should remain after inlining outer + tiny always leaf"
    );
    let args = [Val::Int(7), Val::Int(5)];
    let before_cap =
        must_ok_msg(run_calls_in(bank_cap.bodies[0].1.view(), id(1), &args, FUEL, &bank_cap, TestHeap), "eval before");
    let after_cap = must_ok_msg(run_calls_in(out_cap.view(), id(1), &args, FUEL, &bank_cap, TestHeap), "eval after");
    assert_eq!(after_cap, before_cap);
}
