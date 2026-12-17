//! Scalar replacement ([`super::sroa`]) against the evaluator: on generated programs whose
//! slots are stored and loaded straight, through constant `ptr_add`s, across branches and
//! counted loops and around `slot_live`/`slot_dead`, the output verifies, keeps only the slot
//! whose address is offset by a value, and runs as the input does (`eval::run_in` on both, the
//! same arguments). A program the evaluator finds undefined says nothing and passes. The
//! control plants a stale store (`Plant::KeepStaleStore`) and the oracle must catch it.
//!
//! The rule checked is the Reference's (Behavior considered undefined; Place expressions): a
//! place holds the value last written to it, wherever that value now lives.

use blaze_own::testing::TestHeap;

use blaze_sim::{Broke, Config, Tape, check, control};

use super::sound_tests::{must_ok, must_ok_msg};
use super::sroa::{Plant, scalar_replace, scalar_replace_planted};
use crate::{
    Block, BlockKind, BuildError, Builder, Flags, Full, Func, IntCond, Op, Ty, Value,
    builder::{MemAttrs, Param, Variadic},
    eval::{Outcome, Val, run_in},
    func::{Conv, SlotId, SlotKind},
    print, verify,
};

/// Far past what a generated run takes (at most nine passes of a loop body).
const FUEL: u64 = 200_000;
/// Each replaced slot is three `i64` cells, at offsets 0, 8 and 16.
const CELLS: u32 = 3;

/// A construct the generator has opened and not yet closed.
enum Open {
    /// In the `then` block: `otherwise` and `join` still to come.
    Then { otherwise: Block, join: Block, mark: usize },
    /// In the `else` block.
    Else { join: Block, mark: usize },
    /// In a loop's body, its counter `i` at `header`.
    Loop { header: Block, exit: Block, i: Value, mark: usize },
}

struct Gen<'t> {
    t: &'t Tape,
    b: Builder<TestHeap, Full>,
    /// The slots the pass must replace.
    slots: Vec<SlotId>,
    /// The slot whose cells are reached through a `ptr_add` by a value: it must stay.
    escaping: SlotId,
    /// The `i64` values usable here: what dominates the current block.
    ints: Vec<Value>,
    open: Vec<Open>,
}

impl Gen<'_> {
    fn int(&mut self) -> Value {
        self.ints[self.t.index(self.ints.len(), "an int")]
    }

    /// A pointer and an access offset that together reach cell `cell` of `slot`: straight,
    /// through a `ptr_add` by an `iconst`, or split between the two.
    fn place(&mut self, slot: SlotId, cell: u32) -> (Value, i32) {
        let base = self.b.slot_addr(slot);
        match self.t.below(3, "addressing") {
            0 => (base, 8 * i32::from_ne_bytes(cell.to_ne_bytes())),
            1 => {
                let by = self.b.iconst(Ty::I64, u128::from(8 * cell));
                (self.b.ptr_add(Flags::NONE, base, by), 0)
            }
            _ => {
                let by = self.b.iconst(Ty::I64, 8);
                let inner = self.b.ptr_add(Flags::NONE, base, by);
                (inner, 8 * i32::from_ne_bytes(cell.to_ne_bytes()) - 8)
            }
        }
    }

    fn store(&mut self, slot: SlotId, cell: u32, value: Value) {
        let (ptr, offset) = self.place(slot, cell);
        self.b.store(Flags::NONE, value, ptr, offset, MemAttrs::default());
    }

    fn load(&mut self, slot: SlotId, cell: u32) -> Value {
        let (ptr, offset) = self.place(slot, cell);
        self.b.load(Ty::I64, Flags::NONE, ptr, offset, MemAttrs::default())
    }

    /// A pointer to cell 0 or 1 of the escaping slot, picked by a value.
    fn escaping_cell(&mut self) -> Value {
        let value = self.int();
        let one = self.b.iconst(Ty::I64, 1);
        let bit = self.b.binary(Op::And, Flags::NONE, value, one);
        let eight = self.b.iconst(Ty::I64, 8);
        let by = self.b.binary(Op::Mul, Flags::NONE, bit, eight);
        let base = self.b.slot_addr(self.escaping);
        self.b.ptr_add(Flags::NONE, base, by)
    }

    fn statement(&mut self) {
        if !self.open.is_empty() && self.t.one_in(5, "close") {
            self.close();
            return;
        }
        let (slots, depth) = (self.slots.len(), self.open.len());
        match self.t.below(9, "statement") {
            0 | 1 => {
                let slot = self.slots[self.t.index(slots, "a slot")];
                let cell = crate::simplify::trunc_u32(self.t.below(u64::from(CELLS), "a cell"));
                let value = self.int();
                self.store(slot, cell, value);
            }
            2 | 3 => {
                let slot = self.slots[self.t.index(slots, "a slot")];
                let cell = crate::simplify::trunc_u32(self.t.below(u64::from(CELLS), "a cell"));
                let value = self.load(slot, cell);
                self.ints.push(value);
            }
            4 => {
                let op = [Op::Add, Op::Sub, Op::Mul, Op::Xor][self.t.index(4, "an operation")];
                let (a, b) = (self.int(), self.int());
                let value = self.b.binary(op, Flags::NONE, a, b);
                self.ints.push(value);
            }
            5 if depth < 2 => {
                let (a, b) = (self.int(), self.int());
                let cond = self.b.icmp(IntCond::Slt, a, b);
                let [then, otherwise, join] = [(); 3].map(|_| self.b.create_block(BlockKind::Normal));
                self.b.br(Flags::NONE, cond, (then, &[]), (otherwise, &[]));
                self.b.begin(then);
                self.open.push(Open::Then { otherwise, join, mark: self.ints.len() });
            }
            6 if depth < 2 => {
                let count = 1 + self.t.below(3, "a trip count");
                let [header, body, exit] = [(); 3].map(|_| self.b.create_block(BlockKind::Normal));
                let zero = self.b.iconst(Ty::I64, 0);
                self.b.jump((header, &[zero]));
                self.b.begin(header);
                let i = self.b.param(Ty::I64);
                let limit = self.b.iconst(Ty::I64, u128::from(count));
                let more = self.b.icmp(IntCond::Slt, i, limit);
                self.b.br(Flags::NONE, more, (body, &[]), (exit, &[]));
                self.b.begin(body);
                let mark = self.ints.len();
                self.ints.push(i);
                self.open.push(Open::Loop { header, exit, i, mark });
            }
            7 => {
                // The slot's bytes start again uninitialised; most times every cell is
                // written again before anything reads it.
                let slot = self.slots[self.t.index(slots, "a slot")];
                if self.t.one_in(2, "dead first") {
                    self.b.slot_dead(slot);
                }
                self.b.slot_live(slot);
                let skipped = match self.t.one_in(4, "a cell left unwritten") {
                    true => crate::simplify::trunc_u32(self.t.below(u64::from(CELLS), "which cell")),
                    false => CELLS,
                };
                for cell in (0..CELLS).filter(|&cell| cell != skipped) {
                    let value = self.int();
                    self.store(slot, cell, value);
                }
            }
            _ => {
                let ptr = self.escaping_cell();
                match self.t.one_in(2, "escaping store") {
                    true => {
                        let value = self.int();
                        self.b.store(Flags::NONE, value, ptr, 0, MemAttrs::default());
                    }
                    false => {
                        let value = self.b.load(Ty::I64, Flags::NONE, ptr, 0, MemAttrs::default());
                        self.ints.push(value);
                    }
                }
            }
        }
    }

    fn close(&mut self) {
        let Some(open) = self.open.pop() else { return };
        match open {
            Open::Then { otherwise, join, mark } => {
                let value = self.int();
                self.b.jump((join, &[value]));
                self.ints.truncate(mark);
                self.b.begin(otherwise);
                self.open.push(Open::Else { join, mark });
            }
            Open::Else { join, mark } => {
                let value = self.int();
                self.b.jump((join, &[value]));
                self.ints.truncate(mark);
                self.b.begin(join);
                let merged = self.b.param(Ty::I64);
                self.ints.push(merged);
            }
            Open::Loop { header, exit, i, mark } => {
                let one = self.b.iconst(Ty::I64, 1);
                let next = self.b.binary(Op::Add, Flags::NONE, i, one);
                self.b.jump((header, &[next]));
                self.ints.truncate(mark);
                self.b.begin(exit);
            }
        }
    }
}

/// `(i64, i64) -> i64`, as every function here is.
fn signature(b: &mut Builder<TestHeap, Full>) {
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64), Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
    b.set_signature(sig);
}

fn random_body(t: &Tape) -> Result<Func<TestHeap>, BuildError> {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    signature(&mut b);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let (x, y) = (b.param(Ty::I64), b.param(Ty::I64));
    let mut slots = Vec::new();
    for _ in 0..1 + t.below(3, "slots") {
        slots.push(b.slot(8 * CELLS, 3, SlotKind::Temp));
    }
    let escaping = b.slot(16, 3, SlotKind::Temp);
    let mut g = Gen { t, b, slots, escaping, ints: vec![x, y], open: Vec::new() };
    // Every cell written before anything reads one.
    for s in 0..g.slots.len() {
        for cell in 0..CELLS {
            let value = g.b.iconst(Ty::I64, 10 * u128::from(crate::size64(s)) + u128::from(cell) + 1);
            let slot = g.slots[s];
            g.store(slot, cell, value);
        }
    }
    for (offset, init) in [(0, 100), (8, 101)] {
        let value = g.b.iconst(Ty::I64, init);
        let base = g.b.slot_addr(g.escaping);
        g.b.store(Flags::NONE, value, base, offset, MemAttrs::default());
    }
    for _ in 0..1 + t.below(30, "statements") {
        g.statement();
    }
    while !g.open.is_empty() {
        g.close();
    }
    // What the run returns: a value here, one cell of the escaping slot (read through a
    // pointer offset by a value, so the slot escapes in every program) and one of each slot.
    let first = g.int();
    let ptr = g.escaping_cell();
    let escaped = g.b.load(Ty::I64, Flags::NONE, ptr, 0, MemAttrs::default());
    let mut sum = g.b.binary(Op::Add, Flags::NONE, first, escaped);
    for s in 0..g.slots.len() {
        let slot = g.slots[s];
        let cell = crate::simplify::trunc_u32(t.below(u64::from(CELLS), "a returned cell"));
        let value = g.load(slot, cell);
        sum = g.b.binary(Op::Add, Flags::NONE, sum, value);
    }
    g.b.ret(&[sum]);
    g.b.finish_checked()
}

fn case(t: &Tape, plant: Plant) -> Result<(), Broke> {
    let func = random_body(t).map_err(|e| Broke::Harness(format!("the generator: {e}")))?;
    let view = func.view();
    let out = scalar_replace_planted(view, plant, TestHeap)
        .map_err(|e| Broke::Oracle(format!("the pass refused a verified function: {e}\n{}", print(view))))?;
    verify(out.view())
        .map_err(|e| Broke::Oracle(format!("the output does not verify: {e}\n{}", print(out.view()))))?;
    if out.slots.len() != 1 {
        return Err(Broke::Oracle(format!(
            "{} slots kept, where only the escaping one must be\n{}",
            out.slots.len(),
            print(out.view())
        )));
    }
    let args = [Val::Int(u128::from(t.below(100, "x"))), Val::Int(u128::from(t.below(100, "y")))];
    let before = match run_in(view, &args, FUEL, TestHeap) {
        Ok(Outcome::Undefined { .. } | Outcome::OutOfFuel) => return Ok(()),
        Ok(outcome) => outcome,
        Err(e) => return Err(Broke::Harness(format!("the evaluator refused the input: {e}\n{}", print(view)))),
    };
    let after = run_in(out.view(), &args, FUEL, TestHeap)
        .map_err(|e| Broke::Oracle(format!("the evaluator refused the output: {e}\n{}", print(out.view()))))?;
    if before != after {
        return Err(Broke::Oracle(format!(
            "differs after scalar replacement: {before:?} became {after:?}\n{}\n{}",
            print(view),
            print(out.view())
        )));
    }
    Ok(())
}

/// Every generated program runs the same after its slots are replaced. Prints "test
/// simplify::sroa_tests::a_replaced_program_runs_as_its_input ... ok".
#[test]
fn a_replaced_program_runs_as_its_input() {
    check(Config::cases(512), |t| case(t, Plant::None));
}

/// Control: a second store to a field not seen by the loads after it. Prints "plant
/// KeepStaleStore: caught at case k of 512" on standard error, then "test
/// simplify::sroa_tests::control_a_stale_store_kept ... ok".
#[test]
fn control_a_stale_store_kept() {
    control(Config::cases(512), Plant::None, Plant::KeepStaleStore, "differs after scalar replacement", case);
}

/// How many instructions of `func` are `op`.
fn count(func: &Func<TestHeap>, op: Op) -> usize {
    let view = func.view();
    (0..view.len()).filter(|&at| view.op(at) == op).count()
}

#[test]
fn a_saved_poll_argument_survives_suspend() {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    let [entry, resume, cancel] = [(); 3].map(|_| b.create_block(BlockKind::Normal));
    b.begin(entry);
    let _state = b.param(Ty::PTR);
    let cx = b.param(Ty::I64);
    let saved = b.slot(8, 3, SlotKind::Named);
    let ptr = b.slot_addr(saved);
    b.store(Flags::NONE, cx, ptr, 0, MemAttrs::default());
    b.suspend(0, resume, cancel, &[cx]);
    b.begin(resume);
    let old = b.load(Ty::I64, Flags::NONE, ptr, 0, MemAttrs::default());
    b.ret(&[old]);
    b.begin(cancel);
    b.cancelled();
    let func = must_ok_msg(b.finish_checked(), "valid coroutine");
    let out = must_ok_msg(scalar_replace(func.view(), TestHeap), "preserve the saved context");
    assert_eq!(out.view(), func.view());
}

#[test]
fn split_accesses_preserve_unspecified_bytes_until_freeze_or_overwrite() {
    for freeze in [false, true] {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let slot = b.slot(8, 3, SlotKind::Named);
        let ptr = b.slot_addr(slot);
        let word = b.iconst(Ty::I32, 17);
        if !freeze {
            let empty = b.uninit(Ty::I64);
            b.store(Flags::NONE, empty, ptr, 0, MemAttrs::default());
            b.store(Flags::NONE, word, ptr, 4, MemAttrs::default());
        }
        b.store(Flags::NONE, word, ptr, 0, MemAttrs::default());
        let wide = b.load(Ty::I64, Flags::NONE, ptr, 0, MemAttrs::default());
        let result = if freeze { b.unary(Op::Freeze, Flags::NONE, wide) } else { wide };
        b.ret(&[result]);
        let func = must_ok_msg(b.finish_checked(), "valid mixed-width slot");
        let out = must_ok_msg(scalar_replace(func.view(), TestHeap), "preserve unspecified bytes");
        assert_eq!(out.view(), func.view());
    }
}

#[test]
fn split_stores_reject_unspecified_arguments_selects_and_block_parameters() {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(Conv::C, Variadic::No, &[super::defined_param(Ty::I1), Param::of(Ty::I64)], &[]);
    b.set_signature(sig);
    let [entry, join] = [(); 2].map(|_| b.create_block(BlockKind::Normal));
    b.begin(entry);
    let flag = b.param(Ty::I1);
    let arg = b.param(Ty::I64);
    let empty = b.uninit(Ty::I64);
    let zero = b.iconst(Ty::I64, 0);
    let selected = b.select(Flags::NONE, flag, empty, zero);
    b.br(Flags::NONE, flag, (join, &[empty]), (join, &[zero]));
    b.begin(join);
    let forwarded = b.param(Ty::I64);
    let word = b.iconst(Ty::I32, 17);
    for value in [arg, selected, forwarded] {
        let slot = b.slot(8, 3, SlotKind::Named);
        let ptr = b.slot_addr(slot);
        b.store(Flags::NONE, value, ptr, 0, MemAttrs::default());
        for offset in [0, 4] {
            b.store(Flags::NONE, word, ptr, offset, MemAttrs::default());
        }
    }
    b.ret(&[]);
    let func = must_ok_msg(b.finish_checked(), "valid forwarded stores");
    let out = must_ok_msg(scalar_replace(func.view(), TestHeap), "avoid observing unspecified bytes");
    assert_eq!(out.view(), func.view());
}

#[test]
fn scalar_replace_rejects_bad_value_even_without_slots() {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    signature(&mut b);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let x = b.param(Ty::I64);
    let _y = b.param(Ty::I64);
    b.ret(&[x]);
    let func = must_ok_msg(b.finish_checked(), "valid return");
    let mut bad = func.view();
    bad.extra = &[1, u32::MAX];
    assert!(matches!(scalar_replace(bad, TestHeap), Err(super::SimplifyError::Verify(_))));
}

/// `f(a, b)`: two cells of one slot written with `a` and `b`, read back, subtracted. The slot
/// and every memory instruction go; `f(7, 3)` still returns 4. Prints "test
/// simplify::sroa_tests::a_slot_only_loaded_and_stored_becomes_values ... ok".
#[test]
fn a_slot_only_loaded_and_stored_becomes_values() {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    signature(&mut b);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let (x, y) = (b.param(Ty::I64), b.param(Ty::I64));
    let slot = b.slot(16, 3, SlotKind::Named);
    let ptr = b.slot_addr(slot);
    b.store(Flags::NONE, x, ptr, 0, MemAttrs::default());
    b.store(Flags::NONE, y, ptr, 8, MemAttrs::default());
    let (p, q) = (
        b.load(Ty::I64, Flags::NONE, ptr, 0, MemAttrs::default()),
        b.load(Ty::I64, Flags::NONE, ptr, 8, MemAttrs::default()),
    );
    let difference = b.binary(Op::Sub, Flags::NONE, p, q);
    b.ret(&[difference]);
    let func = must_ok_msg(b.finish_checked(), "the function builds");
    let out = must_ok_msg(scalar_replace(func.view(), TestHeap), "the pass takes a verified function");
    must_ok_msg(verify(out.view()), "the output verifies");
    assert_eq!(out.slots.len(), 0, "the slot is gone:\n{}", print(out.view()));
    for op in [Op::SlotAddr, Op::Load, Op::Store] {
        assert_eq!(count(&out, op), 0, "no `{}` is left:\n{}", op.name(), print(out.view()));
    }
    let outcome = must_ok_msg(run_in(out.view(), &[Val::Int(7), Val::Int(3)], FUEL, TestHeap), "the output runs");
    assert!(matches!(outcome, Outcome::Returned(ref values) if values[..] == [Val::Int(4)]), "{outcome:?}");
}

/// A cell written on both arms of a branch and read where they meet: the meeting block gains
/// one parameter and each arm passes its value. Prints "test
/// simplify::sroa_tests::a_cell_written_on_two_arms_meets_in_a_parameter ... ok".
#[test]
fn a_cell_written_on_two_arms_meets_in_a_parameter() {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    signature(&mut b);
    let [entry, then, otherwise, join] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
    b.begin(entry);
    let (x, y) = (b.param(Ty::I64), b.param(Ty::I64));
    let slot = b.slot(8, 3, SlotKind::Temp);
    let cond = b.icmp(IntCond::Slt, x, y);
    b.br(Flags::NONE, cond, (then, &[]), (otherwise, &[]));
    b.begin(then);
    let ptr = b.slot_addr(slot);
    b.store(Flags::NONE, x, ptr, 0, MemAttrs::default());
    b.jump((join, &[]));
    b.begin(otherwise);
    let ptr = b.slot_addr(slot);
    b.store(Flags::NONE, y, ptr, 0, MemAttrs::default());
    b.jump((join, &[]));
    b.begin(join);
    let ptr = b.slot_addr(slot);
    let value = b.load(Ty::I64, Flags::NONE, ptr, 0, MemAttrs::default());
    b.ret(&[value]);
    let func = must_ok_msg(b.finish_checked(), "the function builds");
    let out = must_ok_msg(scalar_replace(func.view(), TestHeap), "the pass takes a verified function");
    must_ok_msg(verify(out.view()), "the output verifies");
    assert_eq!(out.view().params(join).len(), 1, "the meeting block's parameter:\n{}", print(out.view()));
    for (args, want) in [([2, 5], 2), ([9, 4], 4)] {
        let args = args.map(Val::Int);
        let outcome = must_ok_msg(run_in(out.view(), &args, FUEL, TestHeap), "the output runs");
        assert!(matches!(outcome, Outcome::Returned(ref values) if values[..] == [Val::Int(want)]), "{outcome:?}");
    }
}

/// Check the actual byte layout against the evaluator before and after promotion.
fn check_split(b: Builder<TestHeap, Full>, cases: &[[u128; 2]]) -> Func<TestHeap> {
    let input = must_ok_msg(b.finish_checked(), "slot accesses verify");
    let out = must_ok_msg(scalar_replace(input.view(), TestHeap), "split and promote");
    must_ok_msg(verify(out.view()), "split fields verify");
    assert!(out.slots.is_empty(), "{}", print(out.view()));
    for op in [Op::Load, Op::Store] {
        assert_eq!(count(&out, op), 0, "{}", print(out.view()));
    }
    for &case in cases {
        let args = case.map(Val::Int);
        let before = must_ok_msg(run_in(input.view(), &args, FUEL, TestHeap), "input runs");
        assert!(matches!(&before, Outcome::Returned(..)), "{before:?}");
        let after = must_ok_msg(run_in(out.view(), &args, FUEL, TestHeap), "output runs");
        assert_eq!(before, after, "{}", print(out.view()));
    }
    out
}

#[test]
fn both_halves_kill_the_incoming_word_unless_read_between_stores() {
    for early in [false, true] {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[super::defined_param(Ty::I64); 2], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let [entry, left, right, join] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let (x, y) = (b.param(Ty::I64), b.param(Ty::I64));
        let slot = b.slot(8, 3, SlotKind::Temp);
        let ptr = b.slot_addr(slot);
        let cond = b.icmp(IntCond::Slt, x, y);
        b.br(Flags::NONE, cond, (left, &[]), (right, &[]));
        for (arm, value) in [(left, x), (right, y)] {
            b.begin(arm);
            b.store(Flags::NONE, value, ptr, 0, MemAttrs::default());
            b.jump((join, &[]));
        }
        b.begin(join);
        let lo = b.iconst(Ty::I32, 0x7654_3210);
        let hi = b.iconst(Ty::I32, 0xfedc_ba98);
        b.store(Flags::NONE, lo, ptr, 0, MemAttrs::default());
        let prior = early.then(|| b.load(Ty::I64, Flags::NONE, ptr, 0, MemAttrs::default()));
        b.store(Flags::NONE, hi, ptr, 4, MemAttrs::default());
        let full = b.load(Ty::I64, Flags::NONE, ptr, 0, MemAttrs::default());
        let result = prior.map_or(full, |old| b.binary(Op::Xor, Flags::NONE, old, full));
        b.ret(&[result]);
        let out = check_split(b, &[[1 << 32, 2 << 32], [9 << 32, 4 << 32]]);
        assert_eq!(out.view().params(join).len(), usize::from(early), "{}", print(out.view()));
    }
}

#[test]
fn mixed_width_stores_cover_every_byte_before_the_wide_read() {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    signature(&mut b);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let (x, y) = (b.param(Ty::I64), b.param(Ty::I64));
    let slot = b.slot(8, 3, SlotKind::Temp);
    let ptr = b.slot_addr(slot);
    for (off, ty, value) in [(4, Ty::I32, y), (0, Ty::I16, x), (3, Ty::I8, y), (2, Ty::I8, x)] {
        let part = b.convert(Op::Trunc, Flags::NONE, ty, value);
        b.store(Flags::NONE, part, ptr, off, MemAttrs::default());
    }
    let word = b.load(Ty::I64, Flags::NONE, ptr, 0, MemAttrs::default());
    b.ret(&[word]);
    check_split(b, &[[0x1234, 0x89ab_cdef]]);
}

#[test]
fn point_copy_keeps_float_fields_and_snapshots_both_at_load() {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let pair = [Param::of(Ty::F32); 2];
    let sig = b.sig(Conv::C, Variadic::No, &pair, &pair);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let (x, y) = (b.param(Ty::F32), b.param(Ty::F32));
    let [src, dst] = [(); 2].map(|_| {
        let slot = b.slot(8, 2, SlotKind::Temp);
        b.slot_addr(slot)
    });
    b.store(Flags::NONE, x, src, 0, MemAttrs::default());
    b.store(Flags::NONE, y, src, 4, MemAttrs::default());
    let packed = b.load(Ty::I64, Flags::NONE, src, 0, MemAttrs::default());
    b.store(Flags::NONE, y, src, 0, MemAttrs::default());
    b.store(Flags::NONE, packed, dst, 0, MemAttrs::default());
    let coords = [0, 4].map(|off| b.load(Ty::F32, Flags::NONE, dst, off, MemAttrs::default()));
    b.ret(&coords);
    // Preserve a NaN payload and negative zero bit for bit.
    let out = check_split(b, &[[0x7fc0_1234, 0x8000_0000]]);
    for op in [Op::Bitcast, Op::Shl, Op::Lshr, Op::Or] {
        assert_eq!(count(&out, op), 0, "{}", print(out.view()));
    }
}

#[test]
fn external_point_copy_splits_only_for_a_plain_single_use_outside_loops() {
    for (flags, in_loop, reused) in [
        (Flags::NONE, false, false),
        (Flags::VOLATILE, false, false),
        (Flags::NONE, true, false),
        (Flags::NONE, false, true),
    ] {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let params = [Param::of(Ty::PTR), Param::of(Ty::I1)];
        let results = [Param::of(Ty::F32), Param::of(Ty::F32), Param::of(Ty::I64)];
        let sig = b.sig(Conv::C, Variadic::No, &params, &results);
        b.set_signature(sig);
        let [entry, body, exit] = [(); 3].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let (src, again) = (b.param(Ty::PTR), b.param(Ty::I1));
        let slot = b.slot(8, 2, SlotKind::Temp);
        let dst = b.slot_addr(slot);
        b.jump((body, &[]));
        b.begin(body);
        let packed = b.load(Ty::I64, flags, src, 0, MemAttrs::default());
        b.store(Flags::NONE, packed, dst, 0, MemAttrs::default());
        if in_loop {
            b.br(Flags::NONE, again, (body, &[]), (exit, &[]));
        } else {
            b.jump((exit, &[]));
        }
        b.begin(exit);
        let [x, y] = [0, 4].map(|off| b.load(Ty::F32, Flags::NONE, dst, off, MemAttrs::default()));
        let extra = if reused { packed } else { b.iconst(Ty::I64, 0) };
        b.ret(&[x, y, extra]);
        let input = must_ok_msg(b.finish_checked(), "point import builds");
        let out = must_ok_msg(scalar_replace(input.view(), TestHeap), "point import promotes");
        let v = out.view();
        must_ok_msg(verify(v), "point import verifies");
        let loads = |ty| (0..v.len()).filter(|&i| v.op(i) == Op::Load && v.ty(Value(crate::low32(i))) == ty).count();
        if in_loop || reused || flags.contains(Flags::VOLATILE) {
            assert_eq!(loads(Ty::I64), 1, "{}", print(v));
        } else {
            assert!(out.slots.is_empty(), "{}", print(v));
            assert_eq!(loads(Ty::I64), 0, "{}", print(v));
            assert_eq!(loads(Ty::F32), 2, "{}", print(v));
        }
    }
}

#[test]
fn overlapping_equal_width_constants_and_offset_four_enum_payload_promote() {
    for constants in [true, false] {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[super::defined_param(Ty::I64); 2], &[Param::of(Ty::I64); 3]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let (x, y) = (b.param(Ty::I64), b.param(Ty::I64));
        let slot = b.slot(16, 3, SlotKind::Temp);
        let ptr = b.slot_addr(slot);
        // Only the equal-width load at offset four cuts the constant stores.
        let words = if constants {
            [0xfe12_3456_789a_bcde, 0x1122_3344_5566_7788].map(|bits| b.iconst(Ty::I64, bits))
        } else {
            [x, y]
        };
        for (offset, word) in [0, 8].into_iter().zip(words) {
            b.store(Flags::NONE, word, ptr, offset, MemAttrs::default());
        }
        if !constants {
            let payload = b.binary(Op::Xor, Flags::NONE, x, y);
            b.store(Flags::NONE, payload, ptr, 4, MemAttrs::default());
        }
        let views = [0, 4, 8].map(|off| b.load(Ty::I64, Flags::NONE, ptr, off, MemAttrs::default()));
        b.ret(&views);
        check_split(b, &[[0x1234_5678_9abc_def0, 0x8765_4321_fedc_ba98]]);
    }
}

/// A slot reached through a `ptr_add` by a parameter, and one read as `i32` inside an `i64`
/// cell, stay in memory as they were. Prints "test
/// simplify::sroa_tests::a_slot_offset_by_a_value_or_read_across_types_stays ... ok".
#[test]
fn a_slot_offset_by_a_value_or_read_across_types_stays() {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    signature(&mut b);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let (x, y) = (b.param(Ty::I64), b.param(Ty::I64));
    let (offset_by_value, two_types) = (b.slot(16, 3, SlotKind::Temp), b.slot(8, 3, SlotKind::Temp));
    let base = b.slot_addr(offset_by_value);
    b.store(Flags::NONE, x, base, 0, MemAttrs::default());
    b.store(Flags::NONE, x, base, 8, MemAttrs::default());
    let eight = b.iconst(Ty::I64, 8);
    let zero = b.iconst(Ty::I64, 0);
    let small = b.icmp(IntCond::Slt, y, x);
    let by = b.select(Flags::NONE, small, eight, zero);
    let ptr = b.ptr_add(Flags::NONE, base, by);
    let first = b.load(Ty::I64, Flags::NONE, ptr, 0, MemAttrs::default());
    let other = b.slot_addr(two_types);
    b.store(Flags::NONE, y, other, 0, MemAttrs::default());
    let low = b.load(Ty::I32, Flags::NONE, other, 0, MemAttrs::default());
    let wide = b.convert(Op::Zext, Flags::NONE, Ty::I64, low);
    let sum = b.binary(Op::Add, Flags::NONE, first, wide);
    b.ret(&[sum]);
    let func = must_ok_msg(b.finish_checked(), "the function builds");
    let out = must_ok_msg(scalar_replace(func.view(), TestHeap), "the pass takes a verified function");
    must_ok_msg(verify(out.view()), "the output verifies");
    assert_eq!(out.slots.len(), 2, "both slots stay:\n{}", print(out.view()));
    assert_eq!(count(&out, Op::Load), 2, "both loads stay:\n{}", print(out.view()));
    let args = [Val::Int(5), Val::Int(1)];
    let before = must_ok_msg(run_in(func.view(), &args, FUEL, TestHeap), "the input runs");
    let after = must_ok_msg(run_in(out.view(), &args, FUEL, TestHeap), "the output runs");
    assert_eq!(before, after, "the same run");
}

/// A function with no slots takes the early-return fast path and keeps its exact semantics.
#[test]
fn a_function_with_no_slots_takes_the_fast_path() {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    signature(&mut b);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let (x, y) = (b.param(Ty::I64), b.param(Ty::I64));
    let sum = b.binary(Op::Add, Flags::NONE, x, y);
    b.ret(&[sum]);
    let func = must_ok_msg(b.finish_checked(), "the function builds");
    let out = must_ok_msg(scalar_replace(func.view(), TestHeap), "the pass takes a verified function");
    must_ok_msg(verify(out.view()), "the output verifies");
    assert_eq!(out.slots.len(), 0);
    let args = [Val::Int(19), Val::Int(23)];
    assert_eq!(
        must_ok_msg(run_in(out.view(), &args, FUEL, TestHeap), "the output runs"),
        Outcome::<TestHeap>::Returned([Val::Int(42)].to_vec_in(blaze_own::testing::TestHeap))
    );
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Escape {
    Exit,
    SharedExit,
    Body,
    UnwrittenOnZeroTrips,
}

/// The validator uses run_in, which cannot follow calls. Inline the observer on both
/// sides only *after* SROA has seen the real escaping call.
fn observe_sum(func: &Func<TestHeap>) -> Func<TestHeap> {
    use crate::{
        body::{Bodies, BodyId},
        inline::{TRIVIAL, inline_trivial},
    };

    struct Reader(Func<TestHeap>);
    impl Bodies for Reader {
        fn callee(&self, from: BodyId, reference: crate::func::RefId) -> Option<(BodyId, crate::View<'_>)> {
            (from == BodyId([0; 32]) && reference.0 == 0).then(|| (BodyId([1; 32]), self.0.view()))
        }
    }

    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let ptr = b.param(Ty::PTR);
    let sum = b.load(Ty::I64, Flags::NONE, ptr, 0, MemAttrs::default());
    b.ret(&[sum]);
    let reader = Reader(must_ok_msg(b.finish_checked(), "reader builds"));
    let out = must_ok_msg(inline_trivial(func.view(), BodyId([0; 32]), &reader, TRIVIAL, TestHeap), "reader inlines");
    assert_eq!(count(out.func(), Op::Call), 0);
    out.into_func()
}

fn accumulator(escape: Escape) -> (Func<TestHeap>, Block) {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    let read = b.reference(crate::func::RefKind::Func, 0);
    let read_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
    let [entry, header, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
    b.begin(entry);
    let x = b.param(Ty::I64);
    let zero = b.iconst(Ty::I64, 0);
    let one = b.iconst(Ty::I64, 1);
    let mask = b.iconst(Ty::I64, 3);
    let limit = b.binary(Op::And, Flags::NONE, x, mask);
    let slot = b.slot(8, 3, SlotKind::Named);
    let ptr = b.slot_addr(slot);
    if escape != Escape::UnwrittenOnZeroTrips {
        b.store(Flags::NONE, x, ptr, 0, MemAttrs::default());
    }
    if escape == Escape::SharedExit {
        let skip = b.icmp(IntCond::Slt, x, zero);
        b.br(Flags::NONE, skip, (exit, &[one]), (header, &[zero]));
    } else {
        b.jump((header, &[zero]));
    }
    b.begin(header);
    let i = b.param(Ty::I64);
    let more = b.icmp(IntCond::Slt, i, limit);
    b.br(Flags::NONE, more, (body, &[]), (exit, &[i]));
    b.begin(body);
    let sum = if escape == Escape::UnwrittenOnZeroTrips {
        x
    } else {
        b.load(Ty::I64, Flags::NONE, ptr, 0, MemAttrs::default())
    };
    let next = b.binary(Op::Add, Flags::NONE, sum, one);
    b.store(Flags::NONE, next, ptr, 0, MemAttrs::default());
    if escape == Escape::Body {
        b.call(Flags::NONE, read, read_sig, &[ptr]);
    }
    let inc = b.binary(Op::Add, Flags::NONE, i, one);
    b.jump((header, &[inc]));
    b.begin(exit);
    let tag = b.param(Ty::I64);
    let observed = b.call(Flags::NONE, read, read_sig, &[ptr]);
    let result = b.binary(Op::Add, Flags::NONE, observed, tag);
    b.ret(&[result]);

    let input = must_ok_msg(b.finish_checked(), "accumulator builds");
    let out = must_ok_msg(scalar_replace(input.view(), TestHeap), "accumulator promotes");
    let v = out.view();
    must_ok_msg(verify(v), "partial promotion verifies");
    let before = observe_sum(&input);
    let after = observe_sum(&out);
    let report =
        super::validate::test_report(super::validate_equivalence(before.view(), after.view(), super::ValidationOpts::default_fast(), TestHeap));
    assert!(report.is_valid(), "{:?}\n{}", &*report, print(v));
    assert!(v.block(exit).any(|at| v.op(at) == Op::Call));
    if matches!(escape, Escape::Exit | Escape::SharedExit) {
        assert_eq!(v.params(header).len(), 2, "counter and accumulator\n{}", print(v));
        for block in [entry, header, body] {
            assert!(!v.block(block).any(|at| matches!(v.op(at), Op::Load | Op::Store)), "{}", print(v));
        }
        let mut branch = v.operands(v.terminator(header));
        branch.value();
        assert_eq!(branch.target().block, body);
        let spill = branch.target().block;
        assert!(v.block(spill).any(|at| v.op(at) == Op::Store), "{}", print(v));
        if escape == Escape::SharedExit {
            assert_ne!(spill, exit);
            assert_eq!(v.operands(v.terminator(spill)).target().block, exit);
            assert!(!v.block(exit).any(|at| v.op(at) == Op::Store));
        }
    }
    (out, body)
}

#[test]
fn accumulator_spills_only_on_exit() {
    let (out, _) = accumulator(Escape::Exit);
    assert_eq!(count(&out, Op::Store), 1);
}

#[test]
fn shared_exit_splits_critical_edges_and_forwards_arguments() {
    let (out, _) = accumulator(Escape::SharedExit);
    assert_eq!(count(&out, Op::Store), 2);
}

#[test]
fn escape_on_the_backedge_keeps_loop_accesses_in_memory() {
    let (out, body) = accumulator(Escape::Body);
    let v = out.view();
    for op in [Op::Load, Op::Store, Op::Call] {
        assert!(v.block(body).any(|at| v.op(at) == op), "{}", print(v));
    }
}

#[test]
fn zero_trip_exit_does_not_store_an_unwritten_field() {
    let (out, body) = accumulator(Escape::UnwrittenOnZeroTrips);
    let v = out.view();
    assert_eq!(count(&out, Op::Store), 1);
    assert!(v.block(body).any(|at| v.op(at) == Op::Store));
}

#[test]
fn dynamic_offset_observes_both_fields_after_escape() {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    signature(&mut b);
    let entry = b.create_block(BlockKind::Normal);
    let exit = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let (x, y) = (b.param(Ty::I64), b.param(Ty::I64));
    let slot = b.slot(16, 3, SlotKind::Temp);
    let base = b.slot_addr(slot);
    b.store(Flags::NONE, x, base, 0, MemAttrs::default());
    let first = b.load(Ty::I64, Flags::NONE, base, 0, MemAttrs::default());
    let sum = b.binary(Op::Add, Flags::NONE, first, y);
    b.store(Flags::NONE, sum, base, 8, MemAttrs::default());
    b.jump((exit, &[]));
    b.begin(exit);
    let mask = b.iconst(Ty::I64, 8);
    let offset = b.binary(Op::And, Flags::NONE, y, mask);
    let ptr = b.ptr_add(Flags::NONE, base, offset);
    let observed = b.load(Ty::I64, Flags::NONE, ptr, 0, MemAttrs::default());
    b.ret(&[observed]);
    let input = must_ok(b.finish_checked());
    let out = must_ok(scalar_replace(input.view(), TestHeap));
    let v = out.view();
    must_ok(verify(v));
    assert_eq!(v.blocks(), 3);
    assert_eq!(count(&out, Op::Load), 1);
    assert_eq!(v.block(Block(2)).filter(|&i| v.op(i) == Op::Store).count(), 2);
    let report = super::validate::test_report(super::validate_equivalence(input.view(), v, super::ValidationOpts::default_fast(), TestHeap));
    assert!(report.is_valid(), "{:?}", &*report);
}

#[test]
fn write_only_loop_before_escape_stays_live_out_without_loads() {
    // Zero SSA loads of `slot` in the promoted region: synthetic escape-edge
    // liveness must still place the loop header parameter and spill on exit.
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    let read = b.reference(crate::func::RefKind::Func, 0);
    let read_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
    let [entry, header, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
    b.begin(entry);
    let x = b.param(Ty::I64);
    let zero = b.iconst(Ty::I64, 0);
    let one = b.iconst(Ty::I64, 1);
    let mask = b.iconst(Ty::I64, 3);
    let limit = b.binary(Op::And, Flags::NONE, x, mask);
    let slot = b.slot(8, 3, SlotKind::Named);
    let ptr = b.slot_addr(slot);
    b.store(Flags::NONE, x, ptr, 0, MemAttrs::default());
    b.jump((header, &[zero]));
    b.begin(header);
    let i = b.param(Ty::I64);
    let more = b.icmp(IntCond::Slt, i, limit);
    b.br(Flags::NONE, more, (body, &[]), (exit, &[]));
    b.begin(body);
    let next = b.binary(Op::Add, Flags::NONE, i, one);
    b.store(Flags::NONE, next, ptr, 0, MemAttrs::default());
    b.jump((header, &[next]));
    b.begin(exit);
    let observed = b.call(Flags::NONE, read, read_sig, &[ptr]);
    b.ret(&[observed]);

    let input = must_ok(b.finish_checked());
    let out = must_ok(scalar_replace(input.view(), TestHeap));
    let v = out.view();
    must_ok(verify(v));
    assert_eq!(v.params(header).len(), 2, "counter and write-only slot param\n{}", print(v));
    for block in [entry, header, body] {
        assert!(!v.block(block).any(|at| matches!(v.op(at), Op::Load | Op::Store)), "{}", print(v));
    }
    assert_eq!(count(&out, Op::Store), 1);
    let before = observe_sum(&input);
    let after = observe_sum(&out);
    let report = super::validate::test_report(super::validate_equivalence(before.view(), after.view(), super::ValidationOpts::default_fast(), TestHeap));
    assert!(report.is_valid(), "{:?}\n{}", &*report, print(v));
}

#[test]
fn overlapping_subfields_before_escape_refuse_partial_promotion() {
    // Overlapping `[0..2)` + `[1..3)` (3-byte span) adjacent to an `i8` at offset 3
    // must NOT be rounded up into a 4-byte `i32` store-back that would clobber byte 3.
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I16), Param::of(Ty::I8)], &[Param::of(Ty::I8)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    let exit = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let val16 = b.param(Ty::I16);
    let guard = b.param(Ty::I8);
    let slot = b.slot(4, 2, SlotKind::Temp);
    let base = b.slot_addr(slot);
    b.store(Flags::NONE, guard, base, 3, MemAttrs::default());
    b.store(Flags::NONE, val16, base, 0, MemAttrs::default());
    b.store(Flags::NONE, val16, base, 1, MemAttrs::default());
    b.jump((exit, &[]));
    b.begin(exit);
    let off3 = b.iconst(Ty::I64, 3);
    let zero = b.iconst(Ty::I64, 0);
    let dyn_off = b.binary(Op::Or, Flags::NONE, off3, zero);
    let ptr = b.ptr_add(Flags::NONE, base, dyn_off);
    let byte3 = b.load(Ty::I8, Flags::NONE, ptr, 0, MemAttrs::default());
    b.ret(&[byte3]);

    let input = must_ok(b.finish_checked());
    let out = must_ok(scalar_replace(input.view(), TestHeap));
    let v = out.view();
    must_ok(verify(v));
    assert_eq!(v.blocks(), 2, "must not promote overlapping 3-byte span:\n{}", print(v));
    assert_eq!(count(&out, Op::Store), 3);
    let report = super::validate::test_report(super::validate_equivalence(input.view(), v, super::ValidationOpts::default_fast(), TestHeap));
    assert!(report.is_valid(), "{:?}\n{}", &*report, print(v));
}

#[test]
fn store_back_budget_caps_high_fanout_slots() {
    // 64 switch arms entering an escaped exit across 10 slots with 8 fields each:
    // 10 * 65 * 8 = 5200 > MAX_STORE_BACKS (4096) and each slot needs 520 > MAX_SLOT_STORE_BACKS (32),
    // so the store-back budget keeps the exploding slots in memory instead of blowing up regalloc.
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    let read = b.reference(crate::func::RefKind::Func, 0);
    let read_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
    let entry = b.create_block(BlockKind::Normal);
    let exit = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let sel = b.param(Ty::I64);
    let mut ptrs = [crate::Value(0); 10];
    for p in &mut ptrs {
        let slot = b.slot(64, 3, SlotKind::Temp);
        let ptr = b.slot_addr(slot);
        for f in 0..8i32 {
            b.store(Flags::NONE, sel, ptr, f * 8, MemAttrs::default());
        }
        // Second access per field so the profitability filter (`accesses > fields`) passes.
        for f in 0..8i32 {
            let v = b.load(Ty::I64, Flags::NONE, ptr, f * 8, MemAttrs::default());
            b.store(Flags::NONE, v, ptr, f * 8, MemAttrs::default());
        }
        *p = ptr;
    }
    let empty: &[crate::Value] = &[];
    let mut case_list = [(0u128, (exit, empty)); 64];
    for (idx, item) in case_list.iter_mut().enumerate() {
        item.0 = u128::from(crate::size64(idx));
    }
    b.switch(sel, (exit, empty), &case_list);
    b.begin(exit);
    let mut acc = sel;
    for ptr in ptrs {
        let got = b.call(Flags::NONE, read, read_sig, &[ptr]);
        acc = b.binary(Op::Add, Flags::NONE, acc, got);
    }
    b.ret(&[acc]);

    let input = must_ok(b.finish_checked());
    let out = must_ok(scalar_replace(input.view(), TestHeap));
    let v = out.view();
    must_ok(verify(v));
    assert_eq!(v.blocks(), 2, "over-budget high-fanout slots must stay in memory:\n{}", print(v));
}
