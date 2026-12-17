//! Canonical keys (canon.rs `Canon::term`) are equal exactly up to a renaming of inference
//! variables.
//!
//! A canonical form names each inference variable by its first occurrence (canon.rs `Canon::
//! var`), so the solver's caches key a goal by its shape, never by which arena variables it
//! happens to hold. The property: two terms get equal keys EXACTLY when one is the other with
//! its variables renamed one-to-one, whatever order the variables were made in and however
//! many unrelated variables were made first. Both directions matter: a key that differs for
//! renamed terms misses the cache (a goal solved twice, two answers for one question); a key
//! that is equal for terms that are not renamings of each other answers one goal with
//! another's answer.
//!
//! This property's home was blaze-ty's tests until its canonicaliser was deleted (98d92bad8a);
//! the canonicaliser the solver runs is this crate's.
//!
//! The oracle is a model: a term drawn as a small tree, and its variables renumbered by first
//! occurrence, printed. Two terms are equal up to renaming when the printings are equal.

use blaze_own::Int as _;
use alloc::boxed::Box;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use blaze_own::{Vec as OwnVec, cap};
use crate::guarded::guard;
use blaze_sim::{Broken, Config, Tape, check, controls};

use crate::canon::Canon;
use crate::error::SolveError;
use crate::term::{Def, List, Mutbl, Ty, TyKind, UintTy, VarKind};
use crate::testing::tys::TestTys;
use crate::tys::Tys;

/// A term of the model.
#[derive(Clone, Debug)]
enum M {
    Var(usize),
    Bool,
    U8,
    Tuple(Vec<M>),
    Adt(u8, Vec<M>),
    Ref(Box<M>),
    Slice(Box<M>),
}

/// A term up to `depth` levels deep over variables `0..nvars`.
fn draw(tape: &Tape, depth: u32, nvars: usize) -> M {
    let leaf = |tape: &Tape| match tape.index(3, "leaf") {
        0 => M::Var(tape.index(nvars, "var")),
        1 => M::Bool,
        _ => M::U8,
    };
    if depth == 0 {
        return leaf(tape);
    }
    match tape.index(5, "node") {
        0 => leaf(tape),
        1 => {
            let n = tape.index(4, "tuple arity");
            M::Tuple((0..n).map(|_| draw(tape, depth - 1, nvars)).collect())
        }
        2 => {
            let d = tape.index(3, "adt").truncate_to::<u8>();
            let n = tape.index(3, "adt arity");
            M::Adt(d, (0..n).map(|_| draw(tape, depth - 1, nvars)).collect())
        }
        3 => M::Ref(Box::new(draw(tape, depth - 1, nvars))),
        _ => M::Slice(Box::new(draw(tape, depth - 1, nvars))),
    }
}

/// `m` with variable `v` renamed `perm[v]`.
fn rename(m: &M, perm: &[usize]) -> M {
    match m {
        M::Var(v) => M::Var(perm[*v]),
        M::Bool => M::Bool,
        M::U8 => M::U8,
        M::Tuple(k) => M::Tuple(k.iter().map(|c| rename(c, perm)).collect()),
        M::Adt(d, k) => M::Adt(*d, k.iter().map(|c| rename(c, perm)).collect()),
        M::Ref(k) => M::Ref(Box::new(rename(k, perm))),
        M::Slice(k) => M::Slice(Box::new(rename(k, perm))),
    }
}

/// `m` printed with its variables numbered by first occurrence (left to right): equal for two
/// terms exactly when one is the other renamed one-to-one.
fn renumbered(m: &M, seen: &mut Vec<usize>, out: &mut String) {
    match m {
        M::Var(v) => {
            let i = match seen.iter().position(|s| s == v) {
                Some(i) => i,
                None => {
                    seen.push(*v);
                    seen.len() - 1
                }
            };
            out.push_str(&format!("?{i}"));
        }
        M::Bool => out.push_str("bool"),
        M::U8 => out.push_str("u8"),
        M::Tuple(k) | M::Adt(_, k) => {
            if let M::Adt(d, _) = m {
                out.push_str(&format!("A{d}"));
            }
            out.push('(');
            for c in k {
                renumbered(c, seen, out);
                out.push(',');
            }
            out.push(')');
        }
        M::Ref(k) => {
            out.push('&');
            renumbered(k, seen, out);
        }
        M::Slice(k) => {
            out.push('[');
            renumbered(k, seen, out);
            out.push(']');
        }
    }
}

fn shown(m: &M) -> String {
    let mut s = String::new();
    renumbered(m, &mut Vec::new(), &mut s);
    s
}

/// The arena or the canonicaliser failed while `doing`: the harness's fault, not a finding.
fn harness(doing: &str, e: SolveError) -> Broken<KeyBroken> {
    Broken::Harness(format!("{doing}: {e:?}"))
}

/// `m` built in `tys`, variable `v` as `vars[v]`.
fn build(tys: &mut TestTys, m: &M, vars: &[Ty]) -> Result<Ty, Broken<KeyBroken>> {
    let building = |e: SolveError| harness("building a term", e);
    let k = match m {
        M::Var(v) => return Ok(vars[*v]),
        M::Bool => TyKind::Bool,
        M::U8 => TyKind::Uint(UintTy::U8),
        M::Tuple(k) => {
            let items = k.iter().map(|c| build(tys, c, vars)).collect::<Result<Vec<_>, _>>()?;
            TyKind::Tuple(tys.mk_list(&items).map_err(building)?)
        }
        M::Adt(d, k) => {
            let items = k.iter().map(|c| build(tys, c, vars)).collect::<Result<Vec<_>, _>>()?;
            let l = if items.is_empty() { List::EMPTY } else { tys.mk_list(&items).map_err(building)? };
            TyKind::Adt(Def(0x4b00 + u128::from(*d)), l)
        }
        M::Ref(k) => {
            let p = build(tys, k, vars)?;
            let r = tys.mk(TyKind::ReStatic).map_err(building)?;
            TyKind::Ref(r, p, Mutbl::Not)
        }
        M::Slice(k) => TyKind::Slice(build(tys, k, vars)?),
    };
    tys.mk(k).map_err(building)
}

/// The invariant the keys break.
#[derive(Debug)]
enum KeyBroken {
    /// The keys' equality is not the terms' equality up to renaming.
    Disagree { keys_equal: bool, a: String, b: String },
}

impl core::fmt::Display for KeyBroken {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            KeyBroken::Disagree { keys_equal, a, b } => {
                write!(f, "keys equal: {keys_equal}, equal up to renaming: {} ({a} / {b})", a == b)
            }
        }
    }
}

blaze_sim::plants! {
    /// The canonicaliser bugs this property must catch.
    enum KeyPlant breaks KeyBroken {
        /// `Canon` as the solver uses it: cleared between forms.
        None,
        /// The second key is written with the first's `Canon` not cleared: its variables are
        /// numbered after the first form's (or as the first form's arena variables were).
        SharedCanon => KeyBroken::Disagree { .. },
    }
}

/// One case: `a` over variables made after `junk` unrelated ones, in index order; `b` either
/// `a` with its variables permuted or a term drawn on its own, over fresh variables made after
/// more unrelated ones and in a shuffled order.
fn keys_case(tape: &Tape, plant: KeyPlant) -> Result<(), Broken<KeyBroken>> {
    let alloc = blaze_own::testing::heap().alloc();
    let nvars = 1 + tape.index(4, "vars");
    let ma = draw(tape, 3, nvars);
    let mb = if tape.coin("rename") {
        let mut perm: Vec<usize> = (0..nvars).collect();
        tape.shuffle(&mut perm, "perm");
        rename(&ma, &perm)
    } else {
        draw(tape, 3, nvars)
    };
    let mut tys = TestTys::new();
    let fresh = |tys: &mut TestTys| -> Result<Ty, Broken<KeyBroken>> {
        tys.fresh(VarKind::Ty).map_err(|e| harness("a fresh variable", e))
    };
    for _ in 0..tape.index(3, "junk before a") {
        fresh(&mut tys)?;
    }
    let mut a_vars = Vec::with_capacity(nvars);
    for _ in 0..nvars {
        a_vars.push(fresh(&mut tys)?);
    }
    for _ in 0..tape.index(3, "junk before b") {
        fresh(&mut tys)?;
    }
    let mut order: Vec<usize> = (0..nvars).collect();
    tape.shuffle(&mut order, "b's variable order");
    let mut b_vars = alloc::vec![Ty::NONE; nvars];
    for &v in &order {
        b_vars[v] = fresh(&mut tys)?;
    }
    let ta = build(&mut tys, &ma, &a_vars)?;
    let tb = build(&mut tys, &mb, &b_vars)?;

    let mut canon = Canon::new_in(alloc);
    let mut ka = guard(cap::Vec::new(), alloc);
    let mut kb = guard(cap::Vec::new(), alloc);
    with alloc = alloc { canon.term_into(&tys, &mut ka.0, ta) }.map_err(|e| harness("canonicalising a", e))?;
    if plant != KeyPlant::SharedCanon {
        canon.clear();
    }
    with alloc = alloc { canon.term_into(&tys, &mut kb.0, tb) }.map_err(|e| harness("canonicalising b", e))?;

    let keys_equal = ka.0.as_slice() == kb.0.as_slice();
    let (a, b) = (shown(&ma), shown(&mb));
    if keys_equal != (a == b) {
        return Err(Broken::Oracle(KeyBroken::Disagree { keys_equal, a, b }));
    }
    Ok(())
}

/// The invariant: `Canon::term`'s keys of two terms are equal exactly when the terms are equal
/// up to a one-to-one renaming of their inference variables.
///
/// Prints `blaze-sim: <this file>:<line>: 400 cases, <n> choices`.
#[test]
fn canonical_keys_are_equal_exactly_up_to_renaming() {
    check(Config::cases(400), |tape| keys_case(tape, KeyPlant::None));
}

/// The control: the clean run passes, and `KeyPlant::SharedCanon` (the second form numbered
/// after the first's variables) is caught as `KeyBroken::Disagree`.
#[test]
fn the_oracle_catches_a_canon_not_cleared_between_forms() {
    controls(Config::cases(400), |tape, plant: KeyPlant| keys_case(tape, plant));
}

#[test]
fn gat_import_keeps_separate_lifetime_and_type_const_ordinals() -> Result<(), SolveError> {
    use crate::facts::Portable;
    use crate::fold::{Inst, Scratch, import, import_slice};

    let mut tys = TestTys::new();
    let mut scratch = Scratch::new_in(blaze_own::testing::heap().alloc());
    let a = tys.mk(TyKind::ReStatic)?;
    let t = tys.mk(TyKind::Bool)?;
    let b = tys.mk(TyKind::ReParam(3))?;
    let n = tys.fresh(VarKind::Const)?;
    let nodes = [TyKind::ReParam(0), TyKind::Param(0), TyKind::ReParam(1), TyKind::ConstParam(1)];
    let p = Portable { nodes: &nodes, lists: &[] };
    let inst = Inst { args: &[a, t, b, n], bound: &[] };
    let mut out = [Ty::NONE; 4];
    let roots = [Ty(0), Ty(1), Ty(2), Ty(3)];
    import_slice(&mut tys, &mut scratch, p, &roots, inst, &mut out, core::panic::Location::caller())?;
    assert_eq!(out, [a, t, b, n]);
    for (root, expected) in roots.into_iter().zip(out) {
        assert_eq!(import(&mut tys, &mut scratch, p, root, inst)?, expected);
    }
    Ok(())
}

#[test]
fn associated_const_predicates_check_the_normalized_value() -> Result<(), crate::Stop> {
    use crate::assembly::{Clause, Goal};
    use crate::eval::{Answer, Solver};
    use crate::term::{AliasKind, Pred, Rigid, TypingMode, ValTy};
    use crate::testing::parse::parse_file;
    use crate::testing::world::{World, def_of};

    let file = match parse_file("lang(sized) trait Sized\ntrait Count { const N: usize; }\nimpl Count for bool { const N: usize = {7}; }") {
        Ok(file) => file,
        Err(e) => panic!("const declarations: {e}"),
    };
    let decls: Vec<_> = file.decls.iter().map(|(line, decl)| (*line, decl)).collect();
    let facts = match World::build(&decls) {
        Ok(world) => world,
        Err(e) => panic!("const world: {e}"),
    };
    let alloc = blaze_own::testing::heap().alloc();
    let mut solver = Solver::new_in(alloc);
    let mut reads = OwnVec::new_in(alloc);
    let mut tys = TestTys::new();
    let boolean = tys.mk(TyKind::Bool)?;
    let size = tys.mk(TyKind::Uint(UintTy::Usize))?;
    let args = tys.mk_list(&[boolean])?;
    let item = def_of("assoc", "Count::N");
    let alias = tys.mk(TyKind::Alias(Rigid::No, AliasKind::Const, item, args))?;
    let rigid = tys.mk(TyKind::Alias(Rigid::Yes, AliasKind::Const, item, args))?;
    let seven = tys.mk(TyKind::ConstValue(ValTy::USIZE, 7))?;
    let byte = tys.mk(TyKind::ConstValue(ValTy::Uint(UintTy::U8), 7))?;
    let param = tys.mk(TyKind::ConstParam(0))?;
    let invalid = Pred::ConstArgHasType { ct: param, ty: seven };
    let env = solver.env(&mut tys, &facts, &[Clause { pred: invalid, bound: 0 }], &mut reads)?;
    for (pred, expected) in [
        (Pred::ConstEvaluatable(alias), Answer::Yes),
        (Pred::ConstEvaluatable(rigid), Answer::Maybe(crate::Certainty::Ambiguous)),
        (Pred::ConstArgHasType { ct: alias, ty: size }, Answer::Yes),
        (Pred::ConstArgHasType { ct: alias, ty: boolean }, Answer::No),
        (Pred::Eq { a: alias, b: seven }, Answer::Yes),
        (Pred::Eq { a: alias, b: byte }, Answer::No),
        (invalid, Answer::No),
    ] {
        let goal = Goal { env, pred, bound: 0 };
        let answer = solver.evaluate(&mut tys, &facts, TypingMode::Analysis, goal, &mut reads)?;
        assert_eq!(answer, expected, "{pred:?}");
    }
    Ok(())
}

#[test]
fn canonical_keys_reject_invalid_integer_and_const_widths() -> Result<(), SolveError> {
    use core::num::NonZeroU8;
    use crate::term::{IntTy, ValTy};

    let alloc = blaze_own::testing::heap().alloc();
    let mut tys = TestTys::new();
    let mut canon = Canon::new_in(alloc);
    let mut words = guard(cap::Vec::new(), alloc);
    let Some(width) = NonZeroU8::new(129) else { panic!("129 is nonzero") };
    let Some(u1) = UintTy::bits(1) else { panic!("u1 is valid") };
    let signed = ValTy::Int(IntTy::Bits(width));
    let unsigned = ValTy::Uint(u1);
    assert_eq!(signed.code(), unsigned.code());
    for bits in [8, 128, 129, 255] {
        let Some(w) = NonZeroU8::new(bits) else { panic!("expected a nonzero width") };
        for kind in [
            TyKind::Int(IntTy::Bits(w)),
            TyKind::Uint(UintTy::Bits(w)),
            TyKind::ConstValue(ValTy::Int(IntTy::Bits(w)), 1),
            TyKind::ConstValue(ValTy::Uint(UintTy::Bits(w)), 1),
        ] {
            let bad = tys.mk(kind)?;
            let result = with alloc = alloc { canon.term_into(&tys, &mut words.0, bad) };
            assert!(matches!(result, Err(SolveError::Malformed(_))));
            assert!(words.0.is_empty());
        }
    }
    let Some(i127) = IntTy::bits(127) else { panic!("i127 is valid") };
    let Some(u127) = UintTy::bits(127) else { panic!("u127 is valid") };
    for kind in [
        TyKind::Int(i127),
        TyKind::Uint(u127),
        TyKind::ConstValue(unsigned, 1),
    ] {
        let valid = tys.mk(kind)?;
        with alloc = alloc { canon.term_into(&tys, &mut words.0, valid) }?;
        canon.clear();
        words.0.clear();
    }
    Ok(())
}
