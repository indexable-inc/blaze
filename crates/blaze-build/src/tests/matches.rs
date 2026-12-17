//! Matches by tests (walk/matches.rs): a reference to a tuple, a `char`, ranges, slice
//! patterns, nested or-patterns, guards, `x @ ..`; built from a body the checker types, run
//! natively, the result compared.

use super::{
    Alloc, Arm, BinOp, BindAnn, BodyBuf, CtorKind, Expr, ExprId, FieldPat, Global, IntSuffix, Intrinsic, ItemKey,
    List, Lit, MAIN, Mutbl, Name, PNode, Pat, PatId, PortableTys, ReprAttrs, SU32, Stmt, TestWorld, Ty, U32, U8,
    UNIT, USIZE, UintTy, build, build_instance, g_lit, g_world, record, variant_pat,
};
#[cfg(target_arch = "aarch64")]
use super::{
    DROPPED, DROP_IN_PLACE, G_DROP, InferCtx, Needs, Outcome, Subst, TestAdts, host_address, host_bounds,
    host_g_drop, run_native, run_native_with,
};

const PACKET: ItemKey = ItemKey(43);
const WRAPPER: ItemKey = ItemKey(41);
const OUTER: ItemKey = ItemKey(42);
const UNWRAP_PAIR: ItemKey = ItemKey(7);

/// A binding with no annotation: the default binding mode applies.
fn plain(b: &mut BodyBuf, name: &str) -> PatId {
    b.pat(Pat::Bind { ann: BindAnn { by_ref: None, mutable: false }, name: Name::of(name), sub: None, ty: None })
}

fn char_pat(b: &mut BodyBuf, c: char) -> PatId {
    let p = b.pat(Pat::Lit(Lit::Char));
    with alloc = blaze_own::testing::heap().alloc() {
        b.pat_lits.0.push((p, u128::from(u32::from(c))));
    }
    p
}

fn range(b: &mut BodyBuf, lo: PatId, hi: PatId) -> PatId {
    b.pat(Pat::Range { lo: Some(lo), hi: Some(hi), inclusive: true })
}

fn or(b: &mut BodyBuf, alts: &[PatId]) -> PatId {
    let alts = b.pats_list(alts);
    b.pat(Pat::Or { alts })
}

fn tuple_pat(b: &mut BodyBuf, elems: &[PatId]) -> PatId {
    let elems = b.pats_list(elems);
    b.pat(Pat::Tuple { elems, rest: None })
}

fn slice_pat(b: &mut BodyBuf, elems: &[PatId], rest: Option<u32>) -> PatId {
    let elems = b.pats_list(elems);
    b.pat(Pat::Slice { elems, rest })
}

fn deref(b: &mut BodyBuf, p: PatId) -> ExprId {
    let e = b.local(p);
    b.e(Expr::Unary { op: blaze_typeck::UnOp::Deref, operand: e })
}

fn arms(b: &mut BodyBuf, list: &[(PatId, Option<ExprId>, ExprId)]) -> List {
    let Ok(start) = u32::try_from(b.arms.0.len()) else { panic!("fixture index") };
    for &(pat, guard, body) in list {
        with alloc = blaze_own::testing::heap().alloc() {
            b.arms.0.push(Arm { pat, guard, body });
        }
    }
    let Ok(len) = u32::try_from(list.len()) else { panic!("fixture index") };
    List { start, len }
}

/// The Reference, "Match expressions": "the first arm whose pattern matches (and whose guard,
/// if any, is true) is taken"; "Binding modes": "Each time a reference is matched using a
/// non-reference pattern, it will automatically dereference the value and update the default
/// binding mode. References will set the default binding mode to `ref`"; "Range patterns": "An
/// inclusive range pattern matches all values from the lower bound up to and including the
/// upper bound"; "Slice patterns" with `..` and `x @ ..`. The arms overlap, so a wrong order
/// or a guard that does not fall through gives another number.
/// ```text
/// enum E { P(u32), Q }
/// fn main() -> u32 {
///     let t = (3u32, 'q');
///     let a: u32 = match &t {
///         (0..=2, _) => 10,
///         (n, 'a'..='z') if *n == 4 => 20,   // the guard fails: falls to the next arm
///         (n, 'p' | 'q') => *n * 100,        // 300; `n: &u32`
///         _ => 7,
///     };
///     let arr = [5u8, 6, 9];
///     let s: &[u8] = &arr;
///     let c: u32 = match s {
///         [] => 1,
///         [_] => 2,
///         [first, .., _] if *first == 6 => 3,
///         [first, rest @ ..] => match rest { [x, y] => *first as u32 * 100 + *x as u32 * 10 + *y as u32, _ => 4 },
///     };                                      // 569
///     let e = E::P(7);
///     let d: u32 = match e { E::P(0..=5) => 1, E::P(6 | 7) => 2, E::P(_) => 3, E::Q => 4 };
///     a * 10000 + c * 10 + d                  // 3_005_692
/// }
/// ```
#[test]
fn tuples_refs_chars_ranges_slices_and_ors_match_in_order() {
    let mut w = TestWorld::new();
    w.func(1, "main", &[], U32);
    w.enum_(40, &[("P", CtorKind::Tuple, &[("0", U32)]), ("Q", CtorKind::Unit, &[])]);
    let mut b = BodyBuf::new();
    let Ok(u32_ty) = b.types.intern(U32) else { panic!("a type interns") };
    let Ok(u8_ty) = b.types.intern(U8) else { panic!("a type interns") };
    let Ok(slice) = b.types.intern(PNode::Slice(u8_ty)) else { panic!("a type interns") };
    let Ok(ref_slice) = b.types.intern(PNode::Ref(Mutbl::Not, slice)) else { panic!("a type interns") };
    let cast = |b: &mut BodyBuf, x: ExprId| b.e(Expr::Cast { operand: x, ty: u32_ty });
    let mut stmts: Vec<Stmt, Global> = Vec::new_in(Global);

    // let t = (3u32, 'q'); let a: u32 = match &t { .. };
    let t = b.bind("t");
    let three = b.int(3, Some(IntSuffix::Uint(UintTy::U32)));
    let q = b.e(Expr::Lit(Lit::Char));
    with alloc = blaze_own::testing::heap().alloc() {
        b.lits.0.push((q, u128::from(u32::from('q'))));
    }
    let t_init = b.tuple(&[three, q]);
    stmts.push(Stmt::Let { pat: t, ty: None, init: Some(t_init), else_: None });
    let (lo, hi) = (b.pat_int(0), b.pat_int(2));
    let r = range(&mut b, lo, hi);
    let w0 = b.pat(Pat::Wild);
    let p1 = tuple_pat(&mut b, &[r, w0]);
    let n2 = plain(&mut b, "n");
    let (ca, cz) = (char_pat(&mut b, 'a'), char_pat(&mut b, 'z'));
    let rc = range(&mut b, ca, cz);
    let p2 = tuple_pat(&mut b, &[n2, rc]);
    let n2e = deref(&mut b, n2);
    let four = b.int(4, None);
    let g2 = b.bin(BinOp::Eq, n2e, four);
    let n3 = plain(&mut b, "n");
    let (cp, cq) = (char_pat(&mut b, 'p'), char_pat(&mut b, 'q'));
    let pq = or(&mut b, &[cp, cq]);
    let p3 = tuple_pat(&mut b, &[n3, pq]);
    let n3e = deref(&mut b, n3);
    let hundred = b.int(100, None);
    let body3 = b.bin(BinOp::Mul, n3e, hundred);
    let p4 = b.pat(Pat::Wild);
    let (b1, b2, b4) = (b.int(10, None), b.int(20, None), b.int(7, None));
    let list = arms(&mut b, &[(p1, None, b1), (p2, Some(g2), b2), (p3, None, body3), (p4, None, b4)]);
    let te = b.local(t);
    let rt = b.e(Expr::Ref { mutbl: Mutbl::Not, operand: te });
    let ma = b.e(Expr::Match { scrutinee: rt, arms: list });
    let a = b.bind("a");
    stmts.push(Stmt::Let { pat: a, ty: Some(u32_ty), init: Some(ma), else_: None });

    // let arr = [5u8, 6, 9]; let s: &[u8] = &arr; let c: u32 = match s { .. };
    let arr = b.bind("arr");
    let (e5, e6, e9) = (b.int(5, None), b.int(6, None), b.int(9, None));
    let arr_init = b.array(&[e5, e6, e9]);
    stmts.push(Stmt::Let { pat: arr, ty: None, init: Some(arr_init), else_: None });
    let s = b.bind("s");
    let arr_e = b.local(arr);
    let s_init = b.e(Expr::Ref { mutbl: Mutbl::Not, operand: arr_e });
    stmts.push(Stmt::Let { pat: s, ty: Some(ref_slice), init: Some(s_init), else_: None });
    let q1 = slice_pat(&mut b, &[], None);
    let w1 = b.pat(Pat::Wild);
    let q2 = slice_pat(&mut b, &[w1], None);
    let (f3, dots, w3) = (plain(&mut b, "first"), b.pat(Pat::Wild), b.pat(Pat::Wild));
    let q3 = slice_pat(&mut b, &[f3, dots, w3], Some(1));
    let f3e = deref(&mut b, f3);
    let six = b.int(6, None);
    let g3 = b.bin(BinOp::Eq, f3e, six);
    let (f4, rest) = (plain(&mut b, "first"), plain(&mut b, "rest"));
    let q4 = slice_pat(&mut b, &[f4, rest], Some(1));
    // match rest { [x, y] => .., _ => 4 }
    let (x, y) = (plain(&mut b, "x"), plain(&mut b, "y"));
    let xy = slice_pat(&mut b, &[x, y], None);
    let f4e = deref(&mut b, f4);
    let f4e = cast(&mut b, f4e);
    let k = b.int(100, None);
    let f4k = b.bin(BinOp::Mul, f4e, k);
    let xe = deref(&mut b, x);
    let xe = cast(&mut b, xe);
    let k = b.int(10, None);
    let xk = b.bin(BinOp::Mul, xe, k);
    let ye = deref(&mut b, y);
    let ye = cast(&mut b, ye);
    let sum = b.bin(BinOp::Add, f4k, xk);
    let sum = b.bin(BinOp::Add, sum, ye);
    let w5 = b.pat(Pat::Wild);
    let four = b.int(4, None);
    let inner = arms(&mut b, &[(xy, None, sum), (w5, None, four)]);
    let rest_e = b.local(rest);
    let body4 = b.e(Expr::Match { scrutinee: rest_e, arms: inner });
    let (c1, c2, c3) = (b.int(1, None), b.int(2, None), b.int(3, None));
    let list = arms(&mut b, &[(q1, None, c1), (q2, None, c2), (q3, Some(g3), c3), (q4, None, body4)]);
    let s_e = b.local(s);
    let mc = b.e(Expr::Match { scrutinee: s_e, arms: list });
    let c = b.bind("c");
    stmts.push(Stmt::Let { pat: c, ty: Some(u32_ty), init: Some(mc), else_: None });

    // let e = E::P(7); let d: u32 = match e { .. };
    let e = b.bind("e");
    let seven = b.int(7, None);
    let e_init = b.call("P", &[seven]);
    stmts.push(Stmt::Let { pat: e, ty: None, init: Some(e_init), else_: None });
    let (lo, hi) = (b.pat_int(0), b.pat_int(5));
    let r = range(&mut b, lo, hi);
    let v1 = variant_pat(&mut b, "P", &[r]);
    let (six, seven) = (b.pat_int(6), b.pat_int(7));
    let o = or(&mut b, &[six, seven]);
    let v2 = variant_pat(&mut b, "P", &[o]);
    let w6 = b.pat(Pat::Wild);
    let v3 = variant_pat(&mut b, "P", &[w6]);
    let qp = b.path("Q");
    let v4 = b.pat(Pat::Path(qp));
    let (d1, d2, d3, d4) = (b.int(1, None), b.int(2, None), b.int(3, None), b.int(4, None));
    let list = arms(&mut b, &[(v1, None, d1), (v2, None, d2), (v3, None, d3), (v4, None, d4)]);
    let e_e = b.local(e);
    let md = b.e(Expr::Match { scrutinee: e_e, arms: list });
    let d = b.bind("d");
    stmts.push(Stmt::Let { pat: d, ty: Some(u32_ty), init: Some(md), else_: None });

    let (a_e, c_e, d_e) = (b.local(a), b.local(c), b.local(d));
    let k = b.int(10000, None);
    let a_k = b.bin(BinOp::Mul, a_e, k);
    let k = b.int(10, None);
    let c_k = b.bin(BinOp::Mul, c_e, k);
    let sum = b.bin(BinOp::Add, a_k, c_k);
    let sum = b.bin(BinOp::Add, sum, d_e);
    let root = b.block(&stmts, Some(sum));
    let built = build(&w, &b, root).unwrap_or_else(|e| panic!("{e}"));
    #[cfg(target_arch = "aarch64")]
    assert_eq!(blaze_own::blaze_int::Cast::<u64, u32>::truncate(run_native(&[(MAIN, &built)])), 3_005_692);
    let _ = built;
}

fn f64_expr(b: &mut BodyBuf, x: f64) -> ExprId {
    let e = b.e(Expr::Lit(Lit::Float(Some(blaze_typeck::FloatTy::F64))));
    with alloc = blaze_own::testing::heap().alloc() {
        b.lits.0.push((e, u128::from(x.to_bits())));
    }
    e
}

/// A float literal pattern of `bits` (tests.rs `float_pat` reads `pat_lits`).
fn f64_pat(b: &mut BodyBuf, bits: u64) -> PatId {
    let p = b.pat(Pat::Lit(Lit::Float(Some(blaze_typeck::FloatTy::F64))));
    with alloc = blaze_own::testing::heap().alloc() {
        b.pat_lits.0.push((p, u128::from(bits)));
    }
    p
}

fn str_pat(b: &mut BodyBuf, text: &'static str) -> PatId {
    let p = b.pat(Pat::Lit(Lit::Str));
    with alloc = blaze_own::testing::heap().alloc() {
        b.pat_strs.0.push((p, text));
    }
    p
}

fn str_expr(b: &mut BodyBuf, text: &'static str) -> ExprId {
    let e = b.e(Expr::Lit(Lit::Str));
    with alloc = blaze_own::testing::heap().alloc() {
        b.strs.0.push((e, text));
    }
    e
}

/// walk/matches/forms.rs. The Reference, "Or-patterns": every alternative binds the same
/// names at the same types, and the first alternative whose tests pass binds them; "Path
/// patterns": a path to a constant is refutable, compared with the constant's value;
/// "Literal patterns": "Literal patterns match exactly the same value as what is created by
/// the literal", a float compared as `==` compares (IEEE 754: a NaN equals nothing, `-0.0 ==
/// 0.0`), a string by its bytes. (These quotes are from memory: no copy of the Reference was
/// reachable from this lane.) The NaN arm stands for a pattern of NaN's bits, which the
/// language refuses as a constant pattern; built, it must still never match.
/// ```text
/// const K: u32 = 5;
/// fn main() -> u32 {
///     let t = (7u32, 1u32);
///     let a: u32 = match t { (1, n) | (n, 1) => n, _ => 9 };          // 7: the second alternative
///     let c1: u32 = match 6u32 { K => 10, _ => 20 };                   // 20
///     let c2: u32 = match 5u32 { K => 1, _ => 2 };                     // 1
///     let n = 0.0f64 / 0.0;
///     let z = -0.0f64;
///     let f1: u32 = match n { <NaN's bits> => 1, 0.0 => 2, _ => 3 };   // 3
///     let f2: u32 = match z { 0.0 => 4, _ => 5 };                      // 4
///     let s = "ab";
///     let g1: u32 = match s { "ac" => 1, "abc" => 2, "ab" => 3, _ => 4 };            // 3
///     let s2 = "0123456789";
///     let g2: u32 = match s2 { "0123456788" => 1, "0123456789" => 2, _ => 3 };      // 2
///     a * 1_000_000 + (c1 + c2) * 10_000 + (f1 * 10 + f2) * 100 + g1 * 10 + g2
/// }   // 7_000_000 + 210_000 + 3_400 + 32 = 7_213_432
/// ```
/// Each wrong reading gives another number: the binding read from the first alternative's
/// place (`a` 1) or its slot left unwritten (`a` 0 or garbage); a constant as a catch-all
/// binding (`c1` 10: 7_113_432); NaN equal to a NaN pattern by bits or by an unordered
/// compare (`f1` 1: 7_211_432); `-0.0` compared by bits (`f2` 5: 7_213_532); a string of
/// equal length and other bytes matching (`g1` 1: 7_213_412; `g2` 1, a word compare that
/// skips the tail: 7_213_431).
#[test]
fn binding_ors_consts_floats_and_strings_match_by_value() {
    let mut w = TestWorld::new();
    w.func(1, "main", &[], U32);
    w.func(30, "K", &[], U32);
    w.consts.push((ItemKey(30), Some(record(&[5, 0, 0, 0], 2))));
    let mut b = BodyBuf::new();
    let Ok(u32_ty) = b.types.intern(U32) else { panic!("a type interns") };
    let mut stmts: Vec<Stmt, Global> = Vec::new_in(Global);
    let let_u32 =|b: &mut BodyBuf, stmts: &mut Vec<Stmt, Global>, name: &str, init: ExprId| -> PatId {
        let p = b.bind(name);
        stmts.push(Stmt::Let { pat: p, ty: Some(u32_ty), init: Some(init), else_: None });
        p
    };

    // let t = (7u32, 1u32); let a: u32 = match t { (1, n) | (n, 1) => n, _ => 9 };
    let t = b.bind("t");
    let (seven, one_) = (b.int(7, SU32), b.int(1, SU32));
    let t_init = b.tuple(&[seven, one_]);
    stmts.push(Stmt::Let { pat: t, ty: None, init: Some(t_init), else_: None });
    let (k1, n1) = (b.pat_int(1), plain(&mut b, "n"));
    let alt1 = tuple_pat(&mut b, &[k1, n1]);
    let (n2, k2) = (plain(&mut b, "n"), b.pat_int(1));
    let alt2 = tuple_pat(&mut b, &[n2, k2]);
    let o = or(&mut b, &[alt1, alt2]);
    // A use of `n` resolves to its first binding (blaze-zir body/machine.rs `activate`).
    let n_e = b.local(n1);
    let w0 = b.pat(Pat::Wild);
    let nine = b.int(9, None);
    let list = arms(&mut b, &[(o, None, n_e), (w0, None, nine)]);
    let t_e = b.local(t);
    let ma = b.e(Expr::Match { scrutinee: t_e, arms: list });
    let a = let_u32(&mut b, &mut stmts, "a", ma);

    // match 6u32 { K => 10, _ => 20 } and match 5u32 { K => 1, _ => 2 }
    let const_match =|b: &mut BodyBuf, x: u128, hit: u128, miss: u128| -> ExprId {
        let s = b.int(x, SU32);
        let kp = b.path("K");
        let kpat = b.pat(Pat::Path(kp));
        let wp = b.pat(Pat::Wild);
        let (h, m) = (b.int(hit, None), b.int(miss, None));
        let list = arms(b, &[(kpat, None, h), (wp, None, m)]);
        b.e(Expr::Match { scrutinee: s, arms: list })
    };
    let m1 = const_match(&mut b, 6, 10, 20);
    let c1 = let_u32(&mut b, &mut stmts, "c1", m1);
    let m2 = const_match(&mut b, 5, 1, 2);
    let c2 = let_u32(&mut b, &mut stmts, "c2", m2);

    // let n = 0.0f64 / 0.0; let z = -0.0f64;
    let n = b.bind("n");
    let (z1, z2) = (f64_expr(&mut b, 0.0), f64_expr(&mut b, 0.0));
    let n_init = b.bin(BinOp::Div, z1, z2);
    stmts.push(Stmt::Let { pat: n, ty: None, init: Some(n_init), else_: None });
    let z = b.bind("z");
    let zero = f64_expr(&mut b, 0.0);
    let z_init = b.e(Expr::Unary { op: blaze_typeck::UnOp::Neg, operand: zero });
    stmts.push(Stmt::Let { pat: z, ty: None, init: Some(z_init), else_: None });
    // match n { <NaN> => 1, 0.0 => 2, _ => 3 }
    let (pn, p0, wn) = (f64_pat(&mut b, f64::NAN.to_bits()), f64_pat(&mut b, 0.0f64.to_bits()), b.pat(Pat::Wild));
    let (r1, r2, r3) = (b.int(1, None), b.int(2, None), b.int(3, None));
    let list = arms(&mut b, &[(pn, None, r1), (p0, None, r2), (wn, None, r3)]);
    let n_e = b.local(n);
    let mf1 = b.e(Expr::Match { scrutinee: n_e, arms: list });
    let f1 = let_u32(&mut b, &mut stmts, "f1", mf1);
    // match z { 0.0 => 4, _ => 5 }
    let (pz, wz) = (f64_pat(&mut b, 0.0f64.to_bits()), b.pat(Pat::Wild));
    let (r4, r5) = (b.int(4, None), b.int(5, None));
    let list = arms(&mut b, &[(pz, None, r4), (wz, None, r5)]);
    let z_e = b.local(z);
    let mf2 = b.e(Expr::Match { scrutinee: z_e, arms: list });
    let f2 = let_u32(&mut b, &mut stmts, "f2", mf2);

    // let s = "ab"; match s { "ac" => 1, "abc" => 2, "ab" => 3, _ => 4 }
    let s = b.bind("s");
    let s_init = str_expr(&mut b, "ab");
    stmts.push(Stmt::Let { pat: s, ty: None, init: Some(s_init), else_: None });
    let (q1, q2, q3, q4) = (str_pat(&mut b, "ac"), str_pat(&mut b, "abc"), str_pat(&mut b, "ab"), b.pat(Pat::Wild));
    let (r1, r2, r3, r4) = (b.int(1, None), b.int(2, None), b.int(3, None), b.int(4, None));
    let list = arms(&mut b, &[(q1, None, r1), (q2, None, r2), (q3, None, r3), (q4, None, r4)]);
    let s_e = b.local(s);
    let mg1 = b.e(Expr::Match { scrutinee: s_e, arms: list });
    let g1 = let_u32(&mut b, &mut stmts, "g1", mg1);
    // let s2 = "0123456789"; match s2 { "0123456788" => 1, "0123456789" => 2, _ => 3 }
    let s2 = b.bind("s2");
    let s2_init = str_expr(&mut b, "0123456789");
    stmts.push(Stmt::Let { pat: s2, ty: None, init: Some(s2_init), else_: None });
    let (q1, q2, q3) = (str_pat(&mut b, "0123456788"), str_pat(&mut b, "0123456789"), b.pat(Pat::Wild));
    let (r1, r2, r3) = (b.int(1, None), b.int(2, None), b.int(3, None));
    let list = arms(&mut b, &[(q1, None, r1), (q2, None, r2), (q3, None, r3)]);
    let s2_e = b.local(s2);
    let mg2 = b.e(Expr::Match { scrutinee: s2_e, arms: list });
    let g2 = let_u32(&mut b, &mut stmts, "g2", mg2);

    // a * 1_000_000 + (c1 + c2) * 10_000 + (f1 * 10 + f2) * 100 + g1 * 10 + g2
    let times = |b: &mut BodyBuf, x: ExprId, k: u128| {
        let k = b.int(k, None);
        b.bin(BinOp::Mul, x, k)
    };
    let a_e = b.local(a);
    let a_k = times(&mut b, a_e, 1_000_000);
    let (c1_e, c2_e) = (b.local(c1), b.local(c2));
    let c = b.bin(BinOp::Add, c1_e, c2_e);
    let c_k = times(&mut b, c, 10_000);
    let (f1_e, f2_e) = (b.local(f1), b.local(f2));
    let f1_k = times(&mut b, f1_e, 10);
    let f = b.bin(BinOp::Add, f1_k, f2_e);
    let f_k = times(&mut b, f, 100);
    let (g1_e, g2_e) = (b.local(g1), b.local(g2));
    let g1_k = times(&mut b, g1_e, 10);
    let g = b.bin(BinOp::Add, g1_k, g2_e);
    let sum = b.bin(BinOp::Add, a_k, c_k);
    let sum = b.bin(BinOp::Add, sum, f_k);
    let sum = b.bin(BinOp::Add, sum, g);
    let root = b.block(&stmts, Some(sum));
    let built = build(&w, &b, root).unwrap_or_else(|e| panic!("{e}"));
    #[cfg(target_arch = "aarch64")]
    assert_eq!(blaze_own::blaze_int::Cast::<u64, u32>::truncate(run_native(&[(MAIN, &built)])), 7_213_432);
    let _ = built;
}

/// Moves out of a match by tests' scrutinee (walk/moves.rs). The Reference, "Identifier
/// patterns": "By default, identifier patterns bind a variable to a copy of or move from the
/// matched value depending on whether the matched value implements `Copy`"; "Destructors":
/// "If a variable has been partially initialized, only its initialized fields are dropped";
/// "The fields of a tuple are dropped in order"; a scope's variables "in reverse order of
/// declaration"; "Temporary scopes": the temporary scope of an expression is the smallest of a
/// list that does not name a `match` scrutinee, so a temporary scrutinee lives to the end of
/// its statement. A tuple of three droppable fields (`G` appends its `x` when dropped) and a
/// selector; the second arm moves the first `G` out and returns it, the first moves none:
/// ```text
/// fn main() {                                             // sel = 1          sel = 0
///     let t = (sel, G { x: 1 }, G { x: 2 }, G { x: 3 });
///     let r = match t { (0, _, _, _) => G { x: 7 }, (_, a, _, _) => a };
///     let k = G { x: 9 };
/// }   // k, r, then what is left of t, field by field:      9, 1, 2, 3       9, 7, 1, 2, 3
/// fn main() {
///     let r = match (sel, G { x: 1 }, G { x: 2 }, G { x: 3 }) { /* the same arms */ };
///     // the temporary's rest drops here, at the `let`'s end:  2, 3             1, 2, 3
///     let k = G { x: 9 };
/// }   // then k and r:                                      9, 1             9, 7
/// ```
/// A double drop (the scrutinee dropped whole after the move) gives `9, 1, 1, 2, 3`; a missed
/// drop (the rest never dropped, or the moved part only) gives a shorter list; a temporary held
/// to the block's end gives `9, 1, 2, 3`. Only `G`'s glue is given: the rest drops field by
/// field. Prints nothing; passes as "test ... ok".
#[test]
fn a_match_by_tests_moves_a_part_out_and_drops_the_rest_once() {
    let mut w = TestWorld::new();
    w.func(1, "main", &[], UNIT);
    let g = g_world(&mut w);
    let cases: [(bool, u128, &[i32]); 4] =
        [(false, 1, &[9, 1, 2, 3]), (false, 0, &[9, 7, 1, 2, 3]), (true, 1, &[2, 3, 9, 1]), (true, 0, &[1, 2, 3, 9, 7])];
    for (temp, sel, want) in cases {
        let mut b = BodyBuf::new();
        let mut stmts: Vec<Stmt, Global> = Vec::new_in(Global);
        let s = b.int(sel, None);
        let (g1, g2, g3) = (g_lit(&mut b, 1), g_lit(&mut b, 2), g_lit(&mut b, 3));
        let value = b.tuple(&[s, g1, g2, g3]);
        let scrutinee = if temp {
            value
        } else {
            let t = b.bind("t");
            stmts.push(Stmt::Let { pat: t, ty: None, init: Some(value), else_: None });
            b.local(t)
        };
        let zero = b.pat_int(0);
        let (w1, w2, w3) = (b.pat(Pat::Wild), b.pat(Pat::Wild), b.pat(Pat::Wild));
        let p0 = tuple_pat(&mut b, &[zero, w1, w2, w3]);
        let g7 = g_lit(&mut b, 7);
        let a = plain(&mut b, "a");
        let (v0, v2, v3) = (b.pat(Pat::Wild), b.pat(Pat::Wild), b.pat(Pat::Wild));
        let p1 = tuple_pat(&mut b, &[v0, a, v2, v3]);
        let a_e = b.local(a);
        let list = arms(&mut b, &[(p0, None, g7), (p1, None, a_e)]);
        let m = b.e(Expr::Match { scrutinee, arms: list });
        let r = b.bind("r");
        stmts.push(Stmt::Let { pat: r, ty: None, init: Some(m), else_: None });
        let k = b.bind("k");
        let k_init = g_lit(&mut b, 9);
        stmts.push(Stmt::Let { pat: k, ty: None, init: Some(k_init), else_: None });
        let root = b.block(&stmts, None);
        let mut ground = PortableTys::new_in(Alloc::global());
        let main = build_instance(&w, &b, MAIN, root, &[], &mut ground).unwrap_or_else(|e| panic!("temp={temp} sel={sel}: {e}"));
        #[cfg(target_arch = "aarch64")]
        {
            let mut gb = BodyBuf::new();
            let p = gb.bind("to_drop");
            with alloc = blaze_own::testing::heap().alloc() {
                gb.params.0.push(p);
            }
            let groot = gb.block(&[], None);
            let view = gb.view(DROP_IN_PLACE, groot);
            let mut cx = InferCtx::new_in(Alloc::global());
            let checked = match blaze_typeck::check(&view, &w, &mut cx, &Needs::new_in(Alloc::global()), Alloc::global()) {
                Ok(Outcome::Done(c)) => c,
                other => panic!("the check did not finish: {:?}", other.err()),
            };
            let Some(sig) = w.sig(DROP_IN_PLACE) else { panic!("a signature") };
            let Ok(ty) = ground.intern(g) else { panic!("intern") };
            let Ok(args) = ground.intern_list(&[ty]) else { panic!("intern") };
            let mut subst = Subst { args: &[ty], ground: &mut ground, scratch: Alloc::global() };
            let glue = crate::build_drop_glue(&view, &checked, &sig, &mut subst, &TestAdts { world: &w, body: &gb }, Global)
                .unwrap_or_else(|e| panic!("{e}"));
            DROPPED.with(|d| d.borrow_mut().clear());
            run_native_with(&[(G_DROP, host_address::<extern "C" fn(_) -> _>(host_g_drop))], &[(DROP_IN_PLACE, Some(args), &glue), (MAIN, None, &main)]);
            let seen = DROPPED.with(|d| d.borrow().clone());
            assert_eq!(seen.as_slice(), want, "temp={temp} sel={sel}");
        }
        let _ = (main, want, g);
    }
}

/// Matching a transparent DST wrapper (`#[repr(transparent)] struct Wrapper { inner: [u8] }`,
/// like `std::ffi::OsStr` / `Slice` / `Path`) keeps the wide pointer `(data_ptr, len)` intact
/// across `peel`/`deref_at`, `parts`, and `by_ref` bindings and never emits a thin-pointer
/// `load.ptr` that would drop the metadata and double-dereference the slice bytes. Also covers
/// binding an unsized-tail struct itself by `ref` (`Outer { inner }` -> `inner: &Wrapper`).
/// ```text
/// #[repr(transparent)] struct Wrapper { inner: [u8] }
/// #[repr(transparent)] struct Outer { inner: Wrapper }
/// fn unwrap_pair(a: &Wrapper, b: &Wrapper) -> (&[u8], &[u8]) {
///     match (a, b) {
///         (Wrapper { inner: x }, Wrapper { inner: y }) => (x, y),
///     }
/// }
/// fn main() -> usize {
///     let ba = [11u8, 22, 33, 44, 55];
///     let bb = [66u8, 77, 88];
///     let sa: &[u8] = &ba;
///     let sb: &[u8] = &bb;
///     let wa: &Wrapper = transmute(sa);
///     let wb: &Wrapper = transmute(sb);
///     let (x, y) = unwrap_pair(wa, wb);
///     let px: (*const u8, usize) = transmute(x);
///     let py: (*const u8, usize) = transmute(y);
///     let oa: &Outer = transmute(sa);
///     let inner_b: usize = match oa {
///         Outer { inner } => match inner {
///             Wrapper { inner: s } => s[2] as usize,
///         },
///     };
///     px.1 * 1_000_000 + py.1 * 100_000 + x[0] as usize * 1_000 + y[2] as usize * 10 + inner_b
/// }
/// ```
/// Expected: `5_311_913` and zero `Op::Load` of `Ty::PTR` in `unwrap_pair`.
#[test]
fn matching_transparent_dst_wrapper_keeps_wide_pointer_without_double_deref() {

    let mut w = TestWorld::new();
    w.func(1, "main", &[], USIZE);
    w.bounds_fn();
    w.generic_func(6, "transmute", 2, &[PNode::Param(0)], PNode::Param(1));
    with alloc = blaze_own::testing::heap().alloc() {
        w.intrinsics.0.push((ItemKey(6), Intrinsic::Table(crate::intrinsics::Which::Transmute)));
    }
    let u8_w = w.ty(U8);
    w.strukt(41, "Wrapper", &[("inner", PNode::Slice(u8_w))]);
    with alloc = blaze_own::testing::heap().alloc() {
        w.reprs.0.push((WRAPPER, ReprAttrs { transparent: true, ..ReprAttrs::RUST }));
    }
    w.strukt(42, "Outer", &[("inner", PNode::Adt(WRAPPER, List::EMPTY))]);
    with alloc = blaze_own::testing::heap().alloc() {
        w.reprs.0.push((OUTER, ReprAttrs { transparent: true, ..ReprAttrs::RUST }));
    }
    let ref_wrapper_w = w.ref_(Mutbl::Not, PNode::Adt(WRAPPER, List::EMPTY));
    let ref_slice_w = w.ref_(Mutbl::Not, PNode::Slice(u8_w));
    let pair_slice_w = w.tuple(&[ref_slice_w, ref_slice_w]);
    w.func(7, "unwrap_pair", &[ref_wrapper_w, ref_wrapper_w], pair_slice_w);

    // fn unwrap_pair(a: &Wrapper, b: &Wrapper) -> (&[u8], &[u8])
    let mut ub = BodyBuf::new();
    let pa = ub.bind("a");
    let pb = ub.bind("b");
    with alloc = blaze_own::testing::heap().alloc() {
        ub.params.0.push(pa);
        ub.params.0.push(pb);
    }
    let a_e = ub.local(pa);
    let b_e = ub.local(pb);
    let scr = ub.tuple(&[a_e, b_e]);
    let x_pat = plain(&mut ub, "x");
    let Ok(f0) = u32::try_from(ub.field_pats.0.len()) else { panic!("fixture index") };
    with alloc = blaze_own::testing::heap().alloc() {
        ub.field_pats.0.push(FieldPat { name: Name::of("inner"), pat: x_pat });
    }
    let wp0 = ub.path("Wrapper");
    let wpat0 = ub.pat(Pat::Struct { path: wp0, fields: List { start: f0, len: 1 }, rest: false });
    let y_pat = plain(&mut ub, "y");
    let Ok(f1) = u32::try_from(ub.field_pats.0.len()) else { panic!("fixture index") };
    with alloc = blaze_own::testing::heap().alloc() {
        ub.field_pats.0.push(FieldPat { name: Name::of("inner"), pat: y_pat });
    }
    let wp1 = ub.path("Wrapper");
    let wpat1 = ub.pat(Pat::Struct { path: wp1, fields: List { start: f1, len: 1 }, rest: false });
    let arm_pat = tuple_pat(&mut ub, &[wpat0, wpat1]);
    let x_e = ub.local(x_pat);
    let y_e = ub.local(y_pat);
    let arm_body = ub.tuple(&[x_e, y_e]);
    let uarms = arms(&mut ub, &[(arm_pat, None, arm_body)]);
    let umatch = ub.e(Expr::Match { scrutinee: scr, arms: uarms });
    let uroot = ub.block(&[], Some(umatch));
    let heap = blaze_own::testing::heap();
    let mut g = PortableTys::new_in(heap.alloc());
    let unwrap_pair = build_instance(&w, &ub, UNWRAP_PAIR, uroot, &[], &mut g).unwrap_or_else(|e| panic!("{e}"));
    blaze_lir::verify(unwrap_pair.func.view()).unwrap_or_else(|e| panic!("unwrap_pair does not verify: {e}"));
    let view = unwrap_pair.func.view();
    let text = blaze_lir::print(view);
    let ptr_loads = (0..view.ops.len())
        .filter(|&i| {
            view.op(i) == blaze_lir::Op::Load && {
                let Ok(index) = u32::try_from(i) else { panic!("fixture index") };
                view.ty(blaze_lir::Value(index)) == Ty::PTR
            }
        })
        .count();
    assert_eq!(ptr_loads, 0, "matching `&Wrapper` must keep the wide pointer without loading a thin pointer:\n{text}");

    // fn main() -> usize
    let mut b = BodyBuf::new();
    let Ok(u8_ty) = b.types.intern(U8) else { panic!("a type interns") };
    let Ok(usize_ty) = b.types.intern(USIZE) else { panic!("a type interns") };
    let Ok(slice_u8) = b.types.intern(PNode::Slice(u8_ty)) else { panic!("a type interns") };
    let Ok(ref_slice) = b.types.intern(PNode::Ref(Mutbl::Not, slice_u8)) else { panic!("a type interns") };
    let Ok(p_u8) = b.types.intern(PNode::Ptr(Mutbl::Not, u8_ty)) else { panic!("a type interns") };
    let Ok(raw_pair_l) = b.types.intern_list(&[p_u8, usize_ty]) else { panic!("a list interns") };
    let Ok(raw_pair) = b.types.intern(PNode::Tuple(raw_pair_l)) else { panic!("a type interns") };
    let Ok(wrapper_ty) = b.types.intern(PNode::Adt(WRAPPER, List::EMPTY)) else { panic!("a type interns") };
    let Ok(ref_wrapper) = b.types.intern(PNode::Ref(Mutbl::Not, wrapper_ty)) else { panic!("a type interns") };
    let Ok(outer_ty) = b.types.intern(PNode::Adt(OUTER, List::EMPTY)) else { panic!("a type interns") };
    let Ok(ref_outer) = b.types.intern(PNode::Ref(Mutbl::Not, outer_ty)) else { panic!("a type interns") };
    let su8 = Some(IntSuffix::Uint(UintTy::U8));
    let sus = Some(IntSuffix::Uint(UintTy::Usize));

    let ba = b.bind("ba");
    let a0 = b.int(11, su8);
    let a1 = b.int(22, su8);
    let a2 = b.int(33, su8);
    let a3 = b.int(44, su8);
    let a4 = b.int(55, su8);
    let ba_init = b.array(&[a0, a1, a2, a3, a4]);
    let bb = b.bind("bb");
    let b0 = b.int(66, su8);
    let b1 = b.int(77, su8);
    let b2 = b.int(88, su8);
    let bb_init = b.array(&[b0, b1, b2]);
    let sa = b.bind("sa");
    let ba_e = b.local(ba);
    let sa_init = b.e(Expr::Ref { mutbl: Mutbl::Not, operand: ba_e });
    let sb = b.bind("sb");
    let bb_e = b.local(bb);
    let sb_init = b.e(Expr::Ref { mutbl: Mutbl::Not, operand: bb_e });
    let wa = b.bind("wa");
    let sa_e = b.local(sa);
    let wa_init = b.call("transmute", &[sa_e]);
    let wb = b.bind("wb");
    let sb_e = b.local(sb);
    let wb_init = b.call("transmute", &[sb_e]);
    let (x_loc, y_loc) = (b.bind("x"), b.bind("y"));
    let xy_pat = tuple_pat(&mut b, &[x_loc, y_loc]);
    let wa_e = b.local(wa);
    let wb_e = b.local(wb);
    let xy_init = b.call("unwrap_pair", &[wa_e, wb_e]);
    let px = b.bind("px");
    let x_e = b.local(x_loc);
    let px_init = b.call("transmute", &[x_e]);
    let py = b.bind("py");
    let y_e = b.local(y_loc);
    let py_init = b.call("transmute", &[y_e]);

    // let oa: &Outer = transmute(sa);
    // let inner_b = match oa { Outer { inner } => match inner { Wrapper { inner: s } => s[2] as usize } };
    let oa = b.bind("oa");
    let sa_e2 = b.local(sa);
    let oa_init = b.call("transmute", &[sa_e2]);
    let inner_pat = plain(&mut b, "inner");
    let Ok(fo) = u32::try_from(b.field_pats.0.len()) else { panic!("fixture index") };
    with alloc = blaze_own::testing::heap().alloc() {
        b.field_pats.0.push(FieldPat { name: Name::of("inner"), pat: inner_pat });
    }
    let op = b.path("Outer");
    let opat = b.pat(Pat::Struct { path: op, fields: List { start: fo, len: 1 }, rest: false });
    let s_pat = plain(&mut b, "s");
    let Ok(fw) = u32::try_from(b.field_pats.0.len()) else { panic!("fixture index") };
    with alloc = blaze_own::testing::heap().alloc() {
        b.field_pats.0.push(FieldPat { name: Name::of("inner"), pat: s_pat });
    }
    let wp = b.path("Wrapper");
    let wpat = b.pat(Pat::Struct { path: wp, fields: List { start: fw, len: 1 }, rest: false });
    let s_e = b.local(s_pat);
    let two = b.int(2, sus);
    let s2 = b.index(s_e, two);
    let s2_us = b.e(Expr::Cast { operand: s2, ty: usize_ty });
    let inner_arms = arms(&mut b, &[(wpat, None, s2_us)]);
    let inner_e = b.local(inner_pat);
    let inner_match = b.e(Expr::Match { scrutinee: inner_e, arms: inner_arms });
    let outer_arms = arms(&mut b, &[(opat, None, inner_match)]);
    let oa_e = b.local(oa);
    let outer_match = b.e(Expr::Match { scrutinee: oa_e, arms: outer_arms });
    let inner_b = b.bind("inner_b");

    // px.1 * 1_000_000 + py.1 * 100_000 + x[0] as usize * 1_000 + y[2] as usize * 10 + inner_b
    let px_e = b.local(px);
    let px_len = b.tfield(px_e, 1);
    let k1m = b.int(1_000_000, sus);
    let t0 = b.bin(BinOp::Mul, px_len, k1m);
    let py_e = b.local(py);
    let py_len = b.tfield(py_e, 1);
    let k100k = b.int(100_000, sus);
    let t1 = b.bin(BinOp::Mul, py_len, k100k);
    let x_e2 = b.local(x_loc);
    let zero = b.int(0, sus);
    let x0 = b.index(x_e2, zero);
    let x0_us = b.e(Expr::Cast { operand: x0, ty: usize_ty });
    let k1k = b.int(1_000, sus);
    let t2 = b.bin(BinOp::Mul, x0_us, k1k);
    let y_e2 = b.local(y_loc);
    let two2 = b.int(2, sus);
    let y2 = b.index(y_e2, two2);
    let y2_us = b.e(Expr::Cast { operand: y2, ty: usize_ty });
    let k10 = b.int(10, sus);
    let t3 = b.bin(BinOp::Mul, y2_us, k10);
    let ib_e = b.local(inner_b);
    let sum = b.bin(BinOp::Add, t0, t1);
    let sum = b.bin(BinOp::Add, sum, t2);
    let sum = b.bin(BinOp::Add, sum, t3);
    let sum = b.bin(BinOp::Add, sum, ib_e);

    let root = b.block(
        &[
            Stmt::Let { pat: ba, ty: None, init: Some(ba_init), else_: None },
            Stmt::Let { pat: bb, ty: None, init: Some(bb_init), else_: None },
            Stmt::Let { pat: sa, ty: Some(ref_slice), init: Some(sa_init), else_: None },
            Stmt::Let { pat: sb, ty: Some(ref_slice), init: Some(sb_init), else_: None },
            Stmt::Let { pat: wa, ty: Some(ref_wrapper), init: Some(wa_init), else_: None },
            Stmt::Let { pat: wb, ty: Some(ref_wrapper), init: Some(wb_init), else_: None },
            Stmt::Let { pat: xy_pat, ty: None, init: Some(xy_init), else_: None },
            Stmt::Let { pat: px, ty: Some(raw_pair), init: Some(px_init), else_: None },
            Stmt::Let { pat: py, ty: Some(raw_pair), init: Some(py_init), else_: None },
            Stmt::Let { pat: oa, ty: Some(ref_outer), init: Some(oa_init), else_: None },
            Stmt::Let { pat: inner_b, ty: Some(usize_ty), init: Some(outer_match), else_: None },
        ],
        Some(sum),
    );
    let built = build(&w, &b, root).unwrap_or_else(|e| panic!("{e}"));
    blaze_lir::verify(built.func.view()).unwrap_or_else(|e| panic!("main does not verify: {e}"));
    #[cfg(target_arch = "aarch64")]
    {
        let host = [(ItemKey(5), host_address::<extern "C" fn(_, _) -> _>(host_bounds))];
        assert_eq!(run_native_with(&host, &[(UNWRAP_PAIR, None, &unwrap_pair), (MAIN, None, &built)]), 5_311_913);
    }
    let _ = (built, unwrap_pair);
}

/// Matching an unsized-tail struct (`#[repr(C)] struct Packet { tag: u32, tail: [u8] }`) and
/// unsized tuple (`&(u32, [u8])`) extracts the sized prefix field `tag` from `*(data_ptr + 0)`
/// and projects the unsized tail field `tail` as a wide pointer `(data_ptr + 4, meta)`. Covers:
/// 1. `match p { Packet { tag, tail } => .. }` (peeling `&Packet` via `deref_at` + `parts`),
/// 2. `match *p { Packet { tag, ref tail } => .. }` (explicit unsized scrutinee `Task::Place`),
/// 3. `let Packet { tag, tail } = p;` (irrefutable pattern peeling `&Packet`),
/// 4. `match tup { (tag, tail) => .. }` (`Pat::Tuple` on unsized `&(u32, [u8])`).
/// Expected: `424_254_234_424_425`.
#[test]
fn matching_unsized_tail_struct_and_tuple_projects_prefix_and_tail() {

    let mut w = TestWorld::new();
    w.func(1, "main", &[], USIZE);
    w.bounds_fn();
    w.generic_func(6, "transmute", 2, &[PNode::Param(0)], PNode::Param(1));
    with alloc = blaze_own::testing::heap().alloc() {
        w.intrinsics.0.push((ItemKey(6), Intrinsic::Table(crate::intrinsics::Which::Transmute)));
    }
    let u8_w = w.ty(U8);
    w.strukt(43, "Packet", &[("tag", U32), ("tail", PNode::Slice(u8_w))]);
    with alloc = blaze_own::testing::heap().alloc() {
        w.reprs.0.push((PACKET, ReprAttrs { c: true, ..ReprAttrs::RUST }));
    }

    let mut b = BodyBuf::new();
    let Ok(u8_ty) = b.types.intern(U8) else { panic!("a type interns") };
    let Ok(u32_ty) = b.types.intern(U32) else { panic!("a type interns") };
    let Ok(usize_ty) = b.types.intern(USIZE) else { panic!("a type interns") };
    let Ok(p_u8) = b.types.intern(PNode::Ptr(Mutbl::Not, u8_ty)) else { panic!("a type interns") };
    let Ok(slice_u8) = b.types.intern(PNode::Slice(u8_ty)) else { panic!("a type interns") };
    let Ok(raw_pair_l) = b.types.intern_list(&[p_u8, usize_ty]) else { panic!("a list interns") };
    let Ok(raw_pair) = b.types.intern(PNode::Tuple(raw_pair_l)) else { panic!("a type interns") };
    let Ok(packet_ty) = b.types.intern(PNode::Adt(PACKET, List::EMPTY)) else { panic!("a type interns") };
    let Ok(ref_packet) = b.types.intern(PNode::Ref(Mutbl::Not, packet_ty)) else { panic!("a type interns") };
    let Ok(dst_tup_l) = b.types.intern_list(&[u32_ty, slice_u8]) else { panic!("a list interns") };
    let Ok(dst_tup) = b.types.intern(PNode::Tuple(dst_tup_l)) else { panic!("a type interns") };
    let Ok(ref_dst_tup) = b.types.intern(PNode::Ref(Mutbl::Not, dst_tup)) else { panic!("a type interns") };
    let su32 = Some(IntSuffix::Uint(UintTy::U32));
    let sus = Some(IntSuffix::Uint(UintTy::Usize));

    // let raw = [42u32, 0x0504_0302u32];  // bytes: 2A 00 00 00 | 02 03 04 05
    // let q: *const u8 = transmute(&raw);
    // let p: &Packet = transmute((q, 4usize));
    let raw = b.bind("raw");
    let r0 = b.int(42, su32);
    let r1 = b.int(0x0504_0302, su32);
    let raw_init = b.array(&[r0, r1]);
    let q = b.bind("q");
    let raw_e = b.local(raw);
    let ref_raw = b.e(Expr::Ref { mutbl: Mutbl::Not, operand: raw_e });
    let q_init = b.call("transmute", &[ref_raw]);
    let p = b.bind("p");
    let q_e = b.local(q);
    let four = b.int(4, sus);
    let qn = b.tuple(&[q_e, four]);
    let p_init = b.call("transmute", &[qn]);

    // 1. match p { Packet { tag, tail } => { let t: (*const u8, usize) = transmute(tail); *tag as usize * 1000 + t.1 * 100 + tail[0] as usize * 10 + tail[3] as usize } }
    let tag1 = plain(&mut b, "tag");
    let tail1 = plain(&mut b, "tail");
    let Ok(f1) = u32::try_from(b.field_pats.0.len()) else { panic!("fixture index") };
    with alloc = blaze_own::testing::heap().alloc() {
        b.field_pats.0.push(FieldPat { name: Name::of("tag"), pat: tag1 });
        b.field_pats.0.push(FieldPat { name: Name::of("tail"), pat: tail1 });
    }
    let pp1 = b.path("Packet");
    let pat1 = b.pat(Pat::Struct { path: pp1, fields: List { start: f1, len: 2 }, rest: false });
    let t_loc = b.bind("t");
    let tail1_e = b.local(tail1);
    let t_init = b.call("transmute", &[tail1_e]);
    let tag1_d = deref(&mut b, tag1);
    let tag1_us = b.e(Expr::Cast { operand: tag1_d, ty: usize_ty });
    let k1000 = b.int(1_000, sus);
    let a0 = b.bin(BinOp::Mul, tag1_us, k1000);
    let t_e = b.local(t_loc);
    let t_len = b.tfield(t_e, 1);
    let k100 = b.int(100, sus);
    let a1 = b.bin(BinOp::Mul, t_len, k100);
    let tail1_e2 = b.local(tail1);
    let i0 = b.int(0, sus);
    let tb0 = b.index(tail1_e2, i0);
    let tb0_us = b.e(Expr::Cast { operand: tb0, ty: usize_ty });
    let k10 = b.int(10, sus);
    let a2 = b.bin(BinOp::Mul, tb0_us, k10);
    let tail1_e3 = b.local(tail1);
    let i3 = b.int(3, sus);
    let tb3 = b.index(tail1_e3, i3);
    let tb3_us = b.e(Expr::Cast { operand: tb3, ty: usize_ty });
    let a_sum = b.bin(BinOp::Add, a0, a1);
    let a_sum = b.bin(BinOp::Add, a_sum, a2);
    let a_sum = b.bin(BinOp::Add, a_sum, tb3_us);
    let body1 = b.block(&[Stmt::Let { pat: t_loc, ty: Some(raw_pair), init: Some(t_init), else_: None }], Some(a_sum));
    let arms1 = arms(&mut b, &[(pat1, None, body1)]);
    let p_e1 = b.local(p);
    let m1 = b.e(Expr::Match { scrutinee: p_e1, arms: arms1 });
    let a_loc = b.bind("a");

    // 2. match *p { Packet { tag, ref tail } => tag as usize * 100 + tail[1] as usize * 10 + tail[2] as usize }
    let tag2 = plain(&mut b, "tag2");
    let tail2 = b.pat(Pat::Bind {
        ann: BindAnn { by_ref: Some(Mutbl::Not), mutable: false },
        name: Name::of("tail2"),
        sub: None,
        ty: None,
    });
    let Ok(f2) = u32::try_from(b.field_pats.0.len()) else { panic!("fixture index") };
    with alloc = blaze_own::testing::heap().alloc() {
        b.field_pats.0.push(FieldPat { name: Name::of("tag"), pat: tag2 });
        b.field_pats.0.push(FieldPat { name: Name::of("tail"), pat: tail2 });
    }
    let pp2 = b.path("Packet");
    let pat2 = b.pat(Pat::Struct { path: pp2, fields: List { start: f2, len: 2 }, rest: false });
    let tag2_e = b.local(tag2);
    let tag2_us = b.e(Expr::Cast { operand: tag2_e, ty: usize_ty });
    let k100_2 = b.int(100, sus);
    let b0 = b.bin(BinOp::Mul, tag2_us, k100_2);
    let tail2_e = b.local(tail2);
    let i1 = b.int(1, sus);
    let tb1 = b.index(tail2_e, i1);
    let tb1_us = b.e(Expr::Cast { operand: tb1, ty: usize_ty });
    let k10_2 = b.int(10, sus);
    let b1 = b.bin(BinOp::Mul, tb1_us, k10_2);
    let tail2_e2 = b.local(tail2);
    let i2 = b.int(2, sus);
    let tb2 = b.index(tail2_e2, i2);
    let tb2_us = b.e(Expr::Cast { operand: tb2, ty: usize_ty });
    let b_sum = b.bin(BinOp::Add, b0, b1);
    let b_sum = b.bin(BinOp::Add, b_sum, tb2_us);
    let arms2 = arms(&mut b, &[(pat2, None, b_sum)]);
    let p_deref = deref(&mut b, p);
    let m2 = b.e(Expr::Match { scrutinee: p_deref, arms: arms2 });
    let b_loc = b.bind("b");

    // 3. let Packet { tag: ltag, tail: ltail } = p;
    let ltag = plain(&mut b, "ltag");
    let ltail = plain(&mut b, "ltail");
    let Ok(f3) = u32::try_from(b.field_pats.0.len()) else { panic!("fixture index") };
    with alloc = blaze_own::testing::heap().alloc() {
        b.field_pats.0.push(FieldPat { name: Name::of("tag"), pat: ltag });
        b.field_pats.0.push(FieldPat { name: Name::of("tail"), pat: ltail });
    }
    let pp3 = b.path("Packet");
    let pat3 = b.pat(Pat::Struct { path: pp3, fields: List { start: f3, len: 2 }, rest: false });
    let p_e3 = b.local(p);
    let ltag_d = deref(&mut b, ltag);
    let ltag_us = b.e(Expr::Cast { operand: ltag_d, ty: usize_ty });
    let k10_3 = b.int(10, sus);
    let c0 = b.bin(BinOp::Mul, ltag_us, k10_3);
    let ltail_e = b.local(ltail);
    let i2_3 = b.int(2, sus);
    let ltb2 = b.index(ltail_e, i2_3);
    let ltb2_us = b.e(Expr::Cast { operand: ltb2, ty: usize_ty });
    let c_init = b.bin(BinOp::Add, c0, ltb2_us);
    let c_loc = b.bind("c");

    // 4. let tup: &(u32, [u8]) = transmute((q, 4usize));
    //    let d = match tup { (ttag, ttail) => *ttag as usize * 10 + ttail[3] as usize };
    let tup = b.bind("tup");
    let q_e2 = b.local(q);
    let four2 = b.int(4, sus);
    let qn2 = b.tuple(&[q_e2, four2]);
    let tup_init = b.call("transmute", &[qn2]);
    let ttag = plain(&mut b, "ttag");
    let ttail = plain(&mut b, "ttail");
    let pat4 = tuple_pat(&mut b, &[ttag, ttail]);
    let ttag_d = deref(&mut b, ttag);
    let ttag_us = b.e(Expr::Cast { operand: ttag_d, ty: usize_ty });
    let k10_4 = b.int(10, sus);
    let d0 = b.bin(BinOp::Mul, ttag_us, k10_4);
    let ttail_e = b.local(ttail);
    let i3_4 = b.int(3, sus);
    let ttb3 = b.index(ttail_e, i3_4);
    let ttb3_us = b.e(Expr::Cast { operand: ttb3, ty: usize_ty });
    let d_body = b.bin(BinOp::Add, d0, ttb3_us);
    let arms4 = arms(&mut b, &[(pat4, None, d_body)]);
    let tup_e = b.local(tup);
    let m4 = b.e(Expr::Match { scrutinee: tup_e, arms: arms4 });
    let d_loc = b.bind("d");

    // a * 10_000_000_000 + b * 1_000_000 + c * 1_000 + d
    let a_e = b.local(a_loc);
    let k10b = b.int(10_000_000_000, sus);
    let s0 = b.bin(BinOp::Mul, a_e, k10b);
    let b_e = b.local(b_loc);
    let k1m = b.int(1_000_000, sus);
    let s1 = b.bin(BinOp::Mul, b_e, k1m);
    let c_e = b.local(c_loc);
    let k1k = b.int(1_000, sus);
    let s2 = b.bin(BinOp::Mul, c_e, k1k);
    let d_e = b.local(d_loc);
    let total = b.bin(BinOp::Add, s0, s1);
    let total = b.bin(BinOp::Add, total, s2);
    let total = b.bin(BinOp::Add, total, d_e);

    let root = b.block(
        &[
            Stmt::Let { pat: raw, ty: None, init: Some(raw_init), else_: None },
            Stmt::Let { pat: q, ty: Some(p_u8), init: Some(q_init), else_: None },
            Stmt::Let { pat: p, ty: Some(ref_packet), init: Some(p_init), else_: None },
            Stmt::Let { pat: a_loc, ty: Some(usize_ty), init: Some(m1), else_: None },
            Stmt::Let { pat: b_loc, ty: Some(usize_ty), init: Some(m2), else_: None },
            Stmt::Let { pat: pat3, ty: None, init: Some(p_e3), else_: None },
            Stmt::Let { pat: c_loc, ty: Some(usize_ty), init: Some(c_init), else_: None },
            Stmt::Let { pat: tup, ty: Some(ref_dst_tup), init: Some(tup_init), else_: None },
            Stmt::Let { pat: d_loc, ty: Some(usize_ty), init: Some(m4), else_: None },
        ],
        Some(total),
    );
    let built = build(&w, &b, root).unwrap_or_else(|e| panic!("{e}"));
    blaze_lir::verify(built.func.view()).unwrap_or_else(|e| panic!("main does not verify: {e}"));
    #[cfg(target_arch = "aarch64")]
    {
        let host = [(ItemKey(5), host_address::<extern "C" fn(_, _) -> _>(host_bounds))];
        assert_eq!(run_native_with(&host, &[(MAIN, None, &built)]), 424_254_234_424_425);
    }
    let _ = built;
}
