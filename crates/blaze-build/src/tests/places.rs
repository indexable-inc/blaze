//! Places of unsized types (walk.rs, "Unsized places"): a dereference of a wide pointer is a
//! place with the pointer's metadata, and a wide pointer read out of memory is the whole pair.
//! Each built from a body the checker types, then run natively and its result compared.

use super::{
    BinOp, BodyBuf, CtorKind, Expr, IntSuffix, Intrinsic, ItemKey, List, Mutbl, Name, PNode, PortableTys,
    ReprAttrs, ScopeId, StaticItem, Stmt, TestWorld, U32, U8, USIZE, UintTy, build, build_instance,
};
#[cfg(target_arch = "aarch64")]
use super::{MAIN, host_address, host_bounds, run_native_with};

const HEADER: ItemKey = ItemKey(41);
const SLICE_HDR: ItemKey = ItemKey(42);
const PROTECTED: ItemKey = ItemKey(43);
const LENGTH: ItemKey = ItemKey(8);
const PACKET: ItemKey = ItemKey(40);
const SUM4: ItemKey = ItemKey(7);

/// The Reference, "Dereference operator": "On non-pointer types `*x` is equivalent to
/// `*std::ops::Deref::deref(&x)`"; on a reference it denotes the place it points to.
/// "Dynamically Sized Types": "Pointer types to DSTs are sized but have twice the size of the
/// size of pointers to sized types: pointers to slices also store the number of elements of the
/// slice". So `&*s` of `s: &[u8]` is `s` again, address and length, and `*r` of `r: &&[u8]`
/// reads both words.
/// ```text
/// fn main() -> usize {
///     let a = [7u8, 2, 3];
///     let s: &[u8] = &a;
///     let t: &[u8] = &*s;
///     let r: &&[u8] = &t;
///     let u: &[u8] = *r;
///     let p: (*const u8, usize) = transmute(u);
///     let v: &[u8] = r;      // a deref coercion
///     p.1 * 100 + *p.0 as usize + u[1] as usize * 1000 + v[2] as usize * 10_000   // 32307
/// }
/// ```
#[test]
fn a_wide_pointer_reborrows_and_reads_back_whole() {
    let mut w = TestWorld::new();
    w.func(1, "main", &[], USIZE);
    w.bounds_fn();
    w.generic_func(6, "transmute", 2, &[PNode::Param(0)], PNode::Param(1));
    with alloc = blaze_own::testing::heap().alloc() {
        w.intrinsics.0.push((ItemKey(6), Intrinsic::Table(crate::intrinsics::Which::Transmute)));
    }
    let mut b = BodyBuf::new();
    let Ok(u8_ty) = b.types.intern(U8) else { panic!("a type interns") };
    let Ok(usize_ty) = b.types.intern(USIZE) else { panic!("a type interns") };
    let Ok(slice) = b.types.intern(PNode::Slice(u8_ty)) else { panic!("a type interns") };
    let Ok(ref_slice) = b.types.intern(PNode::Ref(Mutbl::Not, slice)) else { panic!("a type interns") };
    let Ok(ref_ref) = b.types.intern(PNode::Ref(Mutbl::Not, ref_slice)) else { panic!("a type interns") };
    let Ok(p) = b.types.intern(PNode::Ptr(Mutbl::Not, u8_ty)) else { panic!("a type interns") };
    let Ok(l) = b.types.intern_list(&[p, usize_ty]) else { panic!("a list interns") };
    let Ok(pair) = b.types.intern(PNode::Tuple(l)) else { panic!("a type interns") };
    let (a, s, t, r, u, pp) = (b.bind("a"), b.bind("s"), b.bind("t"), b.bind("r"), b.bind("u"), b.bind("p"));
    let e7 = b.int(7, None);
    let e2 = b.int(2, None);
    let e3 = b.int(3, None);
    let arr = b.array(&[e7, e2, e3]);
    let a_e = b.local(a);
    let s_init = b.e(Expr::Ref { mutbl: Mutbl::Not, operand: a_e });
    let s_e = b.local(s);
    let star_s = b.e(Expr::Unary { op: blaze_typeck::UnOp::Deref, operand: s_e });
    let t_init = b.e(Expr::Ref { mutbl: Mutbl::Not, operand: star_s });
    let t_e = b.local(t);
    let r_init = b.e(Expr::Ref { mutbl: Mutbl::Not, operand: t_e });
    let r_e = b.local(r);
    let u_init = b.e(Expr::Unary { op: blaze_typeck::UnOp::Deref, operand: r_e });
    let u_e = b.local(u);
    let p_init = b.call("transmute", &[u_e]);
    let p_e = b.local(pp);
    let len = b.tfield(p_e, 1);
    let k = b.int(100, None);
    let len_k = b.bin(BinOp::Mul, len, k);
    let p_e = b.local(pp);
    let addr = b.tfield(p_e, 0);
    let first = b.e(Expr::Unary { op: blaze_typeck::UnOp::Deref, operand: addr });
    let first = b.e(Expr::Cast { operand: first, ty: usize_ty });
    let u_e = b.local(u);
    let one = b.int(1, None);
    let second = b.index(u_e, one);
    let second = b.e(Expr::Cast { operand: second, ty: usize_ty });
    let k = b.int(1000, None);
    let second_k = b.bin(BinOp::Mul, second, k);
    let sum = b.bin(BinOp::Add, len_k, first);
    let sum = b.bin(BinOp::Add, sum, second_k);
    // `let v: &[u8] = r;`: a deref coercion (Deref, Deref, Borrow): the inner pointer is loaded
    // whole, then `v[2] * 10_000`.
    let vv = b.bind("v");
    let r_e = b.local(r);
    let v_e = b.local(vv);
    let two = b.int(2, None);
    let third = b.index(v_e, two);
    let third = b.e(Expr::Cast { operand: third, ty: usize_ty });
    let k = b.int(10_000, None);
    let third_k = b.bin(BinOp::Mul, third, k);
    let sum = b.bin(BinOp::Add, sum, third_k);
    let root = b.block(
        &[
            Stmt::Let { pat: a, ty: None, init: Some(arr), else_: None },
            Stmt::Let { pat: s, ty: Some(ref_slice), init: Some(s_init), else_: None },
            Stmt::Let { pat: t, ty: Some(ref_slice), init: Some(t_init), else_: None },
            Stmt::Let { pat: r, ty: Some(ref_ref), init: Some(r_init), else_: None },
            Stmt::Let { pat: u, ty: Some(ref_slice), init: Some(u_init), else_: None },
            Stmt::Let { pat: vv, ty: Some(ref_slice), init: Some(r_e), else_: None },
            Stmt::Let { pat: pp, ty: Some(pair), init: Some(p_init), else_: None },
        ],
        Some(sum),
    );
    let built = build(&w, &b, root).unwrap_or_else(|e| panic!("{e}"));
    #[cfg(target_arch = "aarch64")]
    {
        let host = [(ItemKey(5), host_address::<extern "C" fn(_, _) -> _>(host_bounds))];
        assert_eq!(run_native_with(&host, &[(MAIN, None, &built)]), 32307);
    }
    let _ = built;
}

/// The Reference, "Dynamically Sized Types": "Structs may contain a DST as the last field; this
/// makes the struct itself a DST", and "pointers to slices also store the number of elements".
/// "Type layout", "The `C` representation": each field at the next offset that is a multiple of
/// its alignment, in declaration order; a slice `[u8]`'s alignment is `u8`'s, 1. So in
/// `#[repr(C)] struct Packet { tag: u16, body: [u8] }` `tag` is at 0 and `body` at 2, and a
/// `&Packet` is the address and the body's length (walk/unsized_tail.rs).
/// ```text
/// fn sum4(s: &[u8]) -> usize { s[0] as usize + s[1] as usize + s[2] as usize + s[3] as usize }
/// fn main() -> usize {
///     let a = [7u16, 0x0302, 0x0504];          // bytes 07 00 02 03 04 05 (little-endian)
///     let q: *const u8 = transmute(&a);
///     let p: &Packet = transmute((q, 4usize));  // tag 7, body [2, 3, 4, 5]
///     let t: (*const u8, usize) = transmute(&p.body);
///     p.tag as usize + p.body[1] as usize * 10 + t.1 * 100 + sum4(&p.body) * 1000
/// }
/// ```
/// 7 + 3 * 10 + 4 * 100 + (2 + 3 + 4 + 5) * 1000 = 14437. A body at offset 0 (the tail placed
/// without the prefix) reads `p.body[1]` as 0 and sums 7 + 0 + 2 + 3: 12407 is the wrong fix's.
#[test]
fn a_struct_with_a_slice_tail_is_read_through_its_wide_pointer() {
    let u16_ = PNode::Uint(UintTy::U16);
    let mut w = TestWorld::new();
    w.func(1, "main", &[], USIZE);
    w.bounds_fn();
    w.generic_func(6, "transmute", 2, &[PNode::Param(0)], PNode::Param(1));
    with alloc = blaze_own::testing::heap().alloc() {
        w.intrinsics.0.push((ItemKey(6), Intrinsic::Table(crate::intrinsics::Which::Transmute)));
    }
    let u8_w = w.ty(U8);
    w.strukt(40, "Packet", &[("tag", u16_), ("body", PNode::Slice(u8_w))]);
    with alloc = blaze_own::testing::heap().alloc() {
        w.reprs.0.push((PACKET, ReprAttrs { c: true, ..ReprAttrs::RUST }));
    }
    let ref_slice_w = w.ref_(Mutbl::Not, PNode::Slice(u8_w));
    w.func(7, "sum4", &[ref_slice_w], USIZE);

    // sum4: the four elements, each `s[i] as usize`.
    let mut c = BodyBuf::new();
    let s = c.bind("s");
    with alloc = blaze_own::testing::heap().alloc() {
        c.params.0.push(s);
    }
    let Ok(usize_c) = c.types.intern(USIZE) else { panic!("a type interns") };
    let mut sum = None;
    for i in 0..4u128 {
        let s_e = c.local(s);
        let ix = c.int(i, None);
        let el = c.index(s_e, ix);
        let el = c.e(Expr::Cast { operand: el, ty: usize_c });
        sum = Some(match sum {
            None => el,
            Some(acc) => c.bin(BinOp::Add, acc, el),
        });
    }
    let croot = c.block(&[], sum);
    let heap = blaze_own::testing::heap();
    let mut g = PortableTys::new_in(heap.alloc());
    let sum4 = build_instance(&w, &c, SUM4, croot, &[], &mut g).unwrap_or_else(|e| panic!("{e}"));

    let mut b = BodyBuf::new();
    let Ok(u8_ty) = b.types.intern(U8) else { panic!("a type interns") };
    let Ok(usize_ty) = b.types.intern(USIZE) else { panic!("a type interns") };
    let Ok(p_u8) = b.types.intern(PNode::Ptr(Mutbl::Not, u8_ty)) else { panic!("a type interns") };
    let Ok(packet) = b.types.intern(PNode::Adt(PACKET, List::EMPTY)) else { panic!("a type interns") };
    let Ok(ref_packet) = b.types.intern(PNode::Ref(Mutbl::Not, packet)) else { panic!("a type interns") };
    let Ok(l) = b.types.intern_list(&[p_u8, usize_ty]) else { panic!("a list interns") };
    let Ok(pair) = b.types.intern(PNode::Tuple(l)) else { panic!("a type interns") };
    let su16 = Some(IntSuffix::Uint(UintTy::U16));
    let (a, q, p, t) = (b.bind("a"), b.bind("q"), b.bind("p"), b.bind("t"));
    let e0 = b.int(7, su16);
    let e1 = b.int(0x0302, su16);
    let e2 = b.int(0x0504, su16);
    let arr = b.array(&[e0, e1, e2]);
    let a_e = b.local(a);
    let ref_a = b.e(Expr::Ref { mutbl: Mutbl::Not, operand: a_e });
    let q_init = b.call("transmute", &[ref_a]);
    let q_e = b.local(q);
    let four = b.int(4, Some(IntSuffix::Uint(UintTy::Usize)));
    let qn = b.tuple(&[q_e, four]);
    let p_init = b.call("transmute", &[qn]);
    let p_e = b.local(p);
    let body = b.field(p_e, "body");
    let ref_body = b.e(Expr::Ref { mutbl: Mutbl::Not, operand: body });
    let t_init = b.call("transmute", &[ref_body]);
    // p.tag as usize
    let p_e = b.local(p);
    let tag = b.field(p_e, "tag");
    let tag = b.e(Expr::Cast { operand: tag, ty: usize_ty });
    // p.body[1] as usize * 10
    let p_e = b.local(p);
    let body = b.field(p_e, "body");
    let one = b.int(1, None);
    let second = b.index(body, one);
    let second = b.e(Expr::Cast { operand: second, ty: usize_ty });
    let k = b.int(10, None);
    let second_k = b.bin(BinOp::Mul, second, k);
    // t.1 * 100
    let t_e = b.local(t);
    let len = b.tfield(t_e, 1);
    let k = b.int(100, None);
    let len_k = b.bin(BinOp::Mul, len, k);
    // sum4(&p.body) * 1000
    let p_e = b.local(p);
    let body = b.field(p_e, "body");
    let ref_body = b.e(Expr::Ref { mutbl: Mutbl::Not, operand: body });
    let summed = b.call("sum4", &[ref_body]);
    let k = b.int(1000, None);
    let sum_k = b.bin(BinOp::Mul, summed, k);
    let total = b.bin(BinOp::Add, tag, second_k);
    let total = b.bin(BinOp::Add, total, len_k);
    let total = b.bin(BinOp::Add, total, sum_k);
    let root = b.block(
        &[
            Stmt::Let { pat: a, ty: None, init: Some(arr), else_: None },
            Stmt::Let { pat: q, ty: Some(p_u8), init: Some(q_init), else_: None },
            Stmt::Let { pat: p, ty: Some(ref_packet), init: Some(p_init), else_: None },
            Stmt::Let { pat: t, ty: Some(pair), init: Some(t_init), else_: None },
        ],
        Some(total),
    );
    let built = build(&w, &b, root).unwrap_or_else(|e| panic!("{e}"));
    #[cfg(target_arch = "aarch64")]
    {
        let host = [(ItemKey(5), host_address::<extern "C" fn(_, _) -> _>(host_bounds))];
        assert_eq!(run_native_with(&host, &[(SUM4, None, &sum4), (MAIN, None, &built)]), 14437);
    }
    let _ = (built, sum4);
}

/// Nested unsized-tail struct field projection (`triomphe::HeaderSliceWithLengthProtected::length`):
/// `#[repr(transparent)] struct Protected { inner: HeaderSlice }` where
/// `#[repr(C)] struct HeaderSlice { header: HeaderWithLength, slice: [u8] }` and
/// `#[repr(C)] struct HeaderWithLength { length: usize }`.
/// Reading `self.inner.header.length` walks `self.inner` as an intermediate field base with no
/// adjustments of its own; `walk/moves/boxes.rs` `path_steps` and `walk/moves.rs`
/// `temp_field_path` must stop before asking `repr` of the unsized `self.inner` base (otherwise
/// `scan_part_moves` refuses `self.inner.header.length` with `UNSIZED_BY_VALUE`).
#[test]
fn a_nested_unsized_tail_struct_field_projection_is_read_without_by_value_refusal() {

    let mut w = TestWorld::new();
    w.func(1, "main", &[], USIZE);
    w.generic_func(6, "transmute", 2, &[PNode::Param(0)], PNode::Param(1));
    with alloc = blaze_own::testing::heap().alloc() {
        w.intrinsics.0.push((ItemKey(6), Intrinsic::Table(crate::intrinsics::Which::Transmute)));
    }
    w.strukt(41, "HeaderWithLength", &[("length", USIZE)]);
    with alloc = blaze_own::testing::heap().alloc() {
        w.reprs.0.push((HEADER, ReprAttrs { c: true, ..ReprAttrs::RUST }));
    }
    let u8_w = w.ty(U8);
    w.strukt(42, "HeaderSlice", &[("header", PNode::Adt(HEADER, List::EMPTY)), ("slice", PNode::Slice(u8_w))]);
    with alloc = blaze_own::testing::heap().alloc() {
        w.reprs.0.push((SLICE_HDR, ReprAttrs { c: true, ..ReprAttrs::RUST }));
    }
    w.strukt(43, "Protected", &[("inner", PNode::Adt(SLICE_HDR, List::EMPTY))]);
    with alloc = blaze_own::testing::heap().alloc() {
        w.reprs.0.push((PROTECTED, ReprAttrs { transparent: true, ..ReprAttrs::RUST }));
    }
    let ref_prot_w = w.ref_(Mutbl::Not, PNode::Adt(PROTECTED, List::EMPTY));
    w.func(8, "length", &[ref_prot_w], USIZE);

    // fn length(p: &Protected) -> usize { p.inner.header.length }
    let mut lf = BodyBuf::new();
    let p_pat = lf.bind("p");
    with alloc = blaze_own::testing::heap().alloc() {
        lf.params.0.push(p_pat);
    }
    let p_e = lf.local(p_pat);
    let inner = lf.field(p_e, "inner");
    let hdr = lf.field(inner, "header");
    let len = lf.field(hdr, "length");
    let lroot = lf.block(&[], Some(len));
    let heap = blaze_own::testing::heap();
    let mut g = PortableTys::new_in(heap.alloc());
    let length_built = build_instance(&w, &lf, LENGTH, lroot, &[], &mut g).unwrap_or_else(|e| panic!("{e}"));

    // fn main() -> usize { let raw = [42usize, 0]; let p: &Protected = transmute((&raw as *const usize, 4usize)); length(p) }
    let mut b = BodyBuf::new();
    let Ok(usize_ty) = b.types.intern(USIZE) else { panic!("a type interns") };
    let Ok(p_usize) = b.types.intern(PNode::Ptr(Mutbl::Not, usize_ty)) else { panic!("a type interns") };
    let Ok(prot) = b.types.intern(PNode::Adt(PROTECTED, List::EMPTY)) else { panic!("a type interns") };
    let Ok(ref_prot) = b.types.intern(PNode::Ref(Mutbl::Not, prot)) else { panic!("a type interns") };
    let (raw, q, p) = (b.bind("raw"), b.bind("q"), b.bind("p"));
    let e0 = b.int(42, Some(IntSuffix::Uint(UintTy::Usize)));
    let e1 = b.int(0, Some(IntSuffix::Uint(UintTy::Usize)));
    let arr = b.array(&[e0, e1]);
    let raw_e = b.local(raw);
    let ref_raw = b.e(Expr::Ref { mutbl: Mutbl::Not, operand: raw_e });
    let q_init = b.call("transmute", &[ref_raw]);
    let q_e = b.local(q);
    let four = b.int(4, Some(IntSuffix::Uint(UintTy::Usize)));
    let pair = b.tuple(&[q_e, four]);
    let p_init = b.call("transmute", &[pair]);
    let p_e = b.local(p);
    let res = b.call("length", &[p_e]);
    let root = b.block(
        &[
            Stmt::Let { pat: raw, ty: None, init: Some(arr), else_: None },
            Stmt::Let { pat: q, ty: Some(p_usize), init: Some(q_init), else_: None },
            Stmt::Let { pat: p, ty: Some(ref_prot), init: Some(p_init), else_: None },
        ],
        Some(res),
    );
    let built = build(&w, &b, root).unwrap_or_else(|e| panic!("{e}"));
    #[cfg(target_arch = "aarch64")]
    assert_eq!(run_native_with(&[], &[(LENGTH, None, &length_built), (MAIN, None, &built)]), 42);
    let _ = (built, length_built);
}

/// Auto-ref method calls on a `static` (`STATIC.method()`) must borrow the static place directly
/// via `data_addr` and NEVER materialize a stack-temporary copy of the static.
#[test]
fn a_static_method_call_borrows_the_static_place_without_stack_copy() {
    let mut w = TestWorld::new();
    let counter_adt = ItemKey(50);
    let counter_imp = ItemKey(51);
    let counter_read = ItemKey(52);
    let counter_static = ItemKey(53);
    w.strukt(50, "Counter", &[("value", U32)]);
    let counter_node = PNode::Adt(counter_adt, List::EMPTY);
    let ref_counter = w.ref_(Mutbl::Not, counter_node);
    w.func(1, "main", &[], U32);
    w.func(52, "read", &[ref_counter], U32);
    w.method(counter_adt, "read", counter_imp, counter_read);
    w.func(53, "COUNTER", &[], counter_node);
    with alloc = blaze_own::testing::heap().alloc() {
        w.statics.0.push((
            counter_static,
            StaticItem { thread_local: false, mutable: false, extern_weak: false },
        ));
    }

    let mut b = BodyBuf::new();
    let recv_path = b.path("COUNTER");
    let recv = b.e(Expr::Path(recv_path));
    let call = b.e(Expr::MethodCall {
        receiver: recv,
        name: Name::of("read"),
        generic_args: List::EMPTY,
        args: List::EMPTY,
        scope: ScopeId(0),
    });
    let root = b.block(&[], Some(call));

    let built = build(&w, &b, root).unwrap_or_else(|e| panic!("{e}"));
    let text = blaze_lir::print(built.func.view());
    assert!(text.contains("data_addr"), "expected direct static address:\n{text}");
    assert!(
        !text.contains("stack_addr"),
        "static auto-ref method call must not copy the static to a stack temp:\n{text}"
    );
    assert_eq!(
        text.lines().filter(|l| l.contains("store") || l.contains("memcpy")).count(),
        0,
        "static auto-ref method call must not emit a copy store:\n{text}"
    );
    assert_eq!(built.statics.as_slice(), &[counter_static]);
}

/// Foreign `#[linkage = "extern_weak"]` statics (e.g. Linux `std`'s `__cxa_thread_atexit_impl:
/// Option<extern "C" fn(...)>` and `__dso_handle: *mut u8`) evaluate directly to the symbol's
/// address (or null when undefined) and MUST NEVER emit a `load` dereferencing the symbol's
/// `data_addr` (which would read machine-code prologue bytes as a function pointer and jump to
/// an unaligned PC -> SIGBUS, or dereference null -> SIGSEGV).
#[test]
fn extern_weak_static_evaluates_to_symbol_address_without_deref() {
    let mut w = TestWorld::new();
    let weak_ptr_static = ItemKey(60);
    let weak_fn_static = ItemKey(61);
    let normal_ptr_static = ItemKey(62);
    let u8_ptr = PNode::Ptr(Mutbl::Mut, w.ty(U8));
    let u32_ty = w.ty(U32);
    let Ok(fn_sig) = w.types.intern_list(&[u32_ty]) else { panic!("fn sig list") };
    let c_fn_ptr = PNode::FnPtr(
        fn_sig,
        blaze_typeck::FnPtrHeader { abi: blaze_typeck::Abi::C, safety: blaze_typeck::Safety::Unsafe, c_variadic: false },
    );
    w.enum_(70, &[("None", CtorKind::Unit, &[]), ("Some", CtorKind::Tuple, &[("0", c_fn_ptr)])]);
    let opt_fn = PNode::Adt(ItemKey(70), List::EMPTY);

    w.func(1, "main", &[], u8_ptr);
    w.func(60, "WEAK_PTR", &[], u8_ptr);
    w.func(61, "WEAK_FN", &[], opt_fn);
    w.func(62, "NORMAL_PTR", &[], u8_ptr);
    with alloc = blaze_own::testing::heap().alloc() {
        w.statics.0.push((
            weak_ptr_static,
            StaticItem { thread_local: false, mutable: false, extern_weak: true },
        ));
        w.statics.0.push((
            weak_fn_static,
            StaticItem { thread_local: false, mutable: false, extern_weak: true },
        ));
        w.statics.0.push((
            normal_ptr_static,
            StaticItem { thread_local: false, mutable: false, extern_weak: false },
        ));
    }

    // 1. Pointer-typed `extern_weak` static (`__dso_handle: *mut u8`): returns `data_addr` directly,
    //    with zero loads from the static address.
    let mut b_ptr = BodyBuf::new();
    let p_path = b_ptr.path("WEAK_PTR");
    let p_expr = b_ptr.e(Expr::Path(p_path));
    let p_root = b_ptr.block(&[], Some(p_expr));
    let built_ptr = build(&w, &b_ptr, p_root).unwrap_or_else(|e| panic!("{e}"));
    let text_ptr = blaze_lir::print(built_ptr.func.view());
    assert!(text_ptr.contains("data_addr"), "expected data_addr for WEAK_PTR:\n{text_ptr}");
    assert!(
        !text_ptr.contains("load"),
        "extern_weak pointer static must not dereference its symbol address:\n{text_ptr}"
    );
    assert_eq!(built_ptr.statics.as_slice(), &[weak_ptr_static]);

    // 2. Niche-enum `extern_weak` static (`Option<unsafe extern "C" fn() -> u32>`): stores
    //    `data_addr` into a temp slot rather than loading/copying bytes from `data_addr`.
    let mut w_opt = TestWorld::new();
    let u32_ty2 = w_opt.ty(U32);
    let Ok(fn_sig2) = w_opt.types.intern_list(&[u32_ty2]) else { panic!("fn sig list") };
    let c_fn_ptr2 = PNode::FnPtr(
        fn_sig2,
        blaze_typeck::FnPtrHeader { abi: blaze_typeck::Abi::C, safety: blaze_typeck::Safety::Unsafe, c_variadic: false },
    );
    w_opt.enum_(70, &[("None", CtorKind::Unit, &[]), ("Some", CtorKind::Tuple, &[("0", c_fn_ptr2)])]);
    let opt_fn2 = PNode::Adt(ItemKey(70), List::EMPTY);
    w_opt.func(1, "main", &[], opt_fn2);
    w_opt.func(61, "WEAK_FN", &[], opt_fn2);
    with alloc = blaze_own::testing::heap().alloc() {
        w_opt.statics.0.push((
            weak_fn_static,
            StaticItem { thread_local: false, mutable: false, extern_weak: true },
        ));
    }
    let mut b_opt = BodyBuf::new();
    let f_path = b_opt.path("WEAK_FN");
    let f_expr = b_opt.e(Expr::Path(f_path));
    let f_root = b_opt.block(&[], Some(f_expr));
    let built_opt = build(&w_opt, &b_opt, f_root).unwrap_or_else(|e| panic!("{e}"));
    let text_opt = blaze_lir::print(built_opt.func.view());
    assert!(text_opt.contains("data_addr"), "expected data_addr for WEAK_FN:\n{text_opt}");
    let Some(addr_val) = text_opt
        .lines()
        .find_map(|line| {
            line.contains("data_addr")
                .then(|| line.trim().split_whitespace().next())
                .flatten()
        })
    else {
        panic!("data_addr result SSA name");
    };
    let derefs_sym = text_opt.lines().any(|line| {
        (line.contains("load") || line.contains("memcpy") || line.contains("memmove"))
            && line.contains(addr_val)
    });
    assert!(
        !derefs_sym,
        "extern_weak Option<fn> static must never dereference `{addr_val}`:\n{text_opt}"
    );
    assert_eq!(built_opt.statics.as_slice(), &[weak_fn_static]);

    // 3. Control: ordinary (non-extern_weak) pointer static MUST still load from `data_addr`.
    let mut b_norm = BodyBuf::new();
    let n_path = b_norm.path("NORMAL_PTR");
    let n_expr = b_norm.e(Expr::Path(n_path));
    let n_root = b_norm.block(&[], Some(n_expr));
    let built_norm = build(&w, &b_norm, n_root).unwrap_or_else(|e| panic!("{e}"));
    let text_norm = blaze_lir::print(built_norm.func.view());
    assert!(text_norm.contains("data_addr"), "expected data_addr for NORMAL_PTR:\n{text_norm}");
    assert!(
        text_norm.contains("load"),
        "control non-extern_weak static must load from its memory address:\n{text_norm}"
    );
    assert_eq!(built_norm.statics.as_slice(), &[normal_ptr_static]);
}
