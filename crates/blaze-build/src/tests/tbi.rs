//! Build typed enum constructors and matches, then exercise their packed words on ARM64.

use super::{
    Arm, BindAnn, BodyBuf, Built, CtorKind, Expr, ExprId, Global, Intrinsic, ItemKey, List, MAIN, Mutbl, Name, PNode, Pat,
    PatId, TestWorld, U32, U8, UintTy, build,
};
use blaze_emit::{EmitProfile, Isa, emit_opt_record_with_profile, emit_record};
use blaze_launch_rt::exec::Executable;
use blaze_own::Alloc;
use blaze_tier::{Arch, Machine, Named, Names, Os, Outside, RoutinePlaces};
use blaze_typeck::UnOp;

const U64: PNode = PNode::Uint(UintTy::U64);
const ENUM: ItemKey = ItemKey(30);
const MACHINE: Machine = Machine {
    arch: Arch::Arm64,
    os: if cfg!(target_os = "macos") { Os::MacOs } else { Os::Linux },
    features: Machine::LSE,
};

struct LeafNames;

impl Names for LeafNames {
    fn name(&self, _: Outside) -> Option<Named<'_>> {
        None
    }

    fn routines(&self) -> RoutinePlaces {
        RoutinePlaces::NONE
    }
}

fn match_arms(body: &mut BodyBuf, scrutinee: ExprId, arms: &[(PatId, ExprId)]) -> ExprId {
    let Ok(start) = u32::try_from(body.arms.0.len()) else { panic!("fixture index") };
    with alloc = blaze_own::testing::heap().alloc() {
        for &(pat, value) in arms {
            body.arms.0.push(Arm { pat, guard: None, body: value });
        }
    }
    let Ok(len) = u32::try_from(arms.len()) else { panic!("fixture index") };
    body.e(Expr::Match { scrutinee, arms: List { start, len } })
}

fn variant_pat(body: &mut BodyBuf, name: &str, payload: PatId) -> PatId {
    let path = body.path(name);
    let elems = body.pats_list(&[payload]);
    body.pat(Pat::TupleStruct { path, elems, rest: None })
}

fn make_enum(left: &str, right: &str, empty: bool) -> (TestWorld, PNode, PNode, PNode) {
    let mut world = TestWorld::new();
    let Ok(a) = world.types.intern(U64) else { panic!("intern u64") };
    let Ok(b) = world.types.intern(U32) else { panic!("intern u32") };
    let a = PNode::Ref(Mutbl::Not, a);
    let b = PNode::Ref(Mutbl::Not, b);
    let args = if empty {
        world.enum_(ENUM.0, &[
            (left, CtorKind::Tuple, &[("0", a)]),
            (right, CtorKind::Tuple, &[("0", b)]),
            ("Empty", CtorKind::Unit, &[]),
        ]);
        List::EMPTY
    } else {
        // Model the standard Result<T, E> declaration in this source-free test world.
        world.generic_enum(ENUM.0, 2, &[
            (left, CtorKind::Tuple, &[("0", PNode::Param(0))]),
            (right, CtorKind::Tuple, &[("0", PNode::Param(1))]),
        ]);
        let args = [world.ty(a), world.ty(b)];
        match world.types.intern_list(&args) {
            Ok(list) => list,
            Err(err) => panic!("intern enum arguments: {err:?}"),
        }
    };
    (world, a, b, PNode::Adt(ENUM, args))
}

fn build_constructor(left: &str, right: &str, empty: bool) -> Built<Global> {
    let (mut world, a, b, _) = make_enum(left, right, empty);
    world.func(MAIN.0, "main", &[U64, a, b], U64);
    world.generic_func(6, "transmute", 2, &[PNode::Param(0)], PNode::Param(1));
    with alloc = blaze_own::testing::heap().alloc() {
        world.intrinsics.0.push((ItemKey(6), Intrinsic::Table(crate::intrinsics::Which::Transmute)));
    }
    let mut body = BodyBuf::new();
    let pick = body.bind("pick");
    let first = body.bind("first");
    let second = body.bind("second");
    with alloc = blaze_own::testing::heap().alloc() {
        body.params.0.extend_from_slice(&[pick, first, second]);
    }
    let scrutinee = body.local(pick);
    let first = body.local(first);
    let second = body.local(second);
    let a = body.call(left, &[first]);
    let b = body.call(right, &[second]);
    let zero = body.pat_int(0);
    let wild = body.pat(Pat::Wild);
    let value = if empty {
        let one = body.pat_int(1);
        let path = body.path("Empty");
        let unit = body.e(Expr::Path(path));
        match_arms(&mut body, scrutinee, &[(zero, a), (one, b), (wild, unit)])
    } else {
        match_arms(&mut body, scrutinee, &[(zero, a), (wild, b)])
    };
    let root = body.call("transmute", &[value]);
    match build(&world, &body, root) {
        Ok(built) => built,
        Err(err) => panic!("build enum constructor: {err}"),
    }
}

fn build_match(left: &str, right: &str, empty: bool, compare: bool) -> Built<Global> {
    let (mut world, _, ref_u32, enum_node) = make_enum(left, right, empty);
    let Ok(enum_ty) = world.types.intern(enum_node) else { panic!("intern enum") };
    world.func(MAIN.0, "main", &[PNode::Ref(Mutbl::Not, enum_ty), ref_u32], U64);
    if compare {
        world.generic_func(6, "ptr_cmp", 1, &[PNode::Param(0), PNode::Param(0)], U8);
        with alloc = blaze_own::testing::heap().alloc() {
            world.intrinsics.0.push((ItemKey(6), Intrinsic::Table(crate::intrinsics::Which::PtrGuaranteedCmp)));
        }
    }

    let mut body = BodyBuf::new();
    let result = body.bind("result");
    let expected = body.bind("expected");
    with alloc = blaze_own::testing::heap().alloc() {
        body.params.0.extend_from_slice(&[result, expected]);
    }
    let result = body.local(result);
    let scrutinee = body.e(Expr::Unary { op: UnOp::Deref, operand: result });
    let a = body.bind("a");
    let b = if compare {
        body.pat(Pat::Bind {
            ann: BindAnn { by_ref: Some(Mutbl::Not), mutable: false },
            name: Name::of("b"),
            sub: None,
            ty: None,
        })
    } else {
        body.bind("b")
    };
    let pa = variant_pat(&mut body, left, a);
    let pb = variant_pat(&mut body, right, b);
    let a = body.local(a);
    let a = body.e(Expr::Unary { op: UnOp::Deref, operand: a });
    let b = body.local(b);
    let b = body.e(Expr::Unary { op: UnOp::Deref, operand: b });
    let b = if compare {
        let expected = body.local(expected);
        let Ok(u32_ty) = body.types.intern(U32) else { panic!("intern u32") };
        let Ok(raw_ptr) = body.types.intern(PNode::Ptr(Mutbl::Not, u32_ty)) else { panic!("intern *const u32") };
        let b = body.e(Expr::Cast { operand: b, ty: raw_ptr });
        let expected = body.e(Expr::Cast { operand: expected, ty: raw_ptr });
        body.call("ptr_cmp", &[b, expected])
    } else {
        b
    };
    let Ok(out) = body.types.intern(U64) else { panic!("intern u64") };
    let b = body.e(Expr::Cast { operand: b, ty: out });
    let root = if empty {
        let path = body.path("Empty");
        let pat = body.pat(Pat::Path(path));
        let value = body.int(99, None);
        match_arms(&mut body, scrutinee, &[(pa, a), (pb, b), (pat, value)])
    } else {
        match_arms(&mut body, scrutinee, &[(pa, a), (pb, b)])
    };
    match build(&world, &body, root) {
        Ok(built) => built,
        Err(err) => panic!("build enum match: {err}"),
    }
}

fn native(built: &Built<Global>, profile: Option<EmitProfile>, check: impl FnOnce(&[u8])) -> Executable {
    assert!(built.refs.is_empty());
    let func = built.func.verified();
    let alloc = Alloc::global();
    let record = match profile {
        Some(profile) => emit_opt_record_with_profile(
            func, &LeafNames, &RoutinePlaces::NONE, MACHINE, profile, &[], alloc,
        ).map(|(emitted, _, _)| emitted),
        None => {
            let isa = Isa {
                arch: MACHINE.arch,
                lse: MACHINE.features & Machine::LSE != 0,
                os: if cfg!(target_os = "macos") { blaze_emit::Os::MacOs } else { blaze_emit::Os::Linux },
            };
            emit_record(func, &LeafNames, &RoutinePlaces::NONE, isa, alloc).map(|(emitted, _)| emitted)
        }
    };
    let emitted = match record {
        Ok(emitted) => emitted,
        Err(err) => panic!("emit native code: {err:?}"),
    };
    assert!(emitted.relocs.is_empty() && emitted.words.is_empty() && emitted.relro.is_empty());
    check(&emitted.code);
    match Executable::new(&emitted.code, 0) {
        Ok(executable) => executable,
        Err(err) => panic!("create executable: {err:?}"),
    }
}

fn contains_instruction(code: &[u8], mask: u32, bits: u32) -> bool {
    code.chunks_exact(4).any(|word| {
        let Ok(bytes) = <[u8; 4]>::try_from(word) else { panic!("expected a four-byte instruction") };
        u32::from_le_bytes(bytes) & mask == bits
    })
}

#[test]
#[expect(unsafe_code, reason = "invoke mapped tagged-pointer fixtures with their declared ABIs")]
fn tbi_aarch64_native_construct_match_deref_and_compare() {
    let (wide, narrow, other) = (0x1234_5678_89ab_cdefu64, 0x1122_3344u32, 0x5566_7788u32);
    for (left, right, empty) in [("Ok", "Err", false), ("A", "B", true)] {
        let constructor = build_constructor(left, right, empty);
        let deref = build_match(left, right, empty, false);
        let compare = build_match(left, right, empty, true);
        for profile in [None, Some(EmitProfile::Fast), Some(EmitProfile::Opt)] {
            let make_exec = native(&constructor, profile, |_| {});
            let get_exec = native(&deref, profile, |code| {
                assert!(contains_instruction(code, 0xffff_fc00, 0xd378_fc00), "missing lsr #56 ({profile:?})");
                // Match bindings can materialize canonical pointers in local slots.
                // The emitter's direct-address test checks mask elimination when no such use exists.
            });
            let equal_exec = native(&compare, profile, |code| {
                assert!(contains_instruction(code, 0xffff_fc00, 0x9240_dc00)
                    || contains_instruction(code, 0xffe0_fc00, 0x8a00_0000), "missing canonical address mask ({profile:?})");
            });
            // SAFETY: the three emitted functions have these scalar/pointer ABI signatures,
            // and the live objects passed to them outlast every call.
            let make: extern "C" fn(u64, *const u64, *const u32) -> u64 = unsafe { make_exec.as_fn() };
            let get: extern "C" fn(*const u64, *const u32) -> u64 = unsafe { get_exec.as_fn() };
            let equal: extern "C" fn(*const u64, *const u32) -> u64 = unsafe { equal_exec.as_fn() };
            let wide_ptr = &raw const wide;
            let narrow_ptr = &raw const narrow;
            let a = make(0, wide_ptr, narrow_ptr);
            let b = make(1, wide_ptr, narrow_ptr);
            assert_eq!(a, blaze_own::blaze_int::Cast::<usize, u64>::widen(wide_ptr.addr()) & crate::layout::TBI_ADDR_MASK);
            assert_eq!(b, (blaze_own::blaze_int::Cast::<usize, u64>::widen(narrow_ptr.addr()) & crate::layout::TBI_ADDR_MASK) | (1 << 56));
            assert_eq!(get(&raw const a, narrow_ptr), wide);
            assert_eq!(get(&raw const b, narrow_ptr), u64::from(narrow));
            assert_eq!(equal(&raw const b, narrow_ptr), 1);
            assert_eq!(equal(&raw const b, &raw const other), 0);
            if empty {
                let unit = make(2, wide_ptr, narrow_ptr);
                assert_eq!(unit, 2 << 56);
                assert_eq!(get(&raw const unit, narrow_ptr), 99);
            }
        }
    }
}
