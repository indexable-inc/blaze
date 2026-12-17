//! Engine piece E2a: a frozen head is a pure function of its item (front2/tables/head.rs).
//!
//! One no_core crate (`app`, over a `core` of the sized family) holds a trait with an
//! associated type and const and a provided fn, a generic struct with a where-clause impl of it,
//! a tuple struct, an enum with constructors, an inherent impl, a where-clause fn and an
//! `impl Trait` return. Every cell of `app` (head.rs `cell_of`) is frozen:
//! - ALONE: each in a fresh store (`freeze`);
//! - FORWARD: in one store, each exported right after it is made, in key order;
//! - REVERSED: in one store, all made in reverse order, then each exported;
//!
//! and the bytes must be equal (`frozen_bytes_do_not_depend_on_what_was_made_before`). Then a
//! frozen head read back equals the store's head (`a_frozen_head_imports_as_today_s_head`), the
//! planted bug (a job-local `PTy` index exported) is caught by the same comparison
//! (`a_job_local_id_is_caught`), and the two `HeadSource`s answer alike.

use blaze_id::{ContentId, CrateItemKey, ItemKey as LibKey};
use blaze_own::Alloc;
use blaze_own::cap::{String, Vec};
use blaze_scope::graph::{CrateId, Sysroot};
use blaze_scope::resolve::{CrateInput, Names, SourceTexts, aligned, resolve_crates};
use blaze_scope::task::Serial;
use blaze_scope::{items_record, names_record};
use blaze_surface::{Edition, ItemKind};
use blaze_unit_graph::{Implicit, Prelude, StdIs};

use super::head::{FreezeError, FreezeFailure, FrozenHead, FrozenHeads, FrozenHeadsOpts, HeadSource, Plant, SeededHeads, SeededHeadsOpts, StoreHeads, StoreHeadsOpts, export, freeze, head_task, reads_seen, want_bytes};
use crate::front2::by_origin;
use crate::front2::head_record::{self, HeadAt};
use crate::front2::heads::{Store, Want};
use crate::front2::keys::{Keys, MemberKind, checker_of, member_key_of};
use crate::front2::lifetimes::LifeOf;
use crate::front2::project::head_digest::{import_with_opaque_origins, opaque_origin, want_digest_in};
use crate::front2::source::{Load, LoadedExpansion, Log, NamesSource, Records};
use crate::guarded::{Covariant, dedup_sorted, guard};

pub(crate) const CORE: &str = "#![no_core]
#![feature(no_core, lang_items)]
pub mod marker {
    #[lang = \"pointee_sized\"]
    pub trait PointeeSized {}
    #[lang = \"meta_sized\"]
    pub trait MetaSized: PointeeSized {}
    #[lang = \"sized\"]
    pub trait Sized: MetaSized {}
}
pub mod prelude {
    pub mod v1 {
        pub use crate::marker::Sized;
    }
    pub mod rust_2015 {
        pub use super::v1::*;
    }
    pub mod rust_2018 {
        pub use super::v1::*;
    }
    pub mod rust_2021 {
        pub use super::v1::*;
    }
    pub mod rust_2024 {
        pub use super::v1::*;
    }
}
";

const APP: &str = "#![no_std]
pub trait Area {
    type Unit;
    const SIDES: u32;
    fn area(&self) -> u32;
    fn twice(&self) -> u32 {
        0
    }
}
pub struct Rect<T> {
    pub w: T,
    pub h: T,
}
pub struct Square(pub u32);
#[non_exhaustive]
pub enum Shape {
    Sq(Square),
    #[cold]
    #[non_exhaustive]
    Pair(u32, u32),
    #[non_exhaustive]
    Empty,
}
impl<T> Area for Rect<T>
where
    T: Area,
{
    type Unit = T;
    const SIDES: u32 = 4;
    fn area(&self) -> u32 {
        0
    }
}
impl Area for Square {
    type Unit = u32;
    const SIDES: u32 = 4;
    fn area(&self) -> u32 {
        0
    }
}
impl<T: Area> Rect<T> {
    pub const CORNERS: u32 = 4;
    pub fn new(w: T, h: T) -> Rect<T> {
        Rect { w, h }
    }
}
pub fn total<T>(x: &T) -> u32
where
    T: Area<Unit = u32>,
{
    0
}
pub fn shaped(s: Square) -> impl Area {
    s
}
pub fn pick(s: Shape, r: &Rect<Square>) -> Shape {
    s
}
pub trait Walk {
    type Iter<'a>
    where
        Self: 'a;
    type Buf<const N: usize>;
}
pub enum Dir {
    Up,
    Down,
}
pub struct Grid<const N: usize>;
impl<const N: usize> Grid<N> {
    pub fn size(&self) -> u32 {
        0
    }
}
pub fn longer<'a, 'b: 'a>(x: &'a u32, y: &'b u32) -> &'a u32 {
    x
}
";

/// World indexes: 0 `app` (the owner), 1 `core`.
const APP_AT: usize = 0;
pub(crate) const CORE_AT: usize = 1;

/// The fixture's texts: `app` is [`APP`], or an edit of it.
struct Texts {
    app: &'static str,
    core: &'static str,
}

impl SourceTexts<'static> for Texts {
    fn read(&self, krate: usize, path: &str) -> Option<&'static str> {
        match (krate, path) {
            (APP_AT, "/app/lib.rs") => Some(self.app),
            (CORE_AT, "/core/lib.rs") => Some(self.core),
            _ => None,
        }
    }
}

pub(crate) fn a() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

/// Corrupt the same field in a live head and in a valid record. Compare the
/// exact shape error so a truncated record cannot accidentally pass the test.
#[test]
fn signature_columns_have_one_canonical_shape() {
    use blaze_driver::world_hooks::{FnAuthority, UsingParams};
    use blaze_ty::{CallableCapture, effect_ty::{EffectRowSet, EffectSet}};
    use blaze_typeck::{FieldView, FloatTy, FnPtrHeader, IntTy, ItemKey, Mutbl, Name, PNode, UintTy, UsingParam};
    use crate::front2::head_record::{HeadRecordError, HeadRef};
    use crate::front2::heads::FnHead;
    use crate::guarded::OwnedVec;

    let tys = crate::must_ok(crate::front2::rows::stable_tys(a()), "stable signature table");
    let b = crate::must_ok(tys.intern_shared(PNode::Bool), "bool");
    let r = crate::must_ok(tys.intern_shared(PNode::Ref(Mutbl::Not, b)), "reference");
    let io = crate::must_ok(tys.intern_list_shared(&[b]), "callable output");
    let f = crate::must_ok(tys.intern_shared(PNode::FnPtr(io, FnPtrHeader::RUST)), "callable");
    let lib = LibKey(ContentId([0x51; 32]));
    let text = "fn test(&self, x: &bool, f: fn() -> bool) using fs: bool {}";
    let mut head = FnHead::inline_const(lib, text, lib, b, a());
    head.self_param = true;
    head.inputs = OwnedVec::from_slice_in(&[r, r, f, b], a());
    head.input_names = OwnedVec::from_slice_in(&[None; 4], a());
    head.positional_opt_out = OwnedVec::from_slice_in(&[true, false, true, true], a());
    head.authority = FnAuthority::from_head(blaze_effects::ItemRow::Unmarked, None,
        UsingParams::from_slice_in(&[UsingParam { name: Name::of("fs"), mutbl: Mutbl::Not, param_index: 3 }], a()), false);
    let contract = |base| Some((CallableCapture::Move, EffectRowSet::concrete(base)));
    let callables = [None, None, contract(EffectSet::PURE), None];
    head.param_callables = OwnedVec::from_slice_in(&callables, a());
    let shared = FieldView::WHOLE_SHARED;
    head.param_views = OwnedVec::from_slice_in(&[(0, shared), (1, FieldView::EMPTY)], a());
    let encode = |head: &FnHead<'_>| head_record::encode(HeadRef::Fn {
        key: ItemKey(17), head, preds: None, static_: None, regions: None, misses: &[],
    }, tys.view(), a());
    let bytes = crate::must_ok(encode(&head), "encode signature");
    let decoded = crate::must_ok(head_record::decode(&bytes, Some(text), &tys, a()), "decode signature");
    assert_eq!(crate::must_ok(head_record::encode(decoded.as_ref(), tys.view(), a()), "re-encode signature").as_slice(), bytes.as_slice());
    let check_decode = |bytes: &[u8], before: &[u8], after: &[u8], why: &str| {
        let mut positions = bytes.windows(before.len()).enumerate().filter(|(_, slice)| *slice == before);
        let (at, _) = crate::must_some(positions.next(), "signature marker");
        assert!(positions.next().is_none(), "ambiguous marker for {why}");
        let mut corrupt = bytes.to_vec();
        corrupt.splice(at..at + before.len(), after.iter().copied());
        assert!(matches!(head_record::decode(&corrupt, Some(text), &tys, a()),
            Err(HeadRecordError::Shape { what }) if what == why), "read {why}");
    };
    let check_corruption = |bytes: &[u8], bad: &FnHead<'_>, before: &[u8], after: &[u8], why: &str| {
        assert!(matches!(encode(bad), Err(HeadRecordError::Shape { what }) if what == why), "write {why}");
        check_decode(bytes, before, after, why);
    };
    let refused = |bad: &FnHead<'_>, before: &[u8], after: &[u8], why: &str| {
        check_corruption(&bytes, bad, before, after, why);
    };

    // Positional opt-outs, absent defaults, callable flag and first contracts.
    let required = [1, 0, 1, 1, 0, 1, 0, 0, 1, 3];
    let tags = |scalars: [Option<u128>; 4]| {
        let mut marker = [1u8, 0, 1, 1, 1].to_vec();
        for scalar in scalars {
            match scalar {
                None => marker.push(0),
                Some(bits) => {
                    marker.push(2);
                    marker.extend_from_slice(&bits.to_le_bytes());
                }
            }
        }
        marker.extend_from_slice(&[1, 0, 0, 1, 3]);
        marker
    };
    for (scalars, why) in [
        ([Some(0), None, None, None], "a receiver or capability default"),
        ([None, None, None, Some(0)], "a receiver or capability default"),
        ([None; 4], "an empty parameter default column"),
    ] {
        let flags = scalars.map(|scalar| scalar.is_some());
        head.param_defaults = OwnedVec::from_slice_in(&flags, a());
        head.default_scalars = OwnedVec::from_slice_in(&scalars, a());
        refused(&head, &required, &tags(scalars), why);
    }
    // Old records could advertise a default with tag 1 and no scalar payload.
    check_decode(&bytes, &required, &[1, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 3],
        "a parameter default without scalar bits");
    check_decode(&bytes, &required, &[1, 0, 1, 1, 1, 0, 3, 0, 0, 1, 0, 0, 1, 3],
        "inconsistent parameter default columns");
    let defaults = [false, true, false, false];
    head.param_defaults = OwnedVec::from_slice_in(&defaults, a());
    head.default_scalars = OwnedVec::new_in(a());
    assert!(matches!(encode(&head), Err(HeadRecordError::Shape { what: "inconsistent parameter default columns" })));
    head.default_scalars = OwnedVec::from_slice_in(&[None, None, Some(1), None], a());
    assert!(matches!(encode(&head), Err(HeadRecordError::Shape { what: "inconsistent parameter default columns" })));
    head.param_defaults = OwnedVec::new_in(a());
    assert!(matches!(encode(&head), Err(HeadRecordError::Shape { what: "inconsistent parameter default columns" })));
    let port = crate::must_ok(tys.intern_shared(PNode::Uint(UintTy::U16)), "port base");
    let bounds = [1, 65535].map(|bits| crate::must_ok(tys.intern_shared(PNode::ConstValue { ty: port, bits }), "port bound"));
    let range = crate::must_ok(tys.intern_list_shared(&bounds), "port range");
    let [one, three, seven, nine] = [1, 3, 7, 9].map(|bits| {
        crate::must_ok(tys.intern_shared(PNode::ConstValue { ty: port, bits }), "disjoint bound")
    });
    let disjoint = crate::must_ok(tys.intern_list_shared(&[one, three, seven, nine]), "disjoint ranges");
    let ch = crate::must_ok(tys.intern_shared(PNode::Char), "char base");
    let char_ranges = |lo, hi| {
        let bounds = [0x41, 0x5a, 0x3b1, 0x3c9, lo, hi].map(|bits| {
            crate::must_ok(tys.intern_shared(PNode::ConstValue { ty: ch, bits }), "char bound")
        });
        PNode::Pat(ch, crate::must_ok(tys.intern_list_shared(&bounds), "char ranges"))
    };
    let chars = char_ranges(0xd7ff, 0xe000);
    let signed = crate::must_ok(tys.intern_shared(PNode::Int(IntTy::Isize)), "isize");
    let negative_bounds = [u128::MAX - 1, u128::MAX].map(|bits| {
        crate::must_ok(tys.intern_shared(PNode::ConstValue { ty: signed, bits }), "negative isize bound")
    });
    let negative = PNode::Pat(signed, crate::must_ok(tys.intern_list_shared(&negative_bounds), "negative isize range"));
    assert_eq!(crate::front2::consts::primitive_bits("'λ'", PNode::Char), Some(0x3bb));
    for (node, valid, invalid) in [
        (chars, Some(0x41), 0x61),
        (chars, Some(0x3bb), 0xd800),
        (chars, Some(0xe000), (1 << 32) + 0x41),
        // 'A' matches the first range, but every later endpoint and pair must be valid.
        (char_ranges(0xd800, 0xe000), None, 0x41),
        (char_ranges(0xd7ff, 0xd800), None, 0x41),
        (char_ranges(u128::from(b'z'), u128::from(b'a')), None, 0x41),
        (PNode::Pat(port, range), Some(443), 0),
        (PNode::Pat(port, disjoint), Some(3), 4),
        (PNode::Pat(port, disjoint), Some(8), 6),
        (PNode::Uint(UintTy::U8), Some(255), 256u128),
        (PNode::Int(IntTy::I8), Some(255), 256),
        // B4 `isize is -2..=-1 = -1` has positive default bits under B8.
        (negative, Some(0xffff_ffff), 0),
        (PNode::Uint(UintTy::Usize), Some(u128::from(u64::MAX)), 1 << 64),
        (PNode::Bool, Some(1), 2),
        (PNode::Char, Some(0x10ffff), 0xd800),
        (PNode::Float(FloatTy::F32), Some(u128::from(u32::MAX)), 1 << 32),
        (PNode::Ref(Mutbl::Not, b), None, 0),
    ] {
        let input = crate::must_ok(tys.intern_shared(node), "default parameter");
        head.inputs = OwnedVec::from_slice_in(&[r, input, f, b], a());
        head.param_defaults = OwnedVec::new_in(a());
        head.default_scalars = OwnedVec::new_in(a());
        let baseline = crate::must_ok(encode(&head), "required parameter");
        let scalars = [None, Some(invalid), None, None];
        head.param_defaults = OwnedVec::from_slice_in(&defaults, a());
        head.default_scalars = OwnedVec::from_slice_in(&scalars, a());
        check_corruption(&baseline, &head, &required, &tags(scalars), "a scalar default outside its parameter type");
        if valid.is_some() {
            head.default_scalars = OwnedVec::from_slice_in(&[None, valid, None, None], a());
            let good = crate::must_ok(encode(&head), "scalar default");
            let decoded = crate::must_ok(head_record::decode(&good, Some(text), &tys, a()), "read scalar default");
            assert!(matches!(decoded.as_ref(), HeadRef::Fn { head, .. }
                if head.default_scalars.as_slice() == [None, valid, None, None]));
        }
    }
    // A match in the first range must not hide malformed later bounds.
    let wrong = crate::must_ok(tys.intern_shared(PNode::ConstValue { ty: b, bits: 1 }), "bool bound");
    head.param_defaults = OwnedVec::from_slice_in(&defaults, a());
    head.default_scalars = OwnedVec::from_slice_in(&[None, Some(2), None, None], a());
    let malformed: [&[_]; 4] = [&[], &[one, three, seven], &[one, three, seven, b], &[one, three, seven, wrong]];
    for bounds in malformed {
        let ranges = crate::must_ok(tys.intern_list_shared(bounds), "malformed ranges");
        let input = crate::must_ok(tys.intern_shared(PNode::Pat(port, ranges)), "malformed refinement");
        head.inputs = OwnedVec::from_slice_in(&[r, input, f, b], a());
        assert!(matches!(encode(&head), Err(HeadRecordError::Shape { .. })));
    }
    head.inputs = OwnedVec::from_slice_in(&[r, r, f, b], a());
    head.param_defaults = OwnedVec::new_in(a());
    head.default_scalars = OwnedVec::new_in(a());

    // Callable flag, two absent contracts, one move contract and a final absence.
    let row = [1, 0, 0, 1, 3, 0, 0, 0, 0, 0, 0, 0];
    head.param_callables = OwnedVec::from_slice_in(&[None; 4], a());
    refused(&head, &row, &[1, 0, 0, 0, 0], "an empty callable column");
    head.param_callables = OwnedVec::from_slice_in(&[None, None, contract(EffectSet::FS), None], a());
    let mut legacy = row;
    crate::must_some(legacy.get_mut(5..7), "base effects").copy_from_slice(&EffectSet::FS.bits().to_le_bytes());
    refused(&head, &row, &legacy, "callable effect row");
    head.param_callables = OwnedVec::from_slice_in(&callables, a());

    let views = |first: u16, second: u16| {
        let mut marker = first.to_le_bytes().to_vec();
        marker.extend_from_slice(&shared.to_bytes());
        marker.extend_from_slice(&second.to_le_bytes());
        marker
    };
    for (first, second) in [(0, 0), (1, 0), (0, 4)] {
        head.param_views = OwnedVec::from_slice_in(&[(first, shared), (second, FieldView::EMPTY)], a());
        refused(&head, &views(0, 1), &views(first, second), "a parameter view's input slot");
    }
}

fn input(name: &'static str, root: &'static str, deps: &'static [(&'static str, usize)]) -> CrateInput<'static> {
    CrateInput {
        name,
        key: CrateItemKey(ContentId::of("blaze-ladder frozen heads crate", name.as_bytes())),
        edition: Edition::E2021,
        implicit: Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2021), proc_macro: false, entry: false },
        root,
        shown_from: "/",
        features: &[],
        deps,
        cfg: &[("target_pointer_width", Some("64")), ("target_arch", Some("aarch64"))],
        script: None,
    }
}

#[test]
fn fresh_nested_variance_skips_the_lifetime_slot() {
    const APP: &str = r#"#![feature(no_core, lang_items)]
#![no_core]
#[lang = "sized"] trait Sized {}
struct Inner<'a, T> { marker: &'a u8, consume: fn(T) }
struct Outer<'a, in T> { inner: Inner<'a, T> }
"#;
    let edition = edition::BlazeEdition::Blaze2026_11;
    let mut krate = input("app", "/app/lib.rs", &[]);
    krate.implicit = Implicit { std: StdIs::Bstd(edition), prelude: Prelude::Blaze(edition), proc_macro: false, entry: false };
    let names = crate::must_ok(
        resolve_crates(&[krate], Sysroot::default(), &Texts { app: APP, core: CORE }, &Serial, blaze_own::testing::bump()),
        "resolve nested variance",
    );
    let item = |name: &str| {
        let mut found = None;
        assert!(NamesSource::each_item(&names, APP_AT, &mut |key, _| {
            if NamesSource::name_of(&names, key) == Some(name) {
                found = Some(key);
            }
        }));
        crate::must_some(found, name)
    };
    let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "checker frame");
    let mut store = Store::new(Some(item("Sized")), &frame, a());
    crate::must_ok(store.ensure(&names, &mut Keys::new_in(a()), Want::Adt(item("Outer"))), "contravariant T");
    let inner = checker_of(item("Inner"));
    assert_eq!(store.maps.adt_lifetimes.get(&inner), None);
    assert_eq!(store.adt_declarations.get(&inner).map(|decl| decl.lifetimes), Some(1));
}

#[test]
fn pointer_defaults_without_a_width_must_agree_on_both_targets() {
    use blaze_typeck::{IntTy, PNode, UintTy};

    let tys = crate::must_ok(crate::front2::rows::stable_tys(a()), "default type table");
    let unsigned = crate::must_ok(tys.intern_shared(PNode::Uint(UintTy::Usize)), "usize");
    let signed = crate::must_ok(tys.intern_shared(PNode::Int(IntTy::Isize)), "isize");
    let validate = |input_ty, cfg: &'static [(&'static str, Option<&'static str>)], bits| {
        let mut krate = input("app", "/app/lib.rs", &[]);
        krate.cfg = cfg;
        let texts = Texts { app: "#![feature(no_core)] #![no_core]", core: CORE };
        let names = crate::must_ok(
            resolve_crates(&[krate], Sysroot::default(), &texts, &Serial, blaze_own::testing::bump()),
            "resolve cfg",
        );
        let module = crate::must_some(names.try_root(APP_AT), "app root");
        let scalar = crate::must_ok(head_record::DefaultScalarType::new(tys.view(), input_ty), "pointer scalar");
        head_record::validate_default_for_module(&names, module, scalar, bits)
    };
    let outside = Err("a scalar default outside its defining target's pointer width");
    assert_eq!(validate(unsigned, &[], 1), Ok(()));
    assert_eq!(validate(unsigned, &[], 0xffff_ffff), Ok(()));
    assert_eq!(validate(unsigned, &[], 0x1_0000_0000), outside);
    assert_eq!(validate(unsigned, &[("target_pointer_width", Some("16"))], 1), Err("invalid or unsupported `target_pointer_width` in crate cfg"));
    assert_eq!(validate(unsigned, &[("target_pointer_width", Some("64"))], 0x1_0000_0000), Ok(()));
    assert_eq!(validate(signed, &[], 1), Ok(()));
    assert_eq!(validate(signed, &[], 0x7fff_ffff), Ok(()));
    assert_eq!(validate(signed, &[], 0x8000_0000), outside);
    assert_eq!(validate(signed, &[], 0xffff_ffff), outside);
    assert_eq!(validate(signed, &[("target_pointer_width", Some("32"))], 0xffff_ffff), Ok(()));
    assert_eq!(validate(signed, &[("target_pointer_width", Some("64"))], 0xffff_ffff), Ok(()));

    let refined = |ty, lo, hi| {
        let bounds = [lo, hi].map(|bits| crate::must_ok(tys.intern_shared(PNode::ConstValue { ty, bits }), "pointer bound"));
        let ranges = crate::must_ok(tys.intern_list_shared(&bounds), "pointer range");
        crate::must_ok(tys.intern_shared(PNode::Pat(ty, ranges)), "refined pointer integer")
    };
    let negative = refined(signed, u128::MAX - 1, u128::MAX);
    let narrow = &[("target_pointer_width", Some("32"))];
    let wide = &[("target_pointer_width", Some("64"))];
    assert_eq!(validate(negative, narrow, u128::from(u32::MAX)), Ok(()));
    assert_eq!(validate(negative, wide, u128::from(u32::MAX)), outside);
    assert_eq!(validate(negative, wide, u128::from(u64::MAX)), Ok(()));
    assert_eq!(validate(negative, narrow, 0), outside);
    assert_eq!(validate(refined(signed, u128::MAX, 1), &[], 0), Ok(()));
    assert_eq!(validate(refined(signed, u128::from(u32::MAX), u128::MAX - 1), &[], 0), outside);
    let masked = u128::from(u32::MAX);
    assert_eq!(validate(refined(signed, masked, masked), narrow, masked), Ok(()));
    // All high bits set with a clear sign bit, or only some high bits set.
    assert_eq!(validate(refined(signed, !masked, 1), narrow, 0), outside);
    assert_eq!(validate(refined(signed, u128::from(u64::MAX), 1), narrow, 0), outside);
    assert_eq!(validate(refined(unsigned, u128::MAX, 1), narrow, 0), outside);
}

#[test]
fn anonymous_integer_expressions_require_suffixes_on_every_operand() {
    use crate::front2::anon::self_typed;

    let edition = parser::Edition::CURRENT;
    assert!(self_typed(edition, "1u7 + 2u7 + 3u7"));
    assert!(self_typed(edition, "1i7 + 2i7"));
    assert!(!self_typed(edition, "1u7 + 2 + 3u7"));
}

#[test]
fn compound_defaults_without_a_width_must_agree_on_both_targets() {
    use crate::front2::project::{BodyRef, ProjectWorld};
    use crate::refusal::SourceFile;

    const APP: &str = r#"#![feature(no_core, lang_items)]
#![no_core]
#[lang = "sized"] trait Sized {}
#[lang = "copy"] trait Copy {}
impl Copy for usize {}
impl Copy for isize {}
impl Copy for u7 {}
impl Copy for u8 {}
impl Copy for i8 {}
impl Copy for bool {}
fn sum(n: usize = 1usize + 2usize) -> usize { n }
fn sum_seven(x: u7 = 1u7 + 2u7 + 3u7) -> u7 { x }
fn shift(n: usize = 1usize >> 32) -> usize { n }
fn masked(n: usize = 4294967296usize & 0usize) -> usize { n }
fn signed(n: isize = 2147483648isize & 0isize) -> isize { n }
fn byte(n: u8 = 256u8 & 0u8) -> u8 { n }
fn signed_byte(n: i8 = 128i8 & 0i8) -> i8 { n }
fn minimum(n: i8 = (-128i8 & 0i8) + 0i8) -> i8 { n }
fn masked_min(n: i8 = (-(128i8) & 0i8) + 0i8) -> i8 { n }
fn paren_min(n: i8 = -(128i8)) -> i8 { n }
fn nested_min(n: i8 = -((128i8)) & 0i8) -> i8 { n }
fn paren_over(n: i8 = -(128i8 & 0i8)) -> i8 { n }
fn seven(n: u8 = match 1u7 { 1u7 => 1, _rest => 0 }) -> u8 { n }
fn seven_over(n: u8 = match 128u7 { 0u7 => 1, _rest => 0 }) -> u8 { n }
fn pattern(n: u8 = match 0u8 { 256u8 => 1, _rest => 0 }) -> u8 { n }
fn negative(n: u8 = match 0i8 { -129i8 => 1, _rest => 0 }) -> u8 { n }
fn bounds(n: u8 = match 0i8 { -128i8..=127i8 => 1, _rest => 0 }) -> u8 { n }
fn low(n: u8 = match 0i8 { -129..=0 => 1, _rest => 0 }) -> u8 { n }
fn high(n: u8 = match 0u7 { 0..=128u7 => 1, _rest => 0 }) -> u8 { n }
fn pointer_pat(n: u8 = match 0usize { 4294967296usize => 1, _rest => 0 }) -> u8 { n }
fn nested(n: usize = (1usize + 2usize) + 3usize) -> usize { n }
fn differs(b: bool = !0usize == 0xffff_ffffusize) -> bool { b }
"#;
    let edition = edition::BlazeEdition::Blaze2026_11;
    let check = |cfg: &'static [(&'static str, Option<&'static str>)], wide, differs| {
        let mut krate = input("app", "/app/lib.rs", &[]);
        krate.implicit = Implicit { std: StdIs::Bstd(edition), prelude: Prelude::Blaze(edition), proc_macro: false, entry: false };
        krate.cfg = cfg;
        let names = crate::must_ok(
            resolve_crates(&[krate], Sysroot::default(), &Texts { app: APP, core: CORE }, &Serial, blaze_own::testing::bump()),
            "resolve defaults",
        );
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "checker frame");
        let file = crate::must_some(names.try_krate(APP_AT).and_then(|app| app.files.first()), "app source");
        let files = [SourceFile { path: file.shown, text: APP }];
        let mut world = crate::must_ok(ProjectWorld::new(&names, &frame, &files, a()), "front2");
        let bodies = world.bodies(a());
        for (name, valid) in [
            ("sum", true), ("sum_seven", true), ("nested", true), ("shift", wide), ("differs", differs),
            ("masked", wide), ("signed", wide), ("byte", false), ("signed_byte", false), ("minimum", true),
            ("masked_min", true), ("paren_min", true), ("nested_min", true), ("paren_over", false),
            ("seven", true), ("seven_over", false), ("pattern", false), ("negative", false),
            ("bounds", true), ("low", false), ("high", false), ("pointer_pat", wide),
        ] {
            let body = bodies.iter().find_map(|&(body, _)| {
                let BodyRef::Free(key) = body else { return None };
                (names.item_text(key)?.name == Some(name)).then_some(body)
            });
            let verdict = world.check(crate::must_some(body, name), a());
            assert_eq!(verdict.is_clean(), valid, "{name} {cfg:?}: {verdict:?}");
        }
    };
    check(&[], false, false);
    check(&[("target_pointer_width", Some("32")), ("target_arch", Some("arm"))], false, true);
    check(&[("target_pointer_width", Some("64")), ("target_arch", Some("aarch64"))], true, true);
}

/// The names source a body job reads: each crate's records.
pub(crate) type Src =&'static Records<'static>;

/// Each crate's records as `blaze check`'s body job gives them, kept for the test run.
struct Kept {
    names: &'static [&'static [u8]],
    items: &'static [&'static [u8]],
    /// Per crate: (package path, text).
    files: &'static [&'static [(&'static str, &'static str)]],
    /// Per crate: (macro call, the text it made), as the engine's store serves an expansion.
    expansions: &'static [&'static [(LibKey, &'static str)]],
}

impl Load<'static> for Kept {
    fn names(&self, krate: usize) -> Option<&'static [u8]> {
        self.names.get(krate).copied()
    }

    fn items(&self, krate: usize) -> Option<&'static [u8]> {
        self.items.get(krate).copied()
    }

    fn file(&self, krate: usize, path: blaze_scope::package_path::PackagePath<'_>) -> Option<&'static str> {
        self.files.get(krate)?.iter().find(|(p, _)| *p == path.as_str()).map(|(_, t)| *t)
    }

    /// The texts, with no origins kept.
    fn expansion(&self, krate: usize, call: blaze_id::ItemKey) -> Option<LoadedExpansion<'static>> {
        let text = self.expansions.get(krate)?.iter().find(|(c, _)| *c == call).map(|(_, t)| *t)?;
        Some(LoadedExpansion { text, origins: None })
    }
}

/// The fixture: its records, `Sized`, and a frame for the stores (all kept for the test run).
/// Over records, as the engine's head tasks read: a key is found from the records when first
/// met, so a fresh key map is a whole one (the solved `Names` source needs every key filed
/// first, `Front2::for_program`).
fn world() -> (Src, Option<LibKey>, &'static blaze_mem::Frame) {
    world_of(APP)
}

/// [`world`] over `app` as the app's text.
pub(crate) fn world_of(app: &'static str) -> (Src, Option<LibKey>, &'static blaze_mem::Frame) {
    world_with_std(app, StdIs::Rust)
}

pub(crate) fn world_with_std(app: &'static str, std: StdIs) -> (Src, Option<LibKey>, &'static blaze_mem::Frame) {
    let (_, names, frame) = paired_world_with_std(app, CORE, std);
    let mut sized = None;
    NamesSource::each_lang(names, CORE_AT, &mut |name, key| {
        if name == "sized" {
            sized = Some(key);
        }
    });
    assert!(sized.is_some(), "core's `Sized`");
    (names, sized, frame)
}

fn paired_world(app: &'static str) -> (&'static Names<'static>, Src, &'static blaze_mem::Frame) {
    paired_world_with_core(app, CORE)
}

/// Keep the same records pipeline when a test needs declarations in the dependency.
pub(crate) fn paired_world_with_core(app: &'static str, core: &'static str) -> (&'static Names<'static>, Src, &'static blaze_mem::Frame) {
    paired_world_with_std(app, core, StdIs::Rust)
}

fn paired_world_with_std(app: &'static str, core: &'static str, std: StdIs) -> (&'static Names<'static>, Src, &'static blaze_mem::Frame) {
    let g = a();
    let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "the records reader's frame");
    let frame: &'static blaze_mem::Frame = blaze_own::Box::leak_static(blaze_own::Box::new_in(frame, g));
    let bump = frame.alloc(blaze_own::Erased::new(frame)).bump();
    let mut app_input = input("app", "/app/lib.rs", &[("core", CORE_AT)]);
    if let StdIs::Bstd(blaze) = std {
        app_input.edition = Edition::E2024;
        app_input.implicit = Implicit { std, prelude: Prelude::Blaze(blaze), proc_macro: false, entry: false };
    }
    let crates = [app_input, input("core", "/core/lib.rs", &[])];
    let sysroot = Sysroot { core: Some(CrateId(crate::must_ok(u32::try_from(CORE_AT), "core crate index"))), ..Sysroot::default() };
    let solved = resolve_crates(&crates, sysroot, &Texts { app, core }, &Serial, bump).unwrap_or_else(|e| panic!("resolve_crates: {e}"));
    let solved: &'static Names<'static> = blaze_own::Box::leak_static(blaze_own::Box::new_in(solved, g));
    let crates = solved.crates();
    let kept = Kept {
        names: frame.alloc_slice_from_iter(crates.iter().map(|c| {
            aligned(&names_record::encode(blaze_own::testing::arena(), c).unwrap_or_else(|e| panic!("the names record of `{}`: {e:?}", c.name)), bump)
        })),
        items: frame.alloc_slice_from_iter(crates.iter().map(|c| {
            aligned(&items_record::encode(c, g).unwrap_or_else(|e| panic!("the items record of `{}`: {e:?}", c.name)), bump)
        })),
        files: frame.alloc_slice_from_iter(crates.iter().map(|c| {
            &*frame.alloc_slice_from_iter(c.files.iter().map(|f| (f.package.as_str(), f.text)))
        })),
        expansions: frame.alloc_slice_from_iter(crates.iter().map(|c| {
            // Found by its call's key (`expansion`), so the map's order is never read.
            let mut made = guard(Vec::new(), g);
            with alloc = g {
                made.0.extend_from_iter(c.expansions.iter().filter_map(|(call, e)| e.made.map(|m| (*call, m.text))));
            }
            &*frame.alloc_slice_copy(&made.0)
        })),
    };
    let crate_names = frame.alloc_slice_from_iter(crates.iter().map(|c| c.name));
    let crate_keys = frame.alloc_slice_from_iter(crates.iter().map(|c| c.key));
    let log: &'static Log<'static> = blaze_own::Box::leak_static(blaze_own::Box::new_in(Log::new(crate_names, g), g));
    let load: &'static Kept = frame.alloc(kept);
    let names: Src = blaze_own::Box::leak_static(blaze_own::Box::new_in(Records::new(crate_keys, load, log, frame, g), g));
    (solved, names, frame)
}

/// The fixture supplies core alone. Without `#![no_std]`, the producer
/// remains readable but its implicit std dependency is absent.
#[test]
fn linked_code_id_rejects_an_incomplete_extern_prelude() {
    use crate::front2::code_id::{DigestError, linked_code_id};
    use blaze_scope::items_record::IncompleteReason;

    let (solved, records, _) = paired_world("pub fn producer() {}");
    let app = crate::must_some(solved.try_krate(APP_AT), "fixture app");
    let producer = crate::must_some(app.tables.texts.values()
        .find(|(item, _)| item.name == Some("producer")), "producer").0;
    let key = producer.key;
    let keys = Keys::new_in(a());
    assert_eq!(linked_code_id(
        solved, None, &keys, checker_of(key), key, producer.text, &[],
        &mut blaze_hash::HashMap::new_in(a()), a(),
    ), Err(DigestError::Incomplete(IncompleteReason::MissingExterns)));
    let text = crate::must_some(records.text_of(key), "ordinary item text remains available").text;
    assert_eq!(linked_code_id(
        records, None, &keys, checker_of(key), key, text, &[],
        &mut blaze_hash::HashMap::new_in(a()), a(),
    ), Err(DigestError::Incomplete(IncompleteReason::MissingInventory)));
}

/// Checking the caller must evaluate its producer constant on demand, even
/// when the reflected function has never had its body checked.
#[test]
fn lazy_code_id_of_matches_the_solve() {
    use crate::front2::program::lazy::LazyProgram;
    use crate::seam::FrontEnd;

    let (solved, records, frame) = paired_world("#![no_std]
#![feature(lang_items, intrinsics)]
#[lang = \"copy\"] trait Copy {}
#[rustc_intrinsic]
const fn blaze_code_id<F>() -> [u8; 32];
const fn code_id_of<F: Copy>(_: F) -> [u8; 32] { blaze_code_id::<F>() }
fn producer() -> u32 { 7 }
const ID: [u8; 32] = code_id_of(producer);
pub fn caller() -> [u8; 32] { ID }
");
    let app = crate::must_some(solved.try_krate(APP_AT), "fixture app");
    let key = |name: &str| {
        let (item, _) = crate::must_some(app.tables.texts.values()
            .find(|(item, _)| item.name == Some(name)), "fixture item");
        checker_of(item.key)
    };
    let caller = key("caller");
    let id = key("ID");
    let demand = |program: &mut dyn FrontEnd| -> [u8; 32] {
        assert!(program.const_record(id).is_none());
        crate::must_some(crate::must_ok(program.check_one(caller), "check caller"), "caller has a body");
        let value = crate::must_some(program.const_record(id), "caller demanded ID");
        let root = crate::must_some(value.allocs.first(), "ID allocation");
        assert!(root.relocs.is_empty());
        crate::must_ok(root.bytes.as_slice().try_into(), "32-byte code identity")
    };
    let mut fresh = crate::must_ok(LazyProgram::new(solved, frame, &[], Some(caller), a()), "solved program");
    let expected = demand(&mut fresh);
    assert_ne!(expected, [0; 32]);
    let mut lazy = crate::must_ok(LazyProgram::from_records(records, frame, &[APP_AT, CORE_AT], Some(caller), a()),
        "record-backed program");
    assert_eq!(demand(&mut lazy), expected);
    assert!(records.errors().is_empty(), "{:?}", records.errors().as_slice());
}

/// Every cell of `app`: each item's whole want, and each impl fn's own; sorted by key.
pub(crate) fn cells(names: Src) -> Covariant<'static, Vec<Want>> {
    let mut out: Covariant<'static, Vec<Want>> = Covariant::new(Vec::new(), a());
    NamesSource::each_item(names, APP_AT, &mut |key, _| {
        let Ok(kind) = by_origin::kind_of_lib(names, key) else { return };
        let Ok(want) = by_origin::item_want(names, kind) else { return };
        with alloc = out.get().1 { out.push(want); }
    });
    let mut impls = guard(Vec::new(), a());
    with alloc = impls.1 {
        impls.0.extend_from_iter(out.iter().filter_map(|w| if let Want::Impl(k) = w { Some(*k) } else { None }));
    }
    for lib in impls.0.iter().copied() {
        NamesSource::each_member(names, lib, &mut |m| {
            if m.kind == ItemKind::Function && m.written_by.is_none() {
                if let Some(name) = m.name {
                    with alloc = out.get().1 { out.push(Want::MemberFn(lib, member_key_of(checker_of(lib), MemberKind::Fn, name))); }
                }
            }
        });
    }
    out.sort_unstable_by_key(|w| want_bytes(*w));
    dedup_sorted(&mut out);
    out
}

type CellBytes = (Want, blaze_surface::RecordBytes<'static>);

/// Each cell's bytes made in ONE store: in `order`; each exported right after it is made
/// (`each_at_once`), or all made first.
fn in_one_store(names: Src, sized: Option<LibKey>, frame: &'static blaze_mem::Frame, order: &[Want], each_at_once: bool, plant: Plant) -> Covariant<'static, Vec<CellBytes>> {
    let mut store = Store::new(sized, frame, a());
    let mut keys = Keys::new_in(a());
    let mut out: Covariant<'static, Vec<CellBytes>> = Covariant::new(Vec::new(), a());
    let put = |store: &mut Store<'static>, keys: &Keys, w: Want, out: &mut Covariant<'static, Vec<CellBytes>>| {
        let bytes = export(names, keys, store, w, plant, a()).unwrap_or_else(|e| panic!("export {w:?}: {e}"));
        with alloc = out.get().1 { out.push((w, bytes)); }
    };
    for w in order.iter().copied() {
        store.ensure(names, &mut keys, w).unwrap_or_else(|e| panic!("ensure {w:?}: {e}"));
        if each_at_once {
            put(&mut store, &keys, w, &mut out);
        }
    }
    if !each_at_once {
        for w in order.iter().copied() {
            put(&mut store, &keys, w, &mut out);
        }
    }
    out.sort_unstable_by_key(|(w, _)| want_bytes(*w));
    out
}

/// Each cell's bytes made alone, each in a fresh store: through `freeze`, or (a planted run)
/// through a fresh store and `export` with the plant.
fn alone(names: Src, sized: Option<LibKey>, frame: &'static blaze_mem::Frame, order: &[Want], plant: Plant) -> Covariant<'static, Vec<CellBytes>> {
    let mut out: Covariant<'static, Vec<CellBytes>> = Covariant::new(Vec::new(), a());
    for w in order.iter().copied() {
        let entry = if plant == Plant::None {
            let f = freeze(names, sized, crate::front2::receiver::Pointers::NOT_LOOKED_UP, w, frame, a(), a()).unwrap_or_else(|e| panic!("freeze {w:?}: {e}"));
            (w, f.bytes)
        } else {
            crate::must_some(in_one_store(names, sized, frame, &[w], true, plant).pop(), "one exported cell")
        };
        with alloc = out.get().1 { out.push(entry); }
    }
    out.sort_unstable_by_key(|(w, _)| want_bytes(*w));
    out
}

/// The cells whose bytes differ between `x` and `y` (both sorted, over the same cells).
fn differing(x: &[CellBytes], y: &[CellBytes]) -> Covariant<'static, Vec<Want>> {
    assert_eq!(x.len(), y.len());
    let mut out = Covariant::new(Vec::new(), a());
    for ((wx, bx), (wy, by)) in x.iter().zip(y.iter()) {
        assert_eq!(wx, wy);
        if bx[..] != by[..] {
            with alloc = out.get().1 { out.push(*wx); }
        }
    }
    out
}

/// Expected line: `frozen heads: N cells, H heads (fn F, adt A, ctor C, trait T, impl I,
/// opaque O), forward = reversed = alone`.
#[test]
fn frozen_bytes_do_not_depend_on_what_was_made_before() {
    let (names, sized, frame) = world();
    let cells = cells(names);
    let mut reversed: Covariant<'static, Vec<Want>> = Covariant::new(Vec::new(), a());
    with alloc = reversed.get().1 { reversed.extend_from_iter(cells.iter().rev().copied()); }

    let alone = alone(names, sized, frame, &cells, Plant::None);
    let forward = in_one_store(names, sized, frame, &cells, true, Plant::None);
    let backward = in_one_store(names, sized, frame, &reversed, false, Plant::None);
    let moved = differing(&alone, &forward);
    assert!(moved.is_empty(), "ORACLE: made forward in one store, these cells froze to other bytes than alone: {:?}", moved.as_slice());
    let moved = differing(&alone, &backward);
    assert!(moved.is_empty(), "ORACLE: made in reverse in one store, these cells froze to other bytes than alone: {:?}", moved.as_slice());

    // The fixture holds every kind the piece names.
    let mut kinds = [0u32; 8];
    let mut heads = 0;
    for (w, bytes) in alone.iter() {
        let frozen = FrozenHead::read(bytes).unwrap_or_else(|e| panic!("read {w:?}: {e}"));
        assert_eq!(frozen.want(), *w);
        for e in frozen.heads() {
            heads += 1;
            kinds[match e.at {
                HeadAt::Fn(_) => 0,
                HeadAt::Adt(_) => 1,
                HeadAt::Ctor(_) => 2,
                HeadAt::Trait(_) => 3,
                HeadAt::Impl(_) => 4,
                HeadAt::Opaque(_) => 5,
                HeadAt::Alias(_) => 6,
                HeadAt::TraitAlias(_) => 7,
            }] += 1;
        }
    }
    assert!(kinds[..6].iter().all(|n| *n > 0), "a head kind is missing from the fixture: {kinds:?}");
    assert!(cells.iter().any(|w| matches!(w, Want::MemberFn(..))), "no impl fn cell: {:?}", cells.as_slice());
    std::println!(
        "frozen heads: {} cells, {heads} heads (fn {}, adt {}, ctor {}, trait {}, impl {}, opaque {}), forward = reversed = alone",
        cells.len(),
        kinds[0],
        kinds[1],
        kinds[2],
        kinds[3],
        kinds[4],
        kinds[5]
    );
}

/// Expected line: `import: N heads read back equal to the store's, in its table and a fresh one`.
#[test]
fn a_frozen_head_imports_as_today_s_head() {
    let (names, sized, frame) = world();
    let cells = cells(names);
    // Today's head: every cell made in one store, as a body job's store holds them.
    let mut store = Store::new(sized, frame, a());
    let mut keys = Keys::new_in(a());
    for w in cells.iter().copied() {
        store.ensure(names, &mut keys, w).unwrap_or_else(|e| panic!("ensure {w:?}: {e}"));
    }
    let mut compared = 0;
    for w in cells.iter().copied() {
        let f = freeze(names, sized, crate::front2::receiver::Pointers::NOT_LOOKED_UP, w, frame, a(), a()).unwrap_or_else(|e| panic!("freeze {w:?}: {e}"));
        let frozen = FrozenHead::read(&f.bytes).unwrap_or_else(|e| panic!("read {w:?}: {e}"));
        // Its meaning is the `Signature` out's digest of the same want in today's store.
        let today = want_digest_in(names, &keys, &mut store, w, a()).unwrap_or_else(|e| panic!("digest {w:?}: {e:?}"));
        assert_eq!(frozen.meaning(), today, "{w:?}: the frozen head means other than the store's");
        // The fn texts, as the body has them.
        let mut texts: Covariant<'static, Vec<(HeadAt, &'static str)>> = Covariant::new(Vec::new(), a());
        for e in frozen.heads() {
            if let HeadAt::Fn(k) = e.at {
                let head = store.fns.get(&k).unwrap_or_else(|| panic!("{w:?}: fn {k:?} not in the store"));
                with alloc = texts.get().1 { texts.push((e.at, head.text)); }
            }
        }
        let mut text_of = |at: HeadAt| texts.iter().find(|(t, _)| *t == at).map(|(_, s)| *s);
        // Into the store's own table: equal to the head filed there, term for term.
        let heads = import_with_opaque_origins(names, &keys, &store, &frozen, &mut text_of, a(), a()).unwrap_or_else(|e| panic!("import {w:?}: {e}"));
        for (at, head) in heads.iter() {
            let filed = head_record::from_store(&store, *at).unwrap_or_else(|e| panic!("{at:?}: {e}"));
            if let Some(what) = head_record::same(head.as_ref(), filed, store.tys.view()) {
                panic!("ORACLE: {w:?}, head {at:?} imported differs from the store's in {what}");
            }
            compared += 1;
        }
        // Into a fresh table: written again, the same record.
        let fresh = Store::new(sized, frame, a());
        let fresh_keys = Keys::new_in(a());
        let again = import_with_opaque_origins(names, &fresh_keys, &fresh, &frozen, &mut text_of, a(), a()).unwrap_or_else(|e| panic!("import {w:?}: {e}"));
        for ((at, head), e) in again.iter().zip(frozen.heads()) {
            let bytes = head_record::encode_with_origins(head.as_ref(), fresh.tys.view(), a(), &|key| opaque_origin(names, &fresh_keys, &fresh, key)).unwrap_or_else(|e| panic!("{at:?}: {e}"));
            assert!(bytes[..] == e.record[..], "ORACLE: {w:?}, head {at:?} read into a fresh table writes other bytes");
        }
    }
    assert!(compared > 0);
    std::println!("import: {compared} heads read back equal to the store's, in its table and a fresh one");
}

/// Step 1 (head_record.rs form 9): a frozen head carries the store's side tables a later head
/// or a body reads, so the import gives what the store gave: `Walk`'s GAT outlives clause and
/// its associated type's own const parameter, `Dir`'s fieldless-enum count, `Grid`'s impl's
/// members' frame with its const parameter, and (form 10) every fn's, ADT's, trait's and
/// impl's lifetime part, made or refused. Control: `same` sees a side row dropped (the fieldless count of a filed enum set to none).
/// Expected line: `side tables: assoc rows R (where W, consts C), fieldless F, frames M`.
#[test]
fn a_frozen_head_carries_the_store_s_side_tables() {
    let (names, sized, frame) = world();
    let cells = cells(names);
    let mut store = Store::new(sized, frame, a());
    let mut keys = Keys::new_in(a());
    for w in cells.iter().copied() {
        store.ensure(names, &mut keys, w).unwrap_or_else(|e| panic!("ensure {w:?}: {e}"));
    }
    let (mut rows, mut wheres, mut consts, mut fieldless, mut frames) = (0, 0, 0, 0, 0);
    for w in cells.iter().copied() {
        let f = freeze(names, sized, crate::front2::receiver::Pointers::NOT_LOOKED_UP, w, frame, a(), a()).unwrap_or_else(|e| panic!("freeze {w:?}: {e}"));
        let frozen = FrozenHead::read(&f.bytes).unwrap_or_else(|e| panic!("read {w:?}: {e}"));
        let mut texts: Covariant<'static, Vec<(HeadAt, &'static str)>> = Covariant::new(Vec::new(), a());
        for e in frozen.heads() {
            if let HeadAt::Fn(k) = e.at {
                with alloc = texts.get().1 { texts.push((e.at, store.fns.get(&k).unwrap_or_else(|| panic!("fn {k:?}")).text)); }
            }
        }
        let mut text_of = |at: HeadAt| texts.iter().find(|(t, _)| *t == at).map(|(_, s)| *s);
        let fresh = Store::new(sized, frame, a());
        let fresh_keys = Keys::new_in(a());
        let heads = import_with_opaque_origins(names, &fresh_keys, &fresh, &frozen, &mut text_of, a(), a()).unwrap_or_else(|e| panic!("import {w:?}: {e}"));
        for (at, head) in heads.iter() {
            match head {
                head_record::Head::Trait { assoc_side, life, .. } => {
                    assert!(life.is_some(), "ORACLE: {at:?}: a trait's lifetime part is not in its record");
                    for r in assoc_side.iter() {
                        rows += 1;
                        wheres += usize::from(r.where_.is_some_and(|w| !w.is_empty()));
                        consts += usize::from(r.consts.as_ref().is_some_and(|c| c.len() == 1));
                    }
                }
                head_record::Head::Adt { fieldless: f, life, .. } => {
                    assert!(life.is_some(), "ORACLE: {at:?}: an ADT's lifetime part is not in its record");
                    fieldless += usize::from(*f == Some(2));
                }
                head_record::Head::Impl { frame: m, life, .. } => {
                    let m = m.as_ref().unwrap_or_else(|| panic!("ORACLE: {at:?}: an impl's frame is not in its record"));
                    assert!(life.is_some(), "ORACLE: {at:?}: an impl's lifetime part is not in its record");
                    frames += usize::from(m.consts.len() == 1);
                }
                // Which refusal, as the store that made every cell filed it for the same fn
                // (`Store::region_gaps`; the freeze's own store is dropped with the freeze).
                head_record::Head::Fn { regions, .. } => assert!(
                    regions.is_some(),
                    "ORACLE: {at:?}: a fn's regions are not in its record (form 22); the gap: {:?}; the fn's own gap: {:?}; its text: {:?}",
                    if let HeadAt::Fn(k) = at { store.region_gaps.get(k) } else { None },
                    if let HeadAt::Fn(k) = at { store.fn_gaps.get(k) } else { None },
                    if let HeadAt::Fn(k) = at { store.fns.get(k).map(|h| h.text) } else { None },
                ),
                head_record::Head::Ctor { .. } | head_record::Head::Alias { .. }
                | head_record::Head::AliasRefused { .. } | head_record::Head::FnRefused { .. }
                | head_record::Head::TraitAlias { .. } | head_record::Head::Opaque { .. } => {}
            }
        }
    }
    assert!(wheres >= 1, "ORACLE: `Walk::Iter`'s `where Self: 'a` is not in the frozen trait ({rows} rows)");
    assert!(consts >= 1, "ORACLE: `Walk::Buf`'s `const N` is not in the frozen trait ({rows} rows)");
    assert!(fieldless >= 1, "ORACLE: `Dir`'s fieldless count is not in the frozen ADT");
    assert!(frames >= 1, "ORACLE: `Grid`'s impl frame with `const N` is not in the frozen impl");
    // Control: a filed enum with its fieldless count dropped is told apart by `same`.
    let mut caught = false;
    for at in head_record::heads_in(&store, a()).iter().copied() {
        let Ok(filed) = head_record::from_store(&store, at) else { continue };
        if let head_record::HeadRef::Adt { fieldless: Some(_), .. } = filed {
            let mut planted = filed;
            if let head_record::HeadRef::Adt { fieldless, .. } = &mut planted {
                *fieldless = None;
            }
            assert_eq!(head_record::same(filed, planted, store.tys.view()), Some("a fieldless enum's variant count"), "CONTROL: a dropped side row passed");
            caught = true;
        }
    }
    assert!(caught, "CONTROL: no fieldless enum filed");
    std::println!("side tables: assoc rows {rows} (where {wheres}, consts {consts}), fieldless {fieldless}, frames {frames}");
}

/// Step 5 (the engine's cell names): each cell's `CellId` is its item's `Signature`, part 0;
/// a fact about a constructor is a read of its ADT's cell, and about a trait's member fn, of
/// its trait's. Control: the constructor's own key names another `Signature` than the cell's,
/// so a read named by the fact's key would miss the edit of its ADT.
/// Expected line: `cells: N named; constructors C, trait fns T read their container's cell`.
#[test]
fn a_fact_reads_the_cell_of_its_item() {
    let (names, sized, frame) = world();
    let cells = cells(names);
    let mut store = Store::new(sized, frame, a());
    let mut keys = Keys::new_in(a());
    for w in cells.iter().copied() {
        store.ensure(names, &mut keys, w).unwrap_or_else(|e| panic!("ensure {w:?}: {e}"));
        let id = super::head::cell_id(w);
        let item = match w {
            Want::MemberFn(_, f) => f,
            w => checker_of(w.key()),
        };
        assert_eq!(id.of, super::head::signature_name(item.0.to_be_bytes()), "{w:?}");
        assert_eq!(id.cell.0, [0; 16], "{w:?}: a head cell is one part");
    }
    let mut ctors = 0;
    for (&k, sig) in store.ctors.iter() {
        let cell = super::head::fact_cell(names, &keys, k).unwrap_or_else(|e| panic!("ctor {k:?}: {e}"));
        assert!(matches!(cell, Want::Adt(lib) if checker_of(lib) == sig.adt), "ORACLE: ctor {k:?} reads {cell:?}, not its ADT's cell");
        assert_ne!(super::head::cell_id(cell).of, super::head::signature_name(k.0.to_be_bytes()), "CONTROL: a ctor's own key names its ADT's cell");
        ctors += 1;
    }
    let mut trait_fns = 0;
    for w in cells.iter().copied() {
        let Want::Members(t) = w else { continue };
        let Some(head) = store.maps.traits.get(&t) else { continue };
        for &(_, f) in head.fns.iter() {
            let cell = super::head::fact_cell(names, &keys, f).unwrap_or_else(|e| panic!("trait fn {f:?}: {e}"));
            assert_eq!(cell, Want::Members(t), "ORACLE: trait fn {f:?} reads {cell:?}");
            trait_fns += 1;
        }
    }
    assert!(ctors > 0 && trait_fns > 0, "the fixture has constructors ({ctors}) and trait fns ({trait_fns})");
    std::println!("cells: {} named; constructors {ctors}, trait fns {trait_fns} read their container's cell", cells.len());
}

/// Control: the comparison sees a job-local id. With the plant on, each fn head's record is
/// followed by its output's index in the store's table; forward and alone then differ.
/// Expected line: `planted: N of M cells caught`.
#[test]
fn a_job_local_id_is_caught() {
    let (names, sized, frame) = world();
    let cells = cells(names);
    let forward = in_one_store(names, sized, frame, &cells, true, Plant::JobLocalId);
    let alone = alone(names, sized, frame, &cells, Plant::JobLocalId);
    let caught = differing(&alone, &forward);
    assert!(!caught.is_empty(), "ORACLE BLIND: a job-local id was exported and every cell froze alike");
    std::println!("planted: {} of {} cells caught", caught.len(), cells.len());
}

/// The two sources a body's view reads heads through answer alike, and a freeze's read list
/// is answered by them. Expected line: `sources: N cells alike; R reads, `total` reads `Area``.
#[test]
fn the_two_sources_answer_alike() {
    let (names, sized, frame) = world();
    let cells = cells(names);
    let mut store = Store::new(sized, frame, a());
    let mut keys = Keys::new_in(a());
    let mut by_store = StoreHeads::new(StoreHeadsOpts { names, keys: &mut keys, store: &mut store, alloc: a() });
    let mut by_freeze = FrozenHeads::new(FrozenHeadsOpts { names, sized, pointers: crate::front2::receiver::Pointers::NOT_LOOKED_UP, frame, scratch: a(), alloc: a() });
    let mut reads = 0;
    for w in cells.iter().copied() {
        let x = by_store.frozen(w).unwrap_or_else(|e| panic!("store {w:?}: {e}"));
        let y = by_freeze.frozen(w).unwrap_or_else(|e| panic!("freeze {w:?}: {e}"));
        assert!(x.bytes() == y.bytes(), "ORACLE: {w:?} froze otherwise from the store than alone");
        let f = freeze(names, sized, crate::front2::receiver::Pointers::NOT_LOOKED_UP, w, frame, a(), a()).unwrap_or_else(|e| panic!("freeze {w:?}: {e}"));
        let seen = reads_seen(&f.reads, &mut by_freeze, a()).unwrap_or_else(|e: FreezeError| panic!("reads of {w:?}: {e}"));
        reads += seen.len();
    }
    // `total`'s where-clause reads the trait.
    let mut total = None;
    let mut area = None;
    NamesSource::each_item(names, APP_AT, &mut |key, _| match NamesSource::name_of(names, key) {
        Some("total") => total = Some(key),
        Some("Area") => area = Some(key),
        Some(_) | None => {}
    });
    let (total, area) = (crate::must_some(total, "`total`"), crate::must_some(area, "`Area`"));
    let f = freeze(names, sized, crate::front2::receiver::Pointers::NOT_LOOKED_UP, Want::Fn(total), frame, a(), a()).unwrap_or_else(|e| panic!("freeze total: {e}"));
    assert!(f.reads.iter().any(|w| *w == Want::Members(area)), "`total`'s reads miss `Area`: {:?}", &f.reads[..]);
    std::println!("sources: {} cells alike; {reads} reads, `total` reads `Area`", cells.len());
}

#[test]
fn known_heads_borrow_the_request_buffer_and_are_never_republished() {
    use super::head::{FrozenError, Known, KnownHeads};

    struct Request<'a>(&'a [u8]);
    impl KnownHeads for Request<'_> {
        fn known(&self, _: Want) -> Known<'_> {
            Known::Bytes(self.0)
        }
    }

    let (names, sized, frame) = world();
    let want = crate::must_some(cells(names).iter().copied().find(|w| names.name_of(w.key()) == Some("total")), "total");
    let pointers = crate::front2::receiver::Pointers::NOT_LOOKED_UP;
    let frozen = crate::must_ok(freeze(names, sized, pointers, want, frame, a(), a()), "freeze total");
    let request = Request(&frozen.bytes);
    let mut source = SeededHeads::new(SeededHeadsOpts {
        names, sized, pointers, frame, scratch: a(), alloc: a(), consts: None, known: Some(&request), owners: None,
    });
    for _ in 0..2 {
        let view = crate::must_ok(source.frozen(want), "borrow known head");
        assert!(core::ptr::eq(view.bytes(), request.0));
    }
    let other = crate::must_some(cells(names).iter().copied().find(|&cell| cell != want), "another cell");
    assert!(matches!(
        source.frozen(other).as_ref().err().and_then(FreezeError::failure),
        Some(FreezeFailure::Read { want: asked, error: FrozenError::WrongCell { found } }) if *asked == other && *found == want
    ));
    assert_eq!(source.kept_len(), 1);
    assert_eq!(source.frozen_from(0).count(), 0);
}

#[cfg(panic = "unwind")]
#[test]
fn publication_unwind_releases_the_active_claim() {
    use super::head::{Known, KnownClaim, KnownHeads};
    use core::cell::Cell;

    struct Publisher {
        active: Cell<usize>,
        publishing: Cell<bool>,
    }
    impl KnownHeads for Publisher {
        fn known(&self, _: Want) -> Known<'_> {
            Known::Freeze
        }

        fn known_or_claim(&self, _: Want, _: &[Want]) -> KnownClaim<'_> {
            self.active.set(self.active.get() + 1);
            KnownClaim::Freeze(Some(1))
        }

        fn publish_closed(&self, _: Want, _: &[u8], _: ContentId) -> bool {
            self.publishing.set(true);
            panic!("injected publication failure")
        }

        fn release_claim(&self, _: Want, _: u64) {
            self.active.set(self.active.get() - 1);
        }
    }

    let (names, sized, frame) = world_of("#![no_std]\npub fn simple() {}");
    let want = crate::must_some(cells(names).iter().copied().find(|w| names.name_of(w.key()) == Some("simple")), "simple");
    let publisher = Publisher { active: Cell::new(0), publishing: Cell::new(false) };
    let pointers = crate::front2::receiver::Pointers::NOT_LOOKED_UP;
    let mut source = SeededHeads::new(SeededHeadsOpts {
        names, sized, pointers, frame, scratch: a(), alloc: a(), consts: None, known: Some(&publisher), owners: None,
    });
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| source.frozen(want).map(|_| ())));
    assert!(result.is_err());
    assert!(publisher.publishing.get());
    assert_eq!(publisher.active.get(), 0);
}

#[test]
fn a_recursive_owner_refusal_leaves_no_failed_cell() {
    let (names, sized, frame) = world();
    let items = cells(names);
    let root = crate::must_some(items.iter().copied().find(|w| names.name_of(w.key()) == Some("total")), "total");
    let pointers = crate::front2::receiver::Pointers::NOT_LOOKED_UP;
    let refuse = core::cell::Cell::new(true);
    let scope = |want| {
        if refuse.get() && want != root {
            return Err("recursive owner unavailable");
        }
        Ok((names, sized, pointers))
    };
    let mut source = SeededHeads::new(SeededHeadsOpts {
        names, sized, pointers, frame, scratch: a(), alloc: a(), consts: None, known: None, owners: None,
    }).with_owner_scope(&scope);
    assert!(matches!(
        source.frozen(root).as_ref().err().and_then(FreezeError::failure),
        Some(FreezeFailure::OwnerScope { want, why: "recursive owner unavailable" }) if *want != root
    ));
    assert_eq!(source.failed_len(), 0);
    assert_eq!(source.kept_len(), 0);
    refuse.set(false);
    let clean = crate::must_ok(freeze(names, sized, pointers, root, frame, a(), a()), "clean total");
    assert_eq!(crate::must_ok(source.frozen(root), "retry total").bytes(), clean.bytes.as_slice());
}

/// Kqueue imports Dispatch's default type and trait predicate. Another import
/// may already have filed Planted's origin in this store before Dispatch arrives.
#[test]
fn imported_adt_predicate_reads_are_independent_of_prefiled_origins() {
    use super::head::{FrozenImportCache, file_frozen_cached};
    use super::owned_reads::{OwnedRecorder, OwnedRecorderOpts, Owning, ReadOwners};
    use super::recorder::TableRead;
    use super::view::{Tables, TablesOpts};
    use blaze_scope::names_cells::NameCell;

    let (records, sized, frame) = world_of("#![no_std]
        pub trait Planted {}
        pub struct NoPlant;
        impl Planted for NoPlant {}
        pub struct Dispatch<P: Planted = NoPlant> { pub plant: P }
        pub struct Kqueue { pub dispatch: Dispatch }");
    let item = |name: &str| {
        let mut found = None;
        NamesSource::each_item(records, APP_AT, &mut |key, _| {
            if NamesSource::name_of(records, key) == Some(name) {
                found = Some(key);
            }
        });
        found.unwrap_or_else(|| panic!("missing {name}"))
    };
    let owner = Want::Adt(item("Kqueue"));
    let cell = Want::Adt(item("Dispatch"));
    let planted = item("Planted");
    let frozen = freeze(records, sized, crate::front2::receiver::Pointers::NOT_LOOKED_UP, cell, frame, a(), a())
        .unwrap_or_else(|e| panic!("freeze Dispatch: {e}"));
    let import = |cache: &FrozenImportCache<'static>, prefile: bool| {
        let reads = OwnedRecorder::new(OwnedRecorderOpts { alloc: a(), owning: Owning::Each });
        let names = Tables::new(TablesOpts { records, impls: None, lang_crates: &[CORE_AT], reads: &reads });
        let store = Store::new(sized, frame, a());
        let keys = Keys::new_in(a());
        if prefile {
            crate::must_ok(keys.item(planted), "file Planted");
        }
        assert_eq!(keys.origin(checker_of(planted)).is_some(), prefile);
        reads.enter(owner);
        let head = FrozenHead::read(&frozen.bytes).unwrap_or_else(|e| panic!("read Dispatch: {e}"));
        file_frozen_cached(names, cell, head, &store, &keys, cache, a()).unwrap_or_else(|e| panic!("import Dispatch: {e}"));
        reads.leave();
        let mut kept = Covariant::new(Vec::new(), a());
        crate::must_ok(reads.reads_of(owner, &mut |read| with alloc = kept.get().1 { kept.push(read) }), "Kqueue reads");
        kept
    };
    let cache = FrozenImportCache::new(a());
    let cold = import(&cache, false);
    let first = checker_of(planted).0.to_be_bytes();
    assert!(cold.contains(&TableRead::Names(NameCell::Beginning { first })));
    assert_eq!(cold.as_slice(), import(&FrozenImportCache::new(a()), true).as_slice());
    assert_eq!(cold.as_slice(), import(&cache, true).as_slice());
}

/// A body's store filed from frozen heads alone (`seed` with no own cell, as a body's world
/// would build it): no lowering, and each cell exports the bytes a lowering store does.
/// Expected line: `filed: N cells from frozen heads, 0 lowered, bytes equal`.
#[test]
fn a_store_filed_from_frozen_heads_alone_lowers_nothing() {
    let (names, sized, frame) = world();
    let cells = cells(names);
    let alone = alone(names, sized, frame, &cells, Plant::None);
    let mut source = SeededHeads::new(SeededHeadsOpts { names, sized, pointers: crate::front2::receiver::Pointers::NOT_LOOKED_UP, frame, scratch: a(), alloc: a(), consts: None, known: None, owners: None });
    let mut store = Store::new(sized, frame, a());
    let keys = Keys::new_in(a());
    for w in cells.iter().copied() {
        if !store.made(w) {
            let s = super::head::seed(names, None, w, &mut source, &store, &keys, a()).unwrap_or_else(|e| panic!("seed {w:?}: {e}"));
            assert_eq!(s, crate::front2::heads::Seeded::Filed, "{w:?}");
        }
        assert!(store.made(w), "ORACLE: {w:?} filed from its frozen head is not made");
    }
    assert_eq!(store.lowered, 0, "ORACLE: a store filed from frozen heads lowered");
    let mut filed: Covariant<'static, Vec<CellBytes>> = Covariant::new(Vec::new(), a());
    for w in cells.iter().copied() {
        let bytes = export(names, &keys, &mut store, w, Plant::None, a()).unwrap_or_else(|e| panic!("export {w:?}: {e}"));
        with alloc = filed.get().1 { filed.push((w, bytes)); }
    }
    let moved = differing(&alone, &filed);
    assert!(moved.is_empty(), "ORACLE: filed from frozen heads, these cells export other bytes than lowered: {:?}", moved.as_slice());
    std::println!("filed: {} cells from frozen heads, 0 lowered, bytes equal", cells.len());
}

/// Traits whose members name each other's heads, as core's `Iterator` and `DoubleEndedIterator`
/// do (`fn rev(self) -> Rev<Self> where Self: DoubleEndedIterator`, `trait DoubleEndedIterator:
/// Iterator { fn next_back(&mut self) -> Option<Self::Item>; }`): no cycle in Rust (the
/// Reference, "Traits": only supertraits may not form one), so every cell is made, under both
/// `NeedsMet` strategies, to equal bytes. clap-root's `Cmd` was refused under `All` with "these
/// items need each other's heads in a cycle: [Iterator, .., Rev, ExactSizeIterator,
/// DoubleEndedIterator]"; this shape does NOT reproduce it (it passes under both), so it guards
/// the shape, not that cause. Expected line: `naming traits: N cells made alike under All and First`.
const NAMING: &str = "#![no_std]
pub struct R<T>(pub T);
pub struct S<T>(pub T);
pub trait A {
    type Item;
    fn next(&mut self) -> Self::Item;
    fn r(self) -> R<Self>
    where
        Self: B + Sized;
    fn s(self) -> S<Self>
    where
        Self: C + Sized;
    fn d(&self) -> u32
    where
        Self: D;
}
pub trait B: A {
    fn back(&mut self) -> Self::Item;
    fn rb(self) -> R<Self>
    where
        Self: Sized;
}
pub trait C: A {
    fn len(&self) -> Self::Item;
    fn cs(self) -> S<Self>
    where
        Self: B + Sized;
}
pub trait D: B + C {
    fn both(&self) -> R<Self::Item>;
}
impl<T: B> A for R<T> {
    type Item = T::Item;
    fn next(&mut self) -> T::Item {
        self.0.back()
    }
    fn r(self) -> R<Self>
    where
        Self: B,
    {
        R(self)
    }
    fn s(self) -> S<Self>
    where
        Self: C,
    {
        S(self)
    }
    fn d(&self) -> u32
    where
        Self: D,
    {
        0
    }
}
impl<T: B> B for R<T> {
    fn back(&mut self) -> T::Item {
        self.0.back()
    }
    fn rb(self) -> R<Self> {
        R(self)
    }
}
";

#[test]
fn traits_naming_each_other_are_made_under_both_strategies() {
    let (names, sized, frame) = world_of(NAMING);
    let cells = cells(names);
    let each = [crate::front2::heads::NeedsMet::All, crate::front2::heads::NeedsMet::First].map(|needs| {
        // Every cell asked in one store from the first, as a body's store asks them.
        let mut store = Store::new(sized, frame, a());
        store.needs = needs;
        let mut keys = Keys::new_in(a());
        for w in cells.iter().copied() {
            store.ensure(names, &mut keys, w).unwrap_or_else(|e| panic!("ORACLE: {needs:?}: ensure {w:?}: {e}"));
        }
        let mut out: Covariant<'static, Vec<CellBytes>> = Covariant::new(Vec::new(), a());
        for w in cells.iter().copied() {
            let bytes = export(names, &keys, &mut store, w, Plant::None, a()).unwrap_or_else(|e| panic!("{needs:?}: export {w:?}: {e}"));
            with alloc = out.get().1 { out.push((w, bytes)); }
        }
        out
    });
    let moved = differing(&each[0], &each[1]);
    assert!(moved.is_empty(), "ORACLE: these cells froze otherwise under All than under First: {:?}", moved.as_slice());
    std::println!("naming traits: {} cells made alike under All and First", cells.len());
}

/// A store filed from frozen heads answers every constructor lookup of every ADT as a store
/// that lowered them: each variant's ctor fn present in one is present in the other, with an
/// equal record. The body `res` of the cost test (`match r { Ok(v) => .., Err(()) => 0 }`)
/// got E0423 when seeded: an enum's tuple-variant ctors were left out of its cell's record
/// (head_digest.rs `want_heads` searched ctors by a key origin only a struct's has).
/// Control: the fixture's enum `Shape` has tuple variants (`Sq`, `Pair`), counted apart; before
/// the fix the seeded store had none of them. Expected line: `ctors: E enum and S struct
/// ctors alike over A ADTs`.
#[test]
fn a_seeded_store_answers_every_ctor_lookup_as_lowering() {
    let (names, sized, frame) = world();
    let cells = cells(names);
    let mut lowered = Store::new(sized, frame, a());
    let mut lkeys = Keys::new_in(a());
    for w in cells.iter().copied() {
        lowered.ensure(names, &mut lkeys, w).unwrap_or_else(|e| panic!("ensure {w:?}: {e}"));
    }
    let mut source = SeededHeads::new(SeededHeadsOpts { names, sized, pointers: crate::front2::receiver::Pointers::NOT_LOOKED_UP, frame, scratch: a(), alloc: a(), consts: None, known: None, owners: None });
    let seeded = Store::new(sized, frame, a());
    let skeys = Keys::new_in(a());
    for w in cells.iter().copied() {
        if !seeded.made(w) {
            super::head::seed(names, None, w, &mut source, &seeded, &skeys, a()).unwrap_or_else(|e| panic!("seed {w:?}: {e}"));
        }
    }
    let (mut enums, mut structs, mut adts) = (0, 0, 0);
    for (adt, row) in lowered.adts.iter() {
        let s = seeded.adts.get(adt).unwrap_or_else(|| panic!("ORACLE: ADT {adt:?} lowered but not filed from its frozen head"));
        assert_eq!(s.variants.len(), row.variants.len(), "ORACLE: ADT {adt:?}'s variants");
        let shape = row.variants.iter().any(|v| v.name == blaze_typeck::Name::of("Pair"));
        assert_eq!(row.non_exhaustive, shape, "only Shape is non-exhaustive");
        assert_eq!(s.non_exhaustive, row.non_exhaustive, "frozen ADT {adt:?}'s non-exhaustive flag");
        assert_eq!(s.variant_non_exhaustive[..], row.variant_non_exhaustive[..]);
        for (at, field) in row.fields.iter().enumerate() {
            assert_eq!(s.field_index.0.get(&field.name), row.field_index.0.get(&field.name));
            if row.kind != blaze_typeck::AdtKind::Enum {
                assert_eq!(s.field_index.0.get(&field.name), Some(&at));
            }
        }
        adts += 1;
        for (v, sv) in row.variants.iter().zip(s.variants.iter()) {
            assert_eq!(v, sv, "ORACLE: ADT {adt:?}'s variant");
            assert_eq!(sv.is_cold, sv.name == blaze_typeck::Name::of("Pair"), "only Shape::Pair is cold");
            if shape {
                let marked = v.name != blaze_typeck::Name::of("Sq");
                assert_eq!(lowered.variant_non_exhaustive.get(&v.key), Some(&(*adt, marked, v.ctor)));
                assert_eq!(seeded.variant_non_exhaustive.get(&v.key), Some(&(*adt, marked, v.ctor)));
            }
            let at = HeadAt::Ctor(v.key);
            match (lowered.ctors.contains_key(&v.key), seeded.ctors.contains_key(&v.key)) {
                (false, false) => continue,
                (true, true) => {}
                (l, s) => panic!("ORACLE: ADT {adt:?} variant {:?}: ctor fn lowered {l}, seeded {s}", v.name),
            }
            let x = head_record::encode(head_record::from_store(&lowered, at).unwrap_or_else(|e| panic!("{at:?}: {e}")), lowered.tys.view(), a()).unwrap_or_else(|e| panic!("{at:?}: {e}"));
            let y = head_record::encode(head_record::from_store(&seeded, at).unwrap_or_else(|e| panic!("{at:?}: {e}")), seeded.tys.view(), a()).unwrap_or_else(|e| panic!("{at:?}: {e}"));
            assert!(x[..] == y[..], "ORACLE: ADT {adt:?} variant {:?}: the seeded ctor fn differs from the lowered one", v.name);
            if row.kind == blaze_typeck::AdtKind::Enum {
                enums += 1;
            } else {
                structs += 1;
            }
        }
    }
    assert!(enums >= 2, "CONTROL: `Shape`'s tuple variants' ctors were not compared ({enums})");
    assert!(structs >= 1, "CONTROL: `Square`'s ctor was not compared ({structs})");
    std::println!("ctors: {enums} enum and {structs} struct ctors alike over {adts} ADTs");
}

/// The wants a cell's own item makes: an ADT's head and definition, a trait's head and
/// members; one for any other cell.
pub(super) fn own_wants(cell: Want) -> u32 {
    match cell {
        Want::Adt(_) | Want::Members(_) => 2,
        Want::Head(_) | Want::Impl(_) | Want::Fn(_) | Want::MemberFn(..) => 1,
    }
}

/// A store seeded from frozen heads lowers only each item's own wants, and freezes to the
/// bytes a store that lowered everything does. Expected line: `seeded: N cells, L wants
/// lowered (own O), unseeded U, bytes equal`.
#[test]
fn a_seeded_freeze_lowers_each_item_once() {
    let (names, sized, frame) = world();
    let cells = cells(names);
    let alone = alone(names, sized, frame, &cells, Plant::None);
    // Today's: each cell frozen alone lowers every head it needs again.
    let mut unseeded = 0u32;
    for w in cells.iter().copied() {
        unseeded += freeze(names, sized, crate::front2::receiver::Pointers::NOT_LOOKED_UP, w, frame, a(), a()).unwrap_or_else(|e| panic!("freeze {w:?}: {e}")).lowered;
    }
    let mut source = SeededHeads::new(SeededHeadsOpts { names, sized, pointers: crate::front2::receiver::Pointers::NOT_LOOKED_UP, frame, scratch: a(), alloc: a(), consts: None, known: None, owners: None });
    for (w, bytes) in alone.iter() {
        let f = source.frozen(*w).unwrap_or_else(|e| panic!("seeded {w:?}: {e}"));
        assert_eq!(f.bytes(), bytes.as_slice(), "ORACLE: {w:?} froze to other bytes seeded than alone");
    }
    // Every cell the source froze: the app's, and core's its items need (`Sized` and the rest).
    let made = source.cells().count();
    let own: u32 = source.cells().map(own_wants).sum();
    let app_own: u32 = cells.iter().map(|w| own_wants(*w)).sum();
    // Beyond them, one lowering per need met of a cell up the stack: two cells whose items
    // need each other's heads (core's sizedness traits: a cell is a trait's head AND members).
    assert_eq!(
        source.lowered,
        own + source.reentered,
        "ORACLE: seeded, {made} cells lowered other than each item's own wants and one per re-entry ({} needs met of a cell up the stack; unseeded: {unseeded}, the app's own {app_own})",
        source.reentered
    );
    // The control: without the seed, a dependency is lowered again by each item that needs it.
    assert!(unseeded > app_own, "the fixture's items need no other's head: unseeded {unseeded}, own {app_own}");
    std::println!(
        "seeded: {} app cells ({made} with core's), {} wants lowered (own {own}, re-entered {}), unseeded {unseeded} for the app's, bytes equal",
        cells.len(),
        source.lowered,
        source.reentered
    );
}

/// One head task per cell of the app, in forward and in reversed order, each order over one
/// shared seeded source: every task's result (name, key, out, bytes, defines, reads) is equal
/// across the orders; each item is lowered once (the source's lowerings are its cells' own
/// wants plus one per re-entry, as `a_seeded_freeze_lowers_each_item_once` states); `out` is the
/// meaning of `bytes`, `defines` that one cell, `reads` sorted and free of the task's own cell.
/// Control: another tool gives another key, the same out. Expected line:
/// `head tasks: N cells, forward and reversed equal, lowered L (own O, re-entered R) in each`.
#[test]
fn head_tasks_are_equal_in_any_order() {
    let (names, sized, frame) = world();
    let cells = cells(names);
    let tool = blaze_drive::key::Tool(ContentId::of("blaze-ladder head task test", b"head"));
    let run = |order: &[Want]| {
        let mut source = SeededHeads::new(SeededHeadsOpts { names, sized, pointers: crate::front2::receiver::Pointers::NOT_LOOKED_UP, frame, scratch: a(), alloc: a(), consts: None, known: None, owners: None });
        let mut done: Covariant<'static, Vec<(Want, super::head::HeadDone<'static>)>> = Covariant::new(Vec::new(), a());
        for w in order.iter().copied() {
            let d = head_task(names, &mut source, w, tool, a());
            if let Some(e) = &d.failed {
                panic!("head task of {w:?} failed: {e}");
            }
            with alloc = done.get().1 { done.push((w, d)); }
        }
        done.sort_unstable_by_key(|(w, _)| want_bytes(*w));
        let own: u32 = source.cells().map(own_wants).sum();
        (done, source.lowered, own, source.reentered)
    };
    let mut reversed: Covariant<'static, Vec<Want>> = Covariant::new(Vec::new(), a());
    with alloc = reversed.get().1 { reversed.extend_from_iter(cells.iter().rev().copied()); }
    let (fwd, lowered_f, own_f, re_f) = run(&cells[..]);
    let (rev, lowered_r, own_r, re_r) = run(&reversed[..]);
    assert_eq!(lowered_f, own_f + re_f, "ORACLE: forward, an item was lowered more than once");
    assert_eq!(lowered_r, own_r + re_r, "ORACLE: reversed, an item was lowered more than once");
    assert_eq!(fwd.len(), rev.len());
    for ((w, f), (_, r)) in fwd.iter().zip(rev.iter()) {
        assert_eq!((f.name, f.key, f.out), (r.name, r.key, r.out), "ORACLE: {w:?}'s name, key or out differs by order");
        assert!(f.bytes[..] == r.bytes[..], "ORACLE: {w:?}'s bytes differ by order");
        assert!(f.defines[..] == r.defines[..] && f.reads[..] == r.reads[..], "ORACLE: {w:?}'s defines or reads differ by order");
        let frozen = FrozenHead::read(&f.bytes).unwrap_or_else(|e| panic!("{w:?}: {e}"));
        assert_eq!(frozen.meaning(), f.out, "{w:?}: out is the bytes' meaning");
        assert_eq!(f.name, super::head::cell_id(*w).of, "{w:?}: named as its cell");
        assert!(f.defines[..] == [(super::head::cell_id(*w).cell, f.out)], "{w:?}: defines its one cell");
        assert!(f.reads.windows(2).all(|p| p[0].0 < p[1].0), "{w:?}: reads sorted, one row a cell");
        assert!(f.reads.iter().all(|(c, _)| *c != super::head::cell_id(*w)), "{w:?}: reads its own cell");
    }
    // Control: the key is the tool's too; the out is not.
    let other = blaze_drive::key::Tool(ContentId::of("blaze-ladder head task test", b"another"));
    let mut source = SeededHeads::new(SeededHeadsOpts { names, sized, pointers: crate::front2::receiver::Pointers::NOT_LOOKED_UP, frame, scratch: a(), alloc: a(), consts: None, known: None, owners: None });
    let (w, f) = &fwd[0];
    let d = head_task(names, &mut source, *w, other, a());
    assert!(d.key != f.key && d.out == f.out, "another tool: another key, the same out");
    std::println!(
        "head tasks: {} cells, forward and reversed equal, lowered {lowered_f} (own {own_f}, re-entered {re_f}) forward, {lowered_r} (own {own_r}, re-entered {re_r}) reversed",
        cells.len()
    );
}

/// Step 1 (head_record.rs form 10): a REAL edit of only a lifetime bound moves the head's
/// meaning, frozen and today's (`want_digest_in`, a `Signature`'s out) alike; a comment written
/// inside the signature moves neither. Control: the comment edit does change the record's bytes
/// (the fn text's digest), so the equal meaning is the reader digest's doing.
/// Expected line: `lifetimes: `longer` moves with `'b: 'a` (bounds 1 -> 0), not with a comment`.
#[test]
fn a_lifetime_bound_alone_moves_the_head() {
    let base = longer_of(APP);
    let unbound = longer_of(edited(APP, "'b: 'a>", "'b>"));
    let commented = longer_of(edited(APP, "y: &'b u32)", "/* the other */ y: &'b u32)"));
    assert_eq!(base.frozen, base.today, "a frozen head means other than today's");
    assert_ne!(base.frozen, unbound.frozen, "ORACLE: dropping `'b: 'a` left the frozen head's meaning");
    assert_ne!(base.today, unbound.today, "ORACLE: dropping `'b: 'a` left the `Signature`'s digest");
    assert_eq!(base.frozen, commented.frozen, "ORACLE: a comment in the signature moved the frozen head");
    assert_eq!(base.today, commented.today, "ORACLE: a comment in the signature moved the `Signature`'s digest");
    assert!(base.bytes[..] != commented.bytes[..], "CONTROL: the comment edit changed nothing the record holds");
    assert_eq!((base.bounds, unbound.bounds), (1, 0), "`longer`'s declared bounds");
    std::println!("lifetimes: `longer` moves with `'b: 'a` (bounds {} -> {}), not with a comment", base.bounds, unbound.bounds);
}

/// `longer`'s cell in a world over `app`: its frozen meaning, today's digest, its frozen
/// bytes, and how many lifetime bounds its lifetime part declares.
struct Longer {
    frozen: ContentId,
    today: ContentId,
    bytes: blaze_surface::RecordBytes<'static>,
    bounds: usize,
}

fn longer_of(app: &'static str) -> Longer {
    let (names, sized, frame) = world_of(app);
    let mut found = None;
    NamesSource::each_item(names, APP_AT, &mut |key, _| {
        if NamesSource::name_of(names, key) == Some("longer") {
            found = Some(key);
        }
    });
    let lib = crate::must_some(found, "`longer`");
    let w = Want::Fn(lib);
    let f = freeze(names, sized, crate::front2::receiver::Pointers::NOT_LOOKED_UP, w, frame, a(), a()).unwrap_or_else(|e| panic!("freeze `longer`: {e}"));
    let frozen = FrozenHead::read(&f.bytes).unwrap_or_else(|e| panic!("read `longer`: {e}")).meaning();
    let mut store = Store::new(sized, frame, a());
    let mut keys = Keys::new_in(a());
    store.ensure(names, &mut keys, w).unwrap_or_else(|e| panic!("ensure `longer`: {e}"));
    let today = want_digest_in(names, &keys, &mut store, w, a()).unwrap_or_else(|e| panic!("digest `longer`: {e:?}"));
    let bounds = match store.lives_of(HeadAt::Fn(checker_of(lib))) {
        Some(LifeOf::Fn(Ok(l))) => l.bounds.len(),
        other => panic!("ORACLE: `longer`'s lifetime part: {other:?}"),
    };
    let bytes = f.bytes;
    Longer { frozen, today, bytes, bounds }
}

/// `from` with its one `old` written as `new`, kept for the test run.
fn edited(from: &'static str, old: &str, new: &str) -> &'static str {
    let at = from.find(old).unwrap_or_else(|| panic!("`{old}` is not in the fixture"));
    let mut text = guard(String::new(), a());
    with alloc = text.1 {
        text.0.push_str(&from[..at]);
        text.0.push_str(new);
        text.0.push_str(&from[at + old.len()..]);
    }
    blaze_own::testing::bump().alloc_str(&text.0)
}

/// D148 across stores (tempo: 9,115 bodies refused `[NoHead]`, every callee whose head came
/// from a record): every head of a kind that holds regions reaches another store laid or
/// refused by name, never absent. Oracle: a free fn `f(&u8) -> &u8`, an inherent `S::m`, a
/// trait's declared `Tr::g` and its impl's for `u8`, each frozen to its cell's record and
/// filed into a store holding nothing else (no text made into heads there), read the same
/// signature column as the store that made them; and a head whose regions its maker refused
/// softly (planted: `Unlaid::NoContainer`, a kind past the first five bytes) or never made (planted: refused, then not filed)
/// reads `Refused` with its kind's name in the other store, as in its maker. Control (rule
/// 23): the old filer (the decoded heads to `file_heads` alone, no recorded regions) reads
/// both planted heads as `NoHead`, the tempo answer.
#[test]
fn every_head_reaches_another_store_laid_or_refused_by_name() {
    use super::head::{RecordedRegions, file_frozen};
    use blaze_typeck::region_facts::UnreadWhy;
    use blaze_typeck::regions::Region;
    const APP: &str = "pub fn f(x: &u8) -> &u8 { x }
pub struct S { b: u8 }
impl S {
    pub fn m(&self) -> &u8 { &self.b }
}
pub trait Tr {
    fn g(&self) -> &u8;
}
impl Tr for u8 {
    fn g(&self) -> &u8 { self }
}
pub fn soft(x: &u8) -> &u8 { x }
pub fn unmade(x: &u8) -> &u8 { x }
";
    let (names, sized, frame) = world_of(APP);
    let named = |name: &str| {
        let mut found = None;
        NamesSource::each_item(names, APP_AT, &mut |key, _| {
            if NamesSource::name_of(names, key) == Some(name) {
                found = Some(key);
            }
        });
        found.unwrap_or_else(|| panic!("`{name}` in the fixture"))
    };
    let sig = |store: &Store<'_>, k: blaze_typeck::ItemKey| -> std::vec::Vec<Region> {
        let filed = store.regions.made(k).unwrap_or_else(|| panic!("ORACLE: {k:?}'s regions: {}", store.regions.unread(k)));
        filed.regions().sig.as_ref().unwrap_or_else(|| panic!("ORACLE: {k:?} has no signature column")).as_slice().to_vec()
    };
    // Each fn cell made in its own store, frozen, and filed into a store of nothing else.
    let mut laid = 0;
    for w in cells(names).iter().copied() {
        if !matches!(w, Want::Fn(_) | Want::MemberFn(..) | Want::Members(_)) {
            continue;
        }
        if matches!(w, Want::Fn(lib) if lib == named("soft") || lib == named("unmade")) {
            continue;
        }
        let mut made = Store::new(sized, frame, a());
        let mut keys = Keys::new_in(a());
        made.ensure(names, &mut keys, w).unwrap_or_else(|e| panic!("ensure {w:?}: {e}"));
        let bytes = export(names, &keys, &mut made, w, Plant::None, a()).unwrap_or_else(|e| panic!("export {w:?}: {e}"));
        let frozen = FrozenHead::read(&bytes).unwrap_or_else(|e| panic!("read {w:?}: {e}"));
        let other = Store::new(sized, frame, a());
        let other_keys = Keys::new_in(a());
        file_frozen(names, w, frozen, &other, &other_keys, a()).unwrap_or_else(|e| panic!("file {w:?}: {e}"));
        for e in frozen.heads() {
            let HeadAt::Fn(k) = e.at else { continue };
            assert_eq!(e.recorded, RecordedRegions::Laid, "ORACLE: {w:?}'s fn {k:?} is not recorded laid");
            assert_eq!(sig(&other, k), sig(&made, k), "ORACLE: {w:?}'s fn {k:?} reads another column filed from its record");
            laid += 1;
        }
    }
    // `f`, `S::m`, `Tr::g` (the trait's) and `<u8 as Tr>::g`.
    assert!(laid >= 4, "ORACLE: {laid} fn heads crossed stores, fewer than the four callees");
    // The planted heads: a soft refusal and regions never made.
    for (name, plant) in [("soft", true), ("unmade", false)] {
        let lib = named(name);
        let (w, k) = (Want::Fn(lib), checker_of(lib));
        let mut made = Store::new(sized, frame, a());
        let mut keys = Keys::new_in(a());
        made.ensure(names, &mut keys, w).unwrap_or_else(|e| panic!("ensure '{name}': {e}"));
        if plant {
            crate::must_ok(made.regions.file_unlaid(k, head_record::Unlaid::NoContainer, head_record::Unlaid::NoContainer.name()), "file region refusal");
        } else {
            crate::must_ok(made.regions.file_refused(k), "file region refusal");
        }
        let want_kind = if plant { head_record::Unlaid::NoContainer } else { head_record::Unlaid::NotMade };
        let bytes = export(names, &keys, &mut made, w, Plant::None, a()).unwrap_or_else(|e| panic!("export '{name}': {e}"));
        let frozen = FrozenHead::read(&bytes).unwrap_or_else(|e| panic!("read '{name}': {e}"));
        let other = Store::new(sized, frame, a());
        file_frozen(names, w, frozen, &other, &Keys::new_in(a()), a()).unwrap_or_else(|e| panic!("file '{name}': {e}"));
        assert!(other.fns.contains_key(&k), "ORACLE: '{name}'s head was not filed");
        assert_eq!(other.regions.unread(k).why, UnreadWhy::Refused { what: want_kind.name() }, "ORACLE: `{name}` reached the other store without its refusal's name");
        // CONTROL: the old filer, the heads alone.
        let old = Store::new(sized, frame, a());
        let mut text_of = |at: HeadAt| {
            if let HeadAt::Fn(_) = at { names.seeded_text_of(lib).map(|t| t.text) } else { None }
        };
        let heads = import_with_opaque_origins(names, &Keys::new_in(a()), &old, &frozen, &mut text_of, a(), a()).unwrap_or_else(|e| panic!("import `{name}`: {e}"));
        old.file_heads(names, w, heads.into_items()).unwrap_or_else(|e| panic!("file `{name}`'s heads alone: {e:?}"));
        assert_eq!(old.regions.unread(k).why, UnreadWhy::NoHead, "CONTROL: the heads alone already carried `{name}`'s refusal, so the recorded regions were not the cause");
    }
}

/// The fixture's world, handed whole to the one thread that files on a small stack.
struct Handed {
    names: Src,
    sized: Option<LibKey>,
    frame: &'static blaze_mem::Frame,
    bytes: std::vec::Vec<u8>,
    want: Want,
}

// SAFETY: `Records` and `Frame` are not `Sync` (cells, a bump cursor) because two threads must
// not use one at once. The test thread hands the world to exactly one spawned thread and then
// only joins it: nothing of the world is touched on the test thread until the join returns,
// so every use is from one thread at a time, ordered by the join. Neither holds a reference
// into a thread-local.
unsafe impl Send for Handed {}

/// The stack a decoded head costs. blaze-cli `a_future_that_stops_being_send_reaches_its_caller`
/// overflowed a 2 MiB stack 145 frames deep, through head_record `decode_retaining`,
/// `import_with_opaque_origins`, `file_frozen` and `seed`: every frame held heads with their
/// clauses (`Preds`) and regions (`FiledRegions`) inline, ~1.4 KB a copy, and a debug frame
/// keeps a copy per temporary. Oracle: a fn cell holding every optional part a fn's record
/// has (where-clauses, laid regions, an opaque with its bounds and laid regions) is read and
/// filed into a fresh store on a thread of 256 KiB, and every part is filed there. Control
/// (rule 23): on the test's own stack the record is checked to hold every part, so the small
/// thread is not passed by a record with little to decode. The sizes themselves are held by
/// `head_record::HEAD_MOST` and `FILED_REGIONS_MOST`, the inline form refused beside them.
#[test]
fn a_head_with_every_part_files_on_a_small_stack() {
    use super::head::{RecordedRegions, file_frozen};
    const APP: &str = "#![no_std]
pub trait Tr {}
impl Tr for u8 {}
pub fn every<'a, T: Tr>(x: &'a T, y: &'a u8) -> impl Tr + 'a
where
    T: 'a,
{
    *y
}
";
    const STACK: usize = 256 << 10;
    let (names, sized, frame) = world_of(APP);
    let mut lib = None;
    NamesSource::each_item(names, APP_AT, &mut |key, _| {
        if NamesSource::name_of(names, key) == Some("every") {
            lib = Some(key);
        }
    });
    let want = Want::Fn(crate::must_some(lib, "`every` in the fixture"));
    let mut made = Store::new(sized, frame, a());
    let mut keys = Keys::new_in(a());
    made.ensure(names, &mut keys, want).unwrap_or_else(|e| panic!("ensure `every`: {e}"));
    let bytes = export(names, &keys, &mut made, want, Plant::None, a()).unwrap_or_else(|e| panic!("export `every`: {e}"));
    // CONTROL: the record holds a fn and its opaque, each with its clauses and laid regions.
    let frozen = FrozenHead::read(&bytes).unwrap_or_else(|e| panic!("read `every`: {e}"));
    let (mut fns, mut opaques) = (0, 0);
    for e in frozen.heads() {
        let k = head_record::regions_key(e.at);
        match e.at {
            HeadAt::Fn(_) => fns += 1,
            HeadAt::Opaque(_) => opaques += 1,
            other => panic!("CONTROL: `every`'s cell holds a {other:?}"),
        }
        assert_eq!(e.recorded, RecordedRegions::Laid, "CONTROL: {:?}'s regions are not in the record", e.at);
        assert!(made.preds.get(&k).is_some(), "CONTROL: {:?} has no clauses to record", e.at);
    }
    assert_eq!((fns, opaques), (1, 1), "CONTROL: `every`'s cell is not one fn and its opaque");
    let handed = Handed { names, sized, frame, bytes: bytes.to_vec(), want };
    let small = std::thread::Builder::new()
        .name(std::string::String::from("head-on-a-small-stack"))
        .stack_size(STACK)
        .spawn(move || {
            let h = handed;
            let frozen = FrozenHead::read(&h.bytes).unwrap_or_else(|e| panic!("read `every` on the small stack: {e}"));
            let other = Store::new(h.sized, h.frame, a());
            file_frozen(h.names, h.want, frozen, &other, &Keys::new_in(a()), a()).unwrap_or_else(|e| panic!("file `every` on the small stack: {e}"));
            let mut filed = 0;
            for e in frozen.heads() {
                let k = head_record::regions_key(e.at);
                assert!(other.regions.made(k).is_some(), "ORACLE: {:?}'s regions were not filed: {}", e.at, other.regions.unread(k));
                assert!(other.preds.get(&k).is_some(), "ORACLE: {:?}'s clauses were not filed", e.at);
                if let HeadAt::Fn(_) = e.at {
                    assert!(other.fns.contains_key(&k), "ORACLE: {:?}'s head was not filed", e.at);
                }
                filed += 1;
            }
            filed
        })
        .unwrap_or_else(|e| panic!("spawn a thread of {STACK} bytes: {e}"));
    let filed = small.join().unwrap_or_else(|_| panic!("ORACLE: filing `every` on a {STACK}-byte stack failed"));
    assert_eq!(filed, 2, "ORACLE: the small stack filed {filed} heads, not the fn and its opaque");
}

/// A fn whose signature names an ADT filed from its RECORD lays the column a store that
/// lowered the ADT from text lays (D148, D155). `V<u8>` is `V<u8, G>`: a store lowering `V`
/// from text makes `G` on the way (its default), one filing `V`'s frozen head (every engine
/// store: a dependency's, std's `Vec<u8>` is `Vec<u8, Global>`) never names `G`, and before
/// D155 the column's walk met `G` uncounted (the tempo `[NoHead]` of every `Vec`-taking
/// toolchain or dependency fn). `G`'s count is a fact of its text, read from its crate's items
/// record through the names, so no head of `G` is needed. Oracle: filed from `V`'s record, `d`
/// lays the column the text store lays. Controls (rule 23): `G` is unmade in the seeded store
/// before `d` is made, so the oracle is not met by a store that never lacked it; and with the
/// names answering no count for `G` (`Records::plant_no_lifetimes`) the same seeded store
/// refuses `d`'s column by name (`Unlaid::Counts`).
#[test]
fn a_fn_over_a_recorded_adt_lays_its_defaults_counts() {
    const APP: &str = "pub struct G;
pub struct V<T, A = G> { t: T, a: A }
pub fn d(v: &V<u8>) -> &u8 { &v.t }
";
    let (names, sized, frame) = world_of(APP);
    let named = |name: &str| {
        let mut found = None;
        NamesSource::each_item(names, APP_AT, &mut |key, _| {
            if NamesSource::name_of(names, key) == Some(name) {
                found = Some(key);
            }
        });
        found.unwrap_or_else(|| panic!("`{name}` in the fixture"))
    };
    let (g, v, d) = (named("G"), named("V"), named("d"));
    let (w, k) = (Want::Fn(d), checker_of(d));
    let sig = |store: &Store<'_>| -> std::vec::Vec<blaze_typeck::regions::Region> {
        let filed = store.regions.made(k).unwrap_or_else(|| panic!("ORACLE: `d`'s regions: {}", store.regions.unread(k)));
        filed.regions().sig.as_ref().unwrap_or_else(|| panic!("ORACLE: `d` has no signature column")).as_slice().to_vec()
    };
    // The text store: `d` made from nothing, `V` and its default lowered from text.
    let mut text = Store::new(sized, frame, a());
    let mut text_keys = Keys::new_in(a());
    text.ensure(names, &mut text_keys, w).unwrap_or_else(|e| panic!("ensure `d`: {e}"));
    assert!(text.made(text.need(g)), "CONTROL: the text store did not make `G`, so it is not the default's maker");
    // The seeded store: `V`'s frozen head filed first, then `d` made.
    let mut maker = Store::new(sized, frame, a());
    let mut maker_keys = Keys::new_in(a());
    maker.ensure(names, &mut maker_keys, Want::Adt(v)).unwrap_or_else(|e| panic!("ensure `V`: {e}"));
    let bytes = export(names, &maker_keys, &mut maker, Want::Adt(v), Plant::None, a()).unwrap_or_else(|e| panic!("export `V`: {e}"));
    let seeded_store = |planted: bool| -> Store<'static> {
        let frozen = FrozenHead::read(&bytes).unwrap_or_else(|e| panic!("read `V`: {e}"));
        let mut seeded = Store::new(sized, frame, a());
        let mut seeded_keys = Keys::new_in(a());
        super::head::file_frozen(names, Want::Adt(v), frozen, &seeded, &seeded_keys, a()).unwrap_or_else(|e| panic!("file `V`: {e}"));
        assert!(!seeded.made(seeded.need(g)), "CONTROL: filing `V`'s record made `G`: the cause is absent and the oracle proves nothing");
        if planted {
            names.plant_no_lifetimes(g);
        }
        seeded.ensure(names, &mut seeded_keys, w).unwrap_or_else(|e| panic!("ensure `d` over `V`'s record: {e}"));
        seeded
    };
    let seeded = seeded_store(false);
    assert_eq!(sig(&seeded), sig(&text), "ORACLE: `d` over `V`'s record lays another column than over `V`'s text");
    // CONTROL: the names answer no count for `G`; `d`'s column is refused by name.
    let planted = seeded_store(true);
    assert!(planted.regions.made(k).is_none(), "CONTROL: with `G`'s count unanswered `d`'s column was laid");
    let kind = planted.region_gaps.get(&k).map(crate::front2::heads::RegionGap::unlaid);
    assert_eq!(kind, Some(head_record::Unlaid::Counts), "CONTROL: `d`'s refusal is not `Counts`: {:?}", planted.region_gaps.get(&k));
}

/// An ADT with RFC 3681 field defaults freezes its synthetic `const _: T = v;` heads inline and
/// imports cleanly into a fresh store without `HeadRecordError::NoText`.
#[test]
fn an_adt_with_field_defaults_freezes_and_imports_inline() {
    const APP: &str = "#![feature(default_field_values)]
pub struct Opts {
    pub name: u32,
    pub limit: u32 = 42,
    pub extra: u32 = 7,
}
pub const MADE: u32 = {
    let o = Opts { name: 1, .. };
    o.name + o.limit + o.extra
};
";
    let (names, sized, frame) = world_of(APP);
    let mut opts = None;
    let mut made = None;
    NamesSource::each_item(names, APP_AT, &mut |key, _| {
        match NamesSource::name_of(names, key) {
            Some("Opts") => opts = Some(key),
            Some("MADE") => made = Some(key),
            Some(_) | None => {}
        }
    });
    let opts = crate::must_some(opts, "`Opts` in fixture");
    let made = crate::must_some(made, "`MADE` in fixture");
    let mut maker = Store::new(sized, frame, a());
    let mut maker_keys = Keys::new_in(a());
    maker.ensure(names, &mut maker_keys, Want::Adt(opts)).unwrap_or_else(|e| panic!("ensure `Opts`: {e}"));
    let bytes = export(names, &maker_keys, &mut maker, Want::Adt(opts), Plant::None, a()).unwrap_or_else(|e| panic!("export `Opts`: {e}"));
    let frozen = FrozenHead::read(&bytes).unwrap_or_else(|e| panic!("read `Opts`: {e}"));
    let mut seeded = Store::new(sized, frame, a());
    let mut seeded_keys = Keys::new_in(a());
    super::head::file_frozen(names, Want::Adt(opts), frozen, &seeded, &seeded_keys, a()).unwrap_or_else(|e| panic!("file `Opts` with inline default: {e}"));
    let defaults = crate::must_some(seeded.field_defaults.get(&checker_of(opts)), "field defaults filed");
    assert!(defaults[0].is_none(), "first field `name` has no default");
    let dk1 = crate::must_some(defaults[1], "second field `limit` has default key");
    let dk2 = crate::must_some(defaults[2], "third field `extra` has default key");
    let head = crate::must_some(seeded.fns.get(&dk1), "synthetic default fn head filed");
    assert!(head.text_inline, "synthetic field default must keep text_inline");
    assert_eq!(head.text, "const _: u32 = 42;");
    for dk in [dk1, dk2] {
        assert!(
            matches!(seeded_keys.origin(dk), Some(crate::front2::keys::Origin::Member { container, kind: MemberKind::Anon, .. }) if *container == checker_of(opts)),
            "frozen ADT field default must file its `MemberKind::Anon` origin into `Keys`",
        );
    }
    let bump = frame.alloc(blaze_own::Erased::new(frame)).bump();
    let prepared = blaze_scope::prepares::Prepares::new_in(bump);
    let lowered = crate::front2::body::lower_member(names, &prepared, &mut seeded_keys, &mut seeded, dk1)
        .unwrap_or_else(|e| panic!("lower imported field default body: {e:?}"));
    assert_eq!(lowered.owner, dk1);
    let index = crate::front2::index::Index::from_source_in(names, &[APP_AT, CORE_AT], a()).unwrap_or_else(|_| panic!("fixture index"));
    let mut buckets = None;
    let mut consts = crate::front2::consts::Consts::new_in(a());
    let mut records = crate::front2::check::Records {
        names,
        keys: &mut seeded_keys,
        index: &index,
        store: &mut seeded,
        buckets: &mut buckets,
        order: crate::front2::check::BuildOrder::AsAsked,
        consts: None,
    };
    let val1 = consts.value(&mut records, &prepared, dk1).unwrap_or_else(|e| panic!("const-eval imported field default `limit`: {e}"));
    assert_eq!(crate::front2::consts::int_of(val1), Some(42));
    let val2 = consts.value(&mut records, &prepared, dk2).unwrap_or_else(|e| panic!("const-eval imported field default `extra`: {e}"));
    assert_eq!(crate::front2::consts::int_of(val2), Some(7));
    // Evaluating a `const` item (`MADE`) whose body uses `Opts { name: 1, .. }` over the
    // frozen ADT must evaluate both imported field defaults cleanly (the `bgit::cli::BGIT_CLI` path).
    let made_val = consts.value(&mut records, &prepared, checker_of(made)).unwrap_or_else(|e| panic!("const-eval `MADE` over frozen ADT defaults: {e}"));
    assert_eq!(crate::front2::consts::int_of(made_val), Some(50));

    // In-process cell transfer (`transfer_cell_in_process`) must also file the anon origins.
    let transferred = Store::new(sized, frame, a());
    let transferred_keys = Keys::new_in(a());
    let mut enc = head_record::EncodeScratch::new_in(a());
    let mut buf = blaze_surface::RecordBytes::new_in(a());
    let cache = super::head::FrozenImportCache::new(a());
    super::head::transfer_cell_in_process(names, Want::Adt(opts), &maker, &maker_keys, &transferred, &transferred_keys, &mut enc, &mut buf, &cache, a())
        .unwrap_or_else(|e| panic!("transfer `Opts` in-process: {e}"));
    for dk in [dk1, dk2] {
        assert!(
            matches!(transferred_keys.origin(dk), Some(crate::front2::keys::Origin::Member { container, kind: MemberKind::Anon, .. }) if *container == checker_of(opts)),
            "in-process transferred ADT field default must file its `MemberKind::Anon` origin into `Keys`",
        );
    }
}

/// A type alias naming `dyn Tr` whose trait has a method returning that alias (like cranelift's
/// `type OwnedTargetIsa = Arc<dyn TargetIsa>` with `TargetIsa::wrapped -> OwnedTargetIsa`) freezes
/// cleanly under both freezing orders (`Alias` first and `Tr` first) without a head cycle.
#[test]
fn a_trait_method_returning_alias_of_dyn_self_freezes_in_either_order() {
    const APP: &str = "pub trait Super {}
pub type Owned<'a> = &'a dyn Isa;
pub trait Isa: Super {
    fn wrapped(&self) -> Owned<'_>;
}
";
    let (names, sized, frame) = world_of(APP);
    let named = |want: &str| {
        let mut found = None;
        NamesSource::each_item(names, APP_AT, &mut |key, _| {
            if NamesSource::name_of(names, key) == Some(want) {
                found = Some(key);
            }
        });
        found.unwrap_or_else(|| panic!("`{want}` in fixture"))
    };
    let (owned, isa) = (named("Owned"), named("Isa"));
    for order in [[Want::Head(owned), Want::Members(isa)], [Want::Members(isa), Want::Head(owned)]] {
        let mut seeded = SeededHeads::new(SeededHeadsOpts { names, sized, pointers: crate::front2::receiver::Pointers::NOT_LOOKED_UP, frame, scratch: a(), alloc: a(), consts: None, known: None, owners: None });
        for want in order {
            seeded.frozen(want).unwrap_or_else(|e| panic!("order {order:?} failed on {want:?}: {e}"));
        }
    }
}

/// Changing a trait's `Self: 'a` bound (`trait T<'a, 'b>: 'a` -> `: 'b`) or supertrait lifetime
/// argument (`trait Sub<'a, 'b>: Sup<'a>` -> `Sup<'b>`) keeps the frozen erased digest
/// (`FrozenHead::meaning()`) identical while moving its `regions` digest.
#[test]
fn trait_self_outlives_edit_keeps_erased_digest_and_moves_regions_digest() {
    let digests_of = |app: &'static str, target: &str| {
        let (names, sized, frame) = world_of(app);
        let mut found = None;
        NamesSource::each_item(names, APP_AT, &mut |key, _| {
            if NamesSource::name_of(names, key) == Some(target) {
                found = Some(key);
            }
        });
        let lib = found.unwrap_or_else(|| panic!("`{target}` in fixture"));
        let w = Want::Members(lib);
        let f = freeze(names, sized, crate::front2::receiver::Pointers::NOT_LOOKED_UP, w, frame, a(), a())
            .unwrap_or_else(|e| panic!("freeze `{target}`: {e}"));
        let frozen = FrozenHead::read(&f.bytes).unwrap_or_else(|e| panic!("read `{target}`: {e}"));
        let entry = frozen
            .heads()
            .find(|e| e.at == HeadAt::Trait(lib))
            .unwrap_or_else(|| panic!("missing Trait entry for `{target}`"));
        (frozen.meaning(), entry.meaning, entry.regions)
    };

    let (m_a, e_a, r_a) = digests_of("pub trait T<'a, 'b>: 'a {}\n", "T");
    let (m_b, e_b, r_b) = digests_of("pub trait T<'a, 'b>: 'b {}\n", "T");
    assert_eq!(e_a, e_b, "`trait T<'a, 'b>: 'a` -> `: 'b` must keep erased reader digest identical");
    assert_eq!(m_a, m_b, "`trait T<'a, 'b>: 'a` -> `: 'b` must keep frozen meaning identical");
    assert_ne!(r_a, r_b, "`trait T<'a, 'b>: 'a` -> `: 'b` must move regions digest");

    let (sm_a, se_a, sr_a) = digests_of("pub trait Sup<'x>: 'x {}\npub trait Sub<'a, 'b>: Sup<'a> {}\n", "Sub");
    let (sm_b, se_b, sr_b) = digests_of("pub trait Sup<'x>: 'x {}\npub trait Sub<'a, 'b>: Sup<'b> {}\n", "Sub");
    assert_eq!(se_a, se_b, "`trait Sub<'a, 'b>: Sup<'a>` -> `Sup<'b>` must keep erased reader digest identical");
    assert_eq!(sm_a, sm_b, "`trait Sub<'a, 'b>: Sup<'a>` -> `Sup<'b>` must keep frozen meaning identical");
    assert_ne!(sr_a, sr_b, "`trait Sub<'a, 'b>: Sup<'a>` -> `Sup<'b>` must move regions digest");
}

/// Importing `Want::Head(trait_lib)` or `Want::MemberFn(impl_lib, f)` via `file_frozen` or
/// `transfer_cell_in_process` must file `Origin::Member` into the destination `Keys` so
/// downstream `assoc_parent_once` / `resolve_instance` never misclassify a bodiless trait method
/// as a standalone fn.
#[test]
fn trait_head_and_member_fn_import_and_transfer_file_member_origins() {
    const APP: &str = "pub trait Show {
    fn fmt(&self) -> u32;
}
pub struct Num(pub u32);
impl Show for Num {
    fn fmt(&self) -> u32 { self.0 }
}
";
    let (names, sized, frame) = world_of(APP);
    let mut trait_lib = None;
    let mut impl_lib = None;
    NamesSource::each_item(names, APP_AT, &mut |key, _| {
        let kind = NamesSource::kind_of_item(names, key);
        if kind == Some(ItemKind::Trait) && NamesSource::name_of(names, key) == Some("Show") {
            trait_lib = Some(key);
        } else if kind == Some(ItemKind::Impl) {
            impl_lib = Some(key);
        }
    });
    let trait_lib = crate::must_some(trait_lib, "`Show` trait in fixture");
    let impl_lib = crate::must_some(impl_lib, "`impl Show for Num` in fixture");
    let trait_ck = checker_of(trait_lib);
    let impl_ck = checker_of(impl_lib);
    let trait_fmt = member_key_of(trait_ck, MemberKind::Fn, "fmt");
    let impl_fmt = member_key_of(impl_ck, MemberKind::Fn, "fmt");

    let mut maker = Store::new(sized, frame, a());
    let mut maker_keys = Keys::new_in(a());
    maker.ensure(names, &mut maker_keys, Want::Head(trait_lib)).unwrap_or_else(|e| panic!("ensure Head(Show): {e}"));
    maker.ensure(names, &mut maker_keys, Want::MemberFn(impl_lib, impl_fmt)).unwrap_or_else(|e| panic!("ensure MemberFn(fmt): {e}"));

    // 1. Frozen record import (`file_frozen`) for `Want::Head(Show)` and `Want::MemberFn(impl, fmt)`.
    let trait_bytes = export(names, &maker_keys, &mut maker, Want::Head(trait_lib), Plant::None, a()).unwrap_or_else(|e| panic!("export Head(Show): {e}"));
    let trait_frozen = FrozenHead::read(&trait_bytes).unwrap_or_else(|e| panic!("read Head(Show): {e}"));
    let seeded_trait = Store::new(sized, frame, a());
    let seeded_trait_keys = Keys::new_in(a());
    super::head::file_frozen(names, Want::Head(trait_lib), trait_frozen, &seeded_trait, &seeded_trait_keys, a())
        .unwrap_or_else(|e| panic!("file_frozen Head(Show): {e}"));
    assert!(
        matches!(seeded_trait_keys.origin(trait_fmt), Some(crate::front2::keys::Origin::Member { container, kind: MemberKind::Fn, name }) if *container == trait_ck && name.as_ref() == "fmt"),
        "file_frozen(Want::Head(trait)) must file trait method Origin::Member",
    );

    let mf_bytes = export(names, &maker_keys, &mut maker, Want::MemberFn(impl_lib, impl_fmt), Plant::None, a()).unwrap_or_else(|e| panic!("export MemberFn(fmt): {e}"));
    let mf_frozen = FrozenHead::read(&mf_bytes).unwrap_or_else(|e| panic!("read MemberFn(fmt): {e}"));
    let seeded_mf = Store::new(sized, frame, a());
    let seeded_mf_keys = Keys::new_in(a());
    super::head::file_frozen(names, Want::MemberFn(impl_lib, impl_fmt), mf_frozen, &seeded_mf, &seeded_mf_keys, a())
        .unwrap_or_else(|e| panic!("file_frozen MemberFn(fmt): {e}"));
    assert!(
        matches!(seeded_mf_keys.origin(impl_fmt), Some(crate::front2::keys::Origin::Member { container, kind: MemberKind::Fn, name }) if *container == impl_ck && name.as_ref() == "fmt"),
        "file_frozen(Want::MemberFn) must file impl method Origin::Member",
    );

    // 2. In-process worker transfer (`transfer_cell_in_process`) for both cells.
    let mut enc = head_record::EncodeScratch::new_in(a());
    let mut buf = blaze_surface::RecordBytes::new_in(a());
    let cache = super::head::FrozenImportCache::new(a());

    let xfer_trait = Store::new(sized, frame, a());
    let xfer_trait_keys = Keys::new_in(a());
    super::head::transfer_cell_in_process(names, Want::Head(trait_lib), &maker, &maker_keys, &xfer_trait, &xfer_trait_keys, &mut enc, &mut buf, &cache, a())
        .unwrap_or_else(|e| panic!("transfer Head(Show): {e}"));
    assert!(
        matches!(xfer_trait_keys.origin(trait_fmt), Some(crate::front2::keys::Origin::Member { container, kind: MemberKind::Fn, name }) if *container == trait_ck && name.as_ref() == "fmt"),
        "transfer_cell_in_process(Want::Head(trait)) must file trait method Origin::Member",
    );

    let xfer_mf = Store::new(sized, frame, a());
    let xfer_mf_keys = Keys::new_in(a());
    super::head::transfer_cell_in_process(names, Want::MemberFn(impl_lib, impl_fmt), &maker, &maker_keys, &xfer_mf, &xfer_mf_keys, &mut enc, &mut buf, &cache, a())
        .unwrap_or_else(|e| panic!("transfer MemberFn(fmt): {e}"));
    assert!(
        matches!(xfer_mf_keys.origin(impl_fmt), Some(crate::front2::keys::Origin::Member { container, kind: MemberKind::Fn, name }) if *container == impl_ck && name.as_ref() == "fmt"),
        "transfer_cell_in_process(Want::MemberFn) must file impl method Origin::Member",
    );
}
