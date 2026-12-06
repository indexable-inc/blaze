//! End-to-end compiler-verified `#[blaze::pod]` and `#[blaze::zeroable]` test through
//! `blaze-ladder` front2, `HeadRecord` (version 57) encode/decode round-trip, and
//! `blaze-typeck` (`rules/pod_check.rs`, `blaze::pod_invariant` & `blaze::zeroable_invariant`).
//!
//! Self-contained `#![no_core]` fixture (runs without external toolchain).

use blaze_ladder::crates::{Inputs, Toolchain, UserCrate};
use blaze_ladder::front2::Front2;
use blaze_ladder::front2::head_record::{HeadAt, HeadRef, decode, encode, from_store};
use blaze_ladder::front2::heads::{Store, Want};
use blaze_ladder::front2::project::{BodyRef, ProjectWorld};
use blaze_ladder::refusal::SourceFile;
use blaze_own::Alloc;
use blaze_scope::names::{self, Written};
use blaze_surface::{Namespace, PathKind};

const TEXT: &str = r#"#![feature(no_core, lang_items, rustc_attrs)]
#![no_core]
#![allow(internal_features)]

#[lang = "pointee_sized"]
trait PointeeSized {}

#[lang = "meta_sized"]
trait MetaSized: PointeeSized {}

#[lang = "sized"]
trait Sized: MetaSized {}

#[lang = "unsafe_cell"]
#[repr(transparent)]
pub struct UnsafeCell<T> {
    pub value: T,
}

#[repr(transparent)]
#[rustc_layout_scalar_valid_range_start(1)]
pub struct NonZeroU32(pub u32);

// --- Valid `#[blaze::pod]` structs ---

#[blaze::pod]
#[repr(C)]
pub struct GoodHeader {
    pub magic: u32,
    pub ver: u16,
    pub flags: u16,
}

#[blaze::pod]
#[repr(transparent)]
pub struct GoodWord(pub u64);

#[blaze::pod]
#[repr(C, packed)]
pub struct GoodPacked {
    pub tag: u8,
    pub val: u32,
}

// --- Invalid `#[blaze::pod]` structs ---

#[blaze::pod]
pub struct BadRustRepr {
    pub a: u32,
    pub b: u32,
}

#[blaze::pod]
#[repr(C)]
pub struct BadPadded(pub u8, pub u32);

#[blaze::pod]
#[repr(C)]
pub struct BadBool {
    pub flag: bool,
}

#[blaze::pod]
#[repr(C)]
pub struct BadChar {
    pub ch: char,
}

#[blaze::pod]
#[repr(C)]
pub struct BadRef<'a> {
    pub r: &'a u32,
}

#[blaze::pod]
#[repr(C)]
pub struct BadNonZero {
    pub n: NonZeroU32,
}

#[blaze::pod]
#[repr(C)]
pub struct BadCell {
    pub c: UnsafeCell<u32>,
}

// --- Valid & Invalid `#[blaze::zeroable]` ADTs ---

#[blaze::zeroable]
pub struct GoodZeroBool {
    pub flag: bool,
    pub a: u8,
    pub b: u32,
}

#[blaze::zeroable]
#[repr(u8)]
pub enum GoodZeroEnum {
    Zero = 0,
    One = 1,
}

#[blaze::zeroable]
pub struct BadZeroRef<'a> {
    pub r: &'a u32,
}

#[blaze::zeroable]
pub struct BadZeroNonZero {
    pub n: NonZeroU32,
}

#[blaze::zeroable]
#[repr(u8)]
pub enum BadZeroEnum {
    One = 1,
    Two = 2,
}

// --- Body entrypoints exercising each ADT ---

pub fn use_good_header(h: GoodHeader) -> u32 { h.magic }
pub fn use_good_word(w: GoodWord) -> u64 { w.0 }
pub fn use_good_packed(p: GoodPacked) -> u8 { p.tag }
pub fn use_good_zero_bool(z: GoodZeroBool) -> bool { z.flag }
pub fn use_good_zero_enum(_e: GoodZeroEnum) {}

pub fn use_bad_rust_repr(x: BadRustRepr) -> u32 { x.a }
pub fn use_bad_padded(x: BadPadded) -> u8 { x.0 }
pub fn use_bad_bool(x: BadBool) -> bool { x.flag }
pub fn use_bad_char(x: BadChar) -> char { x.ch }
pub fn use_bad_ref<'a>(x: BadRef<'a>) -> &'a u32 { x.r }
pub fn use_bad_nonzero(_x: BadNonZero) {}
pub fn use_bad_cell(_x: BadCell) {}
pub fn use_bad_zero_ref<'a>(x: BadZeroRef<'a>) -> &'a u32 { x.r }
pub fn use_bad_zero_nonzero(_x: BadZeroNonZero) {}
pub fn use_bad_zero_enum(_e: BadZeroEnum) {}
"#;

#[test]
fn pod_and_zeroable_end_to_end_and_head_record_roundtrip() {
    let alloc: Alloc<'static> = blaze_own::testing::heap().alloc();
    let files = [(String::from("/pod-test/src/lib.rs"), String::from(TEXT))];
    let edition = edition::PackageEdition::of_manifest("2024").expect("edition 2024");
    let user = UserCrate {
        name: "pod_test",
        dir: "/pod-test/",
        root: "/pod-test/src/lib.rs",
        files: &files,
        edition,
        panic: blaze_build::Panic::Abort,
    };
    let tc = Toolchain::none(alloc);
    let inputs = Inputs::new(&user, &tc).expect("inputs");
    let crates = inputs.crates();
    let names = inputs.resolve(&crates, blaze_own::testing::bump()).expect("resolve");
    let sources = [SourceFile { path: "src/lib.rs", text: TEXT }];
    let frame = blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer).expect("frame");
    let mut front = Front2::new(&names, &frame, &sources, alloc).expect("front2");
    let mut store = Store::new(front.index.lang("sized"), front.frame, alloc);

    let resolve_in = |ns: Namespace, segs: &[&str]| {
        let found = names::path(
            &names,
            names.root(0),
            ns,
            Written { kind: PathKind::Plain, segments: segs },
            alloc,
        )
        .unwrap_or_else(|e| panic!("resolve {segs:?}: {e}"));
        found.whole(segs.len()).unwrap_or_else(|| panic!("{segs:?} not named")).key
    };

    // 1. Verify `AdtRow` flags and `HeadRecord` v57 encode/decode round-trip.
    let expected_flags = [
        ("GoodHeader", true, false),
        ("GoodWord", true, false),
        ("BadPadded", true, false),
        ("GoodZeroBool", false, true),
        ("BadZeroEnum", false, true),
        ("NonZeroU32", false, false),
    ];
    for (name, want_pod, want_zeroable) in expected_flags {
        let lib = resolve_in(Namespace::Types, &[name]);
        store.ensure(&names, &mut front.keys, Want::Adt(lib)).unwrap_or_else(|e| panic!("{name}: {e:?}"));
        let head = from_store(&store, HeadAt::Adt(lib)).unwrap_or_else(|e| panic!("{name}: {e}"));
        let HeadRef::Adt { row, .. } = head else { panic!("{name} is not an Adt head") };
        assert_eq!(row.pod, want_pod, "{name}: pod flag mismatch");
        assert_eq!(row.zeroable, want_zeroable, "{name}: zeroable flag mismatch");

        let bytes = encode(head, store.tys.view(), alloc).unwrap_or_else(|e| panic!("{name}: encode: {e}"));
        let decoded = decode(&bytes, head.text(), &store.tys, alloc).unwrap_or_else(|e| panic!("{name}: decode: {e}"));
        let HeadRef::Adt { row: dec_row, .. } = decoded.as_ref() else { panic!("{name}: decoded not Adt") };
        assert_eq!(dec_row.pod, want_pod, "{name}: round-tripped pod mismatch");
        assert_eq!(dec_row.zeroable, want_zeroable, "{name}: round-tripped zeroable mismatch");
    }

    // 2. End-to-end body checks through `ProjectWorld`.
    let mut world = ProjectWorld::new(&names, &frame, &sources, alloc).expect("ProjectWorld");

    macro_rules! check_fn {
        ($name:expr) => {{
            let lib = resolve_in(Namespace::Values, &[$name]);
            let v = world.check(BodyRef::Free(lib), alloc);
            assert!(v.refused.is_none(), "{} refused: {:?}", $name, v.refused);
            assert!(v.diagnostics.is_empty(), "{} diags: {:?}", $name, v.diagnostics);
            v
        }};
    }

    // Clean cases: 0 findings!
    for clean in [
        "use_good_header",
        "use_good_word",
        "use_good_packed",
        "use_good_zero_bool",
        "use_good_zero_enum",
    ] {
        let v = check_fn!(clean);
        assert!(v.findings.is_empty(), "{clean} must have 0 findings, got: {:?}", v.findings);
    }

    // Rejected `#[blaze::pod]` cases:
    let v_rust = check_fn!("use_bad_rust_repr");
    assert_eq!(v_rust.findings.len(), 1, "BadRustRepr: {:?}", v_rust.findings);
    assert_eq!(v_rust.findings[0].lint, "pod-invariant");
    assert!(
        v_rust.findings[0].text.contains("#[repr(C)]") && v_rust.findings[0].text.contains("#[repr(transparent)]"),
        "BadRustRepr message: {}",
        v_rust.findings[0].text
    );

    let v_pad = check_fn!("use_bad_padded");
    assert_eq!(v_pad.findings.len(), 1, "BadPadded: {:?}", v_pad.findings);
    assert_eq!(v_pad.findings[0].lint, "pod-invariant");
    assert!(
        v_pad.findings[0].text.contains("3-byte")
            && v_pad.findings[0].text.contains("offset 1")
            && v_pad.findings[0].text.contains("_pad: [u8; 3]")
            && v_pad.findings[0].text.contains("reorder"),
        "BadPadded message: {}",
        v_pad.findings[0].text
    );

    for (fn_name, needle) in [
        ("use_bad_bool", "restricted valid bit patterns"),
        ("use_bad_char", "restricted valid bit patterns"),
        ("use_bad_ref", "pointer or reference"),
        ("use_bad_nonzero", "restricted valid bit patterns"),
        ("use_bad_cell", "UnsafeCell"),
    ] {
        let v = check_fn!(fn_name);
        assert_eq!(v.findings.len(), 1, "{fn_name}: {:?}", v.findings);
        assert_eq!(v.findings[0].lint, "pod-invariant", "{fn_name} lint");
        assert!(
            v.findings[0].text.contains(needle),
            "{fn_name} expected `{needle}` in: {}",
            v.findings[0].text
        );
    }

    // Rejected `#[blaze::zeroable]` cases:
    for (fn_name, needle) in [
        ("use_bad_zero_ref", "pointer or reference"),
        ("use_bad_zero_nonzero", "restricted valid bit patterns"),
        ("use_bad_zero_enum", "restricted valid bit patterns"),
    ] {
        let v = check_fn!(fn_name);
        assert_eq!(v.findings.len(), 1, "{fn_name}: {:?}", v.findings);
        assert_eq!(v.findings[0].lint, "zeroable-invariant", "{fn_name} lint");
        assert!(
            v.findings[0].text.contains(needle),
            "{fn_name} expected `{needle}` in: {}",
            v.findings[0].text
        );
    }
}
