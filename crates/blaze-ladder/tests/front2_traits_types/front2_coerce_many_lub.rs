//! End-to-end front2 checks for `CoerceMany` when expected is an unconstrained outer type
//! variable (e.g. `with_label_values(&[&s, "lit"])` where `fn with_labels<V: AsRef<str>>(&[V])`),
//! alongside concrete-expected and incompatible-element negative controls; the hint a later
//! source takes from the merged type (arrays, `break`); and unsizing of an unresolved source
//! toward a `dyn` (`faces_dyn`, rules/coerce.rs).

use crate::test_assert::Must;
use blaze_ladder::crates::{DirShelf, Inputs, Toolchain, UserCrate};
use blaze_ladder::front2::project::{BodyRef, ProjectWorld};
use blaze_ladder::refusal::SourceFile;

const SOURCE: &str = r#"
trait Tr {}
struct C1;
struct C2;
impl Tr for C1 {}
impl Tr for C2 {}

fn with_labels<V: AsRef<str>>(_vals: &[V]) {}
fn take<T>(_x: T) {}
fn take_dyn(_xs: &[&dyn Tr]) {}
fn take_strings(_vals: &[&String]) {}

fn pos_array_string_then_str(s: String) {
    with_labels(&[&s, "lit"]);
}

fn pos_array_str_then_string(s: String) {
    with_labels(&["lit", &s]);
}

fn pos_if_and_block(cond: bool, s: String) {
    take(if cond { &s } else { "lit" });
    take('b: {
        if cond {
            break 'b &s;
        }
        "lit"
    });
}

fn pos_array_diverging_mid(s: String) {
    with_labels(&[&s, panic!(), "lit"]);
}

fn pos_array_diverging_first(s: String) {
    with_labels(&[panic!(), &s, "lit"]);
}

fn pos_concrete_dyn() {
    take_dyn(&[&C1, &C2]);
}

fn pos_diverging_rpit() -> impl Sized {
    panic!()
}

fn pos_diverging_rpit_if(c: bool) -> impl Sized {
    if c {
        panic!()
    } else {
        return todo!();
    }
}

fn neg_concrete_string_slice(s: String) {
    take_strings(&[&s, "lit"]);
}

fn neg_incompatible_elements(s: String) {
    with_labels(&[&s, &42i32]);
}

// An array of tuples with no expected element type: each later tuple is checked with the
// site's merged type as its hint, so its fields coerce field-wise (rustc `check_expr_array`).
// blaze-c `RenderKey::of`: `&[u8; 5]` unsizes to the first tuple's `&[u8]`.
fn pos_tuple_field_unsize(v: Vec<u8>, w: Vec<u8>) {
    for (_label, _list) in [(b"allow" as &[u8], &v), (b"block", &w)] {}
}

// blaze-leb128 `dwarf_tables`: integer literals take `u64`, `&[127]` unsizes to `&[u8]`.
fn pos_tuple_int_and_slice() {
    for (_value, _bytes) in [(2u64, &[2u8][..]), (127, &[127]), (128, &[0x80, 1])] {}
}

fn add(a: f64, b: f64) -> f64 {
    a + b
}
fn sub(a: f64, b: f64) -> f64 {
    a - b
}

// blaze-emit `float_arithmetic_crosses_in_vector_registers`: a fn item and a closure in a later
// tuple coerce to the first tuple's `fn(f64, f64) -> f64` (the closure's signature from it).
fn pos_tuple_fn_pointers() {
    for (_op, _f) in [(1u8, add as fn(f64, f64) -> f64), (2, sub), (3, |a, b| a * b)] {}
}

// blaze-fmt `qualified_paths_run_from_the_innermost_qualifier`: `Option<_>` decided by a later
// tuple, `&[&str; N]` unsizing to `&[&str]`.
fn pos_tuple_option_slice() {
    let _xs = [(None, &["a"][..]), (None, &["a", "b", "c"]), (Some(1usize), &["z"])];
}

// ring 0.17.14 build.rs:477: `&String` deref-coerces to `&str`, `&[]` unsizes to `&[String]`.
fn pos_tuple_deref_and_empty(name: &str, srcs: Vec<String>) {
    let _libs = [(name, &srcs[..], &srcs[..]), (&(String::from(name) + "_test"), &srcs[..], &[])];
}

// The same shapes under an annotated element type (each tuple gets the expected fields).
fn pos_tuple_annotated() {
    let _xs: [(u64, &[u8]); 2] = [(1, &[1]), (2, &[2, 3])];
}

// `break` values share the same hint (rustc `check_expr_break`: `coerce.expected_ty()`, bound
// by the first `break`): the second tuple's `&[u8; 3]` unsizes to `&[u8]`.
fn pos_break_tuple_unsize(c: bool) {
    take(loop {
        if c {
            break (b"ab" as &[u8], 1u8);
        }
        break (b"xyz", 2);
    });
}

// harness-native-render media/shader.rs: `Arc<?T>` to an `Arc` whose argument is a SIZED type that
// only reaches a `dyn` deep inside: `?T` is that type (no unsizing is possible), so `Arc<?T>:
// Default` is decided. Before rules/coerce.rs `faces_dyn`: E0283 on `Arc<?T>: Default`.
fn pos_default_into_sized_wrapper_of_dyn() {
    let _built: std::sync::Arc<std::sync::Mutex<Option<Box<dyn Tr>>>> = std::sync::Arc::default();
}

fn takes_display(_d: &dyn core::fmt::Display) {}

// What #2835 was for, kept: `&?E` (`?E` = `<?F as FromStr>::Err`, unresolved inside the closure)
// to `&dyn Display` is an unsizing deferred until `?F = u32`, not `?E = dyn Display`.
fn pos_parse_map_err_to_dyn(s: &str) -> Result<u32, ()> {
    s.parse().map_err(|e| takes_display(&e))
}

// Controls that stay errors: the hint never makes incompatible tuples agree.
fn neg_tuple_int_kinds() {
    let _xs = [(1u8, "a"), (2u16, "b")];
}

fn neg_tuple_arity() {
    let _xs = [(1u8, "a"), (2u8, "b", 3u8)];
}

// No unsizing target in the first tuple: `&[u8; 3]` does not coerce to `&[u8; 2]`.
fn neg_tuple_array_lengths() {
    let _xs = [(b"ab", 1u8), (b"xyz", 2u8)];
}

fn main() {}
"#;

#[test]
fn coerce_many_unconstrained_expected_positive_and_negative_controls() {
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let home = std::env::var("HOME").must("HOME");
    let tc = Toolchain::open(&mut DirShelf::new(format!("{home}/{}", blaze_paths::home::TOOLCHAIN)))
        .must("installed toolchain");
    let root = "/coerce_many_lub/src/main.rs";
    let files = [(root.to_owned(), SOURCE.to_owned())];
    let user = UserCrate {
        name: "coerce_many_lub",
        dir: "/coerce_many_lub/",
        root,
        files: &files,
        edition: edition::PackageEdition::of_manifest("2024").must("Rust 2024"),
        panic: blaze_build::Panic::Unwind,
    };
    let inputs = Inputs::new(&user, &tc).must("fixture and standard library");
    let crates = inputs.crates();
    let names = inputs.resolve(&crates, blaze_own::testing::bump()).must("fixture names");
    let sources = [SourceFile { path: "src/main.rs", text: SOURCE }];
    let frame = blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer).must("checker frame");
    let mut world = ProjectWorld::new(&names, &frame, &sources, alloc).must("body checker");
    let bodies = world.bodies(alloc);
    let named = |body: BodyRef<'_>| -> Option<String> {
        match body {
            BodyRef::Free(key) => names.item_text(key)?.name.map(str::to_owned),
            BodyRef::Member { name, .. } => Some(name.to_owned()),
        }
    };
    let none: &[&str] = &[];
    for (name, expected_err) in [
        ("pos_array_string_then_str", none),
        ("pos_array_str_then_string", none),
        ("pos_if_and_block", none),
        ("pos_array_diverging_mid", none),
        ("pos_array_diverging_first", none),
        ("pos_concrete_dyn", none),
        ("pos_diverging_rpit", none),
        ("pos_diverging_rpit_if", none),
        ("neg_concrete_string_slice", &["E0308"][..]),
        ("neg_incompatible_elements", &["E0308"][..]),
        ("pos_tuple_field_unsize", none),
        ("pos_tuple_int_and_slice", none),
        ("pos_tuple_fn_pointers", none),
        ("pos_tuple_option_slice", none),
        ("pos_tuple_deref_and_empty", none),
        ("pos_tuple_annotated", none),
        ("pos_break_tuple_unsize", none),
        ("pos_default_into_sized_wrapper_of_dyn", none),
        ("pos_parse_map_err_to_dyn", none),
        ("neg_tuple_int_kinds", &["E0308"][..]),
        ("neg_tuple_arity", &["E0308"][..]),
        ("neg_tuple_array_lengths", &["E0308"][..]),
    ] {
        let matching: Vec<BodyRef<'_>> = bodies
            .iter()
            .map(|&(b, _)| b)
            .filter(|&b| named(b).as_deref() == Some(name))
            .collect();
        assert_eq!(matching.len(), 1, "{name}: expected 1 body");
        let v = world.check(matching[0], alloc);
        assert!(
            v.reads.is_some() && v.gaps.is_empty() && v.refused.is_none() && v.undecided.is_empty(),
            "{name}: {v:?}"
        );
        if expected_err.is_empty() {
            assert!(v.diagnostics.is_empty(), "{name}: expected clean, got {v:?}");
        } else {
            let found = v
                .diagnostics
                .iter()
                .find(|d| expected_err.iter().any(|&code| d.code == code));
            assert!(found.is_some(), "{name}: expected one of {expected_err:?}, got {v:?}");
        }
    }
}
