//! Automatic `Copy` / `Clone` for Blaze-edition transparent all-`pub` no-`Drop` structs
//! (`AdtFlags::AUTO_COPY_PUB`, builtin.rs `step_copy_clone`).

use crate::testing::parse::{Parsed, parse_file};
use crate::testing::run::{PRELUDE, Report, run_text};

const CASES: &str = r#"
extern impl Copy for u32
extern impl Clone for u32
extern impl Copy for i32
extern impl Clone for i32
extern impl<T: ?Sized> Copy for &T
extern impl<T: ?Sized> Clone for &T

struct NonCopy(u32)
struct OnlyClone(u32)
impl Clone for OnlyClone

case auto_copy_pub_concrete = builtin.rs::step_copy_clone
auto_copy_pub struct Pos(i32, i32)
auto_copy_pub struct Alive
auto_copy_pub struct Line(Pos, Pos)
goal Pos: Copy => yes
goal Pos: Clone => yes
goal Alive: Copy => yes
goal Alive: Clone => yes
goal Line: Copy => yes
goal Line: Clone => yes

case auto_copy_pub_generic = builtin.rs::step_copy_clone
auto_copy_pub struct Pair<T>(T, T)
auto_copy_pub struct RefWrap<T>(&T, u32)
goal Pair<i32>: Copy => yes
goal Pair<i32>: Clone => yes
goal Pair<NonCopy>: Copy => no
goal Pair<NonCopy>: Clone => no
goal Pair<OnlyClone>: Copy => no
goal Pair<OnlyClone>: Clone => yes
goal RefWrap<NonCopy>: Copy => yes
goal RefWrap<NonCopy>: Clone => yes

case auto_copy_pub_private_or_enum_non_copy = builtin.rs::step_copy_clone
struct PrivateField(i32, i32)
auto_copy_pub enum Tag { i32 | u32 }
goal PrivateField: Copy => no
goal PrivateField: Clone => no
goal Tag: Copy => no
goal Tag: Clone => no

case auto_copy_pub_has_drop_non_copy = builtin.rs::step_copy_clone
auto_copy_pub struct Guard(i32)
impl Drop for Guard
goal Guard: Copy => no
goal Guard: Clone => no

case auto_copy_pub_explicit_impl_wins = builtin.rs::step_copy_clone
auto_copy_pub struct CustomClone(i32)
impl Clone for CustomClone
auto_copy_pub struct CustomCopy(i32)
impl Copy for CustomCopy
impl Clone for CustomCopy
goal CustomClone: Clone => yes
goal CustomClone: Copy => yes
goal CustomCopy: Copy => yes
goal CustomCopy: Clone => yes

case auto_copy_pub_conditional_clone = builtin.rs::step_copy_clone
extern impl Copy for u8
extern impl Clone for u8
trait Gate
impl Gate for u32
auto_copy_pub struct W<T>(T)
impl<T: Gate> Clone for W<T>
goal W<u8>: Clone => no
goal W<u8>: Copy => no
goal W<u32>: Clone => yes
goal W<u32>: Copy => yes

case auto_copy_pub_negative_impl_overrides = builtin.rs::step_copy_clone
auto_copy_pub struct BigBuf(i32, i32)
impl !Copy for BigBuf
auto_copy_pub struct NoClone(i32)
impl !Clone for NoClone
auto_copy_pub struct SpecPair<T>(T, T)
impl !Copy for SpecPair<i32>
goal BigBuf: Copy => no
goal BigBuf: Clone => yes
goal NoClone: Clone => no
goal NoClone: Copy => no
goal SpecPair<i32>: Copy => no
goal SpecPair<u32>: Copy => yes
"#;

const STRUCTURAL_CASES: &str = r#"
lang(blaze_eq) trait Eq
lang(blaze_hash) trait Hash

extern impl Copy for i32
extern impl Clone for i32
extern impl PartialEq<i32> for i32
extern impl Eq for i32
extern impl Hash for i32
extern impl Debug for i32

extern impl Copy for f64
extern impl Clone for f64
extern impl PartialEq<f64> for f64
extern impl Debug for f64

struct OwnedString(i32)
impl Clone for OwnedString
impl PartialEq<OwnedString> for OwnedString
impl Eq for OwnedString
impl Hash for OwnedString
impl Debug for OwnedString

struct Secret(i32)

case auto_structural_all_six_traits = builtin.rs::step_auto_pub_structural
auto_copy_pub struct Point(i32, i32)
auto_copy_pub struct Unit
auto_copy_pub struct UnsizedTail(i32, [u8])
goal Point: Debug => yes
goal Point: PartialEq<Point> => yes
goal Point: Eq => yes
goal Point: Hash => yes
goal Point: Clone => yes
goal Point: Copy => yes
goal Unit: Debug => yes
goal Unit: PartialEq<Unit> => yes
goal Unit: Eq => yes
goal Unit: Hash => yes
goal Unit: Clone => yes
goal Unit: Copy => yes
goal Point: PartialEq<i32> => no
goal UnsizedTail: Debug => no
goal UnsizedTail: PartialEq<UnsizedTail> => no

case scoped_impl_does_not_suppress_global_defaults = builtin.rs::has_explicit_adt_impl
auto_copy_pub struct Local(i32)
scoped_impl impl@local_clone Clone for Local
scoped_impl impl@local_debug Debug for Local
auto_copy_pub struct Blocked(i32)
scoped_impl impl@local_blocked Clone for Blocked
impl@global_blocked !Clone for Blocked
goal Local: Clone => yes
goal Local: Copy => yes
goal Local: Debug => yes
goal Blocked: Clone => no
goal Blocked: Copy => no

case auto_structural_private_field_gets_none = builtin.rs::step_auto_pub_structural
struct Private(i32)
goal Private: Debug => no
goal Private: PartialEq<Private> => no
goal Private: Eq => no
goal Private: Hash => no
goal Private: Clone => no
goal Private: Copy => no

case auto_structural_linear_excludes_copy_and_clone = builtin.rs::step_auto_pub_structural
auto_structural_pub struct LinearHandle(i32)
goal LinearHandle: Debug => yes
goal LinearHandle: PartialEq<LinearHandle> => yes
goal LinearHandle: Eq => yes
goal LinearHandle: Hash => yes
goal LinearHandle: Clone => no
goal LinearHandle: Copy => no

case auto_structural_conditional_on_fields = builtin.rs::step_auto_pub_structural
auto_copy_pub struct User(i32, OwnedString)
auto_copy_pub struct Metric(i32, f64)
auto_copy_pub struct Wrapper<T>(T)
goal User: Debug => yes
goal User: PartialEq<User> => yes
goal User: Eq => yes
goal User: Hash => yes
goal User: Clone => yes
goal User: Copy => no
goal Metric: Debug => yes
goal Metric: PartialEq<Metric> => yes
goal Metric: Eq => no
goal Metric: Hash => no
goal Metric: Clone => yes
goal Metric: Copy => yes
goal Wrapper<Secret>: Debug => no
goal Wrapper<Secret>: PartialEq<Wrapper<Secret>> => no
goal Wrapper<Secret>: Eq => no
goal Wrapper<Secret>: Hash => no
goal Wrapper<Secret>: Clone => no
goal Wrapper<Secret>: Copy => no

case auto_structural_no_auto_and_explicit_overrides = builtin.rs::step_auto_pub_structural
auto_copy_pub no_auto(Copy) struct NoCopy(i32)
auto_copy_pub no_auto(Clone) struct NoClone(i32)
auto_copy_pub no_auto(PartialEq) struct NoPeq(i32)
auto_copy_pub no_auto(Debug, Hash) struct NoDbgHash(i32)
auto_copy_pub struct CustomDbg(i32)
impl Debug for CustomDbg
auto_copy_pub struct HetEq(i32)
impl PartialEq<i32> for HetEq
goal NoCopy: Copy => no
goal NoCopy: Clone => yes
goal NoCopy: Debug => yes
goal NoClone: Clone => no
goal NoClone: Copy => no
goal NoClone: Debug => yes
goal NoPeq: PartialEq<NoPeq> => no
goal NoPeq: Eq => no
goal NoPeq: Debug => yes
goal NoDbgHash: Debug => no
goal NoDbgHash: Hash => no
goal NoDbgHash: PartialEq<NoDbgHash> => yes
goal NoDbgHash: Eq => yes
goal CustomDbg: Debug => yes
goal HetEq: PartialEq<i32> => yes
goal HetEq: PartialEq<HetEq> => yes
"#;

#[test]
fn auto_copy_pub_solver_cases() -> Parsed<()> {
    let prelude = parse_file(PRELUDE)?;
    let mut report = Report::default();
    run_text("auto_copy_pub", &prelude, CASES, &|_| true, &mut report)?;
    assert_eq!(report.cases, 7, "expected 7 cases");
    assert!(report.failures.is_empty(), "failures: {:#?}", report.failures);
    Ok(())
}

#[test]
fn auto_structural_pub_solver_cases() -> Parsed<()> {
    let prelude = parse_file(PRELUDE)?;
    let mut report = Report::default();
    run_text("auto_structural_pub", &prelude, STRUCTURAL_CASES, &|_| true, &mut report)?;
    assert_eq!(report.cases, 6, "expected 6 cases");
    assert!(report.failures.is_empty(), "failures: {:#?}", report.failures);
    Ok(())
}

#[test]
fn structural_defaults_require_their_lang_items() -> Result<(), crate::Stop> {
    use crate::assembly::Goal;
    use crate::error::{SolveError, Stop};
    use crate::eval::Solver;
    use crate::term::{List, Polarity, Pred, TyKind, TypingMode};
    use crate::testing::{tys::TestTys, world::{World, def_of}};
    use crate::tys::Tys;

    // A unit struct has no field goals to hide a missing prerequisite.
    for (declarations, name) in [
        ("lang(blaze_debug) trait Debug\nauto_structural_pub struct Unit", "Debug"),
        ("lang(sized) trait Sized\nlang(blaze_eq) trait Eq\nauto_structural_pub struct Unit", "Eq"),
    ] {
        let file = match parse_file(declarations) {
            Ok(file) => file,
            Err(e) => panic!("structural declarations: {e}"),
        };
        let decls: alloc::vec::Vec<_> = file.decls.iter().map(|(line, decl)| (*line, decl)).collect();
        let world = match World::build(&decls) {
            Ok(world) => world,
            Err(e) => panic!("structural world: {e}"),
        };
        let alloc = blaze_own::testing::heap().alloc();
        let mut solver = Solver::new_in(alloc);
        let mut tys = TestTys::new();
        let mut reads = blaze_own::Vec::new_in(alloc);
        let env = solver.env(&mut tys, &world, &[], &mut reads)?;
        let unit = tys.mk(TyKind::Adt(def_of("adt", "Unit"), List::EMPTY))?;
        let args = tys.mk_list(&[unit])?;
        let pred = Pred::Trait { trait_: def_of("trait", name), args, polarity: Polarity::Positive };
        let goal = Goal { env, pred, bound: 0 };
        let answer = solver.evaluate(&mut tys, &world, TypingMode::Analysis, goal, &mut reads);
        assert!(matches!(answer, Err(Stop::Error(SolveError::Malformed(_)))), "{name}: {answer:?}");
    }
    Ok(())
}

#[test]
fn builtin_lifetimes_and_dyn_upcasts() -> Parsed<()> {
    let cases = r#"
case unsize_preserves_prefix = builtin.rs::step_struct_unsize
auto_copy_pub struct Borrowed<A, T: ?Sized>(&'a A, T)
goal Borrowed<'a, u8, [u8; 3]>: Unsize<Borrowed<'a, u8, [u8]>> => yes
goal Borrowed<'a, u8, [u8; 3]>: Unsize<Borrowed<'b, u8, [u8]>> => no
goal Borrowed<'a, u8, [u8; 3]>: Unsize<Borrowed<'a, u16, [u8]>> => no

case dyn_marker_lifetime = builtin.rs::assemble_try_as_dyn
goal dyn Debug + 'a: TryAsDynCompatible<'a> => yes
goal dyn Debug + 'a: TryAsDynCompatible<'b> => no
goal dyn Debug + 'static: TryAsDynCompatible<'a> => no
goal dyn Debug + 'a: TryAsDynCompatible => yes

case upcast_requires_target_verdict = builtin.rs::assemble_unsize
dyn_undecided trait Pending
trait Derived: Pending
goal dyn Derived: Unsize<dyn Pending> => dyn_undecided
"#;
    let prelude = parse_file(PRELUDE)?;
    let mut report = Report::default();
    run_text("builtin_lifetimes", &prelude, cases, &|_| true, &mut report)?;
    assert_eq!(report.cases, 3);
    assert!(report.failures.is_empty(), "{:#?}", report.failures);
    Ok(())
}

#[test]
fn auto_summary_rejects_late_lifetimes() -> Parsed<()> {
    // The third type argument is Rc<u8>. Treating slot two as the third type
    // would prove Send for u8 instead, both directly and inside Wrapper.
    let cases = r#"
struct Last<A, B, C>(C)
struct Wrapper<T>(Last<u8, 'static, u8, T>)
case late_direct = structural.rs::step_auto_in
goal Last<u8, 'static, u8, Rc<u8>>: Send => no
case late_nested = auto_summary.rs::walk_field
goal Wrapper<Rc<u8>>: Send => no
"#;
    let prelude = parse_file(PRELUDE)?;
    let mut report = Report::default();
    run_text("late_lifetime", &prelude, cases, &|_| true, &mut report)?;
    assert_eq!(report.failures.len(), 2, "{:#?}", report.failures);
    for failure in report.failures {
        assert!(failure.contains("stop Error(Malformed("), "{failure}");
    }
    Ok(())
}
