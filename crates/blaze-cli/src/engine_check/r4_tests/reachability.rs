//! Demand-driven body checking across cold starts, cache hits and edits.

use super::super::{CheckDemand, CheckLints, stats_line};
use super::{
    CheckScope, Frame, Io, Limits, SimWorld, install_test_shelf, run_check_in, run_check_opts,
    write_file, write_file_in,
};

/// Rule 23 causal test for demand-driven reachable-only body checking:
/// 1. Under `CheckScope::Bin` + `skip_lints = true` (`CheckDemand::ReachableFromEntry`),
///    `dep_lib`'s 11 functions (`used` + `dead_0..dead_9`) AND `app`'s unreachable `app_unused`
///    skip eager `Stage::Bodies` (`eager_dep_bodies_skipped == 11`,
///    `eager_target_bodies_skipped == 1`, `bodies_checked == 1`, `bodies_skipped_unreachable == 12`).
/// 2. Repeat start hits the fast certificate (`entered == 0`).
/// 3. `blaze check` (`CheckScope::Whole`, `CheckDemand::AllWorkspaceBodies`, `skip_lints = false`)
///    never falsely certifies from the `Bin` answer, reuses `main` via identical per-item store
///    keys, skips 0 bodies, and checks all remaining bodies (`app_unused` + 11 `dep_lib`).
/// 4. Reachable target errors (type error + borrow error inside a helper called from `main`)
///    ARE caught eagerly by `CheckScope::Bin` + `skip_lints = true`.
/// 5. Causal proof on unreachable `dep_lib::dead_0`: planting a type error inside unused
///    `dep_lib::dead_0` does NOT enter `dep_lib` bodies during `CheckScope::Bin` start,
///    while `blaze check` (`CheckScope::Whole`) catches it eagerly.
#[test]
fn demand_driven_dep_bodies_skips_dep_stage_bodies_catches_target_errors_and_preserves_blaze_check() {
    let io = Io::simulated(SimWorld::new(77, Limits::USUAL));
    let toolchain = install_test_shelf(&io);

    let dep_clean = "\
pub fn used() -> u32 { 42 }
pub fn dead_0() -> u32 { 0 }
pub fn dead_1() -> u32 { 1 }
pub fn dead_2() -> u32 { 2 }
pub fn dead_3() -> u32 { 3 }
pub fn dead_4() -> u32 { 4 }
pub fn dead_5() -> u32 { 5 }
pub fn dead_6() -> u32 { 6 }
pub fn dead_7() -> u32 { 7 }
pub fn dead_8() -> u32 { 8 }
pub fn dead_9() -> u32 { 9 }
";
    let app_clean = "\
fn app_unused() -> u32 { 7 }
fn main() { let _ = dep_lib::used(); }
";

    write_file(
        &io,
        "Cargo.toml",
        "[workspace]\nmembers = [\"dep_lib\", \"app\"]\nresolver = \"2\"\n",
    );
    write_file(
        &io,
        "Cargo.lock",
        "version = 4\n\n[[package]]\nname = \"dep_lib\"\nversion = \"0.1.0\"\n\n[[package]]\nname = \"app\"\nversion = \"0.1.0\"\ndependencies = [\"dep_lib\"]\n",
    );
    write_file(
        &io,
        "dep_lib/Cargo.toml",
        "[package]\nname = \"dep_lib\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    );
    write_file(&io, "dep_lib/src/lib.rs", dep_clean);
    write_file(
        &io,
        "app/Cargo.toml",
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\ndep_lib = { path = \"../dep_lib\" }\n",
    );
    write_file(&io, "app/src/main.rs", app_clean);

    let bin_scope = CheckScope::Bin { package: "app", root: "app/src/main.rs" };

    // 1. Cold `check_for_start` (`CheckScope::Bin` + `skip_lints = true`):
    //    0 eager `Stage::Bodies` tasks for `dep_lib` (`eager_dep_bodies_skipped == 11`),
    //    `app_unused` skipped as unreachable (`eager_target_bodies_skipped == 1`),
    //    only `main` entered (`bodies_checked == 1`), and `dep_lib` heads still ran.
    let (bin_errs, bin_cold) = run_check_opts(&io, toolchain, bin_scope, true, None);
    assert_eq!((bin_errs, bin_cold.failures), (0, 0), "cold bin start must be clean");
    assert_eq!(
        bin_cold.eager_dep_bodies_skipped, 11,
        "all 11 dep_lib bodies (used + dead_0..dead_9) must skip eager Stage::Bodies"
    );
    assert_eq!(
        bin_cold.eager_target_bodies_skipped, 1,
        "unreachable app_unused must skip eager Stage::Bodies under ReachableFromEntry"
    );
    assert_eq!(
        bin_cold.bodies_checked, 1,
        "only main may enter eager Stage::Bodies; dep_lib and app_unused must be skipped"
    );
    assert_eq!(
        bin_cold.bodies_skipped_unreachable, 12,
        "bodies_skipped_unreachable must sum dep (11) + unreachable target (1)"
    );
    assert_eq!(
        bin_cold.stages[blaze_engine::Stage::Bodies.index()].entered, 1,
        "only main may enter eager Stage::Bodies"
    );
    assert!(
        bin_cold.stages[blaze_engine::Stage::Heads.index()].entered > 0,
        "Stage::Heads must still run for scoped crates"
    );

    // 2. Repeat `check_for_start` hits the fast certificate (0 tasks entered).
    let (repeat_errs, bin_repeat) = run_check_opts(&io, toolchain, bin_scope, true, None);
    assert_eq!((repeat_errs, bin_repeat.failures), (0, 0));
    assert!(bin_repeat.certified, "repeat bin start must hit certificate");
    assert_eq!(bin_repeat.entered, 0);

    // 3. `blaze check` (`CheckScope::Whole`, `skip_lints = false`) is 100% thorough:
    //    never certifies from `CheckScope::Bin`, skips 0 bodies, reuses `main` by identical
    //    per-item store key, and checks all 12 previously unvisited bodies!
    let (whole_errs, whole_checked) = run_check_opts(&io, toolchain, CheckScope::Whole, false, None);
    assert_eq!((whole_errs, whole_checked.failures), (0, 0));
    assert!(!whole_checked.certified, "blaze check must never certify from a narrower Bin start answer");
    assert_eq!(whole_checked.eager_dep_bodies_skipped, 0, "blaze check must skip 0 dep bodies");
    assert_eq!(whole_checked.bodies_skipped_unreachable, 0, "blaze check must skip 0 unreachable bodies");
    assert!(
        whole_checked.stages[blaze_engine::Stage::Bodies.index()].entered >= 12,
        "blaze check must eagerly check app_unused + all 11 dep_lib bodies (entered={})",
        whole_checked.stages[blaze_engine::Stage::Bodies.index()].entered
    );

    // 4. Reachable target type error (called from `main`) caught eagerly by `CheckScope::Bin`.
    io.with_sim(|sim| sim.advance(core::time::Duration::from_secs(2))).expect("advance simulated clock");
    write_file(
        &io,
        "app/src/main.rs",
        "fn app_helper() -> u32 { true }\nfn main() { let _ = app_helper(); let _ = dep_lib::used(); }\n",
    );
    let (target_ty_errs, target_ty_checked) = run_check_opts(&io, toolchain, bin_scope, true, None);
    assert!(
        target_ty_errs > 0,
        "type error in reachable app_helper must be caught eagerly by check_for_start (errs={target_ty_errs}, status={:?})",
        target_ty_checked.status
    );

    // 5. Reachable target borrow error (called from `main`) caught eagerly by `CheckScope::Bin`.
    io.with_sim(|sim| sim.advance(core::time::Duration::from_secs(2))).expect("advance simulated clock");
    write_file(
        &io,
        "app/src/main.rs",
        "fn app_helper() -> u32 { let mut x = 1u32; let r1 = &mut x; let r2 = &mut x; *r1 = 2; *r2 = 3; x }\nfn main() { let _ = app_helper(); let _ = dep_lib::used(); }\n",
    );
    let (target_bc_errs, target_bc_checked) = run_check_opts(&io, toolchain, bin_scope, true, None);
    assert!(
        target_bc_errs > 0,
        "borrow error in reachable app_helper must be caught eagerly by check_for_start (errs={target_bc_errs}, status={:?})",
        target_bc_checked.status
    );

    // 6. Causal control: restore clean `app`, plant a type error inside UNUSED `dep_lib::dead_0`.
    //    `check_for_start` (`Bin` + `skip_lints`) skips `dep_lib` bodies (`eager_dep_bodies_skipped == 11`,
    //    0 errors in `check_for_start`), while `blaze check` (`Whole`) still catches `dead_0`'s error!
    io.with_sim(|sim| sim.advance(core::time::Duration::from_secs(2))).expect("advance simulated clock");
    write_file(&io, "app/src/main.rs", app_clean);
    write_file(
        &io,
        "dep_lib/src/lib.rs",
        &dep_clean.replace("pub fn dead_0() -> u32 { 0 }", "pub fn dead_0() -> u32 { true }"),
    );
    let (dead_bin_errs, dead_bin_checked) = run_check_opts(&io, toolchain, bin_scope, true, None);
    assert_eq!(
        (dead_bin_errs, dead_bin_checked.failures),
        (0, 0),
        "unused dep_lib::dead_0 must not be eagerly body-checked during CheckScope::Bin start"
    );
    assert_eq!(
        dead_bin_checked.eager_dep_bodies_skipped, 11,
        "all 11 dep_lib bodies must remain skipped on Ready/Phases edit"
    );
    let (dead_whole_errs, _) = run_check_opts(&io, toolchain, CheckScope::Whole, false, None);
    assert!(
        dead_whole_errs > 0,
        "blaze check (CheckScope::Whole) must still eagerly catch dep_lib::dead_0's type error"
    );
}

/// Rule 23 causal test for Track U36 (Demand-Driven Reachable-Only Body Checking):
/// A package `app` with `src/main.rs` calling `app::used()` in `src/lib.rs`, alongside 200
/// uncalled functions `unused_0..unused_199`:
/// 1. Under `CheckDemand::ReachableFromEntry` (`CheckScope::Bin` + `skip_lints = true`):
///    - `bodies_checked <= 5` (exact: 2 — `main` and `used`)
///    - `bodies_skipped_unreachable >= 195` (exact: 200 — `unused_0..unused_199`)
///    - `stats_line` reports both `bodies_checked=` and `bodies_skipped_unreachable=`.
/// 2. Immediately running `blaze check` (`CheckDemand::AllWorkspaceBodies`) after `blaze build`:
///    - Proves 100% identical per-item store keys (Rule 21): `main` and `used` hit cache with
///      0 re-entries, so ONLY the 200 unvisited functions enter (`bodies_checked == 200`, NOT 202),
///      and `bodies_skipped_unreachable == 0`.
/// 3. Cold `CheckDemand::AllWorkspaceBodies` in a fresh checkout checks all 202 bodies!
#[test]
fn demand_driven_reachable_build_skips_200_unused_functions_and_shares_store_keys() {
    use core::fmt::Write as _;

    let io = Io::simulated(SimWorld::new(136, Limits::USUAL));
    let toolchain = install_test_shelf(&io);

    let mut lib_src = std::string::String::from("pub fn used() -> u32 { 42 }\n");
    for i in 0..200u32 {
        let _ = writeln!(lib_src, "pub fn unused_{i}() -> u32 {{ {i} + 1 }}");
    }
    let main_src = "fn main() { let _ = app::used(); }\n";
    // Disable unit-test targets explicitly so `CheckScope::Whole` has a 1:1 view per function
    // (exact 202 total bodies: `main` + `app::used` + `unused_0..unused_199`).
    let manifest = "\
[package]
name = \"app\"
version = \"0.1.0\"
edition = \"2024\"

[lib]
test = false

[[bin]]
name = \"app\"
path = \"src/main.rs\"
test = false
";
    let lock = "version = 4\n\n[[package]]\nname = \"app\"\nversion = \"0.1.0\"\n";

    // Checkout A: ReachableFromEntry (`blaze build`/`run`), then AllWorkspaceBodies (`blaze check`).
    write_file_in(&io, "wt_build", "Cargo.toml", manifest);
    write_file_in(&io, "wt_build", "Cargo.lock", lock);
    write_file_in(&io, "wt_build", "src/lib.rs", &lib_src);
    write_file_in(&io, "wt_build", "src/main.rs", main_src);

    let bin_scope = CheckScope::Bin { package: "app", root: "src/main.rs" };
    assert!(CheckDemand::from_scope(bin_scope, CheckLints::Skip).is_reachable_only());
    assert_eq!(CheckDemand::from_scope(CheckScope::Whole, CheckLints::Run), CheckDemand::AllWorkspaceBodies);

    let (bin_errs, bin_checked) = run_check_in(&io, "wt_build", toolchain, bin_scope, true, None);
    assert_eq!((bin_errs, bin_checked.failures), (0, 0), "reachable-only bin check must be clean");
    assert!(
        bin_checked.bodies_checked <= 5,
        "ReachableFromEntry must check <= 5 bodies (got bodies_checked={})",
        bin_checked.bodies_checked
    );
    assert_eq!(bin_checked.bodies_checked, 2, "only main and app::used should be checked");
    assert!(
        bin_checked.bodies_skipped_unreachable >= 195,
        "ReachableFromEntry must skip >= 195 unreachable bodies (got {})",
        bin_checked.bodies_skipped_unreachable
    );
    assert_eq!(
        bin_checked.bodies_skipped_unreachable, 200,
        "all 200 unused_0..unused_199 functions must be skipped"
    );
    let stats_frame = Frame::new(bstd::mem::Tag::Query).expect("stats frame");
    let stats_text = stats_line(&bin_checked, 1_500_000, &stats_frame);
    assert!(
        stats_text.as_str().contains("bodies_checked=2, bodies_skipped_unreachable=200"),
        "stats_line must emit bodies_checked and bodies_skipped_unreachable: {}",
        stats_text.as_str()
    );

    // Immediately run `blaze check` (`AllWorkspaceBodies`) on the same checkout:
    // `main` and `app::used` MUST hit cache via identical per-item store keys, so ONLY the
    // 200 remaining unvisited functions enter `Stage::Bodies`!
    let (whole_after_errs, whole_after) = run_check_in(&io, "wt_build", toolchain, CheckScope::Whole, false, None);
    assert_eq!((whole_after_errs, whole_after.failures), (0, 0), "blaze check after build must be clean");
    assert_eq!(whole_after.bodies_skipped_unreachable, 0, "AllWorkspaceBodies must skip 0 bodies");
    assert_eq!(
        whole_after.bodies_checked, 200,
        "main + app::used must reuse identical per-item store keys from ReachableFromEntry (0 re-entries; only 200 unvisited bodies checked, got {})",
        whole_after.bodies_checked
    );

    // Cold AllWorkspaceBodies on a fresh store must check all 202 bodies!
    let io_cold = Io::simulated(SimWorld::new(137, Limits::USUAL));
    let tc_cold = install_test_shelf(&io_cold);
    write_file_in(&io_cold, "wt_cold", "Cargo.toml", manifest);
    write_file_in(&io_cold, "wt_cold", "Cargo.lock", lock);
    write_file_in(&io_cold, "wt_cold", "src/lib.rs", &lib_src);
    write_file_in(&io_cold, "wt_cold", "src/main.rs", main_src);

    let (cold_errs, cold_whole) = run_check_in(&io_cold, "wt_cold", tc_cold, CheckScope::Whole, false, None);
    assert_eq!((cold_errs, cold_whole.failures), (0, 0));
    assert_eq!(cold_whole.bodies_skipped_unreachable, 0);
    assert_eq!(
        cold_whole.bodies_checked, 202,
        "cold AllWorkspaceBodies must check all 202 bodies (main + used + 200 unused)"
    );
}

/// Rule 23 causal soundness test for `CheckDemand::ReachableFromEntry`:
/// Verifies that soundness roots (`#[no_mangle]`, `#[used]`, `#[unsafe(no_mangle)]`),
/// implicit `Drop` glue (`impl Drop for Guard` -> `cleanup()`), and renamed imports
/// (`use crate::real_helper as aliased`) are ALWAYS checked during `blaze build`, while
/// genuinely unreachable functions remain skipped.
#[test]
fn demand_driven_reachable_checks_soundness_roots_drop_glue_and_use_aliases() {
    let io = Io::simulated(SimWorld::new(138, Limits::USUAL));
    let toolchain = install_test_shelf(&io);

    let manifest = "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
    let lock = "version = 4\n\n[[package]]\nname = \"app\"\nversion = \"0.1.0\"\n";
    let lib_src = "\
pub struct Guard;
impl Drop for Guard {
    fn drop(&mut self) {
        cleanup();
    }
}
fn cleanup() -> u32 { 1 }
pub fn real_helper() -> u32 { 2 }
#[unsafe(no_mangle)]
pub extern \"C\" fn exported_symbol() -> u32 { 3 }
#[used]
static KEPT_STATIC: u32 = 4;
pub fn dead_0() -> u32 { 0 }
pub fn dead_1() -> u32 { 1 }
";
    let main_src = "\
use app::real_helper as aliased_helper;
fn main() {
    let _g = app::Guard;
    let _ = aliased_helper();
}
";
    write_file(&io, "Cargo.toml", manifest);
    write_file(&io, "Cargo.lock", lock);
    write_file(&io, "src/lib.rs", lib_src);
    write_file(&io, "src/main.rs", main_src);

    let bin_scope = CheckScope::Bin { package: "app", root: "src/main.rs" };
    let (errs, checked) = run_check_opts(&io, toolchain, bin_scope, true, None);
    assert_eq!((errs, checked.failures), (0, 0));
    // Reachable: main, Drop::drop, cleanup, real_helper, exported_symbol, KEPT_STATIC = 6.
    // Skipped: dead_0, dead_1 = 2.
    assert_eq!(checked.bodies_checked, 6, "main + Drop::drop + cleanup + aliased real_helper + #[no_mangle] + #[used] must all be checked");
    assert_eq!(checked.bodies_skipped_unreachable, 2, "dead_0 and dead_1 must remain skipped");

    // Plant a type error in `cleanup()` (only reachable via implicit Drop glue — `"drop"` never
    // appears in `main`!): `CheckScope::Bin` MUST catch it eagerly!
    io.with_sim(|sim| sim.advance(core::time::Duration::from_secs(2))).expect("advance simulated clock");
    write_file(&io, "src/lib.rs", &lib_src.replace("fn cleanup() -> u32 { 1 }", "fn cleanup() -> u32 { true }"));
    let (drop_errs, _) = run_check_opts(&io, toolchain, bin_scope, true, None);
    assert!(drop_errs > 0, "type error in helper reached via implicit Drop glue must be caught eagerly");

    // Plant a type error in `#[unsafe(no_mangle)] exported_symbol`: MUST be caught eagerly!
    io.with_sim(|sim| sim.advance(core::time::Duration::from_secs(2))).expect("advance simulated clock");
    write_file(
        &io,
        "src/lib.rs",
        &lib_src.replace("pub extern \"C\" fn exported_symbol() -> u32 { 3 }", "pub extern \"C\" fn exported_symbol() -> u32 { true }"),
    );
    let (export_errs, _) = run_check_opts(&io, toolchain, bin_scope, true, None);
    assert!(export_errs > 0, "type error in #[unsafe(no_mangle)] root must be caught eagerly");

    // Plant a type error in `#[used] static KEPT_STATIC`: MUST be caught eagerly!
    io.with_sim(|sim| sim.advance(core::time::Duration::from_secs(2))).expect("advance simulated clock");
    write_file(&io, "src/lib.rs", &lib_src.replace("static KEPT_STATIC: u32 = 4;", "static KEPT_STATIC: u32 = true;"));
    let (used_errs, _) = run_check_opts(&io, toolchain, bin_scope, true, None);
    assert!(used_errs > 0, "type error in #[used] static root must be caught eagerly");
}

#[test]
fn reached_type_keeps_foreign_callbacks_without_local_calls() {
    // Only the target's outline is available. No caller names any of these methods.
    let text = "
        use dep::ImportedTrait;
        struct LocalStruct;
        trait ShadowedTrait {}
        impl foreign_crate::ForeignTrait for LocalStruct { fn called_only_by_dep(&self) {} }
        impl dep::ShadowedTrait for LocalStruct { fn shadowed_callback(&self) {} }
        impl ImportedTrait for LocalStruct { fn imported_callback(&self) {} }
        impl PreludeTrait for LocalStruct { fn prelude_callback(&self) {} }
        struct Cold;
        impl foreign_crate::ForeignTrait for Cold { fn cold_callback(&self) {} }
        fn main() { dep::consume(LocalStruct); }
    ";
    assert_outline_demand(
        text,
        &["main"],
        &["called_only_by_dep", "shadowed_callback", "imported_callback", "prelude_callback"],
        &["cold_callback"],
    );
}

#[test]
fn reachability_follows_union_calls_and_grouped_self_aliases() {
    // Only the alias reaches Bar, and only Bar's foreign impl reaches callback.
    let text = "
        mod foo { pub struct Bar; }
        use foo::Bar::{self as Baz};
        impl dep::Callback for foo::Bar { fn callback(&self) {} }
        fn union(x: u32) -> u32 { x }
        fn unused() {}
        fn main() { let _: Option<Baz> = None; union(1); }
    ";
    assert_outline_demand(text, &["main"], &["union", "callback"], &["unused"]);
}

#[test]
fn impl_demand_follows_header_aliases_and_associated_types() {
    let text = "
        mod m { pub struct Live; }
        use m::{Live as Renamed};
        type Alias = Renamed;
        struct Product;
        impl dep::Producer for &Alias {
            type Output = Product;
            fn produce(&self) {}
        }
        impl dep::Consumer for Product { fn consume(&self) {} }
        trait Unused { fn unused(&self); }
        impl Unused for Product { fn unused(&self) {} }
        fn main() { dep::take(&m::Live); }
    ";
    assert_outline_demand(text, &["main"], &["produce", "consume"], &["unused"]);
}

#[test]
fn blanket_impls_and_macro_roots_do_not_wait_for_a_concrete_type() {
    // The outline pass runs before coherence checking. A bound is not Self.
    let text = "
        trait Bound {}
        impl<T: Bound> dep::Callback for T { fn blanket(&self) {} }
        trait Base { fn local_blanket(&self); }
        trait Child: Base { fn foreign_self(&self); }
        impl<T> Base for T { fn local_blanket(&self) {} }
        impl Child for dep::Other { fn foreign_self(&self) {} }
        #[blaze::register] fn registered() {}
        fn main() { let _: Option<&dyn Child> = None; }
    ";
    assert_outline_demand(
        text,
        &["main", "blanket", "registered"],
        &["local_blanket", "foreign_self"],
        &[],
    );
}

#[test]
fn custom_derive_and_required_signatures_keep_their_dependencies() {
    let text = "
        const LENGTH: usize = 3;
        const WIDTH: usize = 4;
        #[derive(dep::Register)] struct Registered([u8; LENGTH]);
        trait Service { fn send(&self, bytes: [u8; WIDTH]); }
        fn main() { let _: Option<&dyn Service> = None; }
    ";
    assert_outline_demand(text, &["main", "Registered"], &["LENGTH", "WIDTH"], &[]);
}

fn assert_outline_demand(text: &str, roots: &[&str], transitive: &[&str], cold: &[&str]) {
    use super::super::{Name, ReachableSourceFile, compute_reachable_body_names};
    use blaze_hash::HashSet;
    use blaze_surface::{Edition, FileItemsView, ItemIndex};

    let frame = Frame::new(bstd::mem::Tag::Query).expect("frame");
    let alloc = blaze_own::testing::heap().alloc();
    let outline = blaze_zir::file_items::outline(text, Edition::E2024, alloc);
    let bytes = outline.to_file_items(text, blaze_ids::ContentId::of("foreign callbacks", text.as_bytes()), alloc)
        .expect("serialize outline");
    let view = FileItemsView::read(&bytes).expect("open outline");
    let path = "src/main.rs";
    let name = Name::file(path.as_bytes());
    let items = view.items();
    let mut parts = blaze_run::guarded::GuardedVec::with_capacity_in(items.len(), frame.arena().alloc());
    let mut bodies = blaze_run::guarded::GuardedVec::with_capacity_in(items.len(), frame.arena().alloc());
    for (index, entry) in items.enumerate() {
        if crate::work::checked_body_view(view, &entry.item).is_some()
            || crate::work::expansion_entry_view(view, &entry.item, text)
        {
            let chain = crate::signature::stored_chain(view, ItemIndex(u32::try_from(index).expect("index")));
            let part = crate::work::body_name_from_chain(name, chain);
            parts.push(part);
            bodies.push((entry.name, part));
        }
    }
    parts.sort_unstable();
    let file = ReachableSourceFile { name, path, view, text, body_parts: parts.as_slice() };
    let plan = compute_reachable_body_names(&[file], path, &["main"], &frame).expect("demand plan");
    assert_eq!(plan.mapped_bases.len(), roots.len() + transitive.len() + cold.len());
    let root_names = HashSet::from_iter_in(roots.iter().copied(), &frame);
    let transitive_names = HashSet::from_iter_in(transitive.iter().copied(), &frame);
    let cold_names = HashSet::from_iter_in(cold.iter().copied(), &frame);
    for &(item, part) in &bodies {
        let root = root_names.contains(&item);
        assert_eq!(plan.root_bases.binary_search(&part).is_ok(), root, "{item}");
        let reachable = root || transitive_names.contains(&item);
        assert_ne!(reachable, cold_names.contains(&item), "unclassified or conflicting fixture item {item}");
        assert_eq!(plan.reachable_bases.binary_search(&part).is_ok(), reachable, "{item}");
    }
}

#[test]
fn reachable_calls_keep_primitive_named_inherent_methods_and_imports() {
    let io = Io::simulated(SimWorld::new(140, Limits::USUAL));
    let toolchain = install_test_shelf(&io);
    write_file(&io, "Cargo.toml", "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2024\"\n");
    write_file(&io, "Cargo.lock", "version = 4\n\n[[package]]\nname = \"app\"\nversion = \"0.1.0\"\n");
    // No primitive type annotations can accidentally introduce the called names.
    write_file(&io, "src/main.rs", "
struct Reader;
impl Reader {
    fn u32(&self) { self.bool(); }
    fn bool(&self) {}
    fn f64(&self) {}
}
fn u64() {}
use crate::u64 as usize;
fn main() {
    Reader.u32();
    usize();
}
");
    let scope = CheckScope::Bin { package: "app", root: "src/main.rs" };
    let (errs, checked) = run_check_opts(&io, toolchain, scope, true, None);
    assert_eq!((errs, checked.failures), (0, 0));
    assert_eq!(checked.bodies_checked, 4, "main, Reader::u32, Reader::bool and aliased u64");
    assert_eq!(checked.bodies_skipped_unreachable, 1, "only Reader::f64 is unreachable");
}

/// Rule 23 causal test for multi-file target edits under `CheckDemand::ReachableFromEntry`:
/// Editing `src/main.rs` to call a previously-unreachable function in unedited `src/lib.rs`
/// MUST discover and check that newly reachable function (catching its type error) while still
/// skipping the remaining unreachable functions.
#[test]
fn demand_driven_multifile_edit_discovers_newly_reachable_lib_fn() {
    use core::fmt::Write as _;

    let io = Io::simulated(SimWorld::new(139, Limits::USUAL));
    let toolchain = install_test_shelf(&io);

    let mut lib_src = std::string::String::from(
        "pub fn used() -> u32 { 1 }\npub fn later_used() -> u32 { true }\n",
    );
    for i in 0..20u32 {
        let _ = writeln!(lib_src, "pub fn unused_{i}() -> u32 {{ {i} }}");
    }
    write_file(&io, "Cargo.toml", "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2024\"\n");
    write_file(&io, "Cargo.lock", "version = 4\n\n[[package]]\nname = \"app\"\nversion = \"0.1.0\"\n");
    write_file(&io, "src/lib.rs", &lib_src);
    write_file(&io, "src/main.rs", "fn main() { let _ = app::used(); }\n");

    let bin_scope = CheckScope::Bin { package: "app", root: "src/main.rs" };
    let (cold_errs, cold) = run_check_opts(&io, toolchain, bin_scope, true, None);
    assert_eq!((cold_errs, cold.failures), (0, 0), "uncalled later_used with type error must be skipped initially");
    assert_eq!(cold.bodies_checked, 2);
    assert_eq!(cold.bodies_skipped_unreachable, 21);

    // Edit `src/main.rs` to call `app::later_used()` (leaving `src/lib.rs` untouched):
    // must discover and check `later_used` and report its type error!
    io.with_sim(|sim| sim.advance(core::time::Duration::from_secs(2))).expect("advance simulated clock");
    write_file(&io, "src/main.rs", "fn main() { let _ = app::used(); let _ = app::later_used(); }\n");
    let (edit_errs, edited) = run_check_opts(&io, toolchain, bin_scope, true, None);
    assert!(edit_errs > 0, "newly reachable app::later_used type error must be caught on edit");
    assert_eq!(edited.bodies_skipped_unreachable, 20, "remaining 20 unused functions must stay skipped");
}

const BIN: CheckScope<'static> = CheckScope::Bin { package: "app", root: "src/main.rs" };

#[test]
fn scope_demand_matrix_is_exhaustive() {
    let test = CheckScope::Test { packages: &["app"], bin: Some("app"), bin_roots: &["src/main.rs"] };
    let export = CheckScope::Export { package: "app", root: "src/main.rs" };
    let entry = CheckDemand::ReachableFromEntry {
        entry_crate: "app",
        entry_root: "src/main.rs",
        entry_items: &["main"],
    };
    for scope in [CheckScope::Whole, test, BIN, export] {
        for lints in [CheckLints::Run, CheckLints::Skip] {
            let expected = match (scope, lints) {
                (CheckScope::Whole | CheckScope::Test { .. }, CheckLints::Run | CheckLints::Skip)
                | (CheckScope::Bin { .. } | CheckScope::Export { .. }, CheckLints::Run) => CheckDemand::AllWorkspaceBodies,
                (CheckScope::Bin { .. } | CheckScope::Export { .. }, CheckLints::Skip) => entry,
            };
            assert_eq!(CheckDemand::from_scope(scope, lints), expected, "{scope:?} with {lints:?}");
        }
    }
}

fn single_bin(source: &str) -> (Io, blaze_toolchain::ToolchainId) {
    let io = Io::simulated(SimWorld::new(141, Limits::USUAL));
    let toolchain = install_test_shelf(&io);
    write_file(
        &io,
        "Cargo.toml",
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[[bin]]\nname = \"app\"\npath = \"src/main.rs\"\ntest = false\n",
    );
    write_file(&io, "Cargo.lock", "version = 4\n\n[[package]]\nname = \"app\"\nversion = \"0.1.0\"\n");
    write_file(&io, "src/main.rs", source);
    (io, toolchain)
}

const CHAIN: &str = "\
fn main() { helper(); }
fn helper() { leaf(); }
fn leaf() {}
fn unused() { other(); }
fn other() {}
";

// Observe the production planner and scheduler on the simulated check's coordinator thread.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Observe {
    Plan,
    Schedule,
}

std::thread_local! {
    static OBSERVE: core::cell::Cell<Option<Observe>> = const { core::cell::Cell::new(None) };
}

fn check_chain(observe: Observe) {
    let (io, toolchain) = single_bin(CHAIN);
    OBSERVE.set(Some(observe));
    let (errors, checked) = run_check_opts(&io, toolchain, BIN, true, None);
    assert!(OBSERVE.take().is_none(), "check did not visit the requested planning step");
    assert_eq!((errors, checked.failures), (0, 0));
    assert_eq!((checked.bodies_checked, checked.bodies_skipped_unreachable), (3, 2));
}

fn chain_names(planned: &[blaze_engine::Planned]) -> [(blaze_drive::Name, blaze_drive::Name); 5] {
    let file = planned.iter().find(|p| p.name.kind == blaze_drive::Kind::BodyCheck).expect("chain body").file;
    let signatures = crate::signature::SignatureFile::new(b"src/main.rs");
    let frame = Frame::new(bstd::mem::Tag::Query).expect("outline frame");
    let erased = blaze_own::Erased::new(&frame);
    let outline = blaze_zir::file_items::outline(CHAIN, blaze_surface::Edition::E2024, erased.handle());
    ["main", "helper", "leaf", "unused", "other"].map(|name| {
        let item = outline.items().iter().find(|item| {
            item.kind() == blaze_surface::ItemKind::Function
                && item.name.is_some_and(|range| item.text(CHAIN, range) == name)
                && crate::work::checked_body(&outline, item).is_some()
        }).expect("named function with a body task");
        (
            crate::work::body_name(file, &outline, item, CHAIN),
            signatures.entry(&outline, item, CHAIN),
        )
    })
}

pub(in crate::engine_check) fn observe_schedule(
    schedule: &super::super::schedule::Schedule,
    planned: &[blaze_engine::Planned],
) {
    if OBSERVE.get() != Some(Observe::Schedule) || !planned.iter().any(|p| p.name.kind == blaze_drive::Kind::BodyCheck) {
        return;
    }
    OBSERVE.set(None);
    for (at, (body, signature)) in chain_names(planned).into_iter().enumerate() {
        assert_eq!(schedule.reachable(body), at < 3, "body {at}");
        assert_eq!(schedule.reachable(signature), at < 3, "signature {at}");
    }
    for kind in [blaze_drive::Kind::CrateScope, blaze_drive::Kind::ImplBucket] {
        assert!(planned.iter().any(|p| p.name.kind == kind && schedule.reachable(p.name)), "missing {kind:?}");
    }
}

#[test]
fn reachable_marks_transitive_body_tasks_and_prerequisites() {
    check_chain(Observe::Schedule);
}

pub(in crate::engine_check) fn observe_plan(
    plan: &super::super::demand::DemandPlan<'_>,
    planned: &[blaze_engine::Planned],
) {
    use super::super::demand::{BodySlotState, DeferredReason};

    if OBSERVE.get() != Some(Observe::Plan) || !planned.iter().any(|p| p.name.kind == blaze_drive::Kind::BodyCheck) {
        return;
    }
    OBSERVE.set(None);
    let chain = chain_names(planned);
    assert_eq!(plan.roots.as_slice(), &[chain[0].0]);
    assert_eq!(plan.reachable.len(), 3);
    let slots = plan.catalog.slots.as_slice();
    assert_eq!(slots.len(), chain.len());
    assert!(plan.reachable.windows(2).all(|pair| pair[0] < pair[1]));
    assert!(slots.windows(2).all(|pair| pair[0].name < pair[1].name));
    let mut originals = blaze_hash::HashMap::with_capacity_in(chain.len(), *plan.catalog.slots.allocator());
    for task in planned.iter().filter(|p| p.name.kind == blaze_drive::Kind::BodyCheck) {
        assert!(originals.insert(task.name, task).is_none(), "duplicate planned body");
    }
    assert_eq!(originals.len(), chain.len());
    for (at, (body, _)) in chain.into_iter().enumerate() {
        let original = originals.get(&body).expect("planned body");
        let slot = &slots[slots.binary_search_by_key(&body, |slot| slot.name).expect("catalog body")];
        assert_eq!((slot.file, slot.source), (original.file, original.source));
        assert_eq!(plan.reachable.binary_search(&body).is_ok(), at < 3);
        let expected = if at == 0 {
            BodySlotState::EagerRoot
        } else if at < 3 {
            BodySlotState::PredictedReachable
        } else {
            BodySlotState::Deferred(DeferredReason::ColdTarget)
        };
        assert_eq!(slot.state, expected);
    }
}

#[test]
fn reachable_deferred_set_is_disjoint_and_complete() {
    check_chain(Observe::Plan);
}

const DEAD_ERROR: &str = "fn broken() -> u32 { true }\nfn main() {}\n";

#[test]
fn reachable_skips_dead_type_error_all_reports_it() {
    let (io, toolchain) = single_bin(DEAD_ERROR);
    let (errors, start) = run_check_opts(&io, toolchain, BIN, true, None);
    assert_eq!((errors, start.failures, start.bodies_skipped_unreachable), (0, 0, 1));
    let (errors, all) = run_check_opts(&io, toolchain, CheckScope::Whole, false, None);
    assert!(errors > 0, "whole check must diagnose broken's return type");
    assert_eq!(all.bodies_skipped_unreachable, 0);
}

#[test]
fn reachable_reports_newly_live_error_after_edit() {
    let (io, toolchain) = single_bin(DEAD_ERROR);
    let (errors, start) = run_check_opts(&io, toolchain, BIN, true, None);
    assert_eq!((errors, start.failures, start.bodies_skipped_unreachable), (0, 0, 1));
    io.with_sim(|sim| sim.advance(core::time::Duration::from_secs(2))).expect("advance simulated clock");
    write_file(&io, "src/main.rs", &DEAD_ERROR.replace("main() {}", "main() { let _ = broken(); }"));
    let (errors, edited) = run_check_opts(&io, toolchain, BIN, true, None);
    assert!(!edited.certified);
    assert!(errors > 0, "adding only the call must expose broken's return type");
    assert_eq!(edited.bodies_skipped_unreachable, 0);
}

#[test]
fn all_never_reuses_incomplete_reachable_certificate() {
    let (io, toolchain) = single_bin(CHAIN);
    let (errors, start) = run_check_opts(&io, toolchain, BIN, true, None);
    assert_eq!((errors, start.failures, start.bodies_skipped_unreachable), (0, 0, 2));
    let (errors, repeat) = run_check_opts(&io, toolchain, BIN, true, None);
    assert_eq!((errors, repeat.failures, repeat.certified), (0, 0, true));
    // Keep the exact same target and source. Running lints switches demand to all bodies.
    let (errors, all) = run_check_opts(&io, toolchain, BIN, false, None);
    assert_eq!((errors, all.failures), (0, 0));
    assert!(!all.certified);
    assert_eq!((all.bodies_checked, all.bodies_skipped_unreachable), (2, 0));
}

#[test]
fn all_checks_deferred_bodies_in_unchanged_files_when_entry_is_edited() {
    let (io, toolchain) = single_bin("fn main() { let _ = app::used(); }\n");
    let library = "pub fn used() -> u32 { 1 }\npub fn broken() -> u32 { true }\n";
    write_file(&io, "src/lib.rs", library);
    let (errors, start) = run_check_opts(&io, toolchain, BIN, true, None);
    assert_eq!((errors, start.failures), (0, 0));
    assert_eq!((start.bodies_checked, start.bodies_skipped_unreachable), (2, 1));

    // The entry edit leaves the call graph intact. Only widening the demand can expose broken.
    io.with_sim(|sim| sim.advance(core::time::Duration::from_secs(2))).expect("advance simulated clock");
    write_file(&io, "src/main.rs", "fn main() { let _ = app::used() + 1; }\n");
    let (errors, all) = run_check_opts(&io, toolchain, BIN, false, None);
    assert!(!all.certified);
    assert_eq!(all.bodies_skipped_unreachable, 0);
    assert!(errors > 0, "the prior reachable answer omitted broken in the unedited library");

    io.with_sim(|sim| sim.advance(core::time::Duration::from_secs(2))).expect("advance simulated clock");
    write_file(&io, "src/lib.rs", &library.replace("true", "2"));
    let (errors, repaired) = run_check_opts(&io, toolchain, BIN, false, None);
    assert_eq!((errors, repaired.failures), (0, 0), "repairing only broken must clear the error");
}
