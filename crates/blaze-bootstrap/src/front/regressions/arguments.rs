//! Check temporary cleanup and reborrow activation before LIR erases the loan markers.

use blaze_build::{Adts, BuildError, Subst};
use blaze_hash::{FixedState, Map, MapOpts};
use blaze_own::{Alloc, DropWith, LinearGuard};
use blaze_typeck::{Expr, FnSig, PortableTys};
use blaze_typeck::typed_body::{BlockKind, BorrowKind, StmtKind};

use super::super::{BodyBuildAdts, arguments};
use super::{check, item, with_world};
use crate::consteval::CheckedBodyEntry;
use crate::error::BootstrapError;
use crate::{must_ok, must_some};

#[test]
fn rust_call_rejects_permutation_before_tuple_expansion() {
    with_world(r#"#![no_core]
        extern "rust-call" fn apply(tag: u8, pair: (u8, u8)) {}
        fn ordered() { apply(tag: 1, pair: (2, 3)) }
        fn swapped() { apply(pair: (2, 3), tag: 1) }
    "#, true, |world| {
        must_ok(check(world, "ordered"), "identity binding preserves the final tuple");
        let Err(BootstrapError::Typeck(message)) = check(world, "swapped") else {
            panic!("expected a rust-call permutation diagnostic")
        };
        assert!(message.as_str().contains("cannot reorder named arguments for the rust-call ABI"), "{message}");
    });
}

#[test]
fn const_eval_select_rejects_swapping_its_functions() {
    with_world("#![no_core]
        #[rustc_intrinsic] fn const_eval_select<C, R>(args: (), compile: C, runtime: R) -> u8;
        const fn early() -> u8 { 1 }
        fn late() -> u8 { 2 }
        fn ordered() -> u8 { const_eval_select(args: (), compile: early, runtime: late) }
        fn swapped() -> u8 { const_eval_select(args: (), runtime: late, compile: early) }
    ", true, |world| {
        must_ok(check(world, "ordered"), "runtime function remains third");
        let Err(BootstrapError::Typeck(message)) = check(world, "swapped") else {
            panic!("expected a const_eval_select permutation diagnostic")
        };
        assert!(message.as_str().contains("cannot reorder named arguments for const_eval_select"), "{message}");
    });
}

#[test]
fn reordered_call_reports_do_at_the_suspension() {
    with_probe(r#"#![no_core]
        #[lang = "blaze_request"] trait Request { type Answer; }
        impl Request for u8 { type Answer = u8; }
        fn sink(first: u8, second: u8) {}
        fn probe(req: u8) / {suspend} { sink(second: req.do, first: 1) }
    "#, |entry, sig, subst, adts, alloc| {
        assert!(entry.arguments.is_some());
        let Err(BuildError::Unsupported { expr, what }) = arguments::build(entry, sig, subst, adts, alloc)
        else { panic!("expected a source-specific .do diagnostic") };
        assert_eq!(what, "a .do suspension outside the machine ABI");
        assert!(matches!(entry.body_view().exprs.get(expr.ix()), Some(Expr::Do(_))));
    });
}

#[test]
fn reordered_calls_keep_the_generic_suffix_in_the_projected_body() {
    with_world("#![no_core]
        fn sink(first: u8, second: u8) {}
        fn ordered<T>() {
            sink(first: 1, second: 2); sink(first: 3, second: 4);
            sink(first: 5, second: 6); sink(first: 7, second: 8);
        }
        fn swapped<T>() {
            sink(second: 2, first: 1); sink(first: 3, second: 4);
            sink(first: 5, second: 6); sink(first: 7, second: 8);
        }
    ", true, |world| {
        for (name, expected) in [("ordered", 1), ("swapped", 0)] {
            must_ok(check(world, name), "check generic body");
            let key = item(world, name);
            let entry = must_some(world.checked_bodies.get(&key), "generic body");
            let sig = must_some(world.fn_sig_view(key), "generic signature");
            let body = entry.body_view();
            let exec = must_some(blaze_typeck::CheckedExecBody::from_published(&body, &entry.checked), "exec body");
            let opts = blaze_build::OutlineOpts::for_generic(sig.own_count);
            let plan = must_ok(blaze_build::plan_mono_outlines(&exec, &sig, &opts, world.alloc), "outline plan");
            assert_eq!(plan.stats.outlined_regions, expected, "{name}");
        }
    });
}

fn with_probe(
    source: &'static str,
    inspect: impl FnOnce(&CheckedBodyEntry<'_>, &FnSig<'_>, &mut Subst<'_, '_>, &dyn Adts, Alloc<'_>),
) {
    with_world(source, true, |world| {
        must_ok(check(world, "probe"), "check named call");
        let alloc = world.alloc;
        let key = item(world, "probe");
        let entry = must_some(world.checked_bodies.get(&key), "checked probe");
        let sig = must_some(world.fn_sig_view(key), "probe signature");
        let zir = entry.zir.view();
        let pre_eval = Map::new(MapOpts { hasher: FixedState, alloc, capacity: None });
        let adts = BodyBuildAdts::new(world, key, Some(&zir), &pre_eval, world.bump);
        let mut ground = PortableTys::new_in(alloc);
        let mut subst = Subst { args: &[], ground: &mut ground, scratch: alloc };
        inspect(entry, &sig, &mut subst, &adts, alloc);
    });
}

fn inspect_probe(source: &'static str, inspect: impl FnOnce(&mut dyn Iterator<Item = StmtKind>)) {
    with_probe(source, |entry, sig, subst, adts, alloc| {
        let lowered = must_ok(arguments::lower_checked_to_air(entry, sig, subst, adts, alloc), "lower named call");
        let air = LinearGuard::new(lowered, |air| air.drop_with(alloc));
        let body = must_ok(air.body.verify(), "verify probe").view();
        // Both fixtures are straight-line. Ignore destructor edges for unwinding calls.
        let mut normal = body.blocks.iter()
            .filter(|block| block.kind == BlockKind::Normal)
            .flat_map(|block| must_some(body.statements.get(block.stmts.range()), "block statements"))
            .map(|stmt| stmt.kind);
        inspect(&mut normal);
    });
}

#[test]
fn named_call_drops_guard_after_consuming_its_view() {
    inspect_probe(r#"#![no_core]
        #[lang = "drop"] trait Drop { fn drop(&mut self); }
        struct Guard(u8);
        impl Drop for Guard { fn drop(&mut self) { self.0 = 0; } }
        impl Guard { fn view(&self) -> &u8 { &self.0 } }
        fn make_guard(value: u8) -> Guard { Guard(value) }
        fn consume(count: u8, view: &u8) -> u8 { *view }
        fn probe(value: u8) -> u8 { consume(view: make_guard(value).view(), count: 1) }
    "#, |normal| {
        // Dropping before consume would zero the byte read through the borrowed view.
        let mut events = normal.filter(|kind| matches!(kind,
            StmtKind::CallPoly { .. } | StmtKind::DropPlace { .. }
        ));
        let Some(StmtKind::CallPoly { dest: Some(guard), .. }) = events.next() else {
            panic!("expected make_guard")
        };
        assert!(matches!(events.next(), Some(StmtKind::CallPoly { .. })), "view");
        assert!(matches!(events.next(), Some(StmtKind::CallPoly { .. })), "consume");
        assert!(matches!(events.next(), Some(StmtKind::DropPlace { place, .. }) if place == guard));
    });
}

#[test]
fn named_call_activates_mutable_reborrow_after_later_arguments() {
    inspect_probe("#![no_core]
        fn count() -> u8 { 1 }
        fn write(count: u8, slot: &mut u8) { *slot = count; }
        fn probe(slot: &mut u8) { write(slot: slot, count: count()) }
    ", |normal| {
        let mut events = normal.filter(|kind| matches!(kind,
            StmtKind::BorrowPlace { kind: BorrowKind::TwoPhase, .. }
            | StmtKind::TwoPhaseActivate(_) | StmtKind::CallPoly { .. }
        ));
        let Some(StmtKind::BorrowPlace { loan, .. }) = events.next() else {
            panic!("expected a two-phase reservation for slot")
        };
        assert!(matches!(events.next(), Some(StmtKind::CallPoly { .. })), "count");
        assert_eq!(events.next(), Some(StmtKind::TwoPhaseActivate(loan)));
        assert!(matches!(events.next(), Some(StmtKind::CallPoly { .. })), "write");
        assert_eq!(events.next(), None);
    });
}
