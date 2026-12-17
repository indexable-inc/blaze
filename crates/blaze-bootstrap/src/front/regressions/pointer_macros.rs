use blaze_ty::effect_ty::EffectSet;

use super::{assert_refusal, check, lower, signature, with_world};
use crate::error::BootstrapError;
use crate::must_ok;

#[test]
fn legacy_closures_cannot_bypass_callback_bounds() {
    with_world("#![no_core]
        fn noisy() / {panic} {}
        fn take(cb: fn() / {}) {}
        fn leak() -> fn() / {} { || noisy() }
        fn pass() { take(|| noisy()); }
        fn paren(mut cb: fn() / {}) { (cb) = || noisy(); cb(); }
        fn alias(cb: fn() / {}) { let mut x = cb; x = || noisy(); x(); }
        fn projected(cb: fn() / {}) { let mut x = (cb,).0; x = || noisy(); x(); }
        fn destructured(cb: fn() / {}) { let (mut x,) = (cb,); x = || noisy(); x(); }
        fn sibling(cb: fn() / {}, plain: fn()) { let mut x = (cb, plain).1; x = || {}; x(); }
        fn tuple_write(cb: fn() / {}) { let mut pair = (cb,); pair.0 = || noisy(); }
        fn array_write(cb: fn() / {}) { let mut slots = [cb]; slots[0] = || noisy(); }
        fn joined(mut cb: fn() / {}, other: &mut fn(), flag: bool) {
            let p = if flag { &mut cb } else { other };
            *p = || noisy();
        }
        fn conditional(cb: fn() / {}, flag: bool) {
            let mut x = if flag { cb } else { cb };
            x = || noisy();
            x();
        }
        fn delayed(cb: fn() / {}) { let mut x; x = cb; x = || noisy(); x(); }
        fn selected(cb: fn() / {}, flag: bool) {
            let mut x = match flag { true => cb, false => cb };
            x = || noisy();
            x();
        }
        fn via_break(cb: fn() / {}) {
            let mut x = loop { break cb; };
            x = || noisy();
            x();
        }
        fn quiet() / {} {}
        fn factory() -> fn() / {} { quiet }
        fn from_result() { let mut x = factory(); x = || noisy(); x(); }
        fn indirect(mut cb: fn() / {}) { let p = &mut cb; *p = || noisy(); cb(); }
        fn reborrow(mut cb: fn() / {}) {
            let p = &mut cb;
            let (q,) = (&mut *p,);
            *q = || noisy();
            cb();
        }
        fn unrelated_write(cb: fn() / {}, mut plain: fn()) {
            let p = &mut plain;
            *p = || {};
            cb();
        }
        fn delayed_write(cb: fn() / {}, mut plain: fn()) {
            let p;
            p = &mut plain;
            let q = p;
            *q = || {};
            cb();
        }
        fn unknown_write(cb: fn() / {}, p: &mut fn()) { *p = || noisy(); cb(); }
        fn through_read(mut cb: fn() / {}) {
            let p = &mut cb;
            let mut x = *p;
            x = || noisy();
            x();
        }
        fn cyclic(cb: fn() / {}) {
            let mut x = cb;
            let y = x;
            x = y;
            x = || noisy();
            x();
        }
        fn reassigned(cb: fn() / {}, mut plain: fn(), other: &mut fn()) {
            let mut p = &mut plain;
            p = other;
            *p = || noisy();
            cb();
        }
        fn keep(cb: fn() / {}) { let unrelated: fn() = || {}; cb() }
        fn mixed(cb: fn() / {}) { let unrelated: fn() = || {}; take(cb); }
        fn both() -> fn() / {} { let unrelated: fn() = || {}; || noisy() }
        fn ordinary(cb: fn()) {}
        fn unbounded() { ordinary(|| noisy()); }
    ", false, |world| {
        must_ok(check(world, "unbounded"), "ordinary legacy closure conversion");
        must_ok(check(world, "keep"), "unrelated closure alongside bounded parameter");
        must_ok(check(world, "mixed"), "unrelated closure alongside bounded argument");
        for name in ["unrelated_write", "delayed_write", "unknown_write", "reassigned", "sibling"] {
            must_ok(check(world, name), name);
        }
        for name in [
            "leak", "pass", "both", "paren", "alias", "conditional", "delayed", "selected",
            "via_break", "from_result", "indirect", "through_read", "cyclic",
            "projected", "destructured", "reborrow", "tuple_write", "array_write", "joined",
        ] {
            let Err(BootstrapError::Typeck(message)) = check(world, name) else {
                panic!("expected unverified legacy closure refusal in {name}")
            };
            assert!(message.as_str().contains("cannot verify legacy closure conversion"), "{message}");
        }
    });
}

#[test]
fn legacy_indirect_destinations_without_replay() {
    with_world("#![no_core]
        fn noisy() / {panic} {}
        fn unknown(p: &mut fn()) { *p = || noisy(); }
        fn known(mut plain: fn()) {
            let p = &mut plain;
            let q = &mut *p;
            *q = || {};
        }
    ", false, |world| {
        must_ok(check(world, "known"), "reborrow of an ordinary pointer");
        assert!(!world.has_bounded_fn_ptrs);
        must_ok(check(world, "unknown"), "ordinary external pointer");
    });
}

#[test]
fn legacy_external_places_remain_unbounded_in_a_mixed_world() {
    with_world("#![no_core]
        struct S { f: fn() }
        fn set_cb(p: &mut fn()) { *p = || {}; }
        fn copy(p: &fn()) -> fn() { let mut f = *p; f = || {}; f }
        fn replay(cb: fn() / {}, p: &fn(), s: &mut S, arr: &mut [fn()]) {
            let mut f = *p;
            f = || {};
            s.f = || {};
            arr[0] = || {};
            cb();
        }
        fn forward(cb: fn() / {}, mut plain: fn()) { set_cb(&mut plain); cb(); }
        fn escape(mut cb: fn() / {}) { set_cb(&mut cb); cb(); }
        fn wrapped(mut cb: fn() / {}) { let pair = (&mut cb,); set_cb(pair.0); }
    ", false, |world| {
        assert!(world.has_bounded_fn_ptrs);
        for name in ["set_cb", "copy", "replay", "forward"] {
            must_ok(check(world, name), name);
        }
        // The call itself has no closure conversion. Its callee can overwrite cb.
        for name in ["escape", "wrapped"] {
            let Err(BootstrapError::Typeck(message)) = check(world, name) else {
                panic!("expected a bounded callback reference escape diagnostic in {name}")
            };
            assert!(message.as_str().contains("bounded callback reference escapes"), "{message}");
        }
    });
}

#[test]
fn trait_overrides_preserve_callback_contracts() {
    for (source, position) in [
        ("#![no_core]
            fn noisy() / {panic} {}
            trait Factory { fn make() -> fn() / {}; }
            struct S;
            impl Factory for S { fn make() -> fn() { noisy } }
        ", "output"),
        ("#![no_core]
            trait Runner { fn run(cb: fn()); }
            struct S;
            impl Runner for S { fn run(cb: fn() / {}) {} }
        ", "input"),
        ("#![no_core]
            fn noisy() / {panic} {}
            trait Factory { const MAKE: fn() / {}; }
            struct S;
            impl Factory for S { const MAKE: fn() = noisy; }
        ", "output"),
        ("#![no_core]
            fn kernel() / {device} {}
            trait Factory { fn make() -> fn(); }
            struct S;
            impl Factory for S { fn make() -> fn() / {device} { kernel } }
        ", "output"),
        ("#![no_core]
            trait Runner { fn run(cb: fn() / {device}); }
            struct S;
            impl Runner for S { fn run(cb: fn()) {} }
        ", "input"),
    ] {
        lower(source, false, None, |result| {
            let Err(BootstrapError::Front(message)) = result else {
                panic!("expected a callback contract violation for {source}")
            };
            assert!(message.as_str().contains("callback contract"), "{message}");
            assert!(message.as_str().contains(position), "{message}");
        });
    }
    with_world("#![no_core]
        fn quiet() / {} {}
        trait Callbacks {
            fn make() -> fn() / {panic};
            fn run(cb: fn() / {});
            const MAKE: fn() / {};
        }
        struct S;
        impl Callbacks for S {
            fn make() -> fn() / {} { quiet }
            fn run(cb: fn() / {panic}) {}
            const MAKE: fn() / {} = quiet;
        }
    ", false, |world| assert!(world.has_bounded_fn_ptrs));
}

#[test]
fn callback_rows_survive_parameter_patterns() {
    with_world("#![no_core]
        fn named(cb @ _: fn() / {}) / {} { cb() }
        fn borrowed(ref cb: fn() / {}) / {} { cb() }
        fn denied(ref cb: fn() / {panic}) / {} { cb() }
    ", true, |world| {
        must_ok(check(world, "named"), "callback bound on an @ pattern");
        must_ok(check(world, "borrowed"), "callback bound under ref");
        let Err(BootstrapError::Typeck(message)) = check(world, "denied") else {
            panic!("expected a borrowed callback to exceed its caller's row")
        };
        assert!(message.as_str().contains("first EffectRowViolation at"), "{message}");
    });
}

#[test]
fn unmarked_rust_pointers_need_no_callback_analysis() {
    with_world("#![no_core]
        fn apply(f: fn()) { f() }
        fn probe() { let indirect: fn(fn()) = apply; indirect(|| {}); }
    ", false, |world| {
        assert!(!world.has_bounded_fn_ptrs);
        assert!(signature(world, "apply").params.is_none());
        must_ok(check(world, "probe"), "unbounded reification");
    });
}

#[test]
fn nested_pointer_bounds_are_refused_before_erasure() {
    for source in [
        "#![no_core]\nfn invoke(k: fn(fn() / {})) { k(noisy) } fn noisy() / {panic} {}",
        "#![no_core]\nfn factory(k: fn() -> fn() / {}) {}",
        "#![no_core]\ntype Quiet = fn() / {}; fn invoke(k: fn(Quiet)) {}",
        "#![no_core]\ntype Invoke = fn(fn() / {});",
        "#![no_core]\nfn invoke(k: fn(&(u8, fn() / {}))) {}",
        "#![no_core]\nfn invoke(k: fn(fn() / e)) {}",
    ] {
        assert_refusal(source, false, "nested function pointer effect bounds are unsupported");
    }
}

#[test]
fn reification_cannot_erase_callback_contracts() {
    with_world("#![no_core]
        fn apply(f: fn() / {}) { f() }
        fn noisy() / {panic} {}
        fn probe() { let indirect: fn(fn()) = apply; indirect(noisy); }
    ", false, |world| {
        let Err(BootstrapError::Typeck(message)) = check(world, "probe") else {
            panic!("expected a callback erasure diagnostic")
        };
        assert!(message.as_str().contains("erase callback"), "{message}");
    });
}

#[test]
fn callback_results_check_explicit_and_implicit_returns() {
    with_world("#![no_core]
        type Quiet = fn() / {};
        fn quiet() / {} {}
        fn noisy() / {panic} {}
        fn accepted() -> Quiet { quiet }
        fn returned() -> Quiet { return quiet; }
        fn forwarded() -> Quiet { accepted() }
        fn nested() -> Quiet { let inner = || { return noisy; }; quiet }
        fn tail() -> Quiet { noisy }
        fn explicit() -> Quiet { return noisy; }
    ", false, |world| {
        must_ok(check(world, "accepted"), "pure tail");
        must_ok(check(world, "returned"), "pure return");
        must_ok(check(world, "forwarded"), "forwarded result");
        must_ok(check(world, "nested"), "closure return has its own contract");
        for name in ["tail", "explicit"] {
            let Err(BootstrapError::Typeck(message)) = check(world, name) else {
                panic!("expected an effectful result diagnostic in {name}")
            };
            assert!(message.as_str().contains("first Mismatch at"), "{message}");
        }
    });
}

#[test]
fn device_callback_coerces_only_to_a_sufficient_bound() {
    with_world("#![no_core]
        fn launch(f: fn() / {device}) / {device} { f() }
        fn kernel() / {device} {}
        fn blocking() / {block} {}
        fn accepted() / {device} { launch(kernel) }
        fn rejected() / {device} { launch(blocking) }
        fn host(f: fn()) {}
        fn unmarked() { host(kernel) }
    ", true, |world| {
        must_ok(check(world, "launch"), "device pointer invocation");
        must_ok(check(world, "accepted"), "matching device callback");
        for name in ["rejected", "unmarked"] {
            let Err(BootstrapError::Typeck(message)) = check(world, name) else {
                panic!("expected incompatible pointer domains in {name}")
            };
            assert!(message.as_str().contains("first Mismatch at"), "{message}");
        }
    });
}

#[test]
fn alias_defaults_forward_the_selected_pointer_bound() {
    with_world("#![no_core]
        type Pick<T, U = T> = U;
        type Chain<T = fn() / {block}, U = T, V = U> = V;
        fn chained(first: Chain, second: Chain<fn()>, third: Chain<fn(), fn() / {}>) {}
        fn apply(f: Pick<fn() / {}>) {}
        fn override_bound(f: Pick<fn() / {}, fn() / {panic}>) {}
        fn noisy() / {panic} {}
        fn accepted() { override_bound(noisy) }
        fn rejected() { apply(noisy) }
    ", false, |world| {
        assert_eq!(signature(world, "apply").fn_ptr_effects.as_slice(), &[(0, EffectSet::PURE)]);
        assert_eq!(signature(world, "chained").fn_ptr_effects.as_slice(), &[
            (0, EffectSet::BLOCK), (2, EffectSet::PURE),
        ]);
        assert_eq!(signature(world, "override_bound").fn_ptr_effects.as_slice(), &[(0, EffectSet::PANIC)]);
        must_ok(check(world, "accepted"), "written argument overrides default");
        let Err(BootstrapError::Typeck(message)) = check(world, "rejected") else {
            panic!("expected the default to preserve the pure bound")
        };
        assert!(message.as_str().contains("first Mismatch at"), "{message}");
    });
}

#[test]
fn expanded_pointer_bounds_belong_to_the_calling_parameter() {
    // Each expansion numbers types from zero, as does the enclosing signature.
    // The alias also makes the expanded root distinct from its pointer argument.
    with_world("#![no_core]
        type Identity<T> = T;
        macro_rules! blocking { () => { fn() / {block} } }
        macro_rules! handler { () => { Identity<fn() / {panic}> } }
        macro_rules! plain { () => { fn() } }
        fn apply(a: pure fn(), b: blocking!(), c: handler!(), d: plain!(), e: blocking!()) {}
    ", false, |world| {
        assert_eq!(signature(world, "apply").fn_ptr_effects.as_slice(), &[
            (0, EffectSet::PURE),
            (1, EffectSet::BLOCK),
            (2, EffectSet::PANIC),
            (4, EffectSet::BLOCK),
        ]);
    });
}

#[test]
fn higher_ranked_pointer_bounds_survive_direct_and_expanded_binders() {
    with_world("#![no_core]
        macro_rules! callback { () => { for<'a> fn(&'a u8) / {} } }
        fn direct(f: for<'a> fn(&'a u8) / {}) {}
        fn expanded(f: callback!()) {}
        fn quiet(x: &u8) / {} {}
        fn noisy(x: &u8) / {panic} {}
        fn permitted() { direct(quiet); expanded(quiet); }
        fn denied_direct() { direct(noisy); }
        fn denied_expanded() { expanded(noisy); }
    ", false, |world| {
        for name in ["direct", "expanded"] {
            assert_eq!(signature(world, name).fn_ptr_effects.as_slice(), &[(0, EffectSet::PURE)]);
        }
        must_ok(check(world, "permitted"), "pure higher-ranked callbacks");
        for name in ["denied_direct", "denied_expanded"] {
            let Err(BootstrapError::Typeck(message)) = check(world, name) else {
                panic!("expected a higher-ranked callback diagnostic in {name}")
            };
            assert!(message.as_str().contains("first Mismatch at"), "{message}");
        }
    });
}

#[test]
fn enclosing_pointer_cannot_mask_an_invalid_expanded_bound() {
    assert_refusal("#![no_core]
        macro_rules! invalid { () => { pure fn() / {panic} } }
        fn bad(first: pure fn(), second: invalid!()) {}
    ", false, "pure fn requires the empty effect row");
}
