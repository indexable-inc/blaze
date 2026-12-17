//! Signature rows and body rows follow separate lowering paths into front2.

use super::assertions::{must_ok, must_some};
use super::check::{check, with_names};
use blaze_effects::{Cause, EffectSet, Op, RowFrom, Unseen};
use blaze_ladder::front2::project::EFFECT_CODE;
use edition::BlazeEdition;

const BLAZE: &str = BlazeEdition::Blaze2026_11.manifest();
const PREAMBLE: &str = r#"#![feature(no_core, lang_items)]
#![no_core]
#![no_main]
#[lang = "sized"] trait Sized {}
#[lang = "copy"] trait Copy {}
impl Copy for i32 {}
"#;

fn clean(edition: &str, items: &str, function: &str) {
    check(edition, &format!("{PREAMBLE}{items}"), function, |verdict| {
        assert!(verdict.is_clean() && verdict.undecided.is_empty() && verdict.reads.is_some(),
            "{items}: {verdict:?}");
    });
}

#[test]
fn slash_rows_on_functions_pointers_and_closures() {
    for words in ["", "diverge", "state", "suspend", "diverge, state, suspend"] {
        let row = format!("/ {{{words}}}");
        let item = format!("fn probe(cb: fn() {row}) {row} {{ let f = || -> i32 {row} {{ 1 }}; }}");
        clean(BLAZE, &item, "probe");
    }
}

#[test]
fn pure_callback_can_be_called_from_an_implicitly_pure_function() {
    clean(BLAZE, "fn probe(cb: fn() / {}) { cb(); }", "probe");
    clean(BLAZE, "fn probe(other: fn() / {diverge}, cb: fn() / {}) { cb(); }", "probe");
    clean(BLAZE, "fn probe(cb: fn() / {}) { let f = cb; f(); }", "probe");
}

#[test]
fn diverging_callback_violates_implicit_purity() {
    for item in [
        "fn probe(cb: fn() / {diverge}) { cb(); }",
        "fn probe(mut cb: fn() / {}, other: fn() / {diverge}) { cb = other; cb(); }",
    ] {
        check(BLAZE, &format!("{PREAMBLE}{item}"), "probe", |verdict| {
            let [diag] = verdict.diagnostics.as_slice() else { panic!("{item}: {verdict:?}") };
            assert_eq!(diag.code, EFFECT_CODE);
            assert!(diag.text.contains("implicit pure row") && diag.text.contains("diverge"), "{diag:?}");
            let [witness] = verdict.effect_witnesses.as_slice() else { panic!("{verdict:?}") };
            assert_eq!(witness.word, EffectSet::DIVERGE);
            let [site] = witness.steps.as_slice() else { panic!("{witness:?}") };
            assert!(matches!(site.witness.cause, Cause::Row(RowFrom::FnPtrType)), "{site:?}");
        });
    }
}

#[test]
fn raw_const_address_invalidates_callback_bound() {
    let item = "fn probe(mut cb: fn() / {}) { let p = &raw const cb; cb(); }";
    check(BLAZE, &format!("{PREAMBLE}{item}"), "probe", |verdict| {
        assert!(verdict.diagnostics.iter().any(|diag| diag.code == EFFECT_CODE), "{verdict:?}");
        assert!(verdict.effect_witnesses.iter().any(|w| w.steps.iter()
            .any(|step| matches!(step.witness.cause, Cause::Unseen(Unseen::FnPtr)))), "{verdict:?}");
    });
}

#[test]
fn callback_alias_bounds_apply_inside_the_body_and_at_the_call() {
    clean(BLAZE, "type Pure = fn() / {}; fn probe(cb: Pure) { cb(); }", "probe");
    clean(BLAZE, "type Pure = fn() / {}; type Alias = Pure; fn probe(cb: Alias) { cb(); }", "probe");
    for (alias, ty) in [
        ("", "Pure"),
        ("type Id<T> = T;", "Id<Pure>"),
        ("type Id<T = Pure> = T;", "Id"),
    ] {
        let items = format!("{alias} type Pure = fn() / {{}}; fn run(cb: {ty}) {{ cb(); }}");
        clean(BLAZE, &items, "run");
        let caller = "fn bad() / {diverge} { loop {} } fn caller() { run(cb: bad); }";
        check(BLAZE, &format!("{PREAMBLE}{items}{caller}"), "caller", |verdict| {
            let [diag] = verdict.diagnostics.as_slice() else { panic!("{items}: {verdict:?}") };
            assert_eq!(diag.code, EFFECT_CODE);
            assert!(diag.text.contains("argument #0 violates parameter bound") && diag.text.contains("diverge")
                && diag.text.contains("bad"), "{diag:?}");
        });
    }
}

#[test]
fn reordered_arguments_leave_the_implicit_provider_call_alone() {
    let items = r#"
#[blaze::provide]
trait Provide<C> { fn provide(&self) -> C; }
struct Source;
struct Handle;
impl Copy for Handle {}
impl Provide<Handle> for Source { fn provide(&self) -> Handle { Handle } }
fn take(a: i32, b: i32) using handle: Handle {}
fn probe() using src: &Source { take(b: 2, a: 1); }
"#;
    clean(BLAZE, items, "probe");
}

#[test]
fn reordered_callbacks_obey_the_bound_on_the_named_parameter() {
    let items = |signature: &str, args: &str| format!(r#"
static mut COUNTER: i32 = 0;
fn read_only() {{}}
fn write_counter() / {{state}} {{ unsafe {{ *(&raw mut COUNTER) = 1; }} }}
fn call{signature} {{}}
fn probe() {{ call({args}); }}
"#);
    for signature in ["<A, #[blaze::pure] B>(a: A, b: B)", "(a: fn() / {state}, b: fn() / {})"] {
        clean(BLAZE, &items(signature, "b: read_only, a: write_counter"), "probe");
        let bad = items(signature, "b: write_counter, a: read_only");
        check(BLAZE, &format!("{PREAMBLE}{bad}"), "probe", |verdict| {
            let [diag] = verdict.diagnostics.as_slice() else { panic!("{verdict:?}") };
            assert_eq!(diag.code, EFFECT_CODE);
            assert!(diag.text.contains("argument #1 violates parameter bound") && diag.text.contains("state")
                && diag.text.contains("write_counter"), "{diag:?}");
        });
    }
}

#[test]
fn omitted_defaults_preserve_callback_parameter_indices() {
    let items = r#"
fn good() {}
fn bad() / {diverge} { loop {} }
fn run(pad: i32 = 0, cb: fn() / {}, tail: i32 = 1) {}
struct Runner;
impl Runner { fn run(self, pad: i32 = 0, cb: fn() / {}) {} }
"#;
    for (callee, slot) in [("run", 1), ("Runner.run", 2)] {
        clean(BLAZE, &format!("{items} fn probe() {{ {callee}(cb: good); }}"), "probe");
        let source = format!("{PREAMBLE}{items} fn probe() {{ {callee}(cb: bad); }}");
        check(BLAZE, &source, "probe", |verdict| {
            let [diag] = verdict.diagnostics.as_slice() else { panic!("{verdict:?}") };
            assert_eq!(diag.code, EFFECT_CODE);
            let message = format!("argument #{slot} violates parameter bound");
            assert!(diag.text.contains(message.as_str()) && diag.text.contains("diverge")
                && diag.text.contains("bad"), "{diag:?}");
        });
    }
}

#[test]
fn pointer_rows_are_checked_before_aliases_and_fields_are_published() {
    use blaze_ladder::front2::heads::{HeadError, Store, Want};
    use blaze_ladder::front2::keys::Keys;
    use blaze_ladder::front2::types::Why;
    use blaze_scope::names::Written;
    use blaze_surface::{Namespace, PathKind};

    clean(BLAZE, "type Good = fn() / {state}; fn probe(cb: Good) {}", "probe");
    for (name, item, reason) in [
        ("Bad", "type Bad = fn() / {mystery};", "unknown effect"),
        ("BadCap", "type BadCap = fn() / {alloc};", "using alloc"),
        ("Holder", "struct Holder { cb: fn() / {state, state} }", "only once"),
    ] {
        with_names(BLAZE, &format!("{PREAMBLE}{item}"), |names| {
            let alloc = blaze_own::testing::heap().alloc();
            let path = Written { kind: PathKind::Plain, segments: &[name] };
            let key = must_ok(names.item_at(names.root(0), Namespace::Types, path, alloc), name).def.key;
            let frame = must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "head frame");
            let mut store = Store::new(None, &frame, alloc);
            let result = store.ensure(names, &mut Keys::new_in(alloc), Want::Head(key));
            assert!(matches!(&result, Err(HeadError::Item(owner, why))
                if *owner == key && matches!(&**why, Why::Program(message, _) if message.contains(reason))),
                "{item}: {result:?}");
        });
    }
}

#[test]
fn capabilities_belong_in_using_and_point_at_the_exact_word() {
    clean(BLAZE, "struct Alloc; fn probe() using (alloc) {}", "probe");
    for (cap, canonical) in [
        ("alloc", "alloc"), ("fs", "fs"), ("net", "net"),
        ("r#alloc", "alloc"), ("r#AlLoC", "alloc"), ("fS", "fs"), ("r#NeT", "net"),
    ] {
        for item in [
            format!("fn probe() / {{{cap}}} {{}}"),
            format!("fn probe(cb: fn() / {{{cap}}}) {{}}"),
            format!("fn probe(cb: fn()) {{ let f: fn() / {{{cap}}} = cb; }}"),
            format!("fn probe() {{ let f = || -> i32 / {{{cap}}} {{ 1 }}; }}"),
        ] {
            check(BLAZE, &format!("{PREAMBLE}{item}"), "probe", |verdict| {
                let [diag] = verdict.diagnostics.as_slice() else { panic!("{item}: {verdict:?}") };
                assert_eq!(diag.code, EFFECT_CODE, "{item}: {diag:?}");
                assert!(diag.text.contains("using") && diag.text.contains(canonical), "{item}: {diag:?}");
                let start = must_ok(usize::try_from(diag.start), "start");
                let end = must_ok(usize::try_from(diag.end), "end");
                assert_eq!(item.get(start..end), Some(cap), "{item}: {diag:?}");
            });
        }
    }
}

#[test]
fn legacy_marks_keep_their_rust_meaning() {
    let items = r#"
static mut COUNTER: i32 = 0;
#[blaze::noalloc]
fn update() { unsafe { *(&raw mut COUNTER) = 1; } }
#[blaze::pure]
fn caller() { update(); }
"#;
    for edition in ["2021", "2024"] {
        clean(edition, items, "update");
        check(edition, &format!("{PREAMBLE}{items}"), "caller", |verdict| {
            let [diag] = verdict.diagnostics.as_slice() else { panic!("{edition}: {verdict:?}") };
            assert_eq!(diag.code, EFFECT_CODE, "{diag:?}");
            assert!(diag.text.contains("state") && diag.text.contains("update"), "{diag:?}");
        });
    }
}

#[test]
fn implicit_purity_reports_the_call_chain_down_to_the_static() {
    let items = |row: &str| format!(r#"
static mut COUNTER: i32 = 0;
fn write_counter() {row} {{ unsafe {{ *(&raw mut COUNTER) = 1; }} }}
fn relay() {row} {{ write_counter(); }}
fn caller() {row} {{ relay(); }}
"#);
    let implicit = items("");
    let explicit = items("/ {state}");
    for function in ["write_counter", "caller"] {
        check(BLAZE, &format!("{PREAMBLE}{implicit}"), function, |verdict| {
            let [diag] = verdict.diagnostics.as_slice() else { panic!("{function}: {verdict:?}") };
            assert_eq!(diag.code, EFFECT_CODE, "{diag:?}");
            assert!(diag.text.contains("implicit pure row") && diag.text.contains("state"), "{diag:?}");
            let [witness] = verdict.effect_witnesses.as_slice() else { panic!("{verdict:?}") };
            assert_eq!(witness.word, EffectSet::STATE);
            let steps = witness.steps.as_slice();
            assert_eq!(steps.len(), if function == "caller" { 3 } else { 1 });
            for pair in steps.windows(2) {
                let [from, to] = pair else { panic!("incomplete call edge") };
                assert!(matches!(from.witness.cause, Cause::Call { callee, .. } if callee == to.body),
                    "{witness:?}");
            }
            let site = must_some(steps.last(), "primitive operation");
            assert!(matches!(site.witness.cause, Cause::Op(Op::MutableStatic(_))), "{site:?}");
            for name in [function, "write_counter", "static mut", "COUNTER"] {
                assert!(diag.text.contains(name), "{diag:?}");
            }
            assert!(function != "caller" || diag.text.contains("relay"), "{diag:?}");
        });
        clean(BLAZE, &explicit, function);
        clean("2024", &implicit, function);
    }
}

#[test]
fn explicit_callee_bound_allows_an_empty_body_but_a_write_reaches_the_caller() {
    clean(BLAZE, "fn change() / {state} {} fn caller() { change(); }", "caller");
    let items = r#"
static mut COUNTER: i32 = 0;
fn change() / {state} { unsafe { *(&raw mut COUNTER) = 1; } }
fn caller() { change(); }
"#;
    check(BLAZE, &format!("{PREAMBLE}{items}"), "caller", |verdict| {
        let [diag] = verdict.diagnostics.as_slice() else { panic!("{verdict:?}") };
        assert_eq!(diag.code, EFFECT_CODE);
        assert!(diag.text.contains("state") && diag.text.contains("change"), "{diag:?}");
        let [witness] = verdict.effect_witnesses.as_slice() else { panic!("{verdict:?}") };
        assert_eq!(witness.word, EffectSet::STATE);
    });
}

#[test]
fn uncalled_closure_must_obey_its_own_written_bound() {
    let items = |words: &str| format!(r#"
static mut COUNTER: i32 = 0;
fn probe() {{
    let first = || -> i32 / {{}} {{ 0 }};
    let second = || -> i32 / {{{words}}} {{ unsafe {{ *(&raw mut COUNTER) = 1; }} 1 }};
}}
"#);
    clean(BLAZE, &items("state"), "probe");
    for words in ["", "diverge"] {
        check(BLAZE, &format!("{PREAMBLE}{}", items(words)), "probe", |verdict| {
            let [diag] = verdict.diagnostics.as_slice() else { panic!("{verdict:?}") };
            assert_eq!(diag.code, EFFECT_CODE);
            assert!(diag.text.contains("closure#") && diag.text.contains("state"), "{diag:?}");
            let [witness] = verdict.effect_witnesses.as_slice() else { panic!("{verdict:?}") };
            assert_eq!(witness.word, EffectSet::STATE);
            let [site] = witness.steps.as_slice() else { panic!("{witness:?}") };
            assert!(matches!(site.body, blaze_ladder::front2::project::EffectInst::Closure { .. }));
            assert!(matches!(site.witness.cause, Cause::Op(Op::MutableStatic(_))), "{site:?}");
        });
    }
}

#[test]
fn closure_and_pointer_rows_reject_unknown_and_repeated_words() {
    clean(BLAZE, "fn probe(cb: fn()) { let f: fn() / {state} = cb; }", "probe");
    for (words, reason) in [("mystery", "unknown effect"), ("state, state", "only once")] {
        for item in [
            format!("fn probe() {{ let f = || -> i32 / {{{words}}} {{ 1 }}; }}"),
            format!("fn probe(cb: fn() / {{{words}}}) {{}}"),
            format!("fn probe(cb: fn()) {{ let f: fn() / {{{words}}} = cb; }}"),
        ] {
            check(BLAZE, &format!("{PREAMBLE}{item}"), "probe", |verdict| {
                let [diag] = verdict.diagnostics.as_slice() else { panic!("{item}: {verdict:?}") };
                assert_eq!(diag.code, EFFECT_CODE);
                assert!(diag.text.contains(reason), "{diag:?}");
            });
        }
    }
}
