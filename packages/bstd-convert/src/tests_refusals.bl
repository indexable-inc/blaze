//! What the converter refuses or carries instead of making up (the 2026-11-27 sweep of silent
//! fallbacks):
//!
//! - A lifted function a path leaves with no value is refused by name ([`SmRefusal`]), never
//!   emitted as `Done(Ok(()))`.
//! - A sleep or a line out that fails in the generated driver ends the run the way the machine
//!   ends on a failed effect, never `let _ =`.

use crate::{SmRefusal, SmRefusalKind, compile_file_functions};

/// The `if`'s arms are lowered as statements, so the value each reads is not carried to the end.
/// It fails with `lower_fn_to_cfg`'s old `unwrap_or_else(|| "Ok(())")` back: the machine lifts
/// and answers `Ok(())` for a function that returns what it read.
#[test]
fn a_function_left_with_no_value_is_refused_by_name() {
    let src = r#"
use std::fs;

pub fn pick(flag: bool) -> Result<String, String> {
    if flag { fs::read_to_string("a") } else { fs::read_to_string("b") }
}
"#;
    let result = with alloc = blaze_own::testing::heap().alloc() { compile_file_functions(src, None) };
    match result {
        Err(SmRefusal { fn_name, kind: SmRefusalKind::NoReturn { return_type, .. } }) => {
            assert_eq!(fn_name, "pick", "the refusal names the function");
            assert_eq!(return_type, "Result<String, String>");
        }
        Err(other) => panic!("expected a missing return, got {other}"),
        Ok(machines) => panic!(
            "lifted with an invented return: {:?}",
            machines.iter().map(|m| &m.sans_io_code).collect::<Vec<_>>()
        ),
    }

    // A function of `()` that ends with no value returns `()`: lifted.
    let unit = r#"
use std::fs;

pub fn touch(path: &str) {
    let _ = fs::read_to_string(path);
}
"#;
    let lifted = with alloc = blaze_own::testing::heap().alloc() { compile_file_functions(unit, None) }.expect("a function of () ends with ()");
    assert_eq!(lifted.len(), 1);
    assert!(!lifted[0].sans_io_code.contains("Done(Ok(()))"), "{}", lifted[0].sans_io_code);
}

/// It fails with the driver's old `let _ = clock.sleep(..)` / `let _ = out.line(..)` back.
#[test]
fn a_failed_sleep_or_line_out_ends_the_driver() {
    let returns_result = r#"
use std::time::Duration;

pub fn nap(path: &str) -> Result<String, String> {
    println!("start");
    std::thread::sleep(Duration::from_millis(5));
    let text = std::fs::read_to_string(path)?;
    Ok(text)
}
"#;
    let machines = with alloc = blaze_own::testing::heap().alloc() { compile_file_functions(returns_result, None) }.expect("nap lifts");
    assert!(machines[0].sans_io_code.contains("Sleep { duration: core::time::Duration }"));
    let driver = &machines[0].runtime_driver_code;
    assert!(driver.contains("clock.sleep(cx, duration)"), "{driver}");
    assert!(!driver.contains("let _ = out.line") && !driver.contains("let _ = clock.sleep"), "{driver}");
    assert!(driver.contains("if let Err(e) = out.line(cx, text.as_str()) { return Err(format!(\"write to out: {e}\").into()); }"), "{driver}");
    assert!(driver.contains("return Err(format!(\"sleep: {e}\").into());"), "{driver}");

    // A function that returns no `Result` fails as `println!` does: a panic naming the effect.
    let returns_unit = r#"
pub fn say(path: &str) {
    let text = std::fs::read_to_string(path).unwrap();
    println!("{text}");
}
"#;
    let machines = with alloc = blaze_own::testing::heap().alloc() { compile_file_functions(returns_unit, None) }.expect("say lifts");
    let driver = &machines[0].runtime_driver_code;
    assert!(driver.contains("panic!(\"Say driver: write to out: {e}\");"), "{driver}");
}

#[test]
fn generated_locals_cannot_shadow_source_bindings() {
    for name in ["__for_items_0", "__for_item_0", "__res", "__effect"] {
        let source = format!("fn load({name}: &str) -> Result<String, String> {{ std::fs::read_to_string({name}) }}");
        let refusal = with alloc = blaze_own::testing::heap().alloc() { compile_file_functions(&source, None) }.err().expect("generated name collision");
        assert!(refusal.is_unsupported(), "{refusal}");
    }
}

#[test]
fn analysis_labels_do_not_authorize_different_effects() {
    for source in [
        r#"fn copy() { let _ = std::fs::copy("a", "b"); }"#,
        r#"fn binary() { let _ = std::fs::write("a", b"binary"); }"#,
        r#"fn bytes() { let data = "a".as_bytes(); let _ = std::fs::write("x", data); }"#,
        r#"fn deferred() { let _read = || std::fs::read("a"); }"#,
        r#"fn guarded(flag: bool) { let _ = flag && std::fs::read("a").is_ok(); }"#,
    ] {
        let refusal = with alloc = blaze_own::testing::heap().alloc() { compile_file_functions(source, None) }.err().expect("non-equivalent lift");
        assert!(refusal.is_unsupported(), "{refusal}");
    }
}

#[test]
fn no_partial_vector_migration_without_an_allocator_proof() {
    use crate::{questions::AllocStrategy, rewrite::rewrite_rust_source};
    for src in [
        "fn f<A>(a: A) -> Vec<u8, A> { Vec::new_in(a) }",
        "fn f() -> FrameVec<u8> { todo!() }",
        "fn f(alloc: blaze_own::Alloc<'_>) -> blaze_own::Vec<u8, /* preserve */ blaze_own::Alloc<'_>> { blaze_own::Vec::new_in(alloc) }",
        "fn f(alloc: blaze_own::Alloc<'_>) -> blaze_own::Vec<u8, blaze_own::Alloc<'_>> { blaze_own::Vec::new_in(other()) }",
    ] {
        let (code, edits, review) = rewrite_rust_source(src, &[], AllocStrategy::ExplicitAllocHandle);
        assert_eq!(code, src);
        assert!(review && edits == 0, "{src}");
    }
}

#[test]
fn workspace_staging_propagates_allocation_refusal() {
    let heap = blaze_own::testing::heap().alloc();
    let mut snapshot = crate::WorkspaceSnapshot::default();
    snapshot.files.insert("Cargo.toml".to_owned(), "[package]\nname='small'\n".to_owned());
    let analysis = crate::analyze_workspace(&snapshot, heap);
    let failing = blaze_own::Erased::new(blaze_own::testing::FailAt::at(heap, 0));
    let result = crate::convert_workspace(&snapshot, &analysis, &crate::Decisions::default(), None, failing.handle());
    assert!(matches!(result, Err(blaze_own::AllocFailure::Refused { .. })));

    let failing = blaze_own::Erased::new(blaze_own::testing::FailAt::at(heap, 0));
    let result = with alloc = failing.handle() {
        compile_file_functions(r#"fn hello() { println!("hello"); }"#, None)
    };
    assert!(matches!(result, Err(SmRefusal { kind: SmRefusalKind::Allocation(_), .. })));
}
