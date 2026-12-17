//! Observe the destructor before the enclosing function returns. Only the
//! callee's capability clause changes between the two builds.

#![cfg(all(target_arch = "aarch64", target_pointer_width = "64", any(target_os = "macos", target_os = "linux")))]

use blaze_build::BuildError;
use blaze_ladder::refusal::SourceFile;
use blaze_ladder::run::{NewFront, OverflowChecks, RunError, run};
use edition::BlazeEdition;

const HEAD: &str = r#"#![feature(no_core, lang_items)]
#![no_core]
#![no_main]
#[lang = "sized"] pub trait Sized {}
#[lang = "copy"] pub trait Copy {}
impl Copy for i32 {}
impl Copy for bool {}
impl<T> Copy for *mut T {}
impl<T> Copy for &T {}

pub struct Alloc<'a> { target: &'a *mut i32 }
impl<'a> Copy for Alloc<'a> {}

#[blaze::drop_with]
pub trait DropWith<C>: Sized {
    #[blaze::consumes]
    fn drop_with(self, cx: C);
}

#[blaze::linear]
struct Buffer { weight: i32 }

impl<'a> DropWith<Alloc<'a>> for Buffer {
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let Buffer { weight } = self;
        // SAFETY: main owns the counter throughout this synchronous call.
        unsafe { **cx.target = if **cx.target == 0 { weight } else { 1 }; }
    }
}

fn observe(counter: *mut i32) -> i32 "#;

const BODY: &str = r#" {
    {
        let _buffer = Buffer { weight: 21 };
    }
    // SAFETY: main keeps the counter alive, and teardown has finished.
    unsafe { *counter }
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    let mut count: i32 = 0;
    let counter = &raw mut count;
    let provider = Alloc { target: &counter };
    let observed = with alloc = provider { observe(counter) };
    if observed == 21 && count == 21 { 42 } else { 1 }
}
"#;

fn run_main(clause: &str) -> Result<u8, RunError> {
    let text = [HEAD, clause, BODY].concat();
    let files = [SourceFile { path: "src/main.rs", text: &text }];
    let front = NewFront {
        // The missing-provider lookup recognizes the canonical bstd::Alloc.
        package: "bstd",
        edition: BlazeEdition::Blaze2026_11.manifest(),
        shelf: None,
        overflow: OverflowChecks::Off,
    };
    run(&files, "src/main.rs", None, front, blaze_own::testing::heap().shared())
}

#[test]
fn lexical_drop_uses_the_allocator_once() -> Result<(), RunError> {
    assert_eq!(run_main("using alloc: Alloc<'_>")?, 42);
    Ok(())
}

#[test]
fn caller_allocator_does_not_escape_into_an_unmarked_callee() {
    let result = run_main("");
    assert!(matches!(
        &result,
        Err(RunError::Build {
            error: BuildError::UnsupportedPat { what: "missing using alloc: Alloc<'_> to drop local", .. },
            ..
        })
    ), "{result:?}");
}
