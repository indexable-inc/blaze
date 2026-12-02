//! Issue #2895 regression tests:
//! 1. Nested `fn` matching bare enum variants imported by a block-level `use` in the enclosing
//!    function (`ModuleValues::value_name` must consult enclosing block scopes via `Locals`).
//! 2. Nested `fn` matching glob-imported enum variants and doubly-nested functions.
//! 3. Unreachable wide-reference reborrows (`&str`) after `return` or in an unreachable match arm
//!    (`Task::DerefPlace` / `Task::Ref` must preserve `V::None` when `!self.live` instead of
//!    lowering to a thin `V::Scalar`).

#![feature(allocator_api)]

use blaze_ladder::refusal::SourceFile;
use blaze_ladder::run::NewFront;

const NEW: NewFront<'static> = NewFront {
    package: "ladder",
    edition: "2021",
    shelf: None,
    overflow: blaze_build::OverflowChecks::Off,
};

const PRELUDE: &str = r#"#![feature(no_core, lang_items)]
#![no_core]
#![no_main]

#[lang = "pointee_sized"]
pub trait PointeeSized {}
#[lang = "meta_sized"]
pub trait MetaSized: PointeeSized {}
#[lang = "sized"]
pub trait Sized: MetaSized {}
#[lang = "copy"]
pub trait Copy {}
impl Copy for u32 {}
impl Copy for i32 {}
impl Copy for bool {}
impl<T: PointeeSized> Copy for &T {}

#[lang = "option"]
pub enum Option<T> {
    None,
    Some(T),
}

pub mod path {
    pub enum Component<'a> {
        Prefix,
        RootDir,
        CurDir,
        ParentDir,
        Normal(&'a str),
    }
}

enum Component<'a> {
    CurDir,
    Normal(&'a str),
}
"#;

fn run(main: &str) -> Result<u8, String> {
    let text = format!("{PRELUDE}\n{main}\n");
    let files = [SourceFile { path: "src/main.rs", text: &text }];
    blaze_ladder::run::run(&files, "src/main.rs", None, NEW, blaze_own::testing::heap().shared())
        .map_err(|e| format!("{e}"))
}

#[test]
fn nested_fn_matches_variants_from_enclosing_block_use() {
    let main = r#"
fn count_ok(x: u32) -> i32 {
    use path::Component::{CurDir, Normal};
    fn std_to_c(c: path::Component<'_>) -> Option<Component<'_>> {
        Option::Some(match c {
            CurDir => Component::CurDir,
            Normal(n) => Component::Normal(n),
            _ => return Option::None,
        })
    }
    let a = match std_to_c(path::Component::CurDir) {
        Option::Some(Component::CurDir) => 1,
        _ => 10,
    };
    let b = match std_to_c(path::Component::Normal("hi")) {
        Option::Some(Component::Normal(_)) => 2,
        _ => 20,
    };
    let c = match std_to_c(path::Component::ParentDir) {
        Option::None => 4,
        _ => 40,
    };
    if x == 0 { a + b + c } else { 0 }
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    count_ok(0)
}
"#;
    let res = run(main);
    assert_eq!(res, Ok(7), "expected Ok(7) proving CurDir is a unit variant (not a catch-all binding), got {res:?}");
}

#[test]
fn nested_fn_matches_variants_from_enclosing_glob_use_and_double_nesting() {
    let main = r#"
fn outer() -> i32 {
    use path::Component::*;
    fn middle(c: path::Component<'_>) -> i32 {
        fn inner(c: path::Component<'_>) -> i32 {
            match c {
                CurDir => 1,
                ParentDir => 2,
                Normal(_) => 4,
                _ => 8,
            }
        }
        inner(c)
    }
    middle(path::Component::CurDir)
        + middle(path::Component::ParentDir)
        + middle(path::Component::Normal("x"))
        + middle(path::Component::RootDir)
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    outer()
}
"#;
    let res = run(main);
    assert_eq!(res, Ok(15), "expected Ok(15), got {res:?}");
}

#[test]
fn dead_code_wide_ref_reborrow_in_unreachable_arm() {
    let main = r#"
fn helper(c: path::Component<'_>, flag: bool) -> Option<Component<'_>> {
    Option::Some(match c {
        _x => Component::CurDir,
        path::Component::Normal(_n) => {
            Component::Normal(if flag { "a" } else { return Option::None })
        }
    })
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    match helper(path::Component::Normal("z"), true) {
        Option::Some(Component::CurDir) => 9,
        _ => 0,
    }
}
"#;
    let res = run(main);
    assert_eq!(res, Ok(9), "expected Ok(9) for dead-code wide-ref reborrow, got {res:?}");
}
