use blaze_lint_defs::LintId;

use crate::wave1_tests::{Case, case_lints};

#[test]
fn unit_return_before_using() {
    super::check("clippy::unused_unit", "fn f() -> () using alloc: Alloc<'_> {}",
        &["fn f() -> (u8,) using alloc: Alloc<'_> { (0,) }"]);
}

const CASES: [Case; 38] = [
    Case {
        name: "clippy::cast_nan_to_int",
        positive: "fn f() -> u32 { ::std::primitive::f32::NAN as u32 }",
        negative: &[
            "fn f() -> f64 { ::std::primitive::f32::NAN as f64 }",
            "fn f() -> u32 { local::f32::NAN as u32 }",
        ],
    },
    Case {
        name: "clippy::ineffective_open_options",
        positive: r#"fn f() { let _ = ::std::fs::OpenOptions::new().write(true).append(true).open("log"); }"#,
        negative: &[
            r#"fn f() { let _ = ::std::fs::OpenOptions::new().write(false).append(true).open("log"); }"#,
            r#"fn f() { let _ = ::std::fs::OpenOptions::new().write(true).append(true).append(false).open("log"); }"#,
        ],
    },
    Case {
        name: "clippy::suspicious_open_options",
        positive: r#"fn f() { let _ = ::std::fs::OpenOptions::new().write(true).create(true).open("log"); }"#,
        negative: &[
            r#"fn f() { let _ = ::std::fs::OpenOptions::new().write(true).create(true).truncate(false).open("log"); }"#,
            r#"fn f() { let _ = local::OpenOptions::new().write(true).create(true).open("log"); }"#,
        ],
    },
    Case {
        name: "clippy::join_absolute_paths",
        positive: r#"fn f() { let _ = ::std::path::Path::new("base").join("/override"); }"#,
        negative: &[
            r#"fn f() { let _ = ::std::path::Path::new("base").join("child"); }"#,
            r#"fn f() { let _ = local::Path::new("base").join("/override"); }"#,
        ],
    },
    Case {
        name: "clippy::path_buf_push_overwrite",
        positive: r#"fn f() { let mut path = ::std::path::PathBuf::from("base"); path.push("/override"); }"#,
        negative: &[
            r#"fn f() { let mut path = ::std::path::PathBuf::from("base"); path.push("child"); }"#,
            r#"fn f() { local::PathBuf::from("base").push("/override"); }"#,
        ],
    },
    Case {
        name: "clippy::manual_clear",
        positive: "fn f() { let mut values = ::std::vec::Vec::from([1, 2]); values.truncate(0); }",
        negative: &[
            "fn f() { let mut values = ::std::vec::Vec::from([1, 2]); values.truncate(1); }",
            "fn f() { let mut values = local::Vec::from([1, 2]); values.truncate(0); }",
        ],
    },
    Case {
        name: "clippy::double_ended_iterator_last",
        positive: r#"fn f() { let _ = "text".chars().last(); }"#,
        negative: &[
            r#"fn f() { let _ = "text".chars().next_back(); }"#,
            r#"fn f() { let _ = "text".chars().map(|x| { log(x); x }).last(); }"#,
        ],
    },
    Case {
        name: "clippy::by_ref_peekable_peek",
        positive: r#"fn f() { let mut iter = "text".chars(); let _ = iter.by_ref().peekable().peek(); }"#,
        negative: &[
            r#"fn f() { let mut iter = "text".chars(); iter.by_ref().peekable().next(); }"#,
            r#"fn f() { let mut iter = "text".chars().peekable(); iter.peek(); }"#,
        ],
    },
    Case {
        name: "clippy::missing_transmute_annotations",
        positive: "unsafe fn f(value: i32) -> u32 { unsafe { ::std::mem::transmute(value) } }",
        negative: &[
            "unsafe fn f(value: i32) -> u32 { unsafe { ::std::mem::transmute::<i32, u32>(value) } }",
            "fn f(value: i32) -> u32 { local::transmute(value) }",
        ],
    },
    Case {
        name: "clippy::repeat_vec_with_capacity",
        positive: "fn f() { let _: Vec<Vec<u8>> = ::std::vec![::std::vec::Vec::with_capacity(8); 4]; }",
        negative: &[
            "fn f() { let _: Vec<Vec<u8>> = ::std::vec![::std::vec::Vec::with_capacity(8); 1]; }",
            "fn f() { let _: Vec<Vec<u8>> = ::std::vec![::std::vec::Vec::new(); 4]; }",
        ],
    },
    Case {
        name: "clippy::rc_clone_in_vec_init",
        positive: "fn f() { let _ = ::std::vec![::std::rc::Rc::new(1); 4]; }",
        negative: &[
            "fn f() { let _ = ::std::vec![::std::rc::Rc::new(1); 1]; }",
            "fn f() { let _ = ::std::vec![::std::rc::Rc::new(1), ::std::rc::Rc::new(1)]; }",
        ],
    },
    Case {
        name: "clippy::suspicious_else_formatting",
        positive: "fn f(c: bool) { if c {} else\n\n { work(); } }",
        negative: &[
            "fn f(c: bool) { if c {} else { work(); } }",
            "fn f(c: bool) { if c {}\nelse\n{ work(); } }",
            "fn f(c: bool) { if c {} else /* intentional */\n{ work(); } }",
        ],
    },
    Case {
        name: "clippy::suspicious_unary_op_formatting",
        positive: "fn f(a: bool, b: bool) { if a &&! b {} }",
        negative: &[
            "fn f(a: bool, b: bool) { if a && !b {} }",
            "fn f(a: bool, b: bool) { if a &&!b {} }",
        ],
    },
    Case {
        name: "clippy::possible_missing_else",
        positive: "fn f(a: bool, b: bool) { if a {} if b {} }",
        negative: &[
            "fn f(a: bool, b: bool) { if a {}\nif b {} }",
            "fn f(a: bool, b: bool) { if a {} else if b {} }",
        ],
    },
    Case {
        name: "clippy::multi_assignments",
        positive: "fn f(mut a: (), mut b: u8) { a = b = 1; }",
        negative: &[
            "fn f(mut a: bool, b: u8) { a = b == 1; }",
            "fn f() { let a = 1; let b = a; }",
        ],
    },
    Case {
        name: "clippy::empty_loop",
        positive: "fn f() { loop {} }",
        negative: &[
            "fn f() { loop { work(); } }",
            "#[panic_handler] fn panic(_: &core::panic::PanicInfo<'_>) -> ! { loop {} }",
        ],
    },
    Case {
        name: "clippy::empty_enums",
        positive: "enum Empty {}",
        negative: &["enum Value { Unit }", "enum Cond { #[cfg(cond)] Variant }"],
    },
    Case {
        name: "clippy::empty_structs_with_brackets",
        positive: "struct Empty {}",
        negative: &["struct Empty;", "struct Value { item: u8 }"],
    },
    Case {
        name: "clippy::while_float",
        positive: "fn f() { while 2.0f64 < 3.0f64 {} }",
        negative: &["fn f() { while 2 < 3 {} }", "fn f(a: bool) { while a {} }"],
    },
    Case {
        name: "clippy::unused_rounding",
        positive: "fn f() { let x = 1.0f32.ceil(); }",
        negative: &["fn f() { let x = 1.3f32.ceil(); }", "fn f(x: FloatLike) { x.ceil(); }"],
    },
    Case {
        name: "clippy::string_lit_as_bytes",
        positive: r#"fn f() { let x = "ascii".as_bytes(); }"#,
        negative: &[
            r#"fn f() { let x = "café".as_bytes(); }"#,
            r#"fn f() { "ascii".as_bytes().match { b"a" => (), _ => () } }"#,
            r#"fn f() { "ascii".as_bytes() |> match { b"a" => (), _ => () } }"#,
            r#"fn f() { match "ascii".as_bytes() { b"a" => (), _ => () } }"#,
        ],
    },
    Case {
        name: "clippy::needless_as_bytes",
        positive: r#"fn f() { let x = "text".as_bytes().len(); }"#,
        negative: &[
            r#"fn f() { let x = "text".as_bytes().iter(); }"#,
            "fn f(x: Custom) { x.as_bytes().len(); }",
        ],
    },
    Case {
        name: "clippy::sliced_string_as_bytes",
        positive: r#"fn f() { let x = "text"[1..3].as_bytes(); }"#,
        negative: &[
            r#"fn f() { let x = "text"[..].as_bytes(); }"#,
            r#"fn f() { let x = &"text".as_bytes()[1..3]; }"#,
        ],
    },
    Case {
        name: "clippy::bytes_count_to_len",
        positive: r#"fn f() { let x = "text".bytes().count(); }"#,
        negative: &[
            r#"fn f() { let x = "text".chars().count(); }"#,
            "fn f(x: Custom) { x.bytes().count(); }",
        ],
    },
    Case {
        name: "clippy::bytes_nth",
        positive: r#"fn f() { let x = "text".bytes().nth(2); }"#,
        negative: &[r#"fn f() { let x = "text".chars().nth(2); }"#],
    },
    Case {
        name: "clippy::needless_character_iteration",
        positive: r#"fn f() { let x = "text".chars().all(|c| c.is_ascii()); }"#,
        negative: &[
            r#"fn f() { let x = "text".chars().any(|c| c.is_ascii()); }"#,
            r#"fn f() { let x = "text".chars().all(|c| !c.is_ascii()); }"#,
        ],
    },
    Case {
        name: "clippy::string_lit_chars_any",
        positive: r#"fn f() { let x = "text".chars().any(|c| c == 't'); }"#,
        negative: &[
            r#"fn f() { let x = "text".contains('t'); }"#,
            r#"fn f(x: X) { x.chars().any(|c| c == 't'); }"#,
        ],
    },
    Case {
        name: "clippy::no_effect_replace",
        positive: r#"fn f() { let x = "text".replace("t", "t"); }"#,
        negative: &[
            r#"fn f() { let x = "text".replace("t", "T"); }"#,
            r#"fn f(x: Custom) { x.replace("t", "t"); }"#,
        ],
    },
    Case {
        name: "clippy::collapsible_str_replace",
        positive: r#"fn f() { let x = "text".replace('t', "Q").replace('x', "Q"); }"#,
        negative: &[
            r#"fn f() { let x = "text".replace('t', "Q").replace('x', "Z"); }"#,
            r#"fn f() { let x = "text".replace('t', "xx").replace('x', "xx"); }"#,
        ],
    },
    Case {
        name: "clippy::manual_ignore_case_cmp",
        positive: r#"fn f() { let x = "a".to_ascii_lowercase() == "B".to_ascii_lowercase(); }"#,
        negative: &[
            r#"fn f() { let x = "a".to_ascii_lowercase() == "B".to_ascii_uppercase(); }"#,
            r#"fn f() { let x = "a".to_ascii_lowercase() == "B".to_ascii_lowercase() + "c"; }"#,
        ],
    },
    Case {
        name: "clippy::is_digit_ascii_radix",
        positive: "fn f() { let x = 'a'.is_digit(16); }",
        negative: &["fn f() { let x = 'a'.is_digit(8); }", "fn f(x: Custom) { x.is_digit(16); }"],
    },
    Case {
        name: "clippy::to_digit_is_some",
        positive: "fn f() { let x = 'a'.to_digit(8).is_some(); }",
        negative: &["fn f() { let x = 'a'.to_digit(8).unwrap_or(0); }"],
    },
    Case {
        name: "clippy::let_unit_value",
        positive: "fn f() { let value = (); }",
        negative: &["fn f() { let _ = (); }", "fn f() { let value = (0,); }"],
    },
    Case {
        name: "clippy::unused_unit",
        positive: "fn f() -> () {}",
        negative: &["fn f() {}", "fn f() -> (u8,) { (0,) }"],
    },
    Case {
        name: "clippy::for_unbounded_range",
        positive: "fn f() { for x in 0.. { work(); } }",
        negative: &["fn f() { for x in 0..3 { work(); } }", "fn f() { for x in 0.. { break; } }"],
    },
    Case {
        name: "clippy::single_element_loop",
        positive: "fn f() { for x in &[0] { work(); } }",
        negative: &[
            "fn f() { for x in &[0, 1] { work(); } }",
            "fn f() { for x in &[0] { break; } }",
        ],
    },
    Case {
        name: "clippy::manual_str_repeat",
        positive: r#"fn f() { let x = ::std::iter::repeat("a").take(3).collect::<::std::string::String>(); }"#,
        negative: &[
            r#"fn f() { let x = ::std::iter::repeat("a").take(3).collect::<Vec<_>>(); }"#,
            r#"fn f() { let x = custom::iter::repeat("a").take(3).collect::<::std::string::String>(); }"#,
        ],
    },
    Case {
        name: "clippy::box_collection",
        positive: "type Str = ::std::boxed::Box<::std::string::String>;",
        negative: &[
            "type Str = ::std::boxed::Box<str>;",
            "type Str = other::boxed::Box<::std::string::String>;",
        ],
    },
];

pub(super) const COVERED: &[LintId] = &case_lints(&CASES);

#[test]
fn all_cases() {
    for case in &CASES {
        super::check(case.name, case.positive, case.negative);
    }
}
