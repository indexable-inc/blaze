use blaze_lint_defs::LintId;

#[test]
fn unit_return_before_using() {
    super::check("clippy::unused_unit", "fn f() -> () using alloc: Alloc<'_> {}",
        &["fn f() -> (u8,) using alloc: Alloc<'_> { (0,) }"]);
}

macro_rules! cases {
    ($($test:ident: $lint:literal, $yes:expr, [$($no:expr),+ $(,)?];)+) => {
        pub(super) const COVERED: &[LintId] = &[$(LintId::named($lint)),+];

        $(
            #[test]
            fn $test() {
                super::check($lint, $yes, &[$($no),+]);
            }
        )+
    };
}

cases! {
    cast_nan_to_int: "clippy::cast_nan_to_int",
        "fn f() -> u32 { ::std::primitive::f32::NAN as u32 }",
        ["fn f() -> f64 { ::std::primitive::f32::NAN as f64 }",
         "fn f() -> u32 { local::f32::NAN as u32 }"];
    ineffective_open_options: "clippy::ineffective_open_options",
        r#"fn f() { let _ = ::std::fs::OpenOptions::new().write(true).append(true).open("log"); }"#,
        [r#"fn f() { let _ = ::std::fs::OpenOptions::new().write(false).append(true).open("log"); }"#,
         r#"fn f() { let _ = ::std::fs::OpenOptions::new().write(true).append(true).append(false).open("log"); }"#];
    suspicious_open_options: "clippy::suspicious_open_options",
        r#"fn f() { let _ = ::std::fs::OpenOptions::new().write(true).create(true).open("log"); }"#,
        [r#"fn f() { let _ = ::std::fs::OpenOptions::new().write(true).create(true).truncate(false).open("log"); }"#,
         r#"fn f() { let _ = local::OpenOptions::new().write(true).create(true).open("log"); }"#];
    join_absolute_paths: "clippy::join_absolute_paths",
        r#"fn f() { let _ = ::std::path::Path::new("base").join("/override"); }"#,
        [r#"fn f() { let _ = ::std::path::Path::new("base").join("child"); }"#,
         r#"fn f() { let _ = local::Path::new("base").join("/override"); }"#];
    path_buf_push_overwrite: "clippy::path_buf_push_overwrite",
        r#"fn f() { let mut path = ::std::path::PathBuf::from("base"); path.push("/override"); }"#,
        [r#"fn f() { let mut path = ::std::path::PathBuf::from("base"); path.push("child"); }"#,
         r#"fn f() { local::PathBuf::from("base").push("/override"); }"#];
    manual_clear: "clippy::manual_clear",
        "fn f() { let mut values = ::std::vec::Vec::from([1, 2]); values.truncate(0); }",
        ["fn f() { let mut values = ::std::vec::Vec::from([1, 2]); values.truncate(1); }",
         "fn f() { let mut values = local::Vec::from([1, 2]); values.truncate(0); }"];
    double_ended_iterator_last: "clippy::double_ended_iterator_last",
        r#"fn f() { let _ = "text".chars().last(); }"#,
        [r#"fn f() { let _ = "text".chars().next_back(); }"#,
         r#"fn f() { let _ = "text".chars().map(|x| { log(x); x }).last(); }"#];
    by_ref_peekable_peek: "clippy::by_ref_peekable_peek",
        r#"fn f() { let mut iter = "text".chars(); let _ = iter.by_ref().peekable().peek(); }"#,
        [r#"fn f() { let mut iter = "text".chars(); iter.by_ref().peekable().next(); }"#,
         r#"fn f() { let mut iter = "text".chars().peekable(); iter.peek(); }"#];
    missing_transmute_annotations: "clippy::missing_transmute_annotations",
        "unsafe fn f(value: i32) -> u32 { unsafe { ::std::mem::transmute(value) } }",
        ["unsafe fn f(value: i32) -> u32 { unsafe { ::std::mem::transmute::<i32, u32>(value) } }",
         "fn f(value: i32) -> u32 { local::transmute(value) }"];
    repeat_vec_with_capacity: "clippy::repeat_vec_with_capacity",
        "fn f() { let _: Vec<Vec<u8>> = ::std::vec![::std::vec::Vec::with_capacity(8); 4]; }",
        ["fn f() { let _: Vec<Vec<u8>> = ::std::vec![::std::vec::Vec::with_capacity(8); 1]; }",
         "fn f() { let _: Vec<Vec<u8>> = ::std::vec![::std::vec::Vec::new(); 4]; }"];
    rc_clone_in_vec_init: "clippy::rc_clone_in_vec_init",
        "fn f() { let _ = ::std::vec![::std::rc::Rc::new(1); 4]; }",
        ["fn f() { let _ = ::std::vec![::std::rc::Rc::new(1); 1]; }",
         "fn f() { let _ = ::std::vec![::std::rc::Rc::new(1), ::std::rc::Rc::new(1)]; }"];
    else_formatting: "clippy::suspicious_else_formatting",
        "fn f(c: bool) { if c {} else\n\n { work(); } }",
        ["fn f(c: bool) { if c {} else { work(); } }",
         "fn f(c: bool) { if c {}\nelse\n{ work(); } }",
         "fn f(c: bool) { if c {} else /* intentional */\n{ work(); } }"];
    unary_formatting: "clippy::suspicious_unary_op_formatting",
        "fn f(a: bool, b: bool) { if a &&! b {} }",
        ["fn f(a: bool, b: bool) { if a && !b {} }",
         "fn f(a: bool, b: bool) { if a &&!b {} }"];
    missing_else: "clippy::possible_missing_else",
        "fn f(a: bool, b: bool) { if a {} if b {} }",
        ["fn f(a: bool, b: bool) { if a {}\nif b {} }",
         "fn f(a: bool, b: bool) { if a {} else if b {} }"];
    multi_assignments: "clippy::multi_assignments",
        "fn f(mut a: (), mut b: u8) { a = b = 1; }",
        ["fn f(mut a: bool, b: u8) { a = b == 1; }",
         "fn f() { let a = 1; let b = a; }"];
    empty_loop: "clippy::empty_loop", "fn f() { loop {} }",
        ["fn f() { loop { work(); } }",
         "#[panic_handler] fn panic(_: &core::panic::PanicInfo<'_>) -> ! { loop {} }"];
    empty_enum: "clippy::empty_enums", "enum Empty {}",
        ["enum Value { Unit }", "enum Cond { #[cfg(cond)] Variant }"];
    empty_struct: "clippy::empty_structs_with_brackets", "struct Empty {}",
        ["struct Empty;", "struct Value { item: u8 }"];
    while_float: "clippy::while_float", "fn f() { while 2.0f64 < 3.0f64 {} }",
        ["fn f() { while 2 < 3 {} }", "fn f(a: bool) { while a {} }"];
    unused_rounding: "clippy::unused_rounding", "fn f() { let x = 1.0f32.ceil(); }",
        ["fn f() { let x = 1.3f32.ceil(); }", "fn f(x: FloatLike) { x.ceil(); }"];
    string_as_bytes: "clippy::string_lit_as_bytes", r#"fn f() { let x = "ascii".as_bytes(); }"#,
        [r#"fn f() { let x = "café".as_bytes(); }"#,
         r#"fn f() { "ascii".as_bytes().match { b"a" => (), _ => () } }"#,
         r#"fn f() { "ascii".as_bytes() |> match { b"a" => (), _ => () } }"#,
         r#"fn f() { match "ascii".as_bytes() { b"a" => (), _ => () } }"#];
    needless_as_bytes: "clippy::needless_as_bytes",
        r#"fn f() { let x = "text".as_bytes().len(); }"#,
        [r#"fn f() { let x = "text".as_bytes().iter(); }"#,
         "fn f(x: Custom) { x.as_bytes().len(); }"];
    sliced_string_as_bytes: "clippy::sliced_string_as_bytes",
        r#"fn f() { let x = "text"[1..3].as_bytes(); }"#,
        [r#"fn f() { let x = "text"[..].as_bytes(); }"#,
         r#"fn f() { let x = &"text".as_bytes()[1..3]; }"#];
    bytes_count: "clippy::bytes_count_to_len",
        r#"fn f() { let x = "text".bytes().count(); }"#,
        [r#"fn f() { let x = "text".chars().count(); }"#,
         "fn f(x: Custom) { x.bytes().count(); }"];
    bytes_nth: "clippy::bytes_nth", r#"fn f() { let x = "text".bytes().nth(2); }"#,
        [r#"fn f() { let x = "text".chars().nth(2); }"#];
    needless_character_iteration: "clippy::needless_character_iteration",
        r#"fn f() { let x = "text".chars().all(|c| c.is_ascii()); }"#,
        [r#"fn f() { let x = "text".chars().any(|c| c.is_ascii()); }"#,
         r#"fn f() { let x = "text".chars().all(|c| !c.is_ascii()); }"#];
    string_chars_any: "clippy::string_lit_chars_any",
        r#"fn f() { let x = "text".chars().any(|c| c == 't'); }"#,
        [r#"fn f() { let x = "text".contains('t'); }"#,
         r#"fn f(x: X) { x.chars().any(|c| c == 't'); }"#];
    no_effect_replace: "clippy::no_effect_replace",
        r#"fn f() { let x = "text".replace("t", "t"); }"#,
        [r#"fn f() { let x = "text".replace("t", "T"); }"#,
         r#"fn f(x: Custom) { x.replace("t", "t"); }"#];
    collapsible_replace: "clippy::collapsible_str_replace",
        r#"fn f() { let x = "text".replace('t', "Q").replace('x', "Q"); }"#,
        [r#"fn f() { let x = "text".replace('t', "Q").replace('x', "Z"); }"#,
         r#"fn f() { let x = "text".replace('t', "xx").replace('x', "xx"); }"#];
    ignore_case_cmp: "clippy::manual_ignore_case_cmp",
        r#"fn f() { let x = "a".to_ascii_lowercase() == "B".to_ascii_lowercase(); }"#,
        [r#"fn f() { let x = "a".to_ascii_lowercase() == "B".to_ascii_uppercase(); }"#,
         r#"fn f() { let x = "a".to_ascii_lowercase() == "B".to_ascii_lowercase() + "c"; }"#];
    digit_ascii_radix: "clippy::is_digit_ascii_radix",
        "fn f() { let x = 'a'.is_digit(16); }",
        ["fn f() { let x = 'a'.is_digit(8); }", "fn f(x: Custom) { x.is_digit(16); }"];
    to_digit_is_some: "clippy::to_digit_is_some",
        "fn f() { let x = 'a'.to_digit(8).is_some(); }",
        ["fn f() { let x = 'a'.to_digit(8).unwrap_or(0); }"];
    let_unit: "clippy::let_unit_value", "fn f() { let value = (); }",
        ["fn f() { let _ = (); }", "fn f() { let value = (0,); }"];
    unused_unit: "clippy::unused_unit", "fn f() -> () {}",
        ["fn f() {}", "fn f() -> (u8,) { (0,) }"];
    for_unbounded: "clippy::for_unbounded_range", "fn f() { for x in 0.. { work(); } }",
        ["fn f() { for x in 0..3 { work(); } }", "fn f() { for x in 0.. { break; } }"];
    single_element_loop: "clippy::single_element_loop", "fn f() { for x in &[0] { work(); } }",
        ["fn f() { for x in &[0, 1] { work(); } }", "fn f() { for x in &[0] { break; } }"];
    manual_str_repeat: "clippy::manual_str_repeat",
        r#"fn f() { let x = ::std::iter::repeat("a").take(3).collect::<::std::string::String>(); }"#,
        [r#"fn f() { let x = ::std::iter::repeat("a").take(3).collect::<Vec<_>>(); }"#,
         r#"fn f() { let x = custom::iter::repeat("a").take(3).collect::<::std::string::String>(); }"#];
    box_collection: "clippy::box_collection",
        "type Str = ::std::boxed::Box<::std::string::String>;",
        ["type Str = ::std::boxed::Box<str>;", "type Str = other::boxed::Box<::std::string::String>;"];
}
