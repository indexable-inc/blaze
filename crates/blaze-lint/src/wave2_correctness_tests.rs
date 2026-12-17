use super::check;
use blaze_lint_defs::LintId;

pub(super) const COVERED: &[LintId] = &[
    LintId::named("clippy::async_yields_async"),
    LintId::named("clippy::option_env_unwrap"),
    LintId::named("clippy::uninit_assumed_init"),
    LintId::named("clippy::mem_replace_with_uninit"),
    LintId::named("clippy::non_octal_unix_permissions"),
    LintId::named("clippy::mistyped_literal_suffixes"),
    LintId::named("clippy::modulo_one"),
    LintId::named("clippy::unit_cmp"),
    LintId::named("clippy::suspicious_splitn"),
    LintId::named("clippy::iterator_step_by_zero"),
    LintId::named("clippy::iter_skip_zero"),
    LintId::named("clippy::possible_missing_comma"),
    LintId::named("clippy::min_max"),
    LintId::named("clippy::panicking_overflow_checks"),
    LintId::named("clippy::nonsensical_open_options"),
    LintId::named("clippy::vec_resize_to_zero"),
    LintId::named("clippy::mut_from_ref"),
    LintId::named("clippy::match_str_case_mismatch"),
    LintId::named("clippy::transmuting_null"),
    LintId::named("clippy::transmute_null_to_fn"),
    LintId::named("clippy::wrong_transmute"),
    LintId::named("clippy::invisible_characters"),
    LintId::named("clippy::eager_transmute"),
    LintId::named("clippy::unit_hash"),
    LintId::named("clippy::invalid_regex"),
    LintId::named("clippy::derive_ord_xor_partial_ord"),
    LintId::named("clippy::derived_hash_with_manual_eq"),
    LintId::named("clippy::enum_clike_unportable_variant"),
    LintId::named("clippy::impl_hash_borrow_with_str_and_bytes"),
    LintId::named("clippy::inherent_to_string_shadow_display"),
    LintId::named("clippy::recursive_format_impl"),
    LintId::named("clippy::serde_api_misuse"),
    LintId::named("clippy::print_in_format_impl"),
];

#[test]
fn paired_impls() {
    check("clippy::derived_hash_with_manual_eq",
        "#[derive(Hash)] #[blaze::reflect] struct T; impl ::core::cmp::PartialEq for T {}", &[
            "#[blaze::reflect] struct T; impl ::core::cmp::PartialEq for T {}",
        ]);
    check("clippy::derive_ord_xor_partial_ord",
        "#[derive(Ord)] struct T; impl ::core::cmp::PartialOrd for T {}", &[
            "#[derive(Ord)] struct T; impl ::core::cmp::PartialOrd for U {}",
        ]);
    check("clippy::derived_hash_with_manual_eq",
        "impl ::core::cmp::PartialEq for T {} #[derive(Hash)] struct T;", &[
            "#[derive(Hash, PartialEq)] struct T;",
        ]);
    check("clippy::impl_hash_borrow_with_str_and_bytes",
        "impl ::core::borrow::Borrow<str> for T {} impl ::core::borrow::Borrow<[u8]> for T {}", &[
            "impl ::core::borrow::Borrow<str> for T {} impl ::core::borrow::Borrow<[u8]> for U {}",
        ]);
    check("clippy::inherent_to_string_shadow_display",
        "impl ::core::fmt::Display for T {} impl T { fn to_string(&self) -> String { todo!() } }", &[
            "impl ::core::fmt::Display for T {} impl U { fn to_string(&self) -> String { todo!() } }",
        ]);
}

#[test]
fn unportable_discriminants() {
    check("clippy::enum_clike_unportable_variant", "enum T { A = 0x8000_0000 }", &[
        "enum T { A = -0x8000_0000 }",
        "#[repr(u32)] enum T { A = 0x8000_0000 }",
        "#[repr(usize)] enum T { A = 0x8000_0000 }",
    ]);
}

#[test]
fn impl_bodies() {
    check("clippy::recursive_format_impl",
        "impl ::core::fmt::Display for T { fn fmt(&self, f: F) { ::core::write!(f, \"{}\", self); } }", &[
            "impl ::core::fmt::Display for T { fn fmt(&self, f: F) { ::core::write!(f, \"{:?}\", self); } }",
        ]);
    check("clippy::print_in_format_impl",
        "impl ::core::fmt::Debug for T { fn fmt(&self, f: F) { ::std::println!(\"debug\"); } }", &[
            "impl ::core::fmt::Debug for T { fn other(&self) { ::std::println!(\"debug\"); } }",
        ]);
    check("clippy::serde_api_misuse",
        "impl<'de> ::serde::de::Visitor<'de> for T { fn visit_string(self, s: String) {} }", &[
            "impl<'de> ::serde::de::Visitor<'de> for T { fn visit_string(self, s: String) {} fn visit_str(self, s: &str) {} }",
        ]);
}

#[test]
fn invalid_regex() {
    check("clippy::invalid_regex", r#"fn f() { let _ = ::regex::Regex::new(r"(foo"); }"#, &[
        r#"fn f() { let _ = ::regex::Regex::new(r"(foo)"); }"#,
        r#"fn f() { let _ = ::regex::Regex::new(r"[(]"); }"#,
        r#"fn f() { let _ = ::regex::Regex::new(r"\("); }"#,
        r#"fn f() { let _ = ::regex::Regex::new(r"(?x) # ("); }"#,
        r#"fn f() { let _ = regex::Regex::new("("); }"#,
        r#"fn f() { let _ = fixtures::regex::Regex::new("("); }"#,
    ]);
    check("clippy::invalid_regex", r#"fn f() { let _ = ::regex::bytes::Regex::new("[a-z"); }"#, &[
        r#"fn f() { let _ = ::regex::bytes::Regex::new("[a-z]"); }"#,
        r#"fn f() { let _ = ::regex::bytes::Regex::new(pattern); }"#,
    ]);
    check("clippy::invalid_regex", r#"fn f() { let _ = ::regex::Regex::new("*abc"); }"#, &[
        r#"fn f() { let _ = ::regex::Regex::new("a*bc"); }"#,
    ]);
}

#[test]
fn wrong_transmute() {
    check("clippy::wrong_transmute",
        "unsafe fn f(x: f64) -> *const u8 { ::core::mem::transmute::<::core::primitive::f64, *const u8>(x) }", &[
            "unsafe fn f(x: f64) -> u64 { ::core::mem::transmute::<::core::primitive::f64, u64>(x) }",
            "unsafe fn f(x: usize) -> *const u8 { ::core::mem::transmute::<::core::primitive::usize, *const u8>(x) }",
            "unsafe fn f(x: f64) -> *const u8 { custom::mem::transmute::<::core::primitive::f64, *const u8>(x) }",
        ]);
}

#[test]
fn unit_hash() {
    check("clippy::unit_hash",
        "fn f(h: &mut impl ::core::hash::Hasher) { ::core::hash::Hash::hash(&(), h); }", &[
            "fn f(h: &mut impl ::core::hash::Hasher) { ::core::hash::Hash::hash(&1u8, h); }",
            "fn f(h: &mut State) { custom::hash::Hash::hash(&(), h); }",
        ]);
}

#[test]
fn eager_transmute() {
    check("clippy::eager_transmute",
        "unsafe fn f(x: u8) -> Option<i8> { false.then_some(::core::mem::transmute(x)) }", &[
            "unsafe fn f(x: u8) -> Option<i8> { false.then(|| ::core::mem::transmute(x)) }",
            "fn f(x: u8) -> Option<i8> { false.then_some(custom::mem::transmute(x)) }",
            "fn f(x: u8) -> Option<i8> { other.then_some(::core::mem::transmute(x)) }",
        ]);
}

#[test]
fn invisible_characters() {
    check("clippy::invisible_characters", "const S: &str = r#\"ab\u{200b}cd\"#;", &[
        "const S: &str = \"ab\\u{200b}cd\";",
        "const S: &str = r#\"ab cd\"#;",
        "const C: char = '\u{200b}';",
    ]);
}

#[test]
fn async_yields_async() {
    check("clippy::async_yields_async", "fn f() { let _ = async { async move {} }; }", &[
        "fn f() { let _ = async { async {}.await }; }",
        "fn f() { let _ = async { async {}; }; }",
    ]);
}

#[test]
fn option_env_unwrap() {
    check("clippy::option_env_unwrap", "fn f() { ::core::option_env!(\"X\").unwrap(); }", &[
        "fn f() { ::core::option_env!(\"X\").unwrap_or(\"default\"); }",
        "fn f() { option_env!(\"X\").unwrap(); }",
    ]);
}

#[test]
fn uninit_assumed_init() {
    check("clippy::uninit_assumed_init",
        "unsafe fn f() -> u8 { ::core::mem::MaybeUninit::<::core::primitive::u8>::uninit().assume_init() }", &[
            "unsafe fn f() -> () { ::core::mem::MaybeUninit::<()>::uninit().assume_init() }",
            "unsafe fn f() -> u8 { ::core::mem::MaybeUninit::<u8>::new(1).assume_init() }",
            "unsafe fn f() -> u8 { custom::MaybeUninit::<u8>::uninit().assume_init() }",
            "unsafe fn f<u8>() -> u8 { ::core::mem::MaybeUninit::<u8>::uninit().assume_init() }",
        ]);
}

#[test]
fn uninit_read_in_match_arm() {
    check("clippy::uninit_assumed_init",
        "unsafe fn f() -> u8 { match () { () => ::core::mem::MaybeUninit::<::core::primitive::u8>::uninit().assume_init_read() } }",
        &[
            "unsafe fn f() -> u8 { ::core::mem::MaybeUninit::<::core::primitive::u8>::new(0).assume_init_read() }",
            "unsafe fn f() -> () { ::core::mem::MaybeUninit::<()>::uninit().assume_init_read() }",
        ]);
}

#[test]
fn uninit_reference_is_invalid_regardless_of_pointee() {
    check("clippy::uninit_assumed_init",
        "unsafe fn f<T>() { let _ = ::core::mem::MaybeUninit::<&mut T,>::uninit().assume_init(); }",
        &[
            "unsafe fn f<T>(x: &T) { let _ = ::core::mem::MaybeUninit::<&T>::new(x).assume_init(); }",
            "unsafe fn f<T>() { let _ = ::core::mem::MaybeUninit::<&T>::uninit().as_ptr(); }",
        ]);
}

#[test]
fn mem_replace_with_uninit() {
    check("clippy::mem_replace_with_uninit",
        "unsafe fn f(x: &mut u8) { ::core::mem::replace(x, ::core::mem::uninitialized()); }", &[
            "fn f(x: &mut u8) { ::core::mem::replace(x, 0); }",
            "unsafe fn f(x: &mut u8) { other::mem::replace(x, ::core::mem::uninitialized()); }",
        ]);
}

#[test]
fn non_octal_unix_permissions() {
    check("clippy::non_octal_unix_permissions",
        "fn f() -> ::std::fs::Permissions { <::std::fs::Permissions as ::std::os::unix::fs::PermissionsExt>::from_mode(644) }", &[
            "fn f() -> ::std::fs::Permissions { <::std::fs::Permissions as ::std::os::unix::fs::PermissionsExt>::from_mode(0o644) }",
            "fn f() -> Custom { <Custom as ::std::os::unix::fs::PermissionsExt>::from_mode(644) }",
            "fn f() { let _ = custom::PermissionsExt::from_mode(644); }",
        ]);
}

#[test]
fn mistyped_literal_suffixes() {
    check("clippy::mistyped_literal_suffixes", "const N: u16 = 10_8;", &[
        "const N: u8 = 10_u8;",
        "const N: u32 = 4096_8;",
        "const N: u16 = 1_000;",
    ]);
}

#[test]
fn modulo_one() {
    check("clippy::modulo_one", "fn f() { let _ = 13 % 1; }", &[
        "fn f() { let _ = 13 % 2; }",
        "fn f(x: Wrapped) { let _ = x % 1; }",
        "fn f() { let _ = 13 % 1.max(2); }",
    ]);
}

#[test]
fn unit_cmp() {
    check("clippy::unit_cmp", "fn f() -> bool { () == () }", &[
        "fn f() -> bool { make() == () }",
        "fn f() -> bool { (1,) == (1,) }",
    ]);
}

#[test]
fn suspicious_splitn() {
    check("clippy::suspicious_splitn", "fn f() { let _ = \"abc\".splitn(1, ':'); }", &[
        "fn f() { let _ = \"abc\".splitn(2, ':'); }",
        "fn f() { let _ = \"\".splitn(1, ':'); }",
        "fn f() { let _ = \"\\\n\".splitn(1, ':'); }",
        "fn f(x: Custom) { let _ = x.splitn(1, ':'); }",
    ]);
}

#[test]
fn iterator_step_by_zero() {
    check("clippy::iterator_step_by_zero", "fn f() { let _ = ::core::iter::Iterator::step_by((0..4), 0); }", &[
        "fn f() { let _ = ::core::iter::Iterator::step_by((0..4), 2); }",
        "fn f() { let _ = custom::Iterator::step_by((0..4), 0); }",
    ]);
}

#[test]
fn iter_skip_zero() {
    check("clippy::iter_skip_zero", "fn f() { let _ = ::core::iter::Iterator::skip((0..4), 0); }", &[
        "fn f() { let _ = ::core::iter::Iterator::skip((0..4), 2); }",
        "fn f() { let _ = custom::Iterator::skip((0..4), 0); }",
    ]);
}

#[test]
fn possible_missing_comma() {
    check("clippy::possible_missing_comma", "fn f() { let _ = [\n    3\n    -2,\n]; }", &[
        "fn f() { let _ = [\n    3,\n    -2,\n]; }",
        "fn f() { let _ = [\n    3\n        - 2,\n]; }",
        "fn f() { let _ = [3 - 2]; }",
    ]);
}

#[test]
fn min_max() {
    check("clippy::min_max",
        "fn f(x: u8) -> u8 { ::core::cmp::min(1, ::core::cmp::max(3, x)) }", &[
            "fn f(x: u8) -> u8 { ::core::cmp::min(3, ::core::cmp::max(1, x)) }",
            "fn f(x: u8) -> u8 { ::core::cmp::min(1, custom::cmp::max(3, x)) }",
        ]);
}

#[test]
fn panicking_overflow_checks() {
    check("clippy::panicking_overflow_checks", "fn f() { if 250u8 + 10u8 < 250u8 {} }", &[
        "fn f() { if 250u8.checked_add(10u8).is_none() {} }",
        "fn f() { if 1i32 + 2i32 < 1i32 {} }",
        "fn f() { if 1u8 + 2u8 < 4u8 {} }",
    ]);
}

#[test]
fn nonsensical_open_options() {
    check("clippy::nonsensical_open_options",
        "fn f() { let _ = ::std::fs::OpenOptions::new().append(true).truncate(true).open(\"x\"); }", &[
            "fn f() { let _ = ::std::fs::OpenOptions::new().append(true).truncate(false).open(\"x\"); }",
            "fn f() { let _ = custom::fs::OpenOptions::new().append(true).truncate(true).open(\"x\"); }",
        ]);
}

#[test]
fn vec_resize_to_zero() {
    check("clippy::vec_resize_to_zero", "fn f() { ::std::vec::Vec::with_capacity(2).resize(0, 7); }", &[
        "fn f() { ::std::vec::Vec::with_capacity(2).resize(7, 0); }",
        "fn f() { ::std::vec::Vec::new().resize(0, \"value\"); }",
        "fn f() { custom::vec::Vec::new().resize(0, 7); }",
    ]);
}

#[test]
fn mut_from_ref() {
    check("clippy::mut_from_ref", "unsafe fn f(x: &u8) -> &mut u8 { panic!() }", &[
        "unsafe fn f(x: &mut u8) -> &mut u8 { x }",
        "unsafe fn f(x: &u8) -> &'static mut u8 { panic!() }",
        "fn f(x: &u8) -> &mut u8 { panic!() }",
    ]);
}

#[test]
fn match_str_case_mismatch() {
    for positive in [
        r#"fn f() { "Hi".to_ascii_lowercase().as_str().match { "Hi" => {}, _ => {} } }"#,
        r#"fn f() { "Hi".to_uppercase().as_str() |> match { "hi" => {}, _ => {} } }"#,
    ] {
        check("clippy::match_str_case_mismatch", positive, &[
            r#"fn f() { "Hi".to_ascii_lowercase().as_str().match { "hi" => {}, _ => {} } }"#,
            r#"fn f() { "Hi".to_uppercase().as_str() |> match { "HI" => {}, _ => {} } }"#,
            r#"fn f() { x.to_ascii_lowercase().as_str().match { "Hi" => {}, _ => {} } }"#,
        ]);
    }
    check("clippy::match_str_case_mismatch",
        "fn f() { match \"Hi\".to_ascii_lowercase().as_str() { \"Hi\" => {}, _ => {} } }", &[
            "fn f() { match \"Hi\".to_ascii_lowercase().as_str() { \"hi\" => {}, _ => {} } }",
            "fn f(x: Custom) { match x.to_ascii_lowercase().as_str() { \"Hi\" => {}, _ => {} } }",
        ]);
}

#[test]
fn transmuting_null() {
    check("clippy::transmuting_null",
        "unsafe fn f() -> &'static u8 { ::core::mem::transmute::<*const u8, &u8>(::core::ptr::null()) }", &[
            "unsafe fn f(x: *const u8) -> &'static u8 { ::core::mem::transmute::<*const u8, &u8>(x) }",
            "unsafe fn f() -> usize { ::core::mem::transmute::<*const u8, usize>(::core::ptr::null()) }",
        ]);
}

#[test]
fn transmute_null_to_fn() {
    check("clippy::transmute_null_to_fn",
        "unsafe fn f() -> fn() { ::core::mem::transmute::<usize, fn()>(0) }", &[
            "unsafe fn f() -> fn() { ::core::mem::transmute::<usize, fn()>(1) }",
            "unsafe fn f() -> *const u8 { ::core::mem::transmute::<usize, *const u8>(0) }",
        ]);
}
