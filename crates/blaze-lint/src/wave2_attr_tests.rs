use blaze_lint_defs::LintId;

#[test]
fn empty_line_before_comptime_item() {
    super::check("clippy::empty_line_after_outer_attr",
        "#[cold]\n\ncomptime fn schema() -> type { u8 }",
        &["#[cold]\ncomptime fn schema() -> type { u8 }", "fn f() { #[cfg(test)]\n\ncomptime {} }"]);
    super::check("clippy::empty_line_after_outer_attr",
        "#[blaze::reflect]\n\nmachine Transport {}",
        &["#[blaze::reflect]\nmachine Transport {}", "fn f() { #[cfg(test)]\n\nmachine(); }"]);
}

macro_rules! cases {
    ($($name:ident: $yes:expr, [$($no:expr),+ $(,)?];)+) => {
        pub(super) const COVERED: &[LintId] = &[
            $(LintId::named(concat!("clippy::", stringify!($name)))),+
        ];

        $(
            #[test]
            fn $name() {
                super::check(concat!("clippy::", stringify!($name)), $yes, &[$($no),+]);
            }
        )+
    };
}

cases! {
    deprecated_semver: "#[deprecated(since = \"tomorrow\")] fn f() {}",
        ["#[deprecated(since = \"1.2.3-rc.1\")] fn f() {}",
         "#[deprecated(since = \"TBD\")] fn f() {}",
         "#[deprecated(since = \"\\x31.2.3\")] fn f() {}"];
    inline_fn_without_body: "trait T { #[inline(always)] fn f(&self) -> &'static str; }",
        ["trait T { #[inline] fn f(&self) {} }", "extern \"C\" { fn f(); }"];
    useless_attribute: "#[allow(unused_variables)] extern crate core;",
        ["#[allow(unused_extern_crates)] extern crate core;",
         "#![allow(unused_variables)] extern crate core;"];
    deprecated_cfg_attr: "#[cfg_attr(rustfmt, rustfmt_skip)] fn f() {}",
        ["#[rustfmt::skip] fn f() {}", "#[cfg_attr(test, rustfmt::skip)] fn f() {}"];
    deprecated_clippy_cfg_attr: "#[cfg(feature = \"cargo-clippy\")] fn f() {}",
        ["#[cfg(clippy)] fn f() {}", "#[cfg(feature = \"my-cargo-clippy\")] fn f() {}"];
    unnecessary_clippy_cfg: "#[cfg_attr(clippy, allow(clippy::unwrap_used))] fn f() {}",
        ["#[cfg_attr(test, allow(clippy::unwrap_used))] fn f() {}",
         "#[cfg_attr(clippy, allow(unused_variables))] fn f() {}"];
    blanket_clippy_restriction_lints: "#![warn(clippy::restriction)] fn f() {}",
        ["#![allow(clippy::restriction)] fn f() {}", "#![warn(clippy::unwrap_used)] fn f() {}"];
    duplicated_attributes: "#[inline] #[inline] fn f() {}",
        ["#[inline] #[cold] fn f() {}", "#[doc = \"hi\"] #[doc = \"hi\"] fn f() {}"];
    empty_line_after_outer_attr: "#[cold]\n\nfn f() {}",
        ["#[cold]\nfn f() {}", "#![allow(unused)]\n\nfn f() {}"];
    repr_packed_without_abi: "#[repr(packed)] struct Bytes(u8);",
        ["#[repr(C, packed)] struct Bytes(u8);",
         "#[repr(C)] #[repr(packed)] struct Bytes(u8);"];
    non_minimal_cfg: "#[cfg(all(unix))] fn f() {}",
        ["#[cfg(unix)] fn f() {}", "#[cfg(all(unix, test))] fn f() {}"];
    ignore_without_reason: "#[test] #[ignore] fn f() {}",
        ["#[test] #[ignore = \"needs network\"] fn f() {}"];
    should_panic_without_expect: "#[test] #[should_panic] fn f() {}",
        ["#[test] #[should_panic(expected = \"bad input\")] fn f() {}"];
    format_in_format_args: "fn f() { ::std::println!(\"{}\", ::std::format!(\"{}\", 42)); }",
        ["fn f() { ::std::println!(\"{}\", 42); }",
         "fn f() { ::std::println!(\"{}\", wrapper(::std::format!(\"{}\", 42))); }"];
    println_empty_string: "fn f() { ::std::println!(\"\"); }",
        ["fn f() { ::std::println!(); }", "fn f() { ::std::println!(\"hello\"); }",
         "fn f() { local::std::println!(\"\"); }"];
    writeln_empty_string: "fn f() { ::core::writeln!(buf, \"\"); }",
        ["fn f() { ::core::writeln!(buf); }", "fn f() { ::core::writeln!(buf, \"hello\"); }"];
    print_literal: "fn f() { ::std::println!(\"{}\", \"hello\"); }",
        ["fn f() { ::std::println!(\"{}\", text); }"];
    write_literal: "fn f() { ::core::writeln!(buf, \"{}\", \"hello\"); }",
        ["fn f() { ::core::writeln!(buf, \"{}\", text); }"];
    print_with_newline: "fn f() { ::std::print!(\"\\n\"); }",
        ["fn f() { ::std::println!(); }", "fn f() { ::std::print!(\"\\n\\n\"); }"];
    write_with_newline: "fn f() { ::core::write!(buf, \"\\n\"); }",
        ["fn f() { ::core::writeln!(buf); }", "fn f() { ::core::write!(buf, \"\\n\\n\"); }"];
    useless_format: "fn f() { ::std::format!(\"{}\", \"hello\"); }",
        ["fn f() { ::std::format!(\"{}\", number); }"];
    assertions_on_constants: "fn f() { ::core::assert!(true); }",
        ["fn f() { ::core::assert!(ready); }", "fn f() { ::core::debug_assert!(false); }"];
}
