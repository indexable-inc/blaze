use blaze_lint_defs::LintId;

use crate::wave1_tests::{Case, case_lints};

#[test]
fn empty_line_before_comptime_item() {
    super::check("clippy::empty_line_after_outer_attr",
        "#[cold]\n\ncomptime fn schema() -> type { u8 }",
        &["#[cold]\ncomptime fn schema() -> type { u8 }", "fn f() { #[cfg(test)]\n\ncomptime {} }"]);
    super::check("clippy::empty_line_after_outer_attr",
        "#[blaze::reflect]\n\nmachine Transport {}",
        &["#[blaze::reflect]\nmachine Transport {}", "fn f() { #[cfg(test)]\n\nmachine(); }"]);
}

const CASES: [Case; 22] = [
    Case {
        name: "clippy::deprecated_semver",
        positive: "#[deprecated(since = \"tomorrow\")] fn f() {}",
        negative: &[
            "#[deprecated(since = \"1.2.3-rc.1\")] fn f() {}",
            "#[deprecated(since = \"TBD\")] fn f() {}",
            "#[deprecated(since = \"\\x31.2.3\")] fn f() {}",
        ],
    },
    Case {
        name: "clippy::inline_fn_without_body",
        positive: "trait T { #[inline(always)] fn f(&self) -> &'static str; }",
        negative: &["trait T { #[inline] fn f(&self) {} }", "extern \"C\" { fn f(); }"],
    },
    Case {
        name: "clippy::useless_attribute",
        positive: "#[allow(unused_variables)] extern crate core;",
        negative: &[
            "#[allow(unused_extern_crates)] extern crate core;",
            "#![allow(unused_variables)] extern crate core;",
        ],
    },
    Case {
        name: "clippy::deprecated_cfg_attr",
        positive: "#[cfg_attr(rustfmt, rustfmt_skip)] fn f() {}",
        negative: &["#[rustfmt::skip] fn f() {}", "#[cfg_attr(test, rustfmt::skip)] fn f() {}"],
    },
    Case {
        name: "clippy::deprecated_clippy_cfg_attr",
        positive: "#[cfg(feature = \"cargo-clippy\")] fn f() {}",
        negative: &["#[cfg(clippy)] fn f() {}", "#[cfg(feature = \"my-cargo-clippy\")] fn f() {}"],
    },
    Case {
        name: "clippy::unnecessary_clippy_cfg",
        positive: "#[cfg_attr(clippy, allow(clippy::unwrap_used))] fn f() {}",
        negative: &[
            "#[cfg_attr(test, allow(clippy::unwrap_used))] fn f() {}",
            "#[cfg_attr(clippy, allow(unused_variables))] fn f() {}",
        ],
    },
    Case {
        name: "clippy::blanket_clippy_restriction_lints",
        positive: "#![warn(clippy::restriction)] fn f() {}",
        negative: &[
            "#![allow(clippy::restriction)] fn f() {}",
            "#![warn(clippy::unwrap_used)] fn f() {}",
        ],
    },
    Case {
        name: "clippy::duplicated_attributes",
        positive: "#[inline] #[inline] fn f() {}",
        negative: &["#[inline] #[cold] fn f() {}", "#[doc = \"hi\"] #[doc = \"hi\"] fn f() {}"],
    },
    Case {
        name: "clippy::empty_line_after_outer_attr",
        positive: "#[cold]\n\nfn f() {}",
        negative: &["#[cold]\nfn f() {}", "#![allow(unused)]\n\nfn f() {}"],
    },
    Case {
        name: "clippy::repr_packed_without_abi",
        positive: "#[repr(packed)] struct Bytes(u8);",
        negative: &[
            "#[repr(C, packed)] struct Bytes(u8);",
            "#[repr(C)] #[repr(packed)] struct Bytes(u8);",
        ],
    },
    Case {
        name: "clippy::non_minimal_cfg",
        positive: "#[cfg(all(unix))] fn f() {}",
        negative: &["#[cfg(unix)] fn f() {}", "#[cfg(all(unix, test))] fn f() {}"],
    },
    Case {
        name: "clippy::ignore_without_reason",
        positive: "#[test] #[ignore] fn f() {}",
        negative: &["#[test] #[ignore = \"needs network\"] fn f() {}"],
    },
    Case {
        name: "clippy::should_panic_without_expect",
        positive: "#[test] #[should_panic] fn f() {}",
        negative: &["#[test] #[should_panic(expected = \"bad input\")] fn f() {}"],
    },
    Case {
        name: "clippy::format_in_format_args",
        positive: "fn f() { ::std::println!(\"{}\", ::std::format!(\"{}\", 42)); }",
        negative: &[
            "fn f() { ::std::println!(\"{}\", 42); }",
            "fn f() { ::std::println!(\"{}\", wrapper(::std::format!(\"{}\", 42))); }",
        ],
    },
    Case {
        name: "clippy::println_empty_string",
        positive: "fn f() { ::std::println!(\"\"); }",
        negative: &[
            "fn f() { ::std::println!(); }",
            "fn f() { ::std::println!(\"hello\"); }",
            "fn f() { local::std::println!(\"\"); }",
        ],
    },
    Case {
        name: "clippy::writeln_empty_string",
        positive: "fn f() { ::core::writeln!(buf, \"\"); }",
        negative: &[
            "fn f() { ::core::writeln!(buf); }",
            "fn f() { ::core::writeln!(buf, \"hello\"); }",
        ],
    },
    Case {
        name: "clippy::print_literal",
        positive: "fn f() { ::std::println!(\"{}\", \"hello\"); }",
        negative: &["fn f() { ::std::println!(\"{}\", text); }"],
    },
    Case {
        name: "clippy::write_literal",
        positive: "fn f() { ::core::writeln!(buf, \"{}\", \"hello\"); }",
        negative: &["fn f() { ::core::writeln!(buf, \"{}\", text); }"],
    },
    Case {
        name: "clippy::print_with_newline",
        positive: "fn f() { ::std::print!(\"\\n\"); }",
        negative: &["fn f() { ::std::println!(); }", "fn f() { ::std::print!(\"\\n\\n\"); }"],
    },
    Case {
        name: "clippy::write_with_newline",
        positive: "fn f() { ::core::write!(buf, \"\\n\"); }",
        negative: &[
            "fn f() { ::core::writeln!(buf); }",
            "fn f() { ::core::write!(buf, \"\\n\\n\"); }",
        ],
    },
    Case {
        name: "clippy::useless_format",
        positive: "fn f() { ::std::format!(\"{}\", \"hello\"); }",
        negative: &["fn f() { ::std::format!(\"{}\", number); }"],
    },
    Case {
        name: "clippy::assertions_on_constants",
        positive: "fn f() { ::core::assert!(true); }",
        negative: &[
            "fn f() { ::core::assert!(ready); }",
            "fn f() { ::core::debug_assert!(false); }",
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
