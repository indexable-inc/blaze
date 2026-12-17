//! Tests of the derived facts (READINESS 1f, prompt W5), by their stated answers only; nothing
//! runs pkg-config, sw_vers or a compiler.
//!
//! pkg-config 0.29.2's source is the spec for its answers:
//! - pkg.c, `internal_get_package`, for a module with no `.pc` file:
//!   `Package %s was not found in the pkg-config search path.` /
//!   ``Perhaps you should add the directory containing `%s.pc'`` /
//!   `to the PKG_CONFIG_PATH environment variable`;
//! - pkg.c, the command line's modules being the requirements of the `virtual:world` package:
//!   `Package '%s', required by '%s', not found` with `virtual:world`;
//! - main.c: "Error printing is determined as follows: for --exists, --*-version, --list-all
//!   and no options at all, it's off by default and --print-errors will turn it on; for all
//!   other output options, it's on by default"; `--version` prints `VERSION` and exits 0 before
//!   any module is read; no package names prints `Must specify package names on the command line`
//!   and exits 1 (even with `--exists`); a module not found exits 1.
//! - parse.c, `parse_module_list`: comparison operators are `=`, `<`, `<=`, `>`, `>=`, `!=`;
//!   modules are separated by whitespace or commas, in single-arg or split-arg form, and repeated
//!   modules are not deduplicated.
//!
//! Expected from `lanecheck.sh blaze-build-script test facts`:
//! `test blaze-build-script: exit 0; 15 passed, 0 failed`.

use crate::tests::Required;
use blaze_own::Alloc;

use crate::guarded::GuardedString;
use crate::facts::{Fact, FactAnswer, FactRefused, Pins, answer, question, subject};

const PINS: Pins<'static> = Pins {
    clang_version_text: "clang version 23.1.4\nTarget: aarch64-apple-darwin\nThread model: posix\nInstalledDir: /usr/bin\n",
    macos_product_version: "26.1",
    macos_build_version: "25B78",
};

/// The not-found message of pkg-config 0.29.2 for `module` (the module doc's quotes).
fn message(module: &str) -> GuardedString<'static> {
    let mut out = GuardedString::new_in(Alloc::global());
    for piece in [
        "Package ",
        module,
        " was not found in the pkg-config search path.\nPerhaps you should add the directory containing `",
        module,
        ".pc'\nto the PKG_CONFIG_PATH environment variable\nPackage '",
        module,
        "', required by 'virtual:world', not found\n",
    ] {
        out.push_str(piece);
    }
    out
}

fn ask<'s>(program: &'s str, args: &'s [&'s str]) -> FactAnswer<'static> {
    let fact = question(program, args).required("a derived fact");
    answer(&fact, &PINS, Alloc::global()).required("answered")
}

/// libusb1-sys 0.7.0's build.rs, in order: `pkg-config --libs --cflags libusb-1.0` (with
/// `PKG_CONFIG_ALLOW_SYSTEM_*` set, which changes nothing when no `.pc` exists), then
/// `--modversion libusb-1.0`, then (the vendored path) `--libs --cflags libudev`. Each must
/// exit 1 with the message naming exactly that module, so the script takes the vendored path.
/// A fact that answered 0 (or named another module) fails here.
#[test]
fn facts_libusb_queries_are_not_found() {
    let queries: [(&[&str], &str); 3] = [
        (&["--libs", "--cflags", "libusb-1.0"], "libusb-1.0"),
        (&["--modversion", "libusb-1.0"], "libusb-1.0"),
        (&["--libs", "--cflags", "libudev"], "libudev"),
    ];
    for (args, module) in queries {
        let got = ask("/usr/bin/pkg-config", args);
        assert_eq!(got.code, 1, "{args:?}");
        assert_eq!(got.stdout.as_str(), "", "{args:?}");
        assert_eq!(got.stderr.as_str(), message(module).as_str(), "{args:?}");
    }
}

/// Two modules: one message each, in the order named; `pkgconf` answers as `pkg-config`.
#[test]
fn facts_pkg_config_two_modules_in_order() {
    let got = ask("pkgconf", &["--static", "--libs", "zlib", "openssl"]);
    let mut want = message("zlib");
    want.push_str(message("openssl").as_str());
    assert_eq!((got.code, got.stderr.as_str()), (1, want.as_str()));
}

/// main.c: `--exists` is silent unless `--print-errors`; the code is 1 either way.
#[test]
fn facts_pkg_config_exists_is_silent_without_print_errors() {
    let silent = ask("pkg-config", &["--exists", "libusb-1.0"]);
    assert_eq!((silent.code, silent.stderr.as_str()), (1, ""));
    let loud = ask("pkg-config", &["--exists", "--print-errors", "libusb-1.0"]);
    assert_eq!((loud.code, loud.stderr.as_str()), (1, message("libusb-1.0").as_str()));
}

/// `--version` is the stated fixed string, exit 0.
#[test]
fn facts_pkg_config_version() {
    let got = ask("pkg-config", &["--version"]);
    assert_eq!((got.code, got.stdout.as_str(), got.stderr.as_str()), (0, "0.29.2\n", ""));
}

/// An argument the fact does not know is refused naming it, never answered as "not found".
#[test]
fn facts_pkg_config_unknown_flag_is_refused_by_name() {
    let args: &[&str] = &["--frobnicate", "libusb-1.0"];
    let fact = question("pkg-config", args).required("pkg-config is always a fact question");
    let refused = answer(&fact, &PINS, Alloc::global()).expect_err("refused");
    assert_eq!(refused, FactRefused::PkgConfigArgs { arg: GuardedString::from_str_in("--frobnicate", Alloc::global()) });
}

fn refuse(args: &[&str]) -> FactRefused<'static> {
    let fact = question("pkg-config", args).required("pkg-config is always a fact question");
    answer(&fact, &PINS, Alloc::global()).expect_err("refused")
}

/// 0-arg `pkg-config` (as `openssl-sys` spawns to probe availability) and flag-only queries with
/// no package names always print `Must specify package names on the command line\n` and exit 1,
/// even when `--exists` is passed (main.c).
#[test]
fn facts_pkg_config_no_modules_prints_must_specify() {
    const WANT: &str = "Must specify package names on the command line\n";
    let queries: [&[&str]; 7] = [
        &[],
        &["--libs", "--cflags"],
        &["--exists"],
        &["--exists", "--print-errors"],
        &["--print-errors"],
        &["--static"],
        &["--modversion"],
    ];
    for args in queries {
        let got = ask("pkg-config", args);
        assert_eq!((got.code, got.stdout.as_str(), got.stderr.as_str()), (1, "", WANT), "{args:?}");
    }
    let pkgconf = ask("pkgconf", &[]);
    assert_eq!((pkgconf.code, pkgconf.stdout.as_str(), pkgconf.stderr.as_str()), (1, "", WANT));
}

/// All six comparison operators (`=`, `<`, `<=`, `>`, `>=`, `!=`) in single-arg and split-arg
/// form, including realistic version strings (`1.2.3-rc1`, `1:2.3~alpha1`).
#[test]
fn facts_pkg_config_version_constraints_all_operators() {
    let single: [&str; 8] = [
        "foo >= 1.2",
        "foo = 1.0",
        "foo < 2.0",
        "foo <= 2.0",
        "foo > 1.0",
        "foo != 1.0",
        "foo >= 1.2.3-rc1",
        "foo >= 1:2.3~alpha1",
    ];
    let want_foo = message("foo");
    for spec in single {
        let got = ask("pkg-config", &["--libs", "--cflags", spec]);
        assert_eq!((got.code, got.stdout.as_str(), got.stderr.as_str()), (1, "", want_foo.as_str()), "{spec}");
    }
    for op in ["=", "<", "<=", ">", ">=", "!="] {
        let got = ask("pkg-config", &["--libs", "--cflags", "glib-2.0", op, "2.56"]);
        assert_eq!((got.code, got.stdout.as_str(), got.stderr.as_str()), (1, "", message("glib-2.0").as_str()), "split {op}");
    }
    let multi_split = ask("pkg-config", &["--libs", "--cflags", "foo", ">=", "1.0", "bar", "<", "2.0"]);
    let mut want_both = message("foo");
    want_both.push_str(message("bar").as_str());
    assert_eq!((multi_split.code, multi_split.stderr.as_str()), (1, want_both.as_str()));
}

/// `glib-sys` / `system-deps` form: `pkg-config --libs --cflags glib-2.0 "glib-2.0 >= 2.56"`.
/// Real pkg-config 0.29.2 does not deduplicate repeated modules: it emits one message per mention.
#[test]
fn facts_pkg_config_repeated_module_with_constraint_not_deduplicated() {
    let mut twice = message("glib-2.0");
    twice.push_str(message("glib-2.0").as_str());
    for args in [
        &["--libs", "--cflags", "glib-2.0", "glib-2.0 >= 2.56"][..],
        &["--libs", "--cflags", "glib-2.0 >= 2.56", "glib-2.0 < 3.0"][..],
        &["--libs", "--cflags", "glib-2.0", ">=", "2.56", "glib-2.0", "<", "3.0"][..],
    ] {
        let got = ask("pkg-config", args);
        assert_eq!((got.code, got.stdout.as_str(), got.stderr.as_str()), (1, "", twice.as_str()), "{args:?}");
    }
}

/// Comma-separated and multi-spec single-arg constraints.
#[test]
fn facts_pkg_config_comma_and_space_separated_constraints() {
    let mut foo_bar = message("foo");
    foo_bar.push_str(message("bar").as_str());
    for args in [
        &["--libs", "--cflags", "foo >= 1.2, bar < 2.0"][..],
        &["--libs", "--cflags", "foo >= 1.2,bar < 2.0"][..],
        &["--libs", "--cflags", "foo >= 1.2 , bar < 2.0"][..],
        &["--libs", "--cflags", "foo, bar"][..],
        &["--libs", "--cflags", "foo,bar"][..],
        &["--libs", "--cflags", "foo >= 1.2 bar < 2.0"][..],
        &["--libs", "--cflags", "foo >= 1.0,", "bar"][..],
        &["--libs", "--cflags", "foo", ",", "bar"][..],
        &["--libs", "--cflags", "foo >= 1.0", ", bar"][..],
    ] {
        let got = ask("pkg-config", args);
        assert_eq!((got.code, got.stdout.as_str(), got.stderr.as_str()), (1, "", foo_bar.as_str()), "{args:?}");
    }
    let got_four = ask("pkg-config", &["--libs", "foo > 1.0, bar <= 2.0, baz != 3.0, qux = 4.0"]);
    let mut want_four = message("foo");
    for m in ["bar", "baz", "qux"] {
        want_four.push_str(message(m).as_str());
    }
    assert_eq!((got_four.code, got_four.stderr.as_str()), (1, want_four.as_str()));
}

/// `--exists` (and no output flag) stay silent for version constraints unless `--print-errors`.
#[test]
fn facts_pkg_config_exists_with_version_constraint() {
    for args in [
        &["--exists", "glib-2.0 >= 2.56"][..],
        &["--exists", "glib-2.0", ">=", "2.56"][..],
        &["glib-2.0 >= 2.56"][..],
    ] {
        let silent = ask("pkg-config", args);
        assert_eq!((silent.code, silent.stdout.as_str(), silent.stderr.as_str()), (1, "", ""), "{args:?}");
    }
    let want = message("glib-2.0");
    for args in [
        &["--exists", "--print-errors", "glib-2.0 >= 2.56"][..],
        &["--exists", "glib-2.0 >= 2.56", "--print-errors"][..],
        &["--exists", "--print-errors", "glib-2.0", ">=", "2.56"][..],
        &["--print-errors", "glib-2.0 >= 2.56"][..],
    ] {
        let loud = ask("pkg-config", args);
        assert_eq!((loud.code, loud.stdout.as_str(), loud.stderr.as_str()), (1, "", want.as_str()), "{args:?}");
    }
}

/// Malformed constraints, bad operators, dangling/empty commas, empty args, and flags splitting a
/// constraint are refused by name (rule 3: never guess).
#[test]
fn facts_pkg_config_malformed_constraints_refused_by_name() {
    let cases: [(&[&str], &str); 23] = [
        (&["--libs", ">= 1.0"], ">= 1.0"),
        (&["--libs", ">=", "1.0"], ">="),
        (&["--libs", "foo >="], "foo >="),
        (&["--libs", "foo", ">="], ">="),
        (&["--libs", "foo === 1.0"], "foo === 1.0"),
        (&["--libs", "foo == 1.0"], "foo == 1.0"),
        (&["--libs", "foo ! 1.0"], "foo ! 1.0"),
        (&["--libs", "foo <> 1.0"], "foo <> 1.0"),
        (&["--libs", "foo => 1.0"], "foo => 1.0"),
        (&["--libs", "foo>=1.0"], "foo>=1.0"),
        (&["--libs", "foo >=1.0"], "foo >=1.0"),
        (&["--libs", "foo>= 1.0"], "foo>= 1.0"),
        (&["--libs", "foo >= 1.0 < 2.0"], "foo >= 1.0 < 2.0"),
        (&["--libs", "foo", ">=", "1.0", "<", "2.0"], "<"),
        (&["--libs", "foo >= >= 1.0"], "foo >= >= 1.0"),
        (&["--libs", "foo >= -1.0"], "foo >= -1.0"),
        (&["--libs", ",foo"], ",foo"),
        (&["--libs", "foo, "], "foo, "),
        (&["--libs", "foo,,bar"], "foo,,bar"),
        (&["--libs", "foo, >= 1.0"], "foo, >= 1.0"),
        (&["--libs", "foo >= , 1.0"], "foo >= , 1.0"),
        (&["--libs", ""], ""),
        (&["--libs", "   "], "   "),
    ];
    for (args, bad) in cases {
        assert_eq!(refuse(args), FactRefused::PkgConfigArgs { arg: GuardedString::from_str_in(bad, Alloc::global()) }, "{args:?}");
    }
    assert_eq!(
        refuse(&["--libs", "foo", ">=", "--print-errors", "1.0"]),
        FactRefused::PkgConfigArgs { arg: GuardedString::from_str_in("--print-errors", Alloc::global()) }
    );
    assert_eq!(
        refuse(&["--libs", "foo", "--static", ">=", "1.0"]),
        FactRefused::PkgConfigArgs { arg: GuardedString::from_str_in(">=", Alloc::global()) }
    );
    assert_eq!(
        refuse(&["--libs", "foo", ","]),
        FactRefused::PkgConfigArgs { arg: GuardedString::from_str_in(",", Alloc::global()) }
    );
    assert_eq!(
        refuse(&["--libs", "foo >= 1.0,"]),
        FactRefused::PkgConfigArgs { arg: GuardedString::from_str_in("foo >= 1.0,", Alloc::global()) }
    );
}

/// Newlines in any argument (including with `--version`) are refused by name so `facts::subject`'s
/// newline-delimited encoding stays injective.
#[test]
fn facts_pkg_config_newlines_refused_by_name() {
    let cases: [(&[&str], &str); 6] = [
        (&["--libs", "foo\0bar"], "foo\0bar"),
        (&["--libs", "foo\nbar"], "foo\nbar"),
        (&["--libs", "foo >= 1.0\n"], "foo >= 1.0\n"),
        (&["--version", "foo\nbar"], "foo\nbar"),
        (&["--libs\n", "foo"], "--libs\n"),
        (&["--libs", "foo\rbar"], "foo\rbar"),
    ];
    for (args, bad) in cases {
        assert_eq!(refuse(args), FactRefused::PkgConfigArgs { arg: GuardedString::from_str_in(bad, Alloc::global()) }, "{args:?}");
    }
}

#[test]
fn facts_preserve_host_abi_and_reject_ambiguous_targets() {
    let pins = Pins { clang_version_text: "Target: x86_64-unknown-linux-gnux32\n", ..PINS };
    let fact = Fact::RustcVersion { verbose: true };
    let got = answer(&fact, &pins, Alloc::global()).required("host with an ABI suffix");
    assert!(got.stdout.as_str().contains("host: x86_64-unknown-linux-gnux32\n"));
    let ambiguous = Pins { clang_version_text: "Target: aarch64-apple-darwin\nTarget: x86_64-unknown-linux-gnu\n", ..PINS };
    assert_eq!(answer(&fact, &ambiguous, Alloc::global()), Err(FactRefused::RustcNoHost));
    for bad in ["aarch64-unknown-linux-gnu\0", "aarch64-unknown-linux-gnu\r", "--verbose"] {
        assert!(question("rustc", &["--print=target-features", "--target", bad]).is_none());
    }
}

#[test]
fn fact_shim_requires_searchable_probe_rows() {
    use crate::fact_shim::{ShimError, decode_probes, encode_probes};
    use crate::guarded::GuardedVec;
    use crate::probe::{Row, Table};
    let alloc = Alloc::global();
    let mut empty = GuardedVec::new_in(alloc);
    encode_probes("", &Table::EMPTY, &mut empty);
    let (host, rows) = (with alloc = alloc { decode_probes(empty.as_slice()) }).required("no-probe run");
    assert!(host.is_empty() && rows.is_empty());
    let first = Row { key: blaze_ids::ContentId([1; 32]), accepted: true };
    for second in [
        Row { key: blaze_ids::ContentId([0; 32]), accepted: true },
        Row { accepted: false, ..first },
    ] {
        let mut bytes = GuardedVec::new_in(alloc);
        encode_probes("aarch64-apple-darwin", &Table { rows: &[first, second] }, &mut bytes);
        assert_eq!((with alloc = alloc { decode_probes(bytes.as_slice()) }).err(), Some(ShimError::Probes));
    }
}

#[test]
fn fact_shim_over_limit_request_leaves_the_existing_frame_unchanged() {
    use crate::fact_shim::{MAX_RPC_ARGS, MAX_RPC_REQ_BYTES, RPC_TOKEN_LEN, ShimError, encode_probe_rpc_request};
    use crate::guarded::GuardedVec;
    let mut out = GuardedVec::new_in(Alloc::global());
    out.push(42u8);
    // The payload alone fills the cap, before length words and the header.
    let data = [b'x'; MAX_RPC_REQ_BYTES / MAX_RPC_ARGS];
    let arg = core::str::from_utf8(&data).required("ASCII");
    let args = [arg; MAX_RPC_ARGS];
    let result = encode_probe_rpc_request(&[0; RPC_TOKEN_LEN], false, &args, &[], b"", &mut out);
    assert_eq!(result, Err(ShimError::RpcRequest));
    assert_eq!(out.as_slice(), &[42]);
}

/// `sw_vers -productVersion` / `-buildVersion` print the pins, one line; two options are not a
/// fact (sw_vers takes one). On a host declaring no Apple userland (empty macOS pins), `sw_vers`
/// is refused by name while compiler identity and `pkg-config` still answer.
#[test]
fn facts_sw_vers_answers_the_pins() {
    assert_eq!(ask("/usr/bin/sw_vers", &["-productVersion"]).stdout.as_str(), "26.1\n");
    assert_eq!(ask("sw_vers", &["-buildVersion"]).stdout.as_str(), "25B78\n");
    assert_eq!(ask("sw_vers", &["-productName"]).stdout.as_str(), "macOS\n");
    assert_eq!(question("sw_vers", &["-productVersion", "-buildVersion"]), None);

    let linux_pins = Pins {
        clang_version_text: "clang version 23.1.4\nTarget: aarch64-unknown-linux-gnu\nThread model: posix\nInstalledDir: /usr/bin\n",
        macos_product_version: "",
        macos_build_version: "",
    };
    for opt in ["-productVersion", "-buildVersion", "-productName"] {
        let args = [opt];
        let fact = question("sw_vers", &args).required("a derived fact");
        assert_eq!(answer(&fact, &linux_pins, Alloc::global()), Err(FactRefused::NoAppleUserland));
    }
    let cc = question("cc", &["--version"]).required("a derived fact");
    assert_eq!(answer(&cc, &linux_pins, Alloc::global()).required("answered").stdout.as_str(), linux_pins.clang_version_text);
}

/// `clang --version` is the pin's text exactly; `cc -dumpversion` is the pinned LLVM's version;
/// a C tool that is not a compiler (`ar`, `cmake`) and a compile are not facts.
#[test]
fn facts_compiler_identity() {
    let got = ask("/usr/bin/clang", &["--version"]);
    assert_eq!((got.code, got.stdout.as_str()), (0, PINS.clang_version_text));
    assert_eq!(ask("cc", &["-dumpversion"]).stdout.as_str(), "23.1.4\n");
    assert_eq!(question("cmake", &["--version"]), None);
    assert_eq!(question("ar", &["--version"]), None);
    assert_eq!(question("cc", &["-c", "x.c"]), None);
    assert_eq!(question("git", &["--version"]), None);
}

/// The record subjects: the whole question, one field per line, the program by name.
#[test]
fn facts_subjects() {
    with alloc = blaze_own::testing::heap().alloc() {
        let pkg: &[&str] = &["--modversion", "libusb-1.0"];
        assert_eq!(subject(&Fact::PkgConfig { args: pkg }).as_str(), "pkg-config\n--modversion\nlibusb-1.0");
        assert_eq!(subject(&Fact::PkgConfig { args: &[] }).as_str(), "pkg-config");
        assert_eq!(
            subject(&Fact::PkgConfig { args: &["--libs", "glib-2.0 >= 2.56"] }).as_str(),
            "pkg-config\n--libs\nglib-2.0 >= 2.56"
        );
        assert_eq!(subject(&Fact::SwVers { args: &["-productVersion"] }).as_str(), "sw_vers\n-productVersion");
        assert_eq!(subject(&Fact::CompilerVersion { program: "/usr/bin/clang", arg: "--version" }).as_str(), "cc-version\nclang\n--version");
        assert_eq!(
            subject(&Fact::RustcPrintTargetFeatures { target: Some("aarch64-unknown-linux-gnu") }).as_str(),
            "rustc\n--print\ntarget-features\n--target\naarch64-unknown-linux-gnu"
        );
        assert_eq!(
            subject(&Fact::RustcPrintTargetFeatures { target: None }).as_str(),
            "rustc\n--print\ntarget-features"
        );
    }
}

/// `cpufeatures@0.3.2` build.rs runs `rustc --print target-features --target <triple>` and parses
/// the first section (after line 0, before the blank line). Verify pinned feature lists for
/// aarch64, x86_64, and i686, plus refusal on unknown targets/prints (Rule 3, Rule 23).
#[test]
fn facts_rustc_print_target_features_cpufeatures() {
    let has_feature = |stdout: &str, feat: &str| -> bool {
        stdout
            .lines()
            .skip(1)
            .take_while(|line| !line.trim().is_empty())
            .filter_map(|line| line.split_whitespace().next())
            .any(|name| name == feat)
    };

    let a64 = ask("rustc", &["--print", "target-features", "--target", "aarch64-unknown-linux-gnu"]);
    assert_eq!((a64.code, a64.stderr.as_str()), (0, ""));
    assert!(has_feature(a64.stdout.as_str(), "aes"));
    assert!(has_feature(a64.stdout.as_str(), "sha2"));
    assert!(has_feature(a64.stdout.as_str(), "neon"));
    assert!(!has_feature(a64.stdout.as_str(), "fpmr"));

    let x64 = ask("rustc", &["--print=target-features", "--target=x86_64-unknown-linux-gnu"]);
    assert_eq!((x64.code, x64.stderr.as_str()), (0, ""));
    for expected in ["apxf", "avx2", "avx10.1", "avx10.2", "clflushopt", "fma4", "kl", "movdir64b", "movdiri", "movrs", "sha", "widekl"] {
        assert!(has_feature(x64.stdout.as_str(), expected), "missing x86_64 feature {expected}");
    }
    assert!(!has_feature(x64.stdout.as_str(), "avx512er"));
    assert!(!has_feature(x64.stdout.as_str(), "avx512pf"));

    let x86 = ask("rustc", &["--target", "i686-unknown-linux-gnu", "--print", "target-features"]);
    assert_eq!((x86.code, x86.stderr.as_str()), (0, ""));
    assert!(has_feature(x86.stdout.as_str(), "sse2"));

    // Host fallback from pins when `--target` is omitted.
    let host_only = ask("rustc", &["--print", "target-features"]);
    assert_eq!((host_only.code, host_only.stderr.as_str()), (0, ""));
    assert!(has_feature(host_only.stdout.as_str(), "neon"));

    // Controls: unknown target refused loudly; unknown --print not claimed as a derived fact.
    let bad_target = question("rustc", &["--print", "target-features", "--target", "mysteryarch-unknown-none"]).required("recognized form");
    assert!(matches!(answer(&bad_target, &PINS, Alloc::global()), Err(FactRefused::RustcTargetFeatures { .. })));
    assert_eq!(question("rustc", &["--print", "unknown-kind"]), None);
}
