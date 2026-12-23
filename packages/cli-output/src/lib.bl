//! Command-line parsing and error reporting to the process's output streams.

#![cfg_attr(not(test), no_std)]
#![deny(unsafe_code)]
#![warn(blaze::default_policy)]
#![cfg_attr(blaze, feature(blaze_comptime, blaze_const_exprs, blaze_verify, lang_items))]
#![feature(
    allocator_ext,
    atomic_internals,
    auto_traits,
    coerce_unsized,
    const_cmp,
    const_trait_impl,
    contracts,
    core_intrinsics,
    custom_inner_attributes,
    default_field_values,
    fn_static,
    freeze,
    generic_atomic,
    intrinsics,
    macro_attr,
    marker_trait_attr,
    negative_impls,
    portable_simd,
    register_tool,
    rustc_attrs,
    specialization,
    thread_local,
    type_info,
    unsize
)]
#![allow(
    internal_features,
    reason = "`core_intrinsics` for the one reflection intrinsic `own::raw` asks directly \
              (`type_id_vtable`, of an unsized type); `atomic_internals` for the bound of \
              `Atomic<T>` (`AtomicPrimitive`), which `own`'s one `Owns` impl for every atomic \
              has to name; `rustc_attrs` for `#[rustc_comptime]` on `own`'s walk, which calls \
              reflection's compile-time-only functions and so is compile-time-only itself"
)]
#![allow(
    incomplete_features,
    reason = "`contracts`: nightly's `#[core::contracts::ensures]`, the one contract form both \
              builders read"
)]
#![register_tool(blaze)]

pub use blaze_cli::*;
pub mod error;
pub use error::{ErrorRenderOpts, format_error_in, format_error_into, suggest_command_line_into, write_error};

#[cfg(test)]
mod tests {
    use blaze_own::testing::heap;
    use super::{CliError, CommandSpec, FlagSpec, OptSpec, ParseOutcome, PositionalSpec, SubcommandSpec, parse_in};

    const UX_CHECK_SPEC: CommandSpec<'static> = CommandSpec {
        name: "check",
        about: "Check workspace",
        flags: &[
            FlagSpec { long: "verbose", help: "Verbose diagnostics", .. },
            FlagSpec { long: "allow-unsafe", help: "Allow unsafe code", .. },
        ],
        opts: &[OptSpec {
            long: "allow-extra-path",
            value_name: "PATH",
            multiple: true,
            help: "Allow an extra path",
            ..
        }],
        positionals: &[PositionalSpec { name: "DIR", .. }],
        ..
    };

    const UX_RUN_SPEC: CommandSpec<'static> = CommandSpec {
        name: "run",
        about: "Run a binary",
        flags: &[FlagSpec { long: "verbose", short: Some('v'), help: "Verbose logs", .. }],
        positionals: &[PositionalSpec { name: "DIR", .. }],
        ..
    };

    const UX_CLEAN_SPEC: CommandSpec<'static> = CommandSpec {
        name: "clean",
        about: "Clean build state",
        ..
    };

    const UX_COMPLETIONS_SPEC: CommandSpec<'static> = CommandSpec {
        name: "completions",
        about: "Generate shell completions",
        ..
    };

    const UX_APP: CommandSpec<'static> = CommandSpec {
        name: "blaze",
        about: "Fast incremental Rust compiler",
        version: Some("0.1.0"),
        subcommands: &[
            SubcommandSpec { name: "check", about: "Check workspace", spec: &UX_CHECK_SPEC, .. },
            SubcommandSpec { name: "run", about: "Run a binary", spec: &UX_RUN_SPEC, .. },
            SubcommandSpec { name: "clean", about: "Clean build state", spec: &UX_CLEAN_SPEC, .. },
            SubcommandSpec {
                name: "completions",
                about: "Generate shell completions",
                spec: &UX_COMPLETIONS_SPEC,
                ..
            },
        ],
        ..
    };

    #[test]
    fn fuzzy_suggestions_cover_subcommands_flags_prefixes_and_gibberish() {
        let h = heap();

        // Unknown subcommands: substitution, insertion, transposition, unambiguous prefix.
        assert_eq!(
            parse_in(&UX_APP, &["tun", "--", "seize"], h.alloc()),
            Err(CliError::UnknownSubcommand { name: "tun", suggestion: Some("run") })
        );
        assert_eq!(
            parse_in(&UX_APP, &["chek"], h.alloc()),
            Err(CliError::UnknownSubcommand { name: "chek", suggestion: Some("check") })
        );
        assert_eq!(
            parse_in(&UX_APP, &["clena"], h.alloc()),
            Err(CliError::UnknownSubcommand { name: "clena", suggestion: Some("clean") })
        );
        assert_eq!(
            parse_in(&UX_APP, &["comp"], h.alloc()),
            Err(CliError::UnknownSubcommand { name: "comp", suggestion: Some("completions") })
        );
        // Ambiguous prefix (`c` matches check, clean, completions) and gibberish omit suggestion.
        assert_eq!(
            parse_in(&UX_APP, &["c"], h.alloc()),
            Err(CliError::UnknownSubcommand { name: "c", suggestion: None })
        );
        assert_eq!(
            parse_in(&UX_APP, &["zzzzzz"], h.alloc()),
            Err(CliError::UnknownSubcommand { name: "zzzzzz", suggestion: None })
        );

        // Unknown flags: edit distance, unambiguous prefix, short `-v` -> `--verbose`, `--v` -> `--verbose`.
        assert_eq!(
            parse_in(&UX_APP, &["check", "--alow-unsafe"], h.alloc()),
            Err(CliError::UnknownFlag { flag: "alow-unsafe", suggestion: Some("allow-unsafe") })
        );
        assert_eq!(
            parse_in(&UX_APP, &["check", "--alow-extra-path=cc"], h.alloc()),
            Err(CliError::UnknownFlag {
                flag: "alow-extra-path",
                suggestion: Some("allow-extra-path"),
            })
        );
        assert_eq!(
            parse_in(&UX_APP, &["check", "--verbos"], h.alloc()),
            Err(CliError::UnknownFlag { flag: "verbos", suggestion: Some("verbose") })
        );
        assert_eq!(
            parse_in(&UX_APP, &["check", "--verb"], h.alloc()),
            Err(CliError::UnknownFlag { flag: "verb", suggestion: Some("verbose") })
        );
        assert_eq!(
            parse_in(&UX_APP, &["check", "-v"], h.alloc()),
            Err(CliError::UnknownShort { flag: 'v', suggestion: Some("verbose") })
        );
        assert_eq!(
            parse_in(&UX_APP, &["run", "--v"], h.alloc()),
            Err(CliError::UnknownFlag { flag: "v", suggestion: Some("verbose") })
        );
        // Ambiguous `--allow` matches both `allow-unsafe` and `allow-extra-path` -> None.
        assert_eq!(
            parse_in(&UX_APP, &["check", "--allow"], h.alloc()),
            Err(CliError::UnknownFlag { flag: "allow", suggestion: None })
        );
        assert_eq!(
            parse_in(&UX_APP, &["check", "--zzzzzz"], h.alloc()),
            Err(CliError::UnknownFlag { flag: "zzzzzz", suggestion: None })
        );
    }

    #[test]
    fn error_rendering_tty_fix_box_vs_plain_non_tty_and_no_match() {
        use super::{ErrorRenderOpts, format_error_in, suggest_command_line_into};
        use blaze_own::String as OwnString;

        let h = heap();

        // 1. `blaze tun -- seize` preserves full command line in both TTY and plain modes.
        let args = &["tun", "--", "seize"];
        let err = parse_in(&UX_APP, args, h.alloc()).expect_err("unknown subcommand");

        let mut cmd = OwnString::new_in(h.alloc());
        assert!(suggest_command_line_into(&UX_APP, args, &err, &mut cmd).expect("cmd"));
        assert_eq!(cmd.as_str(), "blaze run -- seize");
        // Test-parse the rendered suggestion right back into `parse_in`.
        let reparsed = parse_in(&UX_APP, &["run", "--", "seize"], h.alloc());
        assert!(matches!(reparsed, Ok(ParseOutcome::Matched(_))), "{reparsed:?}");

        // Colored TTY mode: rounded emerald/teal `╭─ fix ──╮` box, no raw `bstd::cli:`, no raw backticks.
        let rich = format_error_in(&UX_APP, args, &err, ErrorRenderOpts::RICH, h.alloc()).expect("rich");
        let r = rich.as_str();
        assert!(blaze_terminal::ansi::has_ansi(r), "TTY mode must emit ANSI styling:\n{r}");
        let r_plain = blaze_terminal::ansi::strip_in(r, h.alloc()).expect("strip");
        let rp = r_plain.as_str();
        assert!(!rp.contains("bstd::cli:"), "must not leak internal prefix:\n{rp}");
        assert!(!rp.contains('`'), "colored TTY output must have zero literal backticks:\n{rp}");
        assert!(rp.contains("error  unknown command tun"), "\n{rp}");
        assert!(rp.contains("╭─ fix ─"), "\n{rp}");
        assert!(rp.contains("Did you mean   blaze run -- seize"), "\n{rp}");
        assert!(rp.contains("╰─"), "\n{rp}");
        assert!(rp.contains("commands: check, run, clean, completions"), "\n{rp}");
        assert!(rp.contains("run blaze --help for full usage"), "\n{rp}");
        // Every box row has identical visible width when the command fits.
        let mut box_lines = rp.lines().filter(|line| {
            let t = line.trim_start();
            t.starts_with('╭') || t.starts_with('│') || t.starts_with('╰')
        });
        assert_eq!(box_lines.clone().count(), 3, "expected 3 box lines:\n{rp}");
        let w0 = blaze_terminal::ansi::visible_width(box_lines.next().expect("first box line"));
        for line in box_lines {
            assert_eq!(blaze_terminal::ansi::visible_width(line), w0, "box widths must align:\n{rp}");
        }

        // Plain non-TTY / NO_COLOR mode: zero ANSI escapes, zero box-drawing chars.
        let plain =
            format_error_in(&UX_APP, args, &err, ErrorRenderOpts::PLAIN, h.alloc()).expect("plain");
        let p = plain.as_str();
        assert!(!blaze_terminal::ansi::has_ansi(p), "plain mode must emit zero ANSI:\n{p}");
        assert!(
            !p.contains('╭') && !p.contains('│') && !p.contains('╰') && !p.contains("+-"),
            "plain mode must emit zero box chrome:\n{p}"
        );
        assert!(!p.contains("bstd::cli:"), "plain mode must not leak internal prefix:\n{p}");
        assert!(p.contains("error: unknown command `tun`"), "\n{p}");
        assert!(p.contains("fix: Did you mean `blaze run -- seize`"), "\n{p}");
        assert!(p.contains("commands: check, run, clean, completions"), "\n{p}");
        assert!(p.contains("run `blaze --help` for full usage"), "\n{p}");

        // 2. Flag typo with inline value preserves `=cc` and surrounding args.
        let flag_args = &["check", "--alow-extra-path=cc", "src"];
        let flag_err = parse_in(&UX_APP, flag_args, h.alloc()).expect_err("unknown flag");
        let flag_rich =
            format_error_in(&UX_APP, flag_args, &flag_err, ErrorRenderOpts::RICH, h.alloc())
                .expect("flag rich");
        let frp = blaze_terminal::ansi::strip_in(flag_rich.as_str(), h.alloc()).expect("strip");
        assert!(
            frp.as_str().contains("Did you mean   blaze check --allow-extra-path=cc src"),
            "\n{}",
            frp.as_str()
        );
        assert!(frp.as_str().contains("run blaze check --help for full usage"), "\n{}", frp.as_str());
        assert!(!frp.as_str().contains('`'), "\n{}", frp.as_str());

        // 3. Gibberish (`zzzzzz`) omits `Did you mean` and `╭─ fix` in BOTH TTY and plain modes.
        let gib_args = &["zzzzzz"];
        let gib_err = parse_in(&UX_APP, gib_args, h.alloc()).expect_err("gibberish");
        let gib_rich =
            format_error_in(&UX_APP, gib_args, &gib_err, ErrorRenderOpts::RICH, h.alloc())
                .expect("gib rich");
        let grp = blaze_terminal::ansi::strip_in(gib_rich.as_str(), h.alloc()).expect("strip");
        assert!(!grp.as_str().contains("Did you mean"), "\n{}", grp.as_str());
        assert!(!grp.as_str().contains("╭─ fix"), "\n{}", grp.as_str());
        assert!(grp.as_str().contains("commands: check, run, clean, completions"), "\n{}", grp.as_str());

        let gib_plain =
            format_error_in(&UX_APP, gib_args, &gib_err, ErrorRenderOpts::PLAIN, h.alloc())
                .expect("gib plain");
        assert!(!gib_plain.as_str().contains("Did you mean"), "\n{}", gib_plain.as_str());
        assert!(!gib_plain.as_str().contains("fix:"), "\n{}", gib_plain.as_str());

        // 4. `ErrorRenderOpts::detect_with` honors pipe, NO_COLOR, CI, and TTY.
        let no_env = |_: &str| None;
        assert_eq!(ErrorRenderOpts::detect_with(&no_env, false, Some(100)), ErrorRenderOpts::PLAIN);
        let no_color = |k: &str| (k == "NO_COLOR").then_some("1");
        assert_eq!(ErrorRenderOpts::detect_with(&no_color, true, Some(100)), ErrorRenderOpts::PLAIN);
        let ci_env = |k: &str| (k == "CI").then_some("1");
        assert_eq!(ErrorRenderOpts::detect_with(&ci_env, true, Some(100)), ErrorRenderOpts::PLAIN);
        let rich_env = |k: &str| match k {
            "COLORTERM" => Some("truecolor"),
            "LANG" => Some("en_US.UTF-8"),
            _ => None,
        };
        let detected = ErrorRenderOpts::detect_with(&rich_env, true, Some(100));
        assert!(detected.color && detected.truecolor && detected.unicode && detected.box_chrome);
        assert_eq!(detected.width, 100);
    }
}
