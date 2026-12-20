//! Sans-IO command-line argument parser for `blaze-bootstrap`.

use blaze_own::{Alloc, Box};
use crate::guarded::{Buffer, Text};
use blaze_typeck::ItemKey;

use crate::error::{BootstrapError, fmt_msg};

/// Usage text printed for `--help` / `-h`.
pub const USAGE: &str = "\
usage: blaze-bootstrap build [OPTIONS]
       blaze-bootstrap run [OPTIONS] [-- [ARGS...]]

Offline Stage-1 bootstrap compiler over Blaze's severed core compiler crates.
build compiles and links an executable offline.
run JIT-compiles functions on first use on macOS and Linux and forwards arguments after --.

OPTIONS:
  --manifest-path <Cargo.toml>   Path to workspace or package Cargo.toml (default: Cargo.toml)
  -p, --package <package>        Package to build or run
  --bin <name>                   Binary target name
  --target <triple>              Target triple (aarch64-apple-darwin, aarch64-unknown-linux-gnu,
                                 x86_64-unknown-linux-gnu, aarch64-pc-windows-msvc)
                                 run requires the host triple (default)
  --cache-dir <dir>              Reuse compiled functions (defaults to BLAZE_BOOTSTRAP_CACHE if set)
  --sysroot <path>               Offline toolchain shelf directory (default: $HOME/.blaze/toolchain)
  -h, --help                     Print this help text

RUN ONLY:
  --opt                          Optimize on first call (default: fast JIT)

BUILD ONLY:
  --no-sysroot                   Require #![no_core] in every crate and omit the toolchain
  -o, --out <output-binary>      Explicit output executable path
  --out-dir <dir>                Output directory for binary and intermediate artifacts (default: target/blaze-bootstrap)
  --print-closure                Print resolved crate graph in topological order and exit
                                 For offline build scripts, save Cargo stdout at the listed
                                 build-script path under --out-dir and generated files in
                                 the adjacent out/ directory. Use macro-build-script for WASI.
                                 After a fresh capture, save the reported 64 hex digits in
                                 the adjacent digest file. Refresh all three on input changes.
                                 Run uses target/blaze-bootstrap.
  --check-item <selector,...>    Check functions or evaluate free constants by key without linking
                                 Separate crate::function names or 32-digit hex keys with commas
  --check-changes <manifest>     Type-check bodies touched by workspace-relative changes
                                 Tab-separated path, new start (1-based), new count per row
                                 Count 0 means deletion after start (0 before the first line)
";

/// Parsed top-level CLI action.
#[derive(Debug, PartialEq, Eq)]
pub enum CliAction<'a> {
    Help,
    Build(BuildCommand<'a>),
    Run(RunCommand<'a>),
}

pub type BuildCommand<'a> = Command<'a, BuildArgs<'a>>;
pub type RunCommand<'a> = Command<'a, RunArgs<'a>>;

/// Shared workspace options and guest arguments, excluding the binary name.
#[derive(Debug, PartialEq, Eq)]
pub struct RunArgs<'a> {
    pub build: BuildArgs<'a>,
    pub opt: bool,
    pub args: Buffer<'a, Text<'a>>,
}

/// The allocator-owning box keeps the record live until the command drops.
pub struct Command<'a, T>(Box<T, Alloc<'a>>);

impl<T> core::ops::Deref for Command<'_, T> {
    type Target = T;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl<T: core::fmt::Debug> core::fmt::Debug for Command<'_, T> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Debug::fmt(&**self, f)
    }
}

impl<T: PartialEq> PartialEq for Command<'_, T> {
    fn eq(&self, other: &Self) -> bool {
        **self == **other
    }
}

impl<T: Eq> Eq for Command<'_, T> {}

/// Validate probe syntax before opening a workspace or the toolchain shelf.
#[derive(Debug, PartialEq, Eq)]
pub enum CheckItem<'a> {
    Key(ItemKey),
    Named { krate: Text<'a>, name: Text<'a> },
    Span { path: Text<'a>, start: u32, count: u32 },
}

/// Parse new-file line ranges before opening the workspace. Preserve manifest order.
pub fn parse_changes<'a>(
    manifest: &str,
    text: &str,
    alloc: Alloc<'a>,
) -> Result<Buffer<'a, CheckItem<'a>>, BootstrapError<'a>> {
    let mut spans: Buffer<'a, CheckItem<'a>> = Buffer::new_in(alloc);
    for row in text.lines() {
        let line = spans.len() + 1;
        let invalid = |why: &str| BootstrapError::Cli(fmt_msg(
            format_args!("--check-changes {manifest}:{line}: {why}"), alloc,
        ));
        let Some((path, fields)) = row.split_once('\t') else {
            return Err(invalid("expected tab-separated path, start and count"));
        };
        let Some((start, count)) = fields.split_once('\t') else {
            return Err(invalid("expected tab-separated path, start and count"));
        };
        if path.trim().is_empty() || path.contains('\\') || path.contains(':')
            || path.contains('\0') || path.contains('\r')
            || path.split('/').any(|part| part.is_empty() || part == "." || part == "..")
        {
            return Err(invalid("expected a normalized workspace-relative path"));
        }
        if start.starts_with('+') || count.starts_with('+') {
            return Err(invalid("start and count must be unsigned decimal integers"));
        }
        let start = start.parse::<u32>().map_err(|why| BootstrapError::Cli(fmt_msg(
            format_args!("--check-changes {manifest}:{line}: invalid decimal u32 start {start}: {why:?}"), alloc,
        )))?;
        let count = count.parse::<u32>().map_err(|why| BootstrapError::Cli(fmt_msg(
            format_args!("--check-changes {manifest}:{line}: invalid decimal u32 count {count}: {why:?}"), alloc,
        )))?;
        if count != 0 && start == 0 {
            return Err(invalid("start is one-based except for deletions"));
        }
        if start.checked_add(count.max(1)).is_none() {
            return Err(invalid("line range overflows u32"));
        }
        spans.push(CheckItem::Span { path: Text::from_str_in(path, alloc), start, count });
    }
    if spans.is_empty() {
        return Err(BootstrapError::Cli(fmt_msg(
            format_args!("--check-changes {manifest}: empty changes manifest"), alloc,
        )));
    }
    Ok(spans)
}

fn selector_part(part: &str) -> bool {
    !part.is_empty() && !part.starts_with('-') && !part.contains(':')
        && !part.chars().any(|ch| ch.is_whitespace())
}

/// Explicit arguments for `blaze-bootstrap build`.
#[derive(Debug, PartialEq, Eq)]
pub struct BuildArgs<'a> {
    pub manifest_path: Option<Text<'a>>,
    pub package: Option<Text<'a>>,
    pub bin: Option<Text<'a>>,
    pub target: Option<Text<'a>>,
    pub out: Option<Text<'a>>,
    pub out_dir: Option<Text<'a>>,
    pub cache_dir: Option<Text<'a>>,
    pub sysroot: Option<Text<'a>>,
    pub no_sysroot: bool,
    pub print_closure: bool,
    pub check_items: Option<Buffer<'a, CheckItem<'a>>>,
    pub check_changes: Option<Text<'a>>,
}

impl<'a> BuildArgs<'a> {
    fn empty() -> Self {
        Self {
            manifest_path: None,
            package: None,
            bin: None,
            target: None,
            out: None,
            out_dir: None,
            cache_dir: None,
            sysroot: None,
            no_sysroot: false,
            print_closure: false,
            check_items: None,
            check_changes: None,
        }
    }

    fn set_check_item(&mut self, value: Text<'a>) -> Result<(), BootstrapError<'a>> using alloc: Alloc<'a> {
        if self.check_items.is_some() {
            return Err(BootstrapError::Cli(fmt_msg(format_args!("duplicate --check-item"), alloc)));
        }
        let mut selectors: Buffer<'a, CheckItem<'a>> = Buffer::new_in(alloc);
        for selector in value.as_str().split(',') {
            selectors.push(CheckItem::parse(selector)?);
        }
        self.check_items = Some(selectors);
        Ok(())
    }

    fn set_cache_dir(&mut self, path: Text<'a>) -> Result<(), BootstrapError<'a>> using alloc: Alloc<'a> {
        if self.cache_dir.is_some() {
            return Err(BootstrapError::Cli(fmt_msg(format_args!("duplicate --cache-dir"), alloc)));
        }
        if path.as_str().trim().is_empty() || path.as_str().starts_with('-') {
            return Err(BootstrapError::Cli(fmt_msg(format_args!("--cache-dir requires a directory"), alloc)));
        }
        self.cache_dir = Some(path);
        Ok(())
    }

    fn set_check_changes(&mut self, path: Text<'a>) -> Result<(), BootstrapError<'a>> using alloc: Alloc<'a> {
        if self.check_changes.is_some() {
            return Err(BootstrapError::Cli(fmt_msg(format_args!("duplicate --check-changes"), alloc)));
        }
        if path.as_str().trim().is_empty() || path.as_str().starts_with('-') {
            return Err(BootstrapError::Cli(fmt_msg(format_args!("--check-changes requires a manifest path"), alloc)));
        }
        self.check_changes = Some(path);
        Ok(())
    }
}

impl<'a> CheckItem<'a> {
    fn parse(selector: &str) -> Result<Self, BootstrapError<'a>> using alloc: Alloc<'a> {
        let malformed = || BootstrapError::Cli(fmt_msg(
            format_args!("--check-item expects 32 hex digits or crate::function, got `{selector}`"), alloc,
        ));
        if let Some((krate, name)) = selector.split_once("::") {
            if !selector_part(krate) || !selector_part(name) {
                return Err(malformed());
            }
            Ok(CheckItem::Named {
                krate: Text::from_str_in(krate, alloc),
                name: Text::from_str_in(name, alloc),
            })
        } else {
            let bytes = blaze_hex::decode_array::<16>(selector.as_bytes()).map_err(|why| BootstrapError::Cli(fmt_msg(
                format_args!("--check-item expects 32 hex digits or crate::function, got `{selector}`: {why:?}"), alloc,
            )))?;
            Ok(CheckItem::Key(ItemKey(u128::from_be_bytes(bytes))))
        }
    }
}

/// Parses `argv` (excluding argv[0]) into a typed [`CliAction`].
pub fn parse_args<'a>(args: &[&str], alloc: Alloc<'a>) -> Result<CliAction<'a>, BootstrapError<'a>> {
    with alloc = alloc { parse_action(args) }
}

fn parse_action<'a>(args: &[&str]) -> Result<CliAction<'a>, BootstrapError<'a>> using alloc: Alloc<'a> {
    let Some((&first, rest)) = args.split_first() else {
        return Err(BootstrapError::Cli(fmt_msg(
            format_args!("expected subcommand `build` or `run` (pass --help for usage)"),
            alloc,
        )));
    };
    if first == "-h" || first == "--help" || first == "help" {
        return Ok(CliAction::Help);
    }
    let run = first == "run";
    if !run && first != "build" {
        return Err(BootstrapError::Cli(fmt_msg(
            format_args!("unknown subcommand `{first}`; expected `build` or `run`"),
            alloc,
        )));
    }

    // Split before parsing so a missing option value cannot consume the separator.
    let mut guest: &[&str] = &[];
    let mut rest = rest;
    if run {
        if let Some(index) = rest.iter().position(|arg| *arg == "--") {
            let (Some(options), Some(args)) = (rest.get(..index), rest.get(index + 1..)) else {
                return Err(BootstrapError::Cli(fmt_msg(format_args!("invalid run argument boundary"), alloc)));
            };
            guest = args;
            rest = options;
        }
    }
    let mut parsed = BuildArgs::empty();
    let mut opt = false;
    let mut i = 0usize;
    while let Some(&arg) = rest.get(i) {
        match arg {
            "-h" | "--help" => return Ok(CliAction::Help),
            "--no-sysroot" if !run => {
                parsed.no_sysroot = true;
                i += 1;
            }
            "--opt" if run => {
                opt = true;
                i += 1;
            }
            "--print-closure" if !run => {
                parsed.print_closure = true;
                i += 1;
            }
            "--check-item" if !run => {
                let val = take_value(rest, &mut i, arg)?;
                parsed.set_check_item(val)?;
            }
            "--check-changes" if !run => {
                let val = take_value(rest, &mut i, arg)?;
                parsed.set_check_changes(val)?;
            }
            "--manifest-path" => {
                let val = take_value(rest, &mut i, "--manifest-path")?;
                parsed.manifest_path = Some(val);
            }
            "-p" | "--package" => {
                let val = take_value(rest, &mut i, arg)?;
                parsed.package = Some(val);
            }
            "--bin" => {
                let val = take_value(rest, &mut i, "--bin")?;
                parsed.bin = Some(val);
            }
            "--target" => {
                let val = take_value(rest, &mut i, "--target")?;
                parsed.target = Some(val);
            }
            "-o" | "--out" if !run => {
                let val = take_value(rest, &mut i, arg)?;
                parsed.out = Some(val);
            }
            "--out-dir" if !run => {
                let val = take_value(rest, &mut i, "--out-dir")?;
                parsed.out_dir = Some(val);
            }
            "--cache-dir" => {
                let val = take_value(rest, &mut i, arg)?;
                parsed.set_cache_dir(val)?;
            }
            "--sysroot" => {
                let val = take_value(rest, &mut i, "--sysroot")?;
                parsed.sysroot = Some(val);
            }
            other => {
                if let Some((flag, val)) = other.split_once('=') {
                    let s = Text::from_str_in(val, alloc);
                    match flag {
                        "--check-item" if !run => parsed.set_check_item(s)?,
                        "--check-changes" if !run => parsed.set_check_changes(s)?,
                        "--manifest-path" => parsed.manifest_path = Some(s),
                        "--package" => parsed.package = Some(s),
                        "--bin" => parsed.bin = Some(s),
                        "--target" => parsed.target = Some(s),
                        "--out" if !run => parsed.out = Some(s),
                        "--out-dir" if !run => parsed.out_dir = Some(s),
                        "--cache-dir" => parsed.set_cache_dir(s)?,
                        "--sysroot" => parsed.sysroot = Some(s),
                        unknown => {
                            return Err(BootstrapError::Cli(fmt_msg(
                                format_args!("unknown flag `{unknown}={val}`"),
                                alloc,
                            )));
                        }
                    }
                    i += 1;
                } else {
                    return Err(BootstrapError::Cli(fmt_msg(
                        format_args!("unexpected argument `{other}`"),
                        alloc,
                    )));
                }
            }
        }
    }

    if run {
        let mut args = Buffer::with_capacity_in(guest.len(), alloc);
        for &arg in guest {
            args.push(Text::from_str_in(arg, alloc));
        }
        let command = Box::new_in(RunArgs { build: parsed, opt, args }, alloc);
        return Ok(CliAction::Run(Command(command)));
    }
    if parsed.check_changes.is_some()
        && (parsed.check_items.is_some() || parsed.print_closure || parsed.out.is_some())
    {
        return Err(BootstrapError::Cli(fmt_msg(
            format_args!("--check-changes cannot be combined with --check-item, --print-closure or -o/--out"),
            alloc,
        )));
    }
    if parsed.check_items.is_some() && (parsed.print_closure || parsed.out.is_some()) {
        return Err(BootstrapError::Cli(fmt_msg(
            format_args!("--check-item cannot be combined with --print-closure or -o/--out"),
            alloc,
        )));
    }
    if parsed.no_sysroot && parsed.sysroot.is_some() {
        return Err(BootstrapError::Cli(fmt_msg(
            format_args!("--sysroot and --no-sysroot are mutually exclusive"),
            alloc,
        )));
    }
    Ok(CliAction::Build(Command(Box::new_in(parsed, alloc))))
}

fn take_value<'a>(
    rest: &[&str],
    index: &mut usize,
    flag: &str,
) -> Result<Text<'a>, BootstrapError<'a>> using alloc: Alloc<'a> {
    let next = *index + 1;
    let Some(&value) = rest.get(next) else {
        return Err(BootstrapError::Cli(fmt_msg(
            format_args!("flag `{flag}` requires a value"),
            alloc,
        )));
    };
    *index += 2;
    Ok(Text::from_str_in(value, alloc))
}

#[cfg(test)]
mod tests {
    use super::{BootstrapError, BuildArgs, CheckItem, CliAction, ItemKey, Text, parse_args, parse_changes};

    #[test]
    fn opt_only_selects_optimized_jit_before_the_run_separator() {
        use blaze_own::testing::{Counting, TestHeap};

        let blocks = Counting::new(TestHeap);
        let erased = blaze_own::Erased::new(&blocks);
        let alloc = erased.handle();
        let CliAction::Run(command) = crate::must_ok(parse_args(&["run", "--opt"], alloc), "parse optimized run")
            else { panic!("expected optimized run") };
        assert!(command.opt);
        drop(command);
        blocks.assert_empty();

        let CliAction::Run(command) = crate::must_ok(parse_args(&["run", "--", "--opt"], alloc), "parse guest option")
            else { panic!("expected fast run") };
        assert!(!command.opt);
        assert_eq!(command.args[0].as_str(), "--opt");
        drop(command);
        blocks.assert_empty();

        assert!(matches!(parse_args(&["build", "-p", "demo", "--opt"], alloc),
            Err(BootstrapError::Cli(_))));
        blocks.assert_empty();
    }

    #[test]
    fn run_forwards_guest_arguments_verbatim_and_releases_storage() {
        use blaze_own::testing::{Counting, TestHeap};

        let blocks = Counting::new(TestHeap);
        let erased = blaze_own::Erased::new(&blocks);
        let alloc = erased.handle();
        let action = parse_args(&[
            "run", "-p", "mypkg", "--bin", "mybin", "--cache-dir", "/tmp/c",
            "--", "arg1", "--flag", "arg2", "--help", "--", "", "a b",
        ], alloc);
        let CliAction::Run(command) = crate::must_ok(action, "parse guest arguments")
            else { panic!("expected run arguments") };
        assert_eq!(command.build.package.as_deref(), Some("mypkg"));
        assert_eq!(command.build.bin.as_deref(), Some("mybin"));
        assert_eq!(command.build.cache_dir.as_deref(), Some("/tmp/c"));
        let expected = ["arg1", "--flag", "arg2", "--help", "--", "", "a b"];
        assert!(command.args.iter().map(Text::as_str).eq(expected));
        drop(command);
        blocks.assert_empty();

        for flag in ["-h", "--help"] {
            let help = parse_args(&["run", "-p", "demo", flag], alloc);
            assert_eq!(crate::must_ok(help, "parse run help"), CliAction::Help);
            blocks.assert_empty();
        }
        let invalid: &[&[&str]] = &[
            &["run", "--flag", "--", "arg1"],
            &["run", "--unknown=value"],
            &["run", "arg1"],
            &["run", "-p", "--", "guest"],
            &["run", "--out-dir=dir"],
            &["run", "-o", "bin"],
            &["run", "--print-closure"],
            &["run", "--no-sysroot"],
            &["build", "--no-sysroot", "--sysroot=/offline"],
            &["run", "--check-item", "a::f"],
            &["run", "--check-changes=changes.tsv"],
            &["run", "--cache-dir=a", "--cache-dir=b"],
            &["build", "--", "arg1"],
        ];
        for args in invalid {
            assert!(matches!(parse_args(args, alloc), Err(BootstrapError::Cli(_))), "{args:?}");
            blocks.assert_empty();
        }
    }

    #[test]
    fn run_defaults_to_empty_arguments_and_accepts_shared_options() {
        let arena = blaze_own::HeapArena::new();
        let CliAction::Run(defaults) = crate::must_ok(parse_args(&["run"], arena.alloc()), "parse run defaults")
            else { panic!("expected run defaults") };
        assert_eq!(defaults.build, BuildArgs::empty());
        assert!(defaults.args.is_empty());
        let action = parse_args(&[
            "run", "--manifest-path", "demo/Cargo.toml", "--sysroot=/offline", "--package=pkg",
            "--target", "aarch64-apple-darwin", "--",
        ], arena.alloc());
        let CliAction::Run(command) = crate::must_ok(action, "parse shared run options")
            else { panic!("expected run arguments") };
        assert_eq!(command.build.manifest_path.as_deref(), Some("demo/Cargo.toml"));
        assert_eq!(command.build.sysroot.as_deref(), Some("/offline"));
        assert_eq!(command.build.package.as_deref(), Some("pkg"));
        assert_eq!(command.build.target.as_deref(), Some("aarch64-apple-darwin"));
        assert!(command.args.is_empty());
    }

    #[test]
    fn command_storage_is_released_on_success_help_and_mid_parse_failure() {
        use blaze_own::testing::{Counting, TestHeap};

        let blocks = Counting::new(TestHeap);
        let erased = blaze_own::Erased::new(&blocks);
        let alloc = erased.handle();
        let command = crate::must_ok(
            parse_args(&["build", "--check-item", "a::f,b::g"], alloc),
            "parse build selectors",
        );
        assert!(matches!(&command, CliAction::Build(_)));
        assert!(blocks.live() > 0);
        drop(command);
        blocks.assert_empty();

        let help = crate::must_ok(parse_args(&["build", "--package", "demo", "--help"], alloc), "parse build help");
        assert_eq!(help, CliAction::Help);
        blocks.assert_empty();

        let error = parse_args(&["build", "--check-item", "a::f,invalid"], alloc).unwrap_err();
        assert!(matches!(&error, BootstrapError::Cli(_)));
        drop(error);
        blocks.assert_empty();
    }

    #[test]
    fn cache_dir_accepts_both_forms_and_releases_storage_on_every_path() {
        use blaze_own::testing::{Counting, TestHeap};

        let blocks = Counting::new(TestHeap);
        let erased = blaze_own::Erased::new(&blocks);
        let alloc = erased.handle();
        let valid: &[&[&str]] = &[
            &["build", "--cache-dir", "fn cache"],
            &["build", "--cache-dir=fn cache"],
        ];
        for args in valid {
            let CliAction::Build(parsed) = crate::must_ok(parse_args(args, alloc), "parse cache directory") else {
                panic!("expected build arguments")
            };
            assert_eq!(parsed.cache_dir.as_deref(), Some("fn cache"));
            drop(parsed);
            blocks.assert_empty();
        }
        let invalid: &[&[&str]] = &[
            &["build", "--cache-dir"],
            &["build", "--cache-dir="],
            &["build", "--cache-dir", " \t"],
            &["build", "--cache-dir", "--print-closure"],
            &["build", "--cache-dir=-bad"],
            &["build", "--cache-dir", "first", "--cache-dir=second"],
            &["build", "--cache-dir=first", "--cache-dir", "second"],
        ];
        for args in invalid {
            assert!(matches!(parse_args(args, alloc), Err(BootstrapError::Cli(_))), "{args:?}");
            blocks.assert_empty();
        }
    }

    #[test]
    fn check_changes_accepts_both_flag_forms_and_offline_records() {
        let arena = blaze_own::HeapArena::new();
        let cases: &[&[&str]] = &[
            &["build", "--check-changes", "changes.tsv", "--out-dir", "records"],
            &["build", "--check-changes=changes.tsv", "--out-dir=records"],
        ];
        for args in cases {
            let action = parse_args(args, arena.alloc());
            let CliAction::Build(parsed) = crate::must_ok(action, "parse change manifest options") else {
                panic!("expected build arguments")
            };
            assert_eq!(crate::must_some(parsed.check_changes.as_ref(), "change manifest").as_str(), "changes.tsv");
            assert_eq!(crate::must_some(parsed.out_dir.as_ref(), "output directory").as_str(), "records");
            assert!(parsed.check_items.is_none());
        }
    }

    #[test]
    fn check_changes_rejects_missing_duplicate_or_conflicting_options() {
        let arena = blaze_own::HeapArena::new();
        let cases: &[&[&str]] = &[
            &["build", "--check-changes"],
            &["build", "--check-changes="],
            &["build", "--check-changes", " "],
            &["build", "--check-changes", "--print-closure"],
            &["build", "--check-changes", "a", "--check-changes=b"],
            &["build", "--check-changes=a", "--check-item=b::c"],
            &["build", "--check-item=b::c", "--check-changes", "a"],
            &["build", "--print-closure", "--check-changes=a"],
            &["build", "--check-changes=a", "-o", "bin"],
            &["build", "--out=bin", "--check-changes=a"],
        ];
        for args in cases {
            assert!(matches!(parse_args(args, arena.alloc()), Err(BootstrapError::Cli(_))), "{args:?}");
        }
    }

    #[test]
    fn check_changes_preserves_order_and_deletion_boundaries() {
        let arena = blaze_own::HeapArena::new();
        let alloc = arena.alloc();
        let text = "src/a b.rs\t1\t2\r\nmain.rs\t0\t0\nmain.rs\t9\t0";
        let spans = crate::must_ok(parse_changes("changes.tsv", text, alloc), "parse change spans");
        assert_eq!(spans.as_slice(), &[
            CheckItem::Span { path: Text::from_str_in("src/a b.rs", alloc), start: 1, count: 2 },
            CheckItem::Span { path: Text::from_str_in("main.rs", alloc), start: 0, count: 0 },
            CheckItem::Span { path: Text::from_str_in("main.rs", alloc), start: 9, count: 0 },
        ]);
    }

    #[test]
    fn check_changes_rejects_invalid_paths_rows_and_overflows() {
        let arena = blaze_own::HeapArena::new();
        for text in [
            "", "\n", "a.rs", "a.rs\t1", "a.rs\t1\t2\t3", "\t1\t1", " \t1\t1",
            "/a.rs\t1\t1", "./a.rs\t1\t1", "src/../a.rs\t1\t1", "src//a.rs\t1\t1",
            "C:/a.rs\t1\t1", "src\\a.rs\t1\t1", "a\0.rs\t1\t1", "src/\t1\t1",
            "a.rs\t0\t1", "a.rs\t-1\t0", "a.rs\t+1\t1", "a.rs\t1\t+1", "a.rs\t1\tx",
            "a.rs\t4294967296\t0", "a.rs\t1\t4294967296", "a.rs\t4294967295\t0",
            "a.rs\t4294967294\t2", "a.rs\t1\t1\n\n",
        ] {
            assert!(matches!(parse_changes("changes.tsv", text, arena.alloc()),
                Err(BootstrapError::Cli(_))), "{text:?}");
        }
        let Err(BootstrapError::Cli(msg)) = parse_changes("changes.tsv", "a.rs\t1\t1\nbad", arena.alloc())
            else { panic!("expected a malformed second row") };
        assert!(msg.as_str().contains("changes.tsv:2:"));
        let Err(BootstrapError::Cli(msg)) = parse_changes("changes.tsv", "a.rs\t1\tx", arena.alloc())
            else { panic!("expected a malformed count") };
        assert!(msg.as_str().contains("changes.tsv:1: invalid decimal u32 count x:"));
        let Err(BootstrapError::Cli(msg)) = parse_args(&["build", "--check-item", "abcd"], arena.alloc())
            else { panic!("expected a short hex key") };
        assert!(msg.as_str().contains("abcd"));
        assert!(msg.as_str().contains("Length"));
    }

    #[test]
    fn check_item_accepts_both_selector_forms_and_offline_records() {
        let arena = blaze_own::HeapArena::new();
        let alloc = arena.alloc();
        let action = parse_args(
            &["build", "--check-item", "demo::work", "--out-dir", "records"], alloc,
        );
        let CliAction::Build(named) = crate::must_ok(action, "parse named selector")
            else { panic!("expected build arguments") };
        let Some([CheckItem::Named { krate, name }]) = named.check_items.as_deref() else {
            panic!("expected a named selector")
        };
        assert_eq!(krate.as_str(), "demo");
        assert_eq!(name.as_str(), "work");
        assert_eq!(crate::must_some(named.out_dir.as_ref(), "output directory").as_str(), "records");
        let action = parse_args(
            &["build", "--check-item=0123456789ABCDEF0123456789abcdef"], alloc,
        );
        let CliAction::Build(keyed) = crate::must_ok(action, "parse key selector")
            else { panic!("expected build arguments") };
        assert_eq!(crate::must_some(keyed.check_items.as_deref(), "key selector"), &[
            CheckItem::Key(ItemKey(0x0123456789abcdef0123456789abcdef)),
        ]);
    }

    #[test]
    fn check_item_preserves_mixed_selector_order() {
        let arena = blaze_own::HeapArena::new();
        let alloc = arena.alloc();
        let action = parse_args(
            &["build", "--check-item=demo::work,0123456789abcdef0123456789abcdef,helper::two"], alloc,
        );
        let CliAction::Build(args) = crate::must_ok(action, "parse mixed selectors")
            else { panic!("expected build arguments") };
        let Some([
            CheckItem::Named { krate, name },
            CheckItem::Key(key),
            CheckItem::Named { krate: other, name: last },
        ]) = args.check_items.as_deref() else { panic!("expected three selectors") };
        assert_eq!((krate.as_str(), name.as_str()), ("demo", "work"));
        assert_eq!(*key, ItemKey(0x0123456789abcdef0123456789abcdef));
        assert_eq!((other.as_str(), last.as_str()), ("helper", "two"));
    }

    #[test]
    fn check_item_rejects_invalid_selectors_before_workspace_setup() {
        let arena = blaze_own::HeapArena::new();
        for value in [
            "demo", "demo::", "::work", "demo:::work", "demo::mod::work",
            "--demo::work", "demo::-w", "demo::a b", "demo\t::work", "demo::work\n",
            "0123456789abcdef0123456789abcde", "0123456789abcdef0123456789abcdef0",
            "0123456789abcdef0123456789abcdeg",
            ",demo::work", "demo::work,", "demo::work,,helper::two", "demo::work,invalid,helper::two",
            "demo::work, helper::two",
        ] {
            assert!(matches!(parse_args(&["build", "--check-item", value], arena.alloc()),
                Err(BootstrapError::Cli(_))), "{value:?}");
        }
    }

    #[test]
    fn check_item_rejects_missing_duplicate_or_conflicting_options() {
        let arena = blaze_own::HeapArena::new();
        let cases: &[&[&str]] = &[
            &["build", "--check-item"],
            &["build", "--check-item="],
            &["build", "--check-item", "  "],
            &["build", "--check-item", "--print-closure"],
            &["build", "--check-item", "a::b", "--check-item=a::c"],
            &["build", "--print-closure", "--check-item=a::b"],
            &["build", "--check-item=a::b", "-o", "bin"],
            &["build", "--out=bin", "--check-item", "a::b"],
        ];
        for args in cases {
            assert!(matches!(parse_args(args, arena.alloc()), Err(BootstrapError::Cli(_))), "{args:?}");
        }
    }
}
