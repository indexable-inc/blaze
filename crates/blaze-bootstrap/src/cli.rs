//! Sans-IO command-line argument parser for `blaze-bootstrap`.

use blaze_own::{ABox, AString, Alloc};

use crate::error::{BootstrapError, fmt_msg};

/// Usage text printed for `--help` / `-h`.
pub const USAGE: &str = "\
usage: blaze-bootstrap build [OPTIONS]

Offline Stage-1 bootstrap compiler over Blaze's severed core compiler crates.
Zero network, zero CAS store, zero JIT, zero daemon, zero sockets.

OPTIONS:
  --manifest-path <Cargo.toml>   Path to workspace or package Cargo.toml (default: Cargo.toml)
  -p, --package <package>        Package to build
  --bin <name>                   Binary target name to compile and link
  --target <triple>              Target triple (aarch64-apple-darwin, aarch64-unknown-linux-gnu, x86_64-unknown-linux-gnu)
  -o, --out <output-binary>      Explicit output executable path
  --out-dir <dir>                Output directory for binary and intermediate artifacts (default: target/blaze-bootstrap)
  --sysroot <path>               Offline toolchain shelf directory (default: $HOME/.blaze/toolchain)
  --print-closure                Print resolved crate graph in topological order and exit
  -h, --help                     Print this help text
";

/// Parsed top-level CLI action.
#[derive(Debug, PartialEq, Eq)]
pub enum CliAction<'a> {
    Help,
    Build(ABox<'a, BuildArgs<'a>>),
}

/// Explicit arguments for `blaze-bootstrap build`.
#[derive(Debug, PartialEq, Eq)]
pub struct BuildArgs<'a> {
    pub manifest_path: Option<AString<'a>>,
    pub package: Option<AString<'a>>,
    pub bin: Option<AString<'a>>,
    pub target: Option<AString<'a>>,
    pub out: Option<AString<'a>>,
    pub out_dir: Option<AString<'a>>,
    pub sysroot: Option<AString<'a>>,
    pub print_closure: bool,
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
            sysroot: None,
            print_closure: false,
        }
    }
}

/// Parses `argv` (excluding argv[0]) into a typed [`CliAction`].
pub fn parse_args<'a>(args: &[&str], alloc: Alloc<'a>) -> Result<CliAction<'a>, BootstrapError<'a>> {
    let Some((&first, rest)) = args.split_first() else {
        return Err(BootstrapError::Cli(fmt_msg(
            format_args!("expected subcommand `build` (pass --help for usage)"),
            alloc,
        )));
    };
    if first == "-h" || first == "--help" || first == "help" {
        return Ok(CliAction::Help);
    }
    if first != "build" {
        return Err(BootstrapError::Cli(fmt_msg(
            format_args!("unknown subcommand `{first}`; expected `build`"),
            alloc,
        )));
    }

    let mut parsed = BuildArgs::empty();
    let mut i = 0usize;
    while i < rest.len() {
        let arg = rest[i];
        match arg {
            "-h" | "--help" => return Ok(CliAction::Help),
            "--print-closure" => {
                parsed.print_closure = true;
                i += 1;
            }
            "--manifest-path" => {
                let val = take_value(rest, &mut i, "--manifest-path", alloc)?;
                parsed.manifest_path = Some(val);
            }
            "-p" | "--package" => {
                let val = take_value(rest, &mut i, arg, alloc)?;
                parsed.package = Some(val);
            }
            "--bin" => {
                let val = take_value(rest, &mut i, "--bin", alloc)?;
                parsed.bin = Some(val);
            }
            "--target" => {
                let val = take_value(rest, &mut i, "--target", alloc)?;
                parsed.target = Some(val);
            }
            "-o" | "--out" => {
                let val = take_value(rest, &mut i, arg, alloc)?;
                parsed.out = Some(val);
            }
            "--out-dir" => {
                let val = take_value(rest, &mut i, "--out-dir", alloc)?;
                parsed.out_dir = Some(val);
            }
            "--sysroot" => {
                let val = take_value(rest, &mut i, "--sysroot", alloc)?;
                parsed.sysroot = Some(val);
            }
            other => {
                if let Some((flag, val)) = other.split_once('=') {
                    let s = AString::from_str_in(val, alloc);
                    match flag {
                        "--manifest-path" => parsed.manifest_path = Some(s),
                        "--package" => parsed.package = Some(s),
                        "--bin" => parsed.bin = Some(s),
                        "--target" => parsed.target = Some(s),
                        "--out" => parsed.out = Some(s),
                        "--out-dir" => parsed.out_dir = Some(s),
                        "--sysroot" => parsed.sysroot = Some(s),
                        _ => {
                            return Err(BootstrapError::Cli(fmt_msg(
                                format_args!("unknown flag `{other}`"),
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

    Ok(CliAction::Build(ABox::new_in(parsed, alloc)))
}

fn take_value<'a>(
    rest: &[&str],
    index: &mut usize,
    flag: &str,
    alloc: Alloc<'a>,
) -> Result<AString<'a>, BootstrapError<'a>> {
    let next = *index + 1;
    let Some(&value) = rest.get(next) else {
        return Err(BootstrapError::Cli(fmt_msg(
            format_args!("flag `{flag}` requires a value"),
            alloc,
        )));
    };
    *index += 2;
    Ok(AString::from_str_in(value, alloc))
}
