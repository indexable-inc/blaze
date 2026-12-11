//! Transparent `git`-style sibling tool dispatcher for lean core `blaze`.
//!
//! Heavy optional subcommands (`prove`, `repl`/`eval`, `mcp`, `codemod`, `deploy`) live in
//! dedicated lean workspace binary crates (`blaze-tool-*`) sharing the exact same workspace
//! libraries with zero code duplication. When invoked via `blaze <subcmd> ...`, core `blaze`
//! locates `blaze-<tool>` beside `current_exe()` or in `$BLAZE_HOME/bin` (`~/.blaze/bin`),
//! forwards all arguments/stdio/exit status cleanly (`exec` on Unix, inherited child spawn on
//! Windows), and fails loudly with a crisp `FixBox` build command when absent (Rule 3).

#![blaze::host_glue]

use std::process::{Command, Stdio};

use blaze_own::{AString, Alloc, Heap, Vec as OwnVec};
use blaze_report::frame::{Caps, Choice};
use blaze_report::frame::plain::View;
pub(crate) use blaze_tool_rt::sibling::{
    MissingTool, SiblingTool, forwarded_args, render_missing_tool_fix_box, resolve_tool_with,
};
use bstd::Cx;
use bstd::args::Args;
use bstd::entry::Status;
use bstd::env::Env;
use bstd::mem::Frame;
use bstd::out::Out;

use crate::CliError;

#[cfg(windows)]
const EXE_SUFFIX: &str = ".exe";
#[cfg(not(windows))]
const EXE_SUFFIX: &str = "";

enum ToolEnvIgnore {
    InvalidHomeVar,
}

impl bstd::error::Why for ToolEnvIgnore {
    fn id(self) -> &'static str {
        match self {
            ToolEnvIgnore::InvalidHomeVar => {
                "invalid-home-var: malformed BLAZE_HOME/HOME env var is skipped while probing sibling tool paths"
            }
        }
    }
}

/// Resolves the installed filesystem path of `tool` across `[current_exe_dir, $BLAZE_HOME/bin]`,
/// returning a typed [`MissingTool`] carrying the exact build command and searched paths when absent.
pub(crate) fn resolve_sibling_tool<'a>(
    tool: SiblingTool,
    env: Option<&Env>,
    alloc: Alloc<'a>,
) -> Result<AString<'a>, MissingTool<'a>> {
    let exe_owned = std::env::current_exe().ok();
    let exe_str = exe_owned.as_ref().and_then(|p| p.to_str());
    let bh = match crate::blaze_home(env) {
        Ok(v) => v,
        Err(err) => {
            bstd::error::ignored(err, ToolEnvIgnore::InvalidHomeVar);
            None
        }
    };
    let uh = match crate::user_home(env) {
        Ok(v) => v,
        Err(err) => {
            bstd::error::ignored(err, ToolEnvIgnore::InvalidHomeVar);
            None
        }
    };

    resolve_tool_with(
        tool,
        exe_str,
        bh,
        uh,
        EXE_SUFFIX,
        |candidate| std::path::Path::new(candidate).is_file(),
        alloc,
    )
}

/// Prints a typed missing-tool refusal and crisp copy-paste `FixBox` to `err`.
pub(crate) fn emit_missing_tool(
    cx: &Cx,
    err: &Out,
    missing: &MissingTool<'_>,
    alloc: Alloc<'_>,
) -> Result<(), CliError> {
    err.line(cx, format_args!("error: {missing}"))?;
    let caps = if err.is_terminal() { Caps::RICH } else { Caps::LINES };
    let rendered = render_missing_tool_fix_box(missing, caps, alloc);
    if !rendered.is_empty() {
        err.write_all(cx, rendered.as_bytes())?;
    }
    Ok(())
}

/// Transparently dispatches `blaze <subcmd> [args...]` to its sibling binary `blaze-<tool>`.
///
/// On Unix, replaces the current process via `exec` so PID, TTY, signals, stdio, and exit code
/// are preserved identically. Fails loudly with a `FixBox` build command if `blaze-<tool>` is
/// not installed (Rule 3: zero silent fallbacks).
pub(crate) fn dispatch_sibling_tool(
    cx: &Cx,
    tool: SiblingTool,
    args: &Args,
    env: Option<&Env>,
    err: &Out,
    heap: &'static Heap,
) -> Result<Status, CliError> {
    let alloc = heap.alloc();
    let bin_path = match resolve_sibling_tool(tool, env, alloc) {
        Ok(path) => path,
        Err(missing) => {
            emit_missing_tool(cx, err, &missing, alloc)?;
            return Ok(Status::FAILED);
        }
    };

    let frame = cx.frame();
    let mut raw: OwnVec<&str, &Frame> = OwnVec::with_capacity_in(args.len(), frame);
    raw.extend(args.each());
    let fwd = forwarded_args(raw.as_slice(), alloc);

    exec_or_spawn_inherited(cx, bin_path.as_str(), fwd.as_slice(), err)
}

fn exec_or_spawn_inherited(
    cx: &Cx,
    bin_path: &str,
    fwd_args: &[&str],
    err: &Out,
) -> Result<Status, CliError> {
    let mut cmd = Command::new(bin_path);
    cmd.args(fwd_args);

    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt as _;
        let exec_err = cmd.exec();
        err.line(
            cx,
            format_args!("error: failed to exec sibling binary `{bin_path}`: {exec_err}"),
        )?;
        Ok(Status::FAILED)
    }

    #[cfg(not(unix))]
    {
        cmd.stdin(Stdio::inherit())
            .stdout(Stdio::inherit())
            .stderr(Stdio::inherit());
        match cmd.status() {
            Ok(status) => {
                let code = status.code().unwrap_or(1);
                Ok(Status(u8::try_from(code.clamp(0, 255)).unwrap_or(1)))
            }
            Err(spawn_err) => {
                err.line(
                    cx,
                    format_args!("error: failed to launch sibling binary `{bin_path}`: {spawn_err}"),
                )?;
                Ok(Status::FAILED)
            }
        }
    }
}

/// Runs the post-`blaze check` verification hook through sibling `blaze-prove --check-hook`.
///
/// - When `explicit_verify` is `true` (`blaze check --verify`), a missing `blaze-prove` binary
///   fails loudly with a `FixBox` build command (Rule 3).
/// - When `explicit_verify` is `false` (default lean `blaze check`), a missing `blaze-prove`
///   binary returns `Ok(Status::OK)` so lean core `blaze check` runs without optional tools.
#[expect(
    clippy::too_many_arguments,
    reason = "post-check hook forwards checked scope and rendering capabilities to sibling blaze-prove"
)]
pub(crate) fn run_check_verify_hook(
    cx: &Cx,
    env: Option<&Env>,
    dir: Option<&str>,
    manifest_path: Option<&str>,
    packages: &[&str],
    explicit_verify: bool,
    view: Option<View>,
    color: Choice,
    stats: bool,
    err: &Out,
    heap: &'static Heap,
) -> Result<Status, CliError> {
    if cx.is_simulated() {
        return Ok(Status::OK);
    }

    let alloc = heap.alloc();
    let bin_path = match resolve_sibling_tool(SiblingTool::Prove, env, alloc) {
        Ok(path) => path,
        Err(missing) => {
            if explicit_verify {
                emit_missing_tool(cx, err, &missing, alloc)?;
                return Ok(Status::FAILED);
            }
            return Ok(Status::OK);
        }
    };

    let mut hook_args: OwnVec<&str, Alloc<'static>> = OwnVec::new_in(alloc);
    hook_args.push("--check-hook");
    if let Some(d) = dir {
        hook_args.push("--dir");
        hook_args.push(d);
    }
    if let Some(mp) = manifest_path {
        hook_args.push("--manifest-path");
        hook_args.push(mp);
    }
    for &pkg in packages {
        hook_args.push("-p");
        hook_args.push(pkg);
    }
    if explicit_verify {
        hook_args.push("--explicit");
    }
    if let Some(v) = view {
        hook_args.push("--view");
        hook_args.push(match v {
            View::Person => "person",
            View::Agent => "agent",
            View::Json => "json",
        });
    }
    hook_args.push("--color");
    hook_args.push(match color {
        Choice::Auto => "auto",
        Choice::Always => "always",
        Choice::Never => "never",
    });
    if stats {
        hook_args.push("--stats");
    }

    let mut cmd = Command::new(bin_path.as_str());
    cmd.args(hook_args.as_slice())
        .stdin(Stdio::null())
        .stdout(Stdio::inherit())
        .stderr(Stdio::inherit());
    match cmd.status() {
        Ok(status) => {
            let code = status.code().unwrap_or(1);
            Ok(Status(u8::try_from(code.clamp(0, 255)).unwrap_or(1)))
        }
        Err(spawn_err) => {
            err.line(
                cx,
                format_args!(
                    "error: failed to launch sibling `{}` for verification: {spawn_err}",
                    bin_path.as_str()
                ),
            )?;
            Ok(Status::FAILED)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn resolves_sibling_binary_path_and_prefers_current_exe_dir() {
        let alloc = blaze_own::testing::heap().alloc();
        let resolved = resolve_tool_with(
            SiblingTool::Prove,
            Some("/opt/blaze/bin/blaze"),
            Some("/var/blaze-home"),
            Some("/Users/dev"),
            "",
            |p| p == "/opt/blaze/bin/blaze-prove" || p == "/var/blaze-home/bin/blaze-prove",
            alloc,
        )
        .expect("should resolve sibling next to current_exe");
        assert_eq!(resolved.as_str(), "/opt/blaze/bin/blaze-prove");

        let from_home = resolve_tool_with(
            SiblingTool::Prove,
            Some("/opt/blaze/bin/blaze"),
            Some("/var/blaze-home"),
            Some("/Users/dev"),
            "",
            |p| p == "/var/blaze-home/bin/blaze-prove",
            alloc,
        )
        .expect("should fall back to BLAZE_HOME/bin when absent beside exe");
        assert_eq!(from_home.as_str(), "/var/blaze-home/bin/blaze-prove");
    }

    #[test]
    fn preserves_all_forwarded_args_verbatim() {
        let alloc = blaze_own::testing::heap().alloc();
        let raw = [
            "blaze",
            "prove",
            "--fuel",
            "4096",
            "--view=json",
            "crates/foo/src/lib.rs",
            "--",
            "extra",
        ];
        let fwd = forwarded_args(&raw, alloc);
        assert_eq!(
            fwd.as_slice(),
            &["prove", "--fuel", "4096", "--view=json", "crates/foo/src/lib.rs", "--", "extra"]
        );
    }

    #[test]
    fn returns_typed_missing_tool_with_exact_build_command_when_absent() {
        let alloc = blaze_own::testing::heap().alloc();
        for &(tool, expected_bin, expected_pkg, expected_cmd) in &[
            (SiblingTool::Prove, "blaze-prove", "blaze-tool-prove", "blaze build -p blaze-tool-prove"),
            (SiblingTool::Repl, "blaze-repl", "blaze-tool-repl", "blaze build -p blaze-tool-repl"),
            (SiblingTool::Mcp, "blaze-mcp", "blaze-tool-mcp", "blaze build -p blaze-tool-mcp"),
            (SiblingTool::Codemod, "blaze-codemod", "blaze-tool-codemod", "blaze build -p blaze-tool-codemod"),
            (SiblingTool::Deploy, "blaze-deploy", "blaze-tool-deploy", "blaze build -p blaze-tool-deploy"),
        ] {
            let missing = resolve_tool_with(
                tool,
                Some("/tmp/nonexistent/blaze"),
                None,
                Some("/Users/dev"),
                "",
                |_| false,
                alloc,
            )
            .expect_err("absent tool must return MissingTool");

            assert_eq!(missing.tool, tool);
            assert_eq!(missing.binary_name(), expected_bin);
            assert_eq!(missing.package_name(), expected_pkg);
            assert_eq!(missing.build_command(), expected_cmd);
            assert_eq!(missing.searched.len(), 2);

            let rendered = render_missing_tool_fix_box(&missing, Caps::LINES, alloc);
            assert!(
                rendered.as_str().contains(expected_cmd),
                "FixBox for {expected_bin} missing build command `{expected_cmd}`:\n{}",
                rendered.as_str()
            );
        }
    }

    #[test]
    fn maps_every_split_subcommand_and_leaves_core_commands_in_process() {
        assert_eq!(SiblingTool::from_subcommand("prove"), Some(SiblingTool::Prove));
        assert_eq!(SiblingTool::from_subcommand("repl"), Some(SiblingTool::Repl));
        assert_eq!(SiblingTool::from_subcommand("eval"), Some(SiblingTool::Repl));
        assert_eq!(SiblingTool::from_subcommand("mcp"), Some(SiblingTool::Mcp));
        assert_eq!(SiblingTool::from_subcommand("codemod"), Some(SiblingTool::Codemod));
        assert_eq!(SiblingTool::from_subcommand("deploy"), Some(SiblingTool::Deploy));

        for core_cmd in ["check", "build", "run", "test", "gc", "self", "store", "why", "explain", "prof", "jit-exec", "rpc"] {
            assert_eq!(SiblingTool::from_subcommand(core_cmd), None, "`{core_cmd}` must remain in core blaze");
        }
    }
}
