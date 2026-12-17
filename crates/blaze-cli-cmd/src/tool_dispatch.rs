//! Transparent `git`-style sibling tool dispatcher for lean core `blaze`.
//!
//! Resolve beside the current executable, then in the Blaze home bin directory, then on PATH.
//! Known workspace commands retain their command word (for aliases) and get a build hint on a
//! miss. External commands see only their own arguments and preserve parser diagnostics on a miss.

#![blaze::host_glue]

use std::process::{Command, Stdio};

use blaze_cli_core::env::{EnvError, blaze_home, env_var, format_usage_text, user_home};
use blaze_own::fixed::FixedString;
use blaze_own::{Alloc, Heap};
use blaze_report::frame::{Caps, Choice};
use blaze_report::frame::plain::View;
pub use blaze_tool_rt::sibling::{
    Forwarding, MissingTool, SiblingTool, forwarded_args, render_missing_tool_fix_box,
    resolve_external_with, resolve_tool_with, valid_subcommand,
};
use bstd::Cx;
use bstd::args::Args;
use bstd::entry::Status;
use bstd::env::Env;
use bstd::out::{Out, OutError};

#[derive(Debug)]
pub enum ToolDispatchError {
    Env(EnvError),
    Out(OutError),
    UsageText(FixedString<160>),
    Text { what: &'static str },
}

blaze_own::enum_from!(ToolDispatchError {
    Env(EnvError),
    Out(OutError),
});

#[cfg(windows)]
const EXE_SUFFIX: &str = ".exe";
#[cfg(not(windows))]
const EXE_SUFFIX: &str = "";

struct ToolSearch<'a> {
    exe: std::path::PathBuf,
    blaze_home: Option<&'a str>,
    user_home: Option<&'a str>,
    path_env: Option<&'a str>,
}

impl<'a> ToolSearch<'a> {
    fn read(env: Option<&'a Env>) -> Result<Self, ToolDispatchError> {
        let exe = std::env::current_exe().map_err(|error| {
            ToolDispatchError::UsageText(format_usage_text(&format_args!("locating blaze for sibling lookup: {error}")))
        })?;
        let blaze_home = blaze_home(env)?;
        let user_home = if blaze_home.is_none() { user_home(env)? } else { None };
        Ok(Self { exe, blaze_home, user_home, path_env: env_var(env, "PATH")? })
    }

    fn exe_path(&self) -> Result<&str, ToolDispatchError> {
        self.exe.to_str().ok_or_else(|| ToolDispatchError::Text { what: "blaze executable path is not UTF-8 during sibling lookup" })
    }

    fn known<'b>(&self, tool: SiblingTool, alloc: Alloc<'b>) -> Result<Result<Command, MissingTool<'b>>, ToolDispatchError> {
        Ok(resolve_tool_with(
            tool,
            Some(self.exe_path()?),
            self.blaze_home,
            self.user_home,
            self.path_env,
            EXE_SUFFIX,
            executable,
            alloc,
        ).map(|path| Command::new(path.as_str())))
    }
}

/// Skip directories and non-executable files. On a probe error other than absence, try the
/// exact path so exec/spawn reports the OS refusal instead of running a lower-priority tool.
fn executable(candidate: &str) -> bool {
    let metadata = match std::fs::metadata(candidate) {
        Ok(metadata) => metadata,
        Err(error) => return !matches!(error.kind(), std::io::ErrorKind::NotFound | std::io::ErrorKind::NotADirectory),
    };
    if !metadata.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        metadata.permissions().mode() & 0o111 != 0
    }
    #[cfg(not(unix))]
    {
        true
    }
}

pub fn dispatch_external(
    cx: &Cx,
    args: &Args,
    env: Option<&Env>,
    err: &Out,
    heap: &'static Heap,
) -> Result<Option<Status>, ToolDispatchError> {
    let Some(sub) = args.get(1).filter(|word| valid_subcommand(word)) else {
        return Ok(None);
    };
    let search = ToolSearch::read(env)?;
    let path = match resolve_external_with(
        sub,
        Some(search.exe_path()?),
        search.blaze_home,
        search.user_home,
        search.path_env,
        EXE_SUFFIX,
        executable,
        heap.alloc(),
    ) {
        Ok(path) => path,
        Err(searched) => {
            let unknown = bstd::cli::CliError::UnknownSubcommand {
                name: sub,
                suggestion: bstd::cli::suggest_subcommand(&blaze_cli_spec::blaze_app::BLAZE_APP, sub),
            };
            bstd::cli::write_error(cx, err, env, &blaze_cli_spec::blaze_app::BLAZE_APP, &[sub], &unknown)?;
            err.line(cx, format_args!(
                "`blaze-{sub}` was not found beside `blaze`, in the Blaze home bin directory or on PATH{searched}"
            ))?;
            return Ok(Some(Status::FAILED));
        }
    };
    let mut cmd = Command::new(path.as_str());
    cmd.args(forwarded_args(args.each(), Forwarding::External));
    exec_or_spawn_inherited(cx, cmd, err).map(Some)
}

/// Prints a typed missing-tool refusal and crisp copy-paste `FixBox` to `err`.
pub fn emit_missing_tool(
    cx: &Cx,
    err: &Out,
    missing: &MissingTool<'_>,
    alloc: Alloc<'_>,
) -> Result<(), ToolDispatchError> {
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
pub fn dispatch_sibling_tool(
    cx: &Cx,
    tool: SiblingTool,
    args: &Args,
    env: Option<&Env>,
    err: &Out,
    heap: &'static Heap,
) -> Result<Status, ToolDispatchError> {
    let alloc = heap.alloc();
    let mut cmd = match ToolSearch::read(env)?.known(tool, alloc)? {
        Ok(cmd) => cmd,
        Err(missing) => {
            emit_missing_tool(cx, err, &missing, alloc)?;
            return Ok(Status::FAILED);
        }
    };

    cmd.args(forwarded_args(args.each(), Forwarding::Workspace));
    exec_or_spawn_inherited(cx, cmd, err)
}

fn exec_or_spawn_inherited(
    cx: &Cx,
    mut cmd: Command,
    err: &Out,
) -> Result<Status, ToolDispatchError> {
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt as _;
        let exec_err = cmd.exec();
        let bin_path = cmd.get_program().to_string_lossy();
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
            Ok(status) => match status.code() {
                Some(code) => match u8::try_from(code) {
                    Ok(byte) => Ok(Status(byte)),
                    // Windows process codes have 32 bits, whereas bstd Status has eight.
                    Err(_) => std::process::exit(code),
                },
                None => Err(ToolDispatchError::Text { what: "sibling process ended without an exit code" }),
            },
            Err(spawn_err) => {
                let bin_path = cmd.get_program().to_string_lossy();
                err.line(
                    cx,
                    format_args!("error: failed to launch sibling binary `{bin_path}`: {spawn_err}"),
                )?;
                Ok(Status::FAILED)
            }
        }
    }
}

/// Windows exposes exception codes as negative i32 values. Clamping those
/// to zero would report a crashed verifier as a successful check.
fn verify_status(code: Option<i32>) -> Status {
    let Some(code) = code else { return Status::FAILED };
    Status(u8::try_from(code.min(255)).unwrap_or(1))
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
pub fn run_check_verify_hook(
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
) -> Result<Status, ToolDispatchError> {
    if cx.is_simulated() {
        return Ok(Status::OK);
    }

    let alloc = heap.alloc();
    let mut cmd = match ToolSearch::read(env)?.known(SiblingTool::Prove, alloc)? {
        Ok(cmd) => cmd,
        Err(missing) => {
            if explicit_verify {
                emit_missing_tool(cx, err, &missing, alloc)?;
                return Ok(Status::FAILED);
            }
            return Ok(Status::OK);
        }
    };

    cmd.arg("--check-hook");
    if let Some(d) = dir {
        cmd.arg("--dir").arg(d);
    }
    if let Some(mp) = manifest_path {
        cmd.arg("--manifest-path").arg(mp);
    }
    for &pkg in packages {
        cmd.arg("-p").arg(pkg);
    }
    if explicit_verify {
        cmd.arg("--explicit");
    }
    if let Some(v) = view {
        cmd.arg("--view").arg(match v {
            View::Person => "person",
            View::Agent => "agent",
            View::Json => "json",
        });
    }
    cmd.arg("--color").arg(match color {
        Choice::Auto => "auto",
        Choice::Always => "always",
        Choice::Never => "never",
    });
    if stats {
        cmd.arg("--stats");
    }

    cmd.stdin(Stdio::null())
        .stdout(Stdio::inherit())
        .stderr(Stdio::inherit());
    match cmd.status() {
        Ok(status) => Ok(verify_status(status.code())),
        Err(spawn_err) => {
            err.line(
                cx,
                format_args!(
                    "error: failed to launch sibling `{}` for verification: {spawn_err}",
                    cmd.get_program().to_string_lossy()
                ),
            )?;
            Ok(Status::FAILED)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{
        Args, Caps, Forwarding, MissingTool, SiblingTool, Status, forwarded_args,
        render_missing_tool_fix_box, resolve_external_with, resolve_tool_with, verify_status,
    };
    use crate::parse_util::{external_candidate, transport_args};
    use blaze_tool_rt::guarded;

    #[test]
    fn verification_only_succeeds_on_a_zero_exit() {
        assert_eq!(verify_status(Some(0)), Status::OK);
        assert_eq!(verify_status(Some(21)), Status(21));
        assert_eq!(verify_status(Some(256)), Status(255));
        assert_eq!(verify_status(Some(0xc000_0005u32.cast_signed())), Status::FAILED);
        assert_eq!(verify_status(None), Status::FAILED);
    }

    #[test]
    fn resolves_sibling_binary_path_and_prefers_current_exe_dir() -> Result<(), MissingTool<'static>> {
        let alloc = blaze_own::testing::heap().alloc();
        let resolved = resolve_tool_with(
            SiblingTool::Prove,
            Some("/opt/blaze/bin/blaze"),
            Some("/var/blaze-home"),
            Some("/Users/dev"),
            Some("/opt/blaze/bin:/other"),
            "",
            |p| p == "/opt/blaze/bin/blaze-prove" || p == "/var/blaze-home/bin/blaze-prove",
            alloc,
        )?;
        assert_eq!(resolved.as_str(), "/opt/blaze/bin/blaze-prove");

        let from_home = resolve_tool_with(
            SiblingTool::Prove,
            Some("/opt/blaze/bin/blaze"),
            Some("/var/blaze-home"),
            Some("/Users/dev"),
            Some("/opt/blaze/bin:/other"),
            "",
            |p| p == "/var/blaze-home/bin/blaze-prove" || p == "/other/blaze-prove",
            alloc,
        )?;
        assert_eq!(from_home.as_str(), "/var/blaze-home/bin/blaze-prove");

        let from_path = resolve_tool_with(
            SiblingTool::Prove, Some("/out/blaze"), None, Some("/home"), Some("/other:/last"), "",
            |p| p == "/other/blaze-prove" || p == "/last/blaze-prove", alloc,
        )?;
        assert_eq!(from_path.as_str(), "/other/blaze-prove");
        Ok(())
    }

    #[test]
    fn preserves_all_forwarded_args_verbatim() {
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
        assert!(forwarded_args(raw.into_iter(), Forwarding::Workspace).eq(raw[1..].iter().copied()));
        assert!(forwarded_args(raw.into_iter(), Forwarding::External).eq(raw[2..].iter().copied()));
    }

    #[test]
    fn only_valid_unregistered_names_can_reach_external_dispatch() {
        use blaze_cli_spec::blaze_app::BLAZE_APP;
        for spec in BLAZE_APP.subcommands {
            assert!(!external_candidate(spec.name));
            for &alias in spec.aliases {
                assert!(!external_candidate(alias));
            }
        }
        for renamed in BLAZE_APP.renamed {
            assert!(!external_candidate(renamed.old));
        }
        for sub in ["", "../foo", "--foo", "help", "status", "daemon"] {
            assert!(!external_candidate(sub));
        }
        let raw = ["blaze", "third_party-2", "--no-daemon", "--", "a b"];
        assert!(external_candidate(raw[1]));
        let alloc = blaze_own::testing::heap().shared();
        let args = Args::from_list(bstd::args::ArgList::from_slices_in(&raw, alloc));
        let (args, local) = transport_args(args, alloc);
        assert!(local);
        assert!(forwarded_args(args.each(), Forwarding::External).eq(raw[2..].iter().copied()));
    }

    #[test]
    fn external_path_miss_reports_all_candidates_and_rejects_invalid_tokens() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        for sub in ["../foo", "--foo", "", "external-ok"] {
            let Err(searched) = resolve_external_with(
                sub, Some("/out/blaze"), Some("/home"), None, Some("/bin:/out:/bin::"), "", |_| false, alloc,
            ) else {
                return Err("external command resolved despite no matching candidate");
            };
            if sub == "external-ok" {
                assert_eq!(searched.paths.len(), 3);
                assert_eq!(searched.paths[2].as_str(), "/bin/blaze-external-ok");
            } else {
                assert!(searched.paths.is_empty());
            }
        }
        Ok(())
    }

    #[test]
    fn returns_typed_missing_tool_with_exact_build_command_when_absent() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        for &tool in SiblingTool::ALL {
            let spec = blaze_cli_spec::blaze_app::find_subcommand(tool.subcommand())
                .ok_or("workspace tool must have a registered CLI spec")?;
            assert_eq!(SiblingTool::from_subcommand(spec.name), Some(tool));
            let package = match spec.name {
                "env" | "home" | "os" | "update" => "env",
                "login" | "logout" | "query" => "query",
                "man" | "completions" | "__complete" => "shell",
                name => name,
            };
            let expected_bin = guarded::format_scratch(alloc, format_args!("blaze-{}", spec.name));
            let expected_pkg = guarded::format_scratch(alloc, format_args!("blaze-tool-{package}"));
            let expected_cmd = if matches!(package, "env" | "shell" | "query") {
                guarded::format_scratch(alloc, format_args!("blaze build -p blaze-tool-{package} --bin {}", expected_bin.as_str()))
            } else {
                guarded::format_scratch(alloc, format_args!("blaze build -p blaze-tool-{package}"))
            };
            let Err(missing) = resolve_tool_with(
                tool,
                Some("/tmp/nonexistent/blaze"),
                None,
                Some("/Users/dev"),
                Some("/opt/blaze/bin:/other"),
                "",
                |_| false,
                alloc,
            ) else {
                return Err("absent tool must return MissingTool");
            };

            assert_eq!(missing.tool, tool);
            assert_eq!(missing.binary_name(), expected_bin.as_str());
            assert_eq!(missing.package_name(), expected_pkg.as_str());
            assert_eq!(missing.build_command(), expected_cmd.as_str());
            assert_eq!(missing.searched.len(), 4);

            let expected_bin = expected_bin.as_str();
            let expected_cmd = expected_cmd.as_str();
            let rendered = render_missing_tool_fix_box(&missing, Caps::LINES, alloc);
            assert!(
                rendered.as_str().contains(expected_cmd),
                "FixBox for {expected_bin} missing build command `{expected_cmd}`:\n{}",
                rendered.as_str()
            );
        }
        Ok(())
    }

    #[test]
    fn maps_every_split_subcommand_and_leaves_core_commands_in_process() {
        assert_eq!(SiblingTool::from_subcommand("prove"), Some(SiblingTool::Prove));
        assert_eq!(SiblingTool::from_subcommand("repl"), Some(SiblingTool::Repl));
        assert_eq!(SiblingTool::from_subcommand("eval"), Some(SiblingTool::Repl));
        assert_eq!(SiblingTool::from_subcommand("mcp"), Some(SiblingTool::Mcp));
        assert_eq!(SiblingTool::from_subcommand("codemod"), Some(SiblingTool::Codemod));
        assert_eq!(SiblingTool::from_subcommand("deploy"), Some(SiblingTool::Deploy));

        for core_cmd in ["check", "build", "run", "test", "gc", "self", "store", "why", "explain", "profile", "jit-exec", "rpc"] {
            assert_eq!(SiblingTool::from_subcommand(core_cmd), None, "`{core_cmd}` must remain in core blaze");
        }
    }
}
