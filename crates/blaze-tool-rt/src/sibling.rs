//! Pure sans-IO `git`-style sibling tool resolution, `MissingTool` error model, `FixBox`
//! renderer, and transparent argv forwarding shared by lean core `blaze` and sibling tool binaries.

use core::fmt;

use blaze_own::cap::{BTreeSet, String};
use blaze_own::Alloc;
use blaze_report::frame::{Caps, FixBox, FixOption, fix_box};
use bstd::vfs::MAX_NAME_LEN;

use crate::guarded::{Guarded, Scratch, format_scratch, guard};

/// Optional commands dispatched to known workspace binaries.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SiblingTool {
    Prove,
    Repl,
    Mcp,
    Codemod,
    Deploy,
    Replay,
    Size,
    Inspect,
    Env,
    Home,
    Os,
    Update,
    Prof,
    Top,
    Query,
    Login,
    Logout,
    Completions,
    Man,
    Complete,
}

struct ToolSpec {
    command: &'static str,
    binary: &'static str,
    package: &'static str,
    build: &'static str,
    fix: &'static str,
}

impl SiblingTool {
    pub const ALL: &'static [Self] = &[
        Self::Prove,
        Self::Repl,
        Self::Mcp,
        Self::Codemod,
        Self::Deploy,
        Self::Replay,
        Self::Size,
        Self::Inspect,
        Self::Env,
        Self::Home,
        Self::Os,
        Self::Update,
        Self::Prof,
        Self::Top,
        Self::Query,
        Self::Login,
        Self::Logout,
        Self::Completions,
        Self::Man,
        Self::Complete,
    ];

    pub fn from_subcommand(subcommand: &str) -> Option<Self> {
        let command = if subcommand == "eval" { "repl" } else { subcommand };
        Self::ALL.iter().copied().find(|tool| tool.subcommand() == command)
    }

    // Keep the static strings together for callers that need const access.
    const fn spec(self) -> ToolSpec {
        match self {
            Self::Prove => ToolSpec {
                command: "prove", binary: "blaze-prove", package: "blaze-tool-prove",
                build: "blaze build -p blaze-tool-prove",
                fix: "Build the `blaze-prove` sibling binary for `blaze prove`",
            },
            Self::Repl => ToolSpec {
                command: "repl", binary: "blaze-repl", package: "blaze-tool-repl",
                build: "blaze build -p blaze-tool-repl",
                fix: "Build the `blaze-repl` sibling binary for `blaze repl`",
            },
            Self::Mcp => ToolSpec {
                command: "mcp", binary: "blaze-mcp", package: "blaze-tool-mcp",
                build: "blaze build -p blaze-tool-mcp",
                fix: "Build the `blaze-mcp` sibling binary for `blaze mcp`",
            },
            Self::Codemod => ToolSpec {
                command: "codemod", binary: "blaze-codemod", package: "blaze-tool-codemod",
                build: "blaze build -p blaze-tool-codemod",
                fix: "Build the `blaze-codemod` sibling binary for `blaze codemod`",
            },
            Self::Deploy => ToolSpec {
                command: "deploy", binary: "blaze-deploy", package: "blaze-tool-deploy",
                build: "blaze build -p blaze-tool-deploy",
                fix: "Build the `blaze-deploy` sibling binary for `blaze deploy`",
            },
            Self::Replay => ToolSpec {
                command: "replay", binary: "blaze-replay", package: "blaze-tool-replay",
                build: "blaze build -p blaze-tool-replay",
                fix: "Build the `blaze-replay` sibling binary for `blaze replay`",
            },
            Self::Size => ToolSpec {
                command: "size", binary: "blaze-size", package: "blaze-tool-size",
                build: "blaze build -p blaze-tool-size",
                fix: "Build the `blaze-size` sibling binary for `blaze size`",
            },
            Self::Inspect => ToolSpec {
                command: "inspect", binary: "blaze-inspect", package: "blaze-tool-inspect",
                build: "blaze build -p blaze-tool-inspect",
                fix: "Build the `blaze-inspect` sibling binary for `blaze inspect`",
            },
            Self::Env => ToolSpec {
                command: "env", binary: "blaze-env", package: "blaze-tool-env",
                build: "blaze build -p blaze-tool-env --bin blaze-env",
                fix: "Build the `blaze-env` sibling binary for `blaze env`",
            },
            Self::Home => ToolSpec {
                command: "home", binary: "blaze-home", package: "blaze-tool-env",
                build: "blaze build -p blaze-tool-env --bin blaze-home",
                fix: "Build the `blaze-home` sibling binary for `blaze home`",
            },
            Self::Os => ToolSpec {
                command: "os", binary: "blaze-os", package: "blaze-tool-env",
                build: "blaze build -p blaze-tool-env --bin blaze-os",
                fix: "Build the `blaze-os` sibling binary for `blaze os`",
            },
            Self::Update => ToolSpec {
                command: "update", binary: "blaze-update", package: "blaze-tool-env",
                build: "blaze build -p blaze-tool-env --bin blaze-update",
                fix: "Build the `blaze-update` sibling binary for `blaze update`",
            },
            Self::Prof => ToolSpec {
                command: "prof", binary: "blaze-prof", package: "blaze-tool-prof",
                build: "blaze build -p blaze-tool-prof",
                fix: "Build the `blaze-prof` sibling binary for `blaze prof`",
            },
            Self::Top => ToolSpec {
                command: "top", binary: "blaze-top", package: "blaze-tool-top",
                build: "blaze build -p blaze-tool-top",
                fix: "Build the `blaze-top` sibling binary for `blaze top`",
            },
            Self::Query => ToolSpec {
                command: "query", binary: "blaze-query", package: "blaze-tool-query",
                build: "blaze build -p blaze-tool-query --bin blaze-query",
                fix: "Build the `blaze-query` sibling binary for `blaze query`",
            },
            Self::Login => ToolSpec {
                command: "login", binary: "blaze-login", package: "blaze-tool-query",
                build: "blaze build -p blaze-tool-query --bin blaze-login",
                fix: "Build the `blaze-login` sibling binary for `blaze login`",
            },
            Self::Logout => ToolSpec {
                command: "logout", binary: "blaze-logout", package: "blaze-tool-query",
                build: "blaze build -p blaze-tool-query --bin blaze-logout",
                fix: "Build the `blaze-logout` sibling binary for `blaze logout`",
            },
            Self::Completions => ToolSpec {
                command: "completions", binary: "blaze-completions", package: "blaze-tool-shell",
                build: "blaze build -p blaze-tool-shell --bin blaze-completions",
                fix: "Build the `blaze-completions` sibling binary for `blaze completions`",
            },
            Self::Man => ToolSpec {
                command: "man", binary: "blaze-man", package: "blaze-tool-shell",
                build: "blaze build -p blaze-tool-shell --bin blaze-man",
                fix: "Build the `blaze-man` sibling binary for `blaze man`",
            },
            Self::Complete => ToolSpec {
                command: "__complete", binary: "blaze-__complete", package: "blaze-tool-shell",
                build: "blaze build -p blaze-tool-shell --bin blaze-__complete",
                fix: "Build the `blaze-__complete` sibling binary for `blaze __complete`",
            },
        }
    }

    pub const fn subcommand(self) -> &'static str {
        self.spec().command
    }

    pub const fn binary_name(self) -> &'static str {
        self.spec().binary
    }

    pub const fn package_name(self) -> &'static str {
        self.spec().package
    }

    pub const fn build_command(self) -> &'static str {
        self.spec().build
    }

    pub const fn fix_label(self) -> &'static str {
        self.spec().fix
    }
}

/// An external command must be a single portable token, never a path or flag.
pub fn valid_subcommand(name: &str) -> bool {
    !name.is_empty()
        && name.len() <= MAX_NAME_LEN - "blaze-".len()
        && !name.starts_with('-')
        && name.bytes().all(|byte| byte.is_ascii_alphanumeric() || byte == b'-' || byte == b'_')
}

/// Ordered candidate filesystem paths searched for a sibling binary:
/// 1. `<current_exe_dir>/<binary><exe_suffix>`
/// 2. `<BLAZE_HOME>/bin/<binary><exe_suffix>` (or `<user_home>/.blaze/bin/<binary><exe_suffix>`)
/// 3. Nonempty PATH entries in order, excluding previously tested paths.
#[derive(Debug, PartialEq, Eq)]
pub struct CandidatePaths<'a> {
    pub paths: Scratch<'a, Guarded<'a, String>>,
}

/// Backslashes in Unix directory names are literal bytes.
fn parent_dir(exe_path: &str, sep: char) -> Option<&str> {
    let trimmed = exe_path.trim_end_matches(['/', sep]);
    let idx = trimmed.rfind(['/', sep])?;
    if idx == 0 {
        trimmed.get(..1)
    } else {
        trimmed.get(..idx)
    }
}

fn join_path(out: &mut String, dir: &str, parts: &[&str], sep: char, suffix: &str)
    using alloc: Alloc<'_>
{
    out.clear();
    out.push_str(dir.trim_end_matches(['/', sep]));
    if out.is_empty() && dir.starts_with(['/', sep]) {
        out.push(sep);
    }
    for part in parts {
        if !out.is_empty() && !out.as_str().ends_with(['/', sep]) {
            out.push(sep);
        }
        out.push_str(part);
    }
    out.push_str(suffix);
}

/// Computes the deterministic candidate paths for `binary_name` (plus `exe_suffix`, e.g. `""` on
/// Unix or `".exe"` on Windows), deduplicated in priority order.
pub fn candidate_paths<'a>(
    exe_path: Option<&str>,
    blaze_home_dir: Option<&str>,
    user_home_dir: Option<&str>,
    path_env: Option<&str>,
    binary_name: &str,
    exe_suffix: &str,
    alloc: Alloc<'a>,
) -> CandidatePaths<'a> {
    // Both pieces must stay inside a single filename on either host.
    if ["", ".", ".."].contains(&binary_name)
        || binary_name.len().saturating_add(exe_suffix.len()) > MAX_NAME_LEN
        || [exe_path, blaze_home_dir, user_home_dir, path_env].into_iter().flatten()
            .any(|input| input.len() > 128 * 1024 || input.contains('\0'))
        || [binary_name, exe_suffix].iter().any(|part| part.contains(['/', '\\', ':', '\0']))
    {
        return CandidatePaths { paths: with alloc = alloc { Scratch::new() } };
    }
    let sep = if exe_suffix == ".exe" { '\\' } else { '/' };
    let beside = [binary_name];
    let under_blaze = ["bin", binary_name];
    let under_user = [blaze_paths::ROOT, "bin", binary_name];
    let local = exe_path.and_then(|path| parent_dir(path, sep)).map(|dir| (dir, beside.as_slice()));
    let home = blaze_home_dir
        .filter(|dir| !dir.is_empty())
        .map(|dir| (dir, under_blaze.as_slice()))
        .or_else(|| user_home_dir.filter(|dir| !dir.is_empty()).map(|dir| (dir, under_user.as_slice())));

    // A semicolon inside a quoted Windows directory is part of its name.
    let mut quoted = false;
    let path_dirs = path_env
        .unwrap_or("")
        .split(|ch| {
            if sep == '/' {
                return ch == ':';
            }
            if ch == '"' {
                quoted = !quoted;
            }
            ch == ';' && !quoted
        })
        .filter_map(|dir| {
            if sep == '/' || !dir.contains('"') {
                return Some(dir);
            }
            let inner = dir.strip_prefix('"')?.strip_suffix('"')?;
            (!inner.contains('"')).then_some(inner)
        })
        .filter(|dir| !dir.is_empty())
        .map(|dir| (dir, beside.as_slice()));
    with alloc = alloc {
        let mut paths: Scratch<'a, Guarded<'a, String>> = Scratch::with_capacity(2);
        for (dir, parts) in [local, home].into_iter().flatten() {
            let mut path = guard(String::new(), alloc);
            join_path(&mut path.0, dir, parts, sep, exe_suffix);
            if !paths.as_slice().iter().any(|seen| seen.as_str() == path.as_str()) {
                paths.push(path);
            }
        }
        let preferred = paths.len();
        let mut seen = guard(BTreeSet::new(), alloc);
        for (dir, parts) in path_dirs {
            // Index borrowed directory components before appending the binary name.
            // A nonempty all-separator directory always denotes the root.
            let normalized = dir.trim_end_matches(['/', sep]);
            if seen.0.insert(normalized) {
                let mut path = guard(String::new(), alloc);
                join_path(&mut path.0, dir, parts, sep, exe_suffix);
                if !paths.as_slice().iter().take(preferred).any(|p| p.as_str() == path.as_str()) {
                    paths.push(path);
                }
            }
        }
        CandidatePaths { paths }
    }
}

/// Typed refusal returned when a required sibling tool binary is not installed (Rule 3: never
/// silently fall back).
#[derive(Debug, PartialEq, Eq)]
pub struct MissingTool<'a> {
    pub tool: SiblingTool,
    pub searched: Scratch<'a, Guarded<'a, String>>,
}

impl MissingTool<'_> {
    /// Copy-paste-ready build command that builds this sibling tool binary.
    pub const fn build_command(&self) -> &'static str {
        self.tool.build_command()
    }

    /// Workspace package name for this sibling tool binary.
    pub const fn package_name(&self) -> &'static str {
        self.tool.package_name()
    }

    /// Sibling binary name (`blaze-<tool>`).
    pub const fn binary_name(&self) -> &'static str {
        self.tool.binary_name()
    }
}

impl fmt::Display for MissingTool<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_fmt(format_args!(
            "sibling tool `{}` is not installed (required for `blaze {}`)",
            self.tool.binary_name(),
            self.tool.subcommand()
        ))?;
        write_searched(f, self.searched.as_slice())
    }
}

impl fmt::Display for CandidatePaths<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write_searched(f, self.paths.as_slice())
    }
}

fn write_searched(f: &mut fmt::Formatter<'_>, paths: &[Guarded<'_, String>]) -> fmt::Result {
    for (idx, path) in paths.iter().enumerate() {
        f.write_str(if idx == 0 { "; searched: " } else { ", " })?;
        f.write_str(path.as_str())?;
    }
    Ok(())
}

impl core::error::Error for MissingTool<'_> {}

/// Renders the actionable `FixBox` telling the user how to build the missing sibling binary.
pub fn render_missing_tool_fix_box<'a>(
    missing: &MissingTool<'_>,
    caps: Caps,
    alloc: Alloc<'a>,
) -> Guarded<'a, String> {
    let mut rendered = guard(String::new(), alloc);
    let options = [FixOption {
        label: missing.tool.fix_label(),
        file_hint: "",
        command: missing.tool.build_command(),
        code_lines: &[],
    }];
    with alloc = alloc {
        fix_box(&mut rendered.0, &FixBox { title: "fix", options: &options }, caps);
    }
    rendered
}

/// Resolves the first existing candidate path using the caller-provided predicate `exists`,
/// returning a typed [`MissingTool`] with all searched paths when absent.
pub fn resolve_tool_with<'a>(
    tool: SiblingTool,
    exe_path: Option<&str>,
    blaze_home_dir: Option<&str>,
    user_home_dir: Option<&str>,
    path_env: Option<&str>,
    exe_suffix: &str,
    exists: impl FnMut(&str) -> bool,
    alloc: Alloc<'a>,
) -> Result<Guarded<'a, String>, MissingTool<'a>> {
    let mut candidates = candidate_paths(
        exe_path,
        blaze_home_dir,
        user_home_dir,
        path_env,
        tool.binary_name(),
        exe_suffix,
        alloc,
    );
    candidates.take_first(exists).ok_or_else(|| MissingTool { tool, searched: candidates.paths })
}

impl<'a> CandidatePaths<'a> {
    pub fn take_first(&mut self, mut exists: impl FnMut(&str) -> bool) -> Option<Guarded<'a, String>> {
        let index = self.paths.as_slice().iter().position(|cand| exists(cand.as_str()))?;
        Some(self.paths.remove_swap(index))
    }
}

/// Probe an unregistered command without inventing a workspace package or a build hint.
pub fn resolve_external_with<'a>(
    subcommand: &str,
    exe_path: Option<&str>,
    blaze_home_dir: Option<&str>,
    user_home_dir: Option<&str>,
    path_env: Option<&str>,
    exe_suffix: &str,
    exists: impl FnMut(&str) -> bool,
    alloc: Alloc<'a>,
) -> Result<Guarded<'a, String>, CandidatePaths<'a>> {
    if !valid_subcommand(subcommand) {
        return Err(CandidatePaths { paths: with alloc = alloc { Scratch::new() } });
    }
    let binary = format_scratch(alloc, format_args!("blaze-{subcommand}"));
    let mut candidates = candidate_paths(
        exe_path,
        blaze_home_dir,
        user_home_dir,
        path_env,
        binary.as_str(),
        exe_suffix,
        alloc,
    );
    candidates.take_first(exists).ok_or(candidates)
}

/// Workspace siblings normalize their own argv and need the command word (e.g. `eval` vs
/// `repl`). Git-style external commands receive only the arguments following that word.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Forwarding {
    Workspace,
    External,
}

pub fn forwarded_args<'a>(
    raw: impl Iterator<Item = &'a str>,
    mode: Forwarding,
) -> impl Iterator<Item = &'a str> {
    raw.skip(match mode {
        Forwarding::Workspace => 1,
        Forwarding::External => 2,
    })
}

/// Normalizes a sibling binary's own argv so BOTH direct invocation (`blaze-prove --fuel 100`)
/// and transparent dispatch (`blaze prove --fuel 100` -> `blaze-prove prove --fuel 100`) yield
/// canonical `["blaze", "<subcmd>", ...]` suitable for `bstd::cli::parse_in(&BLAZE_APP, ...)`.
pub fn normalize_tool_argv<'a, 'b>(
    default_sub: &'a str,
    accepted_subs: &[&str],
    raw_argv: &[&'a str],
    alloc: Alloc<'b>,
) -> Scratch<'b, &'a str> {
    let tail = raw_argv.get(1..).unwrap_or(&[]);
    let already_has_sub = tail
        .first()
        .is_some_and(|first| accepted_subs.contains(first));
    with alloc = alloc {
        let prefix = if already_has_sub { 1 } else { 2 };
        let mut out = Scratch::with_capacity(tail.len().saturating_add(prefix));
        out.push("blaze");
        if !already_has_sub {
            out.push(default_sub);
        }
        out.extend_from_slice(tail);
        out
    }
}

#[cfg(test)]
mod tests {
    use super::{
        Caps, Forwarding, MAX_NAME_LEN, SiblingTool, candidate_paths, format_scratch,
        forwarded_args, normalize_tool_argv, render_missing_tool_fix_box, resolve_external_with,
        resolve_tool_with, valid_subcommand,
    };

    #[test]
    fn resolves_sibling_beside_current_exe_before_blaze_home() {
        let alloc = blaze_own::testing::heap().alloc();
        let Ok(resolved) = resolve_tool_with(
            SiblingTool::Prove,
            Some("/opt/blaze/bin/blaze"),
            None,
            Some("/Users/dev"),
            None,
            "",
            |path| path == "/opt/blaze/bin/blaze-prove" || path == "/Users/dev/.blaze/bin/blaze-prove",
            alloc,
        ) else { panic!("should resolve beside current_exe") };
        assert!(resolved.as_str() == "/opt/blaze/bin/blaze-prove");
    }

    #[test]
    fn resolves_in_blaze_home_bin_when_missing_beside_exe() {
        let alloc = blaze_own::testing::heap().alloc();
        let Ok(resolved) = resolve_tool_with(
            SiblingTool::Repl,
            Some("/tmp/out/blaze"),
            Some("/custom/blaze-home"),
            Some("/Users/dev"),
            None,
            "",
            |path| path == "/custom/blaze-home/bin/blaze-repl",
            alloc,
        ) else { panic!("should resolve in BLAZE_HOME/bin") };
        assert!(resolved.as_str() == "/custom/blaze-home/bin/blaze-repl");
    }

    #[test]
    fn returns_typed_missing_tool_with_build_command_and_fix_box() {
        let alloc = blaze_own::testing::heap().alloc();
        let Err(err) = resolve_tool_with(
            SiblingTool::Mcp,
            Some("/usr/local/bin/blaze"),
            None,
            Some("/Users/dev"),
            None,
            "",
            |_| false,
            alloc,
        ) else { panic!("absent tool must return MissingTool") };

        assert!(err.tool == SiblingTool::Mcp);
        assert!(err.binary_name() == "blaze-mcp");
        assert!(err.package_name() == "blaze-tool-mcp");
        assert!(err.build_command() == "blaze build -p blaze-tool-mcp");
        assert!(err.searched.len() == 2);
        assert!(err.searched.as_slice().first().is_some_and(|path| path.as_str() == "/usr/local/bin/blaze-mcp"));
        assert!(err.searched.as_slice().get(1).is_some_and(|path| path.as_str() == "/Users/dev/.blaze/bin/blaze-mcp"));

        let rendered = render_missing_tool_fix_box(&err, Caps::LINES, alloc);
        assert!(
            rendered.as_str().contains("blaze build -p blaze-tool-mcp"),
            "FixBox must name exact build command:\n{}",
            rendered.as_str()
        );
    }

    #[test]
    fn forwards_and_normalizes_args_verbatim() {
        let alloc = blaze_own::testing::heap().alloc();
        let raw = ["blaze", "eval", "-e", "1 + 1", "--", "extra"];
        assert!(forwarded_args(raw.into_iter(), Forwarding::Workspace).eq(["eval", "-e", "1 + 1", "--", "extra"]));
        assert!(forwarded_args(raw.into_iter(), Forwarding::External).eq(["-e", "1 + 1", "--", "extra"]));

        let from_dispatch =
            normalize_tool_argv("repl", &["repl", "eval"], &["blaze-repl", "eval", "-e", "1 + 1"], alloc);
        assert!(from_dispatch.as_slice() == &["blaze", "eval", "-e", "1 + 1"]);

        let direct =
            normalize_tool_argv("prove", &["prove"], &["blaze-prove", "--fuel", "100", "src/lib.rs"], alloc);
        assert!(direct.as_slice() == &["blaze", "prove", "--fuel", "100", "src/lib.rs"]);

        let empty = normalize_tool_argv("query", &["query"], &[], alloc);
        assert!(empty.as_slice() == &["blaze", "query"]);
        let tail = ["blaze-query", "", "--", "--grant", "", "--help"];
        let normalized = normalize_tool_argv("query", &["query"], &tail, alloc);
        assert!(normalized.as_slice() == &["blaze", "query", "", "--", "--grant", "", "--help"]);
    }

    #[test]
    fn deduplicates_when_exe_is_already_in_blaze_home_bin() {
        let alloc = blaze_own::testing::heap().alloc();
        let cands = candidate_paths(
            Some("/Users/dev/.blaze/bin/blaze"),
            None,
            Some("/Users/dev"),
            None,
            "blaze-codemod",
            "",
            alloc,
        );
        assert!(cands.paths.len() == 1);
        assert!(cands.paths.as_slice().first().is_some_and(|path| path.as_str() == "/Users/dev/.blaze/bin/blaze-codemod"));
    }

    #[test]
    fn quoted_windows_directory_keeps_semicolons() {
        let alloc = blaze_own::testing::heap().alloc();
        let cands = candidate_paths(
            None, None, None, Some(r#""C:\one;two";D:\bin;"C:\one;two\""#),
            "blaze-query", ".exe", alloc,
        );
        assert!(cands.paths.len() == 2);
        assert!(cands.paths.as_slice().first().is_some_and(|path| path.as_str() == r"C:\one;two\blaze-query.exe"));
        assert!(cands.paths.as_slice().get(1).is_some_and(|path| path.as_str() == r"D:\bin\blaze-query.exe"));
    }

    #[test]
    fn rejects_non_filename_components() {
        let alloc = blaze_own::testing::heap().alloc();
        assert!(candidate_paths(None, None, None, Some("/bad\0:/bin"), "blaze", "", alloc).paths.is_empty());
        let Ok(oversized) = core::str::from_utf8(&[b'a'; MAX_NAME_LEN]) else { panic!("ASCII name") };
        assert!(!valid_subcommand(oversized));
        for (name, suffix) in [("..", ""), ("../foo", ""), ("blaze", r"\..\foo")] {
            assert!(candidate_paths(None, None, None, Some("/bin"), name, suffix, alloc).paths.is_empty());
        }
    }

    #[test]
    fn handles_windows_exe_suffix_and_separators() {
        let alloc = blaze_own::testing::heap().alloc();
        let cands = candidate_paths(
            Some(r"C:\tools\blaze\blaze.exe"),
            None,
            Some(r"C:\Users\dev"),
            Some(r";C:\tools\blaze;D:\other;;D:\other;"),
            "blaze-deploy",
            ".exe",
            alloc,
        );
        assert!(cands.paths.len() == 3);
        assert!(cands.paths.as_slice().get(2).is_some_and(|path| path.as_str() == r"D:\other\blaze-deploy.exe"));
        assert!(cands.paths.as_slice().first().is_some_and(|path| path.as_str() == r"C:\tools\blaze\blaze-deploy.exe"));
        assert!(cands.paths.as_slice().get(1).is_some_and(|path| path.as_str() == r"C:\Users\dev\.blaze\bin\blaze-deploy.exe"));
    }

    #[test]
    fn ordered_search_skips_empty_and_duplicate_path_entries() {
        let alloc = blaze_own::testing::heap().alloc();
        let Err(missing) = resolve_tool_with(
            SiblingTool::Replay,
            Some("/out/blaze"),
            Some("/custom"),
            Some("/ignored"),
            Some(":/out/:/other::/custom/bin/:/other:/last:"),
            "",
            |_| false,
            alloc,
        ) else { panic!("all candidates should be reported") };
        assert!(missing.searched.len() == 4);
        assert!(missing.searched.as_slice().first().is_some_and(|path| path.as_str() == "/out/blaze-replay"));
        assert!(missing.searched.as_slice().get(1).is_some_and(|path| path.as_str() == "/custom/bin/blaze-replay"));
        assert!(missing.searched.as_slice().get(2).is_some_and(|path| path.as_str() == "/other/blaze-replay"));
        assert!(missing.searched.as_slice().get(3).is_some_and(|path| path.as_str() == "/last/blaze-replay"));
        let message = format_scratch(alloc, format_args!("{missing}"));
        for path in missing.searched.as_slice() {
            assert!(message.as_str().contains(path.as_str()));
        }
    }

    #[test]
    fn external_command_uses_same_path_order_and_stops_at_first_hit() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut probes = 0;
        let Ok(path) = resolve_external_with(
            "custom_2-x",
            Some("/out/blaze"),
            None,
            Some("/home"),
            Some("/out:/home/.blaze/bin:/first:/last"),
            "",
            |path| {
                probes += 1;
                path.starts_with("/first/") || path.starts_with("/last/")
            },
            alloc,
        ) else { panic!("first PATH hit") };
        assert!(path.as_str() == "/first/blaze-custom_2-x");
        assert!(probes == 3);
    }

    #[test]
    fn invalid_external_names_cannot_reach_probe() {
        let alloc = blaze_own::testing::heap().alloc();
        for sub in ["", ".", "..", "../foo", "/foo", r"a\b", "--foo", "-h", "x y", "ü", "x:y"] {
            let Err(rejected) = resolve_external_with(
                sub, Some("/out/blaze"), None, None, Some("/bin"), "",
                |_| true, alloc,
            ) else { panic!("invalid command") };
            assert!(rejected.paths.is_empty());
        }
    }

    #[test]
    fn all_registered_commands_round_trip_and_render_actionable_fixes() {
        let alloc = blaze_own::testing::heap().alloc();
        assert!(SiblingTool::from_subcommand("eval") == Some(SiblingTool::Repl));
        assert!(SiblingTool::from_subcommand("unknown").is_none());
        for &tool in SiblingTool::ALL {
            assert!(SiblingTool::from_subcommand(tool.subcommand()) == Some(tool));
            assert!(tool.binary_name().strip_prefix("blaze-") == Some(tool.subcommand()));
            let mut words = tool.build_command().split_ascii_whitespace();
            assert!(words.nth(3) == Some(tool.package_name()));
            if SiblingTool::ALL.iter().any(|other| *other != tool && other.package_name() == tool.package_name()) {
                assert!(words.next() == Some("--bin"));
                assert!(words.next() == Some(tool.binary_name()));
            }
            assert!(words.next().is_none());
            assert!(tool.fix_label().contains(tool.binary_name()));
            let Err(missing) = resolve_tool_with(
                tool, None, None, None, Some("/bin"), "", |_| false, alloc,
            ) else { panic!("missing sibling") };
            let fix = render_missing_tool_fix_box(&missing, Caps::LINES, alloc);
            assert!(fix.as_str().contains(tool.build_command()));
            assert!(fix.as_str().contains(tool.binary_name()));
        }
    }
}
