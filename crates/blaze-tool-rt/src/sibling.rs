//! Pure sans-IO `git`-style sibling tool resolution, `MissingTool` error model, `FixBox`
//! renderer, and transparent argv forwarding shared by lean core `blaze` and sibling tool binaries.

use core::fmt;

use blaze_own::cap::String;
use blaze_own::Alloc;
use blaze_report::frame::{Caps, FixBox, FixOption, fix_box};

use crate::guarded::{Guarded, Scratch, guard};

/// Optional heavy tool binaries split out of lean core `blaze` (`crates/blaze-cli`) and
/// dispatched transparently via `git`-style sibling binary lookup.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SiblingTool {
    /// Formal verification, BitVec-LRAT/CIC solver, and PCC auditing (`blaze prove`, `blaze check --verify`).
    Prove,
    /// Stateful typed relational REPL and `blaze eval` (`blaze repl`, `blaze eval`).
    Repl,
    /// Stdio JSON-RPC 2.0 MCP connector (`blaze mcp`).
    Mcp,
    /// Syntax-aware Rust codemod engine (`blaze codemod`).
    Codemod,
    /// Proof-carrying serverless deployment client (`blaze deploy`).
    Deploy,
}

impl SiblingTool {
    /// All sibling tools known to core `blaze`.
    pub const ALL: &'static [Self] = &[
        Self::Prove,
        Self::Repl,
        Self::Mcp,
        Self::Codemod,
        Self::Deploy,
    ];

    /// Maps a canonical `blaze` subcommand name to its sibling tool binary, if split out.
    pub fn from_subcommand(subcommand: &str) -> Option<Self> {
        match subcommand {
            "prove" => Some(Self::Prove),
            "repl" | "eval" => Some(Self::Repl),
            "mcp" => Some(Self::Mcp),
            "codemod" => Some(Self::Codemod),
            "deploy" => Some(Self::Deploy),
            _ => None,
        }
    }

    /// Stem of the sibling binary executable (`blaze-<tool>`).
    pub const fn binary_name(self) -> &'static str {
        match self {
            Self::Prove => "blaze-prove",
            Self::Repl => "blaze-repl",
            Self::Mcp => "blaze-mcp",
            Self::Codemod => "blaze-codemod",
            Self::Deploy => "blaze-deploy",
        }
    }

    /// Workspace Cargo package that builds this sibling binary.
    pub const fn package_name(self) -> &'static str {
        match self {
            Self::Prove => "blaze-tool-prove",
            Self::Repl => "blaze-tool-repl",
            Self::Mcp => "blaze-tool-mcp",
            Self::Codemod => "blaze-tool-codemod",
            Self::Deploy => "blaze-tool-deploy",
        }
    }

    /// Primary `blaze` subcommand dispatched to this sibling binary.
    pub const fn subcommand(self) -> &'static str {
        match self {
            Self::Prove => "prove",
            Self::Repl => "repl",
            Self::Mcp => "mcp",
            Self::Codemod => "codemod",
            Self::Deploy => "deploy",
        }
    }

    /// Copy-paste-ready build command shown in the missing-tool `FixBox`.
    pub const fn build_command(self) -> &'static str {
        match self {
            Self::Prove => "blaze build -p blaze-tool-prove",
            Self::Repl => "blaze build -p blaze-tool-repl",
            Self::Mcp => "blaze build -p blaze-tool-mcp",
            Self::Codemod => "blaze build -p blaze-tool-codemod",
            Self::Deploy => "blaze build -p blaze-tool-deploy",
        }
    }

    /// Human-readable one-line label shown in the missing-tool `FixBox`.
    pub const fn fix_label(self) -> &'static str {
        match self {
            Self::Prove => "Build the `blaze-prove` sibling binary (formal verifier / `blaze prove`)",
            Self::Repl => "Build the `blaze-repl` sibling binary (`blaze repl` / `blaze eval`)",
            Self::Mcp => "Build the `blaze-mcp` sibling binary (MCP JSON-RPC 2.0 server)",
            Self::Codemod => "Build the `blaze-codemod` sibling binary (syntax-aware Rust codemod)",
            Self::Deploy => "Build the `blaze-deploy` sibling binary (serverless deployment client)",
        }
    }
}

/// Ordered candidate filesystem paths searched for a sibling binary:
/// 1. `<current_exe_dir>/<binary><exe_suffix>`
/// 2. `<BLAZE_HOME>/bin/<binary><exe_suffix>` (or `<user_home>/.blaze/bin/<binary><exe_suffix>`)
#[derive(Debug, PartialEq, Eq)]
pub struct CandidatePaths<'a> {
    pub paths: Scratch<'a, Guarded<'a, String>>,
}

/// Extracts the parent directory of `exe_path`, supporting both `/` and `\` separators.
fn parent_dir(exe_path: &str) -> Option<&str> {
    let trimmed = exe_path.trim_end_matches(['/', '\\']);
    let idx = trimmed.rfind(['/', '\\'])?;
    if idx == 0 {
        Some(&trimmed[..1])
    } else {
        Some(&trimmed[..idx])
    }
}

fn join_path(out: &mut String, dir: &str, parts: &[&str], sep: char, suffix: &str)
    using alloc: Alloc<'_>
{
    out.clear();
    out.push_str(dir.trim_end_matches(['/', '\\']));
    if out.is_empty() && dir.starts_with(sep) {
        out.push(sep);
    }
    for part in parts {
        if !out.is_empty() && !out.as_str().ends_with(['/', '\\']) {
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
    binary_name: &str,
    exe_suffix: &str,
    alloc: Alloc<'a>,
) -> CandidatePaths<'a> {
    let sep = if exe_suffix == ".exe" { '\\' } else { '/' };
    let beside = [binary_name];
    let under_blaze = ["bin", binary_name];
    let under_user = [blaze_paths::ROOT, "bin", binary_name];
    let local = exe_path.and_then(parent_dir).map(|dir| (dir, &beside[..]));
    let home = blaze_home_dir
        .filter(|dir| !dir.is_empty())
        .map(|dir| (dir, &under_blaze[..]))
        .or_else(|| user_home_dir.filter(|dir| !dir.is_empty()).map(|dir| (dir, &under_user[..])));

    with alloc = alloc {
        let mut paths: Scratch<'a, Guarded<'a, String>> = Scratch::with_capacity(2);
        for (dir, parts) in [local, home].into_iter().flatten() {
            let mut path = guard(String::new(), alloc);
            join_path(&mut path.0, dir, parts, sep, exe_suffix);
            if paths.is_empty() || paths[0].as_str() != path.as_str() {
                paths.push(path);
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
        write!(
            f,
            "sibling tool `{}` is not installed (required for `blaze {}`)",
            self.tool.binary_name(),
            self.tool.subcommand()
        )?;
        if !self.searched.is_empty() {
            f.write_str("; searched: ")?;
            for (idx, path) in self.searched.as_slice().iter().enumerate() {
                if idx > 0 {
                    f.write_str(", ")?;
                }
                f.write_str(path.as_str())?;
            }
        }
        Ok(())
    }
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
    exe_suffix: &str,
    mut exists: impl FnMut(&str) -> bool,
    alloc: Alloc<'a>,
) -> Result<Guarded<'a, String>, MissingTool<'a>> {
    let mut candidates = candidate_paths(
        exe_path,
        blaze_home_dir,
        user_home_dir,
        tool.binary_name(),
        exe_suffix,
        alloc,
    );
    if let Some(index) = candidates.paths.as_slice().iter().position(|cand| exists(cand.as_str())) {
        return Ok(candidates.paths.remove_swap(index));
    }
    Err(MissingTool { tool, searched: candidates.paths })
}

/// Builds the exact argv slice forwarded from `blaze <subcmd> [rest...]` to `blaze-<tool>`.
///
/// Preserves `<subcmd>` as arg 0 passed to the sibling binary (e.g., `blaze eval -e '1+1'`
/// forwards `["eval", "-e", "1+1"]` to `blaze-repl`, and `blaze prove --fuel 100` forwards
/// `["prove", "--fuel", "100"]` to `blaze-prove`).
pub fn forwarded_args<'a, 'b>(raw_argv: &[&'a str], alloc: Alloc<'b>) -> Scratch<'b, &'a str> {
    let tail = raw_argv.get(1..).unwrap_or(&[]);
    with alloc = alloc {
        let mut out = Scratch::with_capacity(tail.len());
        out.extend_from_slice(tail);
        out
    }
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
        let mut out = Scratch::with_capacity(tail.len() + if already_has_sub { 1 } else { 2 });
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
    use super::*;

    #[test]
    fn resolves_sibling_beside_current_exe_before_blaze_home() {
        let alloc = blaze_own::testing::heap().alloc();
        let resolved = resolve_tool_with(
            SiblingTool::Prove,
            Some("/opt/blaze/bin/blaze"),
            None,
            Some("/Users/dev"),
            "",
            |path| path == "/opt/blaze/bin/blaze-prove" || path == "/Users/dev/.blaze/bin/blaze-prove",
            alloc,
        )
        .expect("should resolve beside current_exe");
        assert_eq!(resolved.as_str(), "/opt/blaze/bin/blaze-prove");
    }

    #[test]
    fn resolves_in_blaze_home_bin_when_missing_beside_exe() {
        let alloc = blaze_own::testing::heap().alloc();
        let resolved = resolve_tool_with(
            SiblingTool::Repl,
            Some("/tmp/out/blaze"),
            Some("/custom/blaze-home"),
            Some("/Users/dev"),
            "",
            |path| path == "/custom/blaze-home/bin/blaze-repl",
            alloc,
        )
        .expect("should resolve in BLAZE_HOME/bin");
        assert_eq!(resolved.as_str(), "/custom/blaze-home/bin/blaze-repl");
    }

    #[test]
    fn returns_typed_missing_tool_with_build_command_and_fix_box() {
        let alloc = blaze_own::testing::heap().alloc();
        let err = resolve_tool_with(
            SiblingTool::Mcp,
            Some("/usr/local/bin/blaze"),
            None,
            Some("/Users/dev"),
            "",
            |_| false,
            alloc,
        )
        .expect_err("absent tool must return MissingTool");

        assert_eq!(err.tool, SiblingTool::Mcp);
        assert_eq!(err.binary_name(), "blaze-mcp");
        assert_eq!(err.package_name(), "blaze-tool-mcp");
        assert_eq!(err.build_command(), "blaze build -p blaze-tool-mcp");
        assert_eq!(err.searched.len(), 2);
        assert_eq!(err.searched[0].as_str(), "/usr/local/bin/blaze-mcp");
        assert_eq!(err.searched[1].as_str(), "/Users/dev/.blaze/bin/blaze-mcp");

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
        let fwd = forwarded_args(&["blaze", "eval", "-e", "1 + 1", "--", "extra"], alloc);
        assert_eq!(fwd.as_slice(), &["eval", "-e", "1 + 1", "--", "extra"]);

        let from_dispatch =
            normalize_tool_argv("repl", &["repl", "eval"], &["blaze-repl", "eval", "-e", "1 + 1"], alloc);
        assert_eq!(from_dispatch.as_slice(), &["blaze", "eval", "-e", "1 + 1"]);

        let direct =
            normalize_tool_argv("prove", &["prove"], &["blaze-prove", "--fuel", "100", "src/lib.rs"], alloc);
        assert_eq!(direct.as_slice(), &["blaze", "prove", "--fuel", "100", "src/lib.rs"]);
    }

    #[test]
    fn deduplicates_when_exe_is_already_in_blaze_home_bin() {
        let alloc = blaze_own::testing::heap().alloc();
        let cands = candidate_paths(
            Some("/Users/dev/.blaze/bin/blaze"),
            None,
            Some("/Users/dev"),
            "blaze-codemod",
            "",
            alloc,
        );
        assert_eq!(cands.paths.len(), 1);
        assert_eq!(cands.paths[0].as_str(), "/Users/dev/.blaze/bin/blaze-codemod");
    }

    #[test]
    fn handles_windows_exe_suffix_and_separators() {
        let alloc = blaze_own::testing::heap().alloc();
        let cands = candidate_paths(
            Some(r"C:\tools\blaze\blaze.exe"),
            None,
            Some(r"C:\Users\dev"),
            "blaze-deploy",
            ".exe",
            alloc,
        );
        assert_eq!(cands.paths.len(), 2);
        assert_eq!(cands.paths[0].as_str(), r"C:\tools\blaze\blaze-deploy.exe");
        assert_eq!(cands.paths[1].as_str(), r"C:\Users\dev\.blaze\bin\blaze-deploy.exe");
    }
}
