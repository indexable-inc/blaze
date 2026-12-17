//! Pure sans-IO `git`-style sibling tool resolution, `MissingTool` error model, `FixBox`
//! renderer, and transparent argv forwarding shared by lean core `blaze` and sibling tool binaries.

use core::fmt;

use blaze_own::cap::{BTreeSet, String};
use blaze_own::Alloc;
use blaze_report::frame::{Caps, FixBox, FixOption, fix_box};

use crate::guarded::{Guarded, Scratch, format_scratch, guard};

// Each canonical command has one executable. Related executables can share a package.
macro_rules! sibling_tools {
    (@build $name:literal, $package:literal) => { concat!("blaze build -p blaze-tool-", $package) };
    (@build $name:literal, $package:literal, multi) => {
        concat!("blaze build -p blaze-tool-", $package, " --bin blaze-", $name)
    };
    ($($variant:ident => $name:literal $(| $alias:literal)*, $package:literal $(, $kind:ident)?;)*) => {
        /// Optional commands dispatched to known workspace binaries.
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum SiblingTool {
            $($variant,)*
        }

        impl SiblingTool {
            pub const ALL: &'static [Self] = &[$(Self::$variant,)*];

            pub fn from_subcommand(subcommand: &str) -> Option<Self> {
                match subcommand {
                    $($name $(| $alias)* => Some(Self::$variant),)*
                    _unknown => None,
                }
            }

            pub const fn subcommand(self) -> &'static str {
                match self {
                    $(Self::$variant => $name,)*
                }
            }

            pub const fn binary_name(self) -> &'static str {
                match self {
                    $(Self::$variant => concat!("blaze-", $name),)*
                }
            }

            pub const fn package_name(self) -> &'static str {
                match self {
                    $(Self::$variant => concat!("blaze-tool-", $package),)*
                }
            }

            pub const fn build_command(self) -> &'static str {
                match self {
                    $(Self::$variant => sibling_tools!(@build $name, $package $(, $kind)?),)*
                }
            }

            pub const fn fix_label(self) -> &'static str {
                match self {
                    $(Self::$variant => concat!("Build the `blaze-", $name, "` sibling binary for `blaze ", $name, "`"),)*
                }
            }
        }
    };
}

sibling_tools! {
    Prove => "prove", "prove";
    Repl => "repl" | "eval", "repl";
    Mcp => "mcp", "mcp";
    Codemod => "codemod", "codemod";
    Deploy => "deploy", "deploy";
    Replay => "replay", "replay";
    Size => "size", "size";
    Inspect => "inspect", "inspect";
    Env => "env", "env", multi;
    Home => "home", "env", multi;
    Os => "os", "env", multi;
    Update => "update", "env", multi;
    Prof => "prof", "prof";
    Top => "top", "top";
    Query => "query", "query", multi;
    Login => "login", "query", multi;
    Logout => "logout", "query", multi;
    Completions => "completions", "shell", multi;
    Man => "man", "shell", multi;
    Complete => "__complete", "shell", multi;
}

/// An external command must be a single portable token, never a path or flag.
pub fn valid_subcommand(name: &str) -> bool {
    !name.is_empty()
        && !name.starts_with('-')
        && name.bytes().all(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'-' | b'_'))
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
    if matches!(binary_name, "" | "." | "..")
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
        write!(
            f,
            "sibling tool `{}` is not installed (required for `blaze {}`)",
            self.tool.binary_name(),
            self.tool.subcommand()
        )?;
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
    use super::*;

    #[test]
    fn resolves_sibling_beside_current_exe_before_blaze_home() {
        let alloc = blaze_own::testing::heap().alloc();
        let resolved = resolve_tool_with(
            SiblingTool::Prove,
            Some("/opt/blaze/bin/blaze"),
            None,
            Some("/Users/dev"),
            None,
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
            None,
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
            None,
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
        let raw = ["blaze", "eval", "-e", "1 + 1", "--", "extra"];
        assert!(forwarded_args(raw.into_iter(), Forwarding::Workspace).eq(["eval", "-e", "1 + 1", "--", "extra"]));
        assert!(forwarded_args(raw.into_iter(), Forwarding::External).eq(["-e", "1 + 1", "--", "extra"]));

        let from_dispatch =
            normalize_tool_argv("repl", &["repl", "eval"], &["blaze-repl", "eval", "-e", "1 + 1"], alloc);
        assert_eq!(from_dispatch.as_slice(), &["blaze", "eval", "-e", "1 + 1"]);

        let direct =
            normalize_tool_argv("prove", &["prove"], &["blaze-prove", "--fuel", "100", "src/lib.rs"], alloc);
        assert_eq!(direct.as_slice(), &["blaze", "prove", "--fuel", "100", "src/lib.rs"]);

        let empty = normalize_tool_argv("query", &["query"], &[], alloc);
        assert_eq!(empty.as_slice(), &["blaze", "query"]);
        let tail = ["blaze-query", "", "--", "--grant", "", "--help"];
        let normalized = normalize_tool_argv("query", &["query"], &tail, alloc);
        assert_eq!(normalized.as_slice(), &["blaze", "query", "", "--", "--grant", "", "--help"]);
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
        assert_eq!(cands.paths.len(), 1);
        assert_eq!(cands.paths[0].as_str(), "/Users/dev/.blaze/bin/blaze-codemod");
    }

    #[test]
    fn quoted_windows_directory_keeps_semicolons() {
        let alloc = blaze_own::testing::heap().alloc();
        let cands = candidate_paths(
            None, None, None, Some(r#""C:\one;two";D:\bin;"C:\one;two\""#),
            "blaze-query", ".exe", alloc,
        );
        assert_eq!(cands.paths.len(), 2);
        assert_eq!(cands.paths[0].as_str(), r"C:\one;two\blaze-query.exe");
        assert_eq!(cands.paths[1].as_str(), r"D:\bin\blaze-query.exe");
    }

    #[test]
    fn rejects_non_filename_components() {
        let alloc = blaze_own::testing::heap().alloc();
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
        assert_eq!(cands.paths.len(), 3);
        assert_eq!(cands.paths[2].as_str(), r"D:\other\blaze-deploy.exe");
        assert_eq!(cands.paths[0].as_str(), r"C:\tools\blaze\blaze-deploy.exe");
        assert_eq!(cands.paths[1].as_str(), r"C:\Users\dev\.blaze\bin\blaze-deploy.exe");
    }

    #[test]
    fn ordered_search_skips_empty_and_duplicate_path_entries() {
        let alloc = blaze_own::testing::heap().alloc();
        let missing = resolve_tool_with(
            SiblingTool::Replay,
            Some("/out/blaze"),
            Some("/custom"),
            Some("/ignored"),
            Some(":/out/:/other::/custom/bin/:/other:/last:"),
            "",
            |_| false,
            alloc,
        ).expect_err("all candidates should be reported");
        assert_eq!(missing.searched.len(), 4);
        assert_eq!(missing.searched[0].as_str(), "/out/blaze-replay");
        assert_eq!(missing.searched[1].as_str(), "/custom/bin/blaze-replay");
        assert_eq!(missing.searched[2].as_str(), "/other/blaze-replay");
        assert_eq!(missing.searched[3].as_str(), "/last/blaze-replay");
        let message = format_scratch(alloc, format_args!("{missing}"));
        for path in missing.searched.as_slice() {
            assert!(message.as_str().contains(path.as_str()));
        }
    }

    #[test]
    fn external_command_uses_same_path_order_and_stops_at_first_hit() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut probes = 0;
        let path = resolve_external_with(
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
        ).expect("first PATH hit");
        assert_eq!(path.as_str(), "/first/blaze-custom_2-x");
        assert_eq!(probes, 3);
    }

    #[test]
    fn invalid_external_names_cannot_reach_probe() {
        let alloc = blaze_own::testing::heap().alloc();
        for sub in ["", ".", "..", "../foo", "/foo", r"a\b", "--foo", "-h", "x y", "ü", "x:y"] {
            let rejected = resolve_external_with(
                sub, Some("/out/blaze"), None, None, Some("/bin"), "",
                |_| panic!("invalid subcommand reached filesystem"), alloc,
            ).expect_err("invalid command");
            assert!(rejected.paths.is_empty());
        }
    }

    #[test]
    fn all_registered_commands_round_trip_and_render_actionable_fixes() {
        let alloc = blaze_own::testing::heap().alloc();
        for &tool in SiblingTool::ALL {
            assert_eq!(SiblingTool::from_subcommand(tool.subcommand()), Some(tool));
            assert_eq!(tool.binary_name().strip_prefix("blaze-"), Some(tool.subcommand()));
            let mut words = tool.build_command().split_ascii_whitespace();
            assert_eq!(words.nth(3), Some(tool.package_name()));
            if SiblingTool::ALL.iter().any(|other| *other != tool && other.package_name() == tool.package_name()) {
                assert_eq!(words.next(), Some("--bin"));
                assert_eq!(words.next(), Some(tool.binary_name()));
            }
            assert_eq!(words.next(), None);
            assert!(tool.fix_label().contains(tool.binary_name()));
            let missing = resolve_tool_with(
                tool, None, None, None, Some("/bin"), "", |_| false, alloc,
            ).expect_err("missing sibling");
            let fix = render_missing_tool_fix_box(&missing, Caps::LINES, alloc);
            assert!(fix.as_str().contains(tool.build_command()));
            assert!(fix.as_str().contains(tool.binary_name()));
        }
    }
}
