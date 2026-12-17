//! `blaze completions`, `blaze man`, and `blaze __complete` — shell completion script
//! generation/installation, groff/mandoc manual page generation/installation, and dynamic
//! completion resolution (cached `github:` repos, workspace packages/bins, capability grant
//! shorthands, explain codes, and subcommands), all driven from `blaze_cli_spec::blaze_app::BLAZE_APP`
//! via `bstd::cli` and `bstd::fs` (zero `unsafe`).

#![feature(allocator_api, register_tool)]
#![register_tool(blaze)]
#![forbid(unsafe_code)]

use core::time::Duration;

use blaze_build_script::served::{InPackage, in_package};
use blaze_cli_spec::blaze_app::{BLAZE_APP, find_subcommand};
use blaze_cli_spec::remote::{RemoteProvider, build_endpoint, parse_response};
use blaze_fetch::pkg_index::{PkgMatch, search_with_overlay, write_completion_description};
use blaze_own::cap::{BTreeSet, String as Text, Vec};
use blaze_own::{Alloc, Erased, Heap, String as OwnString, Vec as OwnVec};
use blaze_tool_rt::cli_util::{env_var, format_usage_text};
use blaze_tool_rt::entry::parse_error_to_cli;
use blaze_tool_rt::guarded::{Guarded, Scratch, format_scratch, guard};
use blaze_tool_rt::sibling::SiblingTool;
use blaze_tool_rt::{BLAZE_VERSION, checkout, guarded, pkg_index};
use bstd::Cx;
use bstd::args::Args;
use bstd::cli::cache::{
    CacheFreshness, CompletionCacheEntry, MAX_CACHE_BYTES, cache_filename_in,
    decode_cache_entry_in, encode_cache_entry_in,
};
use bstd::cli::complete::{
    Candidate, CompleteTarget, DynamicNeed, Shell, format_candidates_into, plan_completions_in,
    render_completions_into, resolve_complete_target, split_command_line_in,
};
use bstd::cli::man::{ManOptions, render_all_man_pages_in, render_man_into};
use bstd::cli::{Matches, ParseOutcome};
use bstd::clock::Clock;
use bstd::entry::Status;
use bstd::env::Env;
use bstd::fs::{Content, Dir, EntryKind, Fs, FsKind, ReadWrite, Unsynced};
use bstd::mem::{Bytes, Frame};
use bstd::out::Out;
use bstd::path::Path;

#[global_allocator]
static HEAP: blaze_mem::counted::Counted = blaze_mem::counted::Counted;

type CliError = blaze_tool_rt::entry::CliError<Guarded<'static, Text>>;

/// Freshness TTL for cached `github:` repository completion queries (10 minutes).
const GITHUB_CACHE_TTL_SECS: u64 = 600;

/// Stale-while-offline grace period for cached `github:` completion queries (24 hours).
const GITHUB_CACHE_STALE_GRACE_SECS: u64 = 86_400;

/// Tight network timeout for interactive Tab completion so Tab never hangs.
const GITHUB_COMPLETE_TIMEOUT: Duration = Duration::from_millis(1500);

/// Channel wait slack past [`GITHUB_COMPLETE_TIMEOUT`] for `blaze-http` reply delivery.
const GITHUB_COMPLETE_WAIT_SLACK: Duration = Duration::from_millis(300);

/// Maximum bytes accepted from a GitHub repository search response during Tab completion.
const GITHUB_RESPONSE_MAX_BYTES: u64 = 256 * 1024;

/// Maximum workspace members scanned during `-p` / `--bin` dynamic completion.
const MAX_WORKSPACE_MEMBERS: usize = 512;

/// Bound both successful suggestions and directory probes that produce none.
const MAX_WORKSPACE_BINS: usize = 512;

/// Maximum ranked `pkg_index` entries emitted during `blaze run <prefix>` target completion.
const MAX_PKG_INDEX_CANDIDATES: usize = 12;

/// Maximum local directory / `.rs` entries emitted during `blaze run <prefix>` target completion.
const MAX_LOCAL_TARGET_ENTRIES: usize = 64;

/// Maximum cached `github-repo-*.comp` files scanned when the user's query is `< 2` bytes.
const MAX_WARM_CACHE_FILES: usize = 8;

/// Maximum candidates returned from cached warm entries for short `< 2`-byte `github:` queries.
const MAX_WARM_CANDIDATES: usize = 20;

/// Maximum bytes read from any single `Cargo.toml` during dynamic completion.
const MAX_MANIFEST_BYTES: usize = 128 * 1024;

// A single --line argument expands to many words. Bound the split itself,
// then bound planning and paths copied into each suggestion.
const MAX_LINE_BYTES: usize = 16 * 1024;
const MAX_WORDS: usize = 4096;
const MAX_PATH_BYTES: usize = 4096;
const MAX_PATH_DEPTH: usize = 128;
const MAX_DIRECTORY_ENTRIES: usize = 8192;

// The GitHub endpoint requests per_page=10. Apply the same limit to cached rows.
const MAX_GITHUB_RESULTS: usize = 10;
const MAX_GITHUB_QUERY_BYTES: usize = 256;

/// Maximum display length of a package or GitHub description in shell Tab menus.
const MAX_DESC_BYTES: usize = 84;

/// User-Agent header for GitHub repository completion lookups.
const USER_AGENT: &str = concat!("blaze/", env!("CARGO_PKG_VERSION"));

#[derive(Clone, Copy)]
enum Ignore {
    OptionalZshSiteDir,
    CompletionCacheIo,
    CompletionCacheDecode,
    CompletionNetworkFetch,
    WorkspaceScanIo,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::OptionalZshSiteDir => {
                "optional-zsh-site-dir: Homebrew/system zsh site-functions directory is absent or not writable; XDG zsh completion was still installed"
            }
            Ignore::CompletionCacheIo => {
                "completion-cache-io: dynamic completion cache could not be read or written; interactive completion continues without failing the shell"
            }
            Ignore::CompletionCacheDecode => {
                "completion-cache-decode: cached completion entry was malformed or stale; interactive completion ignores it and refreshes"
            }
            Ignore::CompletionNetworkFetch => {
                "completion-network-fetch: live GitHub completion query timed out or failed offline; falling back to stale cache or empty results so Tab never hangs"
            }
            Ignore::WorkspaceScanIo => {
                "workspace-scan-io: workspace manifest or src/bin directory absent or unreadable during Tab completion"
            }
        }
    }
}

fn shell_err(msg: core::fmt::Arguments<'_>, heap: &'static Heap) -> CliError {
    CliError::Tool(format_scratch(heap.alloc(), msg))
}

fn non_empty_env<'e>(env: Option<&'e Env>, name: &str) -> Result<Option<&'e str>, CliError> {
    Ok(env_var(env, name)?.filter(|v| !v.is_empty()))
}

fn optional_non_empty_env<'e>(env: Option<&'e Env>, name: &str, why: Ignore) -> Option<&'e str> {
    match non_empty_env(env, name) {
        Ok(value) => value,
        Err(err) => {
            bstd::error::ignored(err, why);
            None
        }
    }
}

fn require_home<'e>(env: Option<&'e Env>, what: &str, heap: &'static Heap) -> Result<&'e str, CliError> {
    let home = non_empty_env(env, "HOME")?.ok_or_else(|| {
        shell_err(format_args!("{what}: HOME environment variable is not set"), heap)
    })?;
    install_base(home)
}

// Confined walks can materialize every prefix of a path.
fn bounded_path(raw: &str) -> bool {
    raw.len() <= MAX_PATH_BYTES
        && !raw.chars().any(char::is_control)
        && raw.split('/').count() <= MAX_PATH_DEPTH
}

// Validate before appending suffixes. In particular "/" must never become an
// empty prefix, which would put user completions in a system directory.
fn install_base(raw: &str) -> Result<&str, CliError> {
    if !bounded_path(raw) {
        return Err(CliError::Usage("installation path too long, too deep or contains a control character"));
    }
    let base = raw.trim_end_matches('/');
    let Some(relative) = base.strip_prefix('/') else {
        return Err(CliError::Usage("HOME and XDG install paths must be absolute and below root"));
    };
    checkout::checked_path(relative)?;
    Ok(base)
}

fn xdg_home<'a>(
    env: Option<&Env>,
    home: &str,
    name: &str,
    suffix: &str,
    alloc: Alloc<'a>,
) -> Result<Guarded<'a, Text>, CliError> {
    if let Some(dir) = non_empty_env(env, name)? {
        return Ok(format_scratch(alloc, format_args!("{}", install_base(dir)?)));
    }
    Ok(format_scratch(alloc, format_args!("{}{suffix}", home.trim_end_matches('/'))))
}

/// Anchor the confined walk at / so a link in HOME itself cannot redirect installation.
fn open_abs_dir(
    cx: &Cx,
    fs: &Fs,
    abs_dir: &str,
    heap: &'static Heap,
) -> Result<Dir<ReadWrite>, CliError> {
    let rel = install_base(abs_dir)?.trim_start_matches('/');
    let path = Path::new(rel)?;
    let dir = fs.home(cx, "/", &path).map_err(|err| {
        shell_err(format_args!("cannot open directory `{abs_dir}`: {err}"), heap)
    })?;
    // Check the directory itself, independent of which man pages exist.
    drop(dir.world().need_fs()?.root().entries_confined(cx, &path)?);
    Ok(dir)
}

/// Opens an absolute OR checkout-relative output directory via `bstd::fs::Fs`.
fn open_target_dir(
    cx: &Cx,
    fs: &Fs,
    raw_dir: &str,
    frame: &Frame,
    heap: &'static Heap,
) -> Result<Dir<ReadWrite>, CliError> {
    if raw_dir.starts_with('/') {
        return open_abs_dir(cx, fs, raw_dir, heap);
    }
    if !bounded_path(raw_dir) {
        return Err(CliError::Usage("invalid or oversized man output path"));
    }
    match checkout::checkout(Some(raw_dir), frame)? {
        checkout::Checkout::Here => Ok(fs.root()),
        checkout::Checkout::Under(rel) => {
            // Reject an existing symlink in any checkout-relative component.
            drop(fs.root().entries_confined(cx, &rel)?);
            Ok(fs.open_dir(cx, &rel)?)
        }
    }
}

/// Atomically publishes `bytes` to `abs_dir/filename` via `bstd::fs::Dir::publish_unsynced`.
fn publish_in_abs_dir(
    cx: &Cx,
    fs: &Fs,
    abs_dir: &str,
    filename: &str,
    bytes: &[u8],
    heap: &'static Heap,
) -> Result<(), CliError> {
    let dir = open_abs_dir(cx, fs, abs_dir, heap)?;
    let leaf = Path::new(filename)?;
    dir.publish_unsynced(cx, &leaf, Content::bytes(bytes), Unsynced::No)
        .map_err(|err| {
            shell_err(format_args!("cannot write `{abs_dir}/{filename}`: {err}"), heap)
        })?;
    Ok(())
}

// The renderers quote prose, but emit these tokens directly into shell case
// patterns, function definitions, compgen word lists and man page filenames.
fn validate_tokens(cmd: &bstd::cli::CommandSpec<'_>) -> Result<(), CliError> {
    fn token(s: &str) -> Result<(), CliError> {
        if s.is_empty() || !s.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.' | b':')) {
            return Err(CliError::Text { what: "invalid shell token in Blaze CLI specification" });
        }
        Ok(())
    }
    token(cmd.name)?;
    for (long, short) in cmd.flags.iter().map(|f| (f.long, f.short))
        .chain(cmd.opts.iter().map(|o| (o.long, o.short)))
    {
        token(long)?;
        if short.is_some_and(|ch| !ch.is_ascii_alphanumeric()) {
            return Err(CliError::Text { what: "invalid short flag in Blaze CLI specification" });
        }
    }
    for values in cmd.opts.iter().map(|o| o.possible_values)
        .chain(cmd.positionals.iter().map(|p| p.possible_values))
    {
        for value in values {
            token(value.name)?;
        }
    }
    for sub in cmd.subcommands {
        token(sub.name)?;
        for alias in sub.aliases {
            token(alias)?;
        }
        validate_tokens(sub.spec)?;
    }
    Ok(())
}

// fmt::Write only returns fmt::Error. Preserve the allocation failure behind it.
struct RenderText<'a> {
    text: Guarded<'a, Text>,
    failure: Option<blaze_own::AllocFailure>,
}

impl core::fmt::Write for RenderText<'_> {
    fn write_str(&mut self, text: &str) -> core::fmt::Result {
        with alloc = self.text.1 {
            self.text.0.try_push_str(text).map_err(|err| {
                self.failure = Some(err);
                core::fmt::Error
            })
        }
    }
}

fn render_text<'a>(
    alloc: Alloc<'a>,
    what: &'static str,
    render: impl FnOnce(&mut RenderText<'a>) -> core::fmt::Result,
) -> Result<Guarded<'a, Text>, CliError> {
    let mut out = RenderText { text: guard(Text::new(), alloc), failure: None };
    let result = render(&mut out);
    if let Some(err) = out.failure {
        return Err(CliError::context(what, err));
    }
    result.map_err(|err| CliError::context(what, err))?;
    Ok(out.text)
}

fn render_blaze_completions_in<'a>(
    shell: Shell,
    alloc: Alloc<'a>,
) -> Result<Guarded<'a, Text>, CliError> {
    let script = render_text(alloc, "cannot render completion script", |out| {
        render_completions_into(&BLAZE_APP, shell, out)
    })?;
    if shell == Shell::Zsh {
        // Pass `-U` to Zsh `_describe` so in-place alias expansion (e.g. `blaze run rg<Tab>`
        // or `blaze run ~ripg<Tab>` -> `github:BurntSushi/ripgrep`) is not filtered out by Zsh.
        const OLD: &str = "_describe -t dynamic 'completions' entries\n";
        const NEW: &str = "_describe -t dynamic 'completions' entries -U\n";
        let (before, after) = script.as_str().split_once(OLD)
            .ok_or(CliError::Text { what: "missing zsh dynamic completion hook" })?;
        return render_text(alloc, "cannot patch zsh completions", |out| {
            use core::fmt::Write;
            out.write_str(before)?;
            out.write_str(NEW)?;
            out.write_str(after)
        });
    }
    Ok(script)
}

fn parse_shell_args<'a, 'f>(
    cx: &Cx,
    args: &'a Args,
    out: &Out,
    alloc: Alloc<'f>,
) -> Result<Option<Matches<'a, Alloc<'f>>>, CliError> {
    match blaze_tool_rt::entry::parse(args, alloc)? {
        ParseOutcome::Matched(parsed) => Ok(Some(parsed)),
        ParseOutcome::Help { command, .. } => {
            blaze_tool_rt::entry::print_help(cx, Some(command.name), out)?;
            Ok(None)
        }
        ParseOutcome::Version { .. } => {
            out.line(cx, format_args!("blaze {}", BLAZE_VERSION.trim()))?;
            Ok(None)
        }
    }
}

/// `blaze completions [fish|nushell|bash|zsh] [--install]`
fn completions(
    cx: &Cx,
    args: &Args,
    fs: &Fs,
    env: Option<&Env>,
    out: &Out,
    heap: &'static Heap,
) -> Result<Status, CliError> {
    let frame = cx.frame();
    let erased = Erased::new(frame);
    let Some(parsed) = parse_shell_args(cx, args, out, erased.handle())? else { return Ok(Status::OK) };

    let install = parsed.flag("install");
    let shell_arg = parsed.positional(0);
    validate_tokens(&BLAZE_APP)?;

    if !install {
        let Some(raw_shell) = shell_arg else {
            return Err(CliError::Usage(
                "`blaze completions` requires `<fish|nushell|bash|zsh>` or `--install`",
            ));
        };
        let shell = raw_shell
            .parse::<Shell>()
            .map_err(|err| CliError::UsageText(format_usage_text(&err)))?;
        let script = render_blaze_completions_in(shell, erased.handle())?;
        out.write_all(cx, script.as_bytes())?;
        return Ok(Status::OK);
    }

    let home = require_home(env, "`blaze completions --install`", heap)?;
    let xdg_config = xdg_home(env, home, "XDG_CONFIG_HOME", "/.config", erased.handle())?;
    let xdg_data = xdg_home(env, home, "XDG_DATA_HOME", "/.local/share", erased.handle())?;

    let all_shells = [Shell::Fish, Shell::Nushell, Shell::Bash, Shell::Zsh];
    let selected_single: [Shell; 1];
    let shells: &[Shell] = match shell_arg {
        Some(raw) => {
            let s = raw.parse::<Shell>().map_err(|err| CliError::UsageText(format_usage_text(&err)))?;
            selected_single = [s];
            &selected_single
        }
        None => &all_shells,
    };

    for &shell in shells {
        let script = render_blaze_completions_in(shell, erased.handle())?;
        let (base, suffix, filename) = match shell {
            Shell::Fish => (&xdg_config, "/fish/completions", "blaze.fish"),
            Shell::Nushell => (&xdg_config, "/nushell/autoload", "blaze.nu"),
            Shell::Bash => (&xdg_data, "/bash-completion/completions", "blaze"),
            Shell::Zsh => (&xdg_data, "/zsh/site-functions", "_blaze"),
        };
        let dir_abs = format_scratch(erased.handle(), format_args!("{}{suffix}", base.as_str()));
        publish_in_abs_dir(
            cx,
            fs,
            dir_abs.as_str(),
            filename,
            script.as_bytes(),
            heap,
        )?;
        out.line(
            cx,
            format_args!("installed {} completion: {}/{filename}", shell.as_str(), dir_abs.as_str()),
        )?;

        // On real hosts (e.g. default macOS zsh), also mirror `_blaze` into existing writable
        // Homebrew / `/usr/local` site-functions directories so zsh autoloads it immediately.
        if shell == Shell::Zsh && !cx.is_simulated() {
            install_optional_zsh_site_functions(cx, fs, script.as_bytes(), out)?;
        }
    }

    Ok(Status::OK)
}

fn install_optional_zsh_site_functions(
    cx: &Cx,
    fs: &Fs,
    script_bytes: &[u8],
    out: &Out,
) -> Result<(), CliError> {
    let leaf = Path::new("_blaze")?;
    for site in ["opt/homebrew/share/zsh/site-functions", "usr/local/share/zsh/site-functions"] {
        let site_rel = Path::new(site)?;
        let site_dir = match fs.home(cx, "/", &site_rel) {
            Ok(d) => d,
            Err(err) => {
                bstd::error::ignored(err, Ignore::OptionalZshSiteDir);
                continue;
            }
        };
        let exists_as_dir = match site_dir.world().need_fs()?.root().entries_confined(cx, &site_rel) {
            Ok(Some(_)) => true,
            Ok(None) => false,
            Err(err) => {
                bstd::error::ignored(err, Ignore::OptionalZshSiteDir);
                false
            }
        };
        if !exists_as_dir {
            continue;
        }
        match site_dir.publish_unsynced(cx, &leaf, Content::bytes(script_bytes), Unsynced::No) {
            Ok(_) => {
                out.line(cx, format_args!("installed zsh completion: /{site}/_blaze"))?;
            }
            Err(err) => {
                bstd::error::ignored(err, Ignore::OptionalZshSiteDir);
            }
        }
    }
    Ok(())
}

/// `blaze man [command] [--out-dir <dir>] [--install]`
fn man(
    cx: &Cx,
    args: &Args,
    fs: &Fs,
    env: Option<&Env>,
    out: &Out,
    heap: &'static Heap,
) -> Result<Status, CliError> {
    let frame = cx.frame();
    let erased = Erased::new(frame);
    let Some(parsed) = parse_shell_args(cx, args, out, erased.handle())? else { return Ok(Status::OK) };

    let install = parsed.flag("install");
    let out_dir = parsed.opt("out-dir");
    let cmd_arg = parsed.positional(0);
    validate_tokens(&BLAZE_APP)?;

    if install && out_dir.is_some() {
        return Err(CliError::Usage(
            "`blaze man`: pass either `--install` or `--out-dir <dir>`, not both",
        ));
    }

    let source = format_scratch(erased.handle(), format_args!("blaze {}", BLAZE_VERSION.trim()));
    let opts = ManOptions {
        section: "1",
        date: "",
        source: source.as_str(),
        manual: "Blaze User Manual",
    };

    if install || out_dir.is_some() {
        if cmd_arg.is_some() {
            return Err(CliError::Usage(
                "`blaze man`: `--install` and `--out-dir` write all man pages; omit `[command]`",
            ));
        }
        let target_label = if install {
            let home = require_home(env, "`blaze man --install`", heap)?;
            let mut dir = xdg_home(env, home, "XDG_DATA_HOME", "/.local/share", erased.handle())?;
            with alloc = erased.handle() { dir.0.push_str("/man/man1"); }
            dir
        } else {
            format_scratch(erased.handle(), format_args!("{}", out_dir.unwrap_or(".")))
        };

        let dir = open_target_dir(cx, fs, target_label.as_str(), frame, heap)?;
        let pages = render_all_man_pages_in(&BLAZE_APP, &opts, erased.handle())
            .map_err(|err| CliError::context("cannot allocate man pages", err))?;
        for page in pages.as_slice() {
            let leaf = Path::new(page.filename.as_str())?;
            dir.publish_unsynced(cx, &leaf, Content::bytes(page.content.as_bytes()), Unsynced::No)
                .map_err(|err| {
                    shell_err(
                        format_args!(
                            "cannot write man page `{}/{}`: {err}",
                            target_label.as_str(),
                            page.filename.as_str()
                        ),
                        heap,
                    )
                })?;
        }
        out.line(
            cx,
            format_args!(
                "installed {} man pages in {}",
                pages.len(),
                target_label.as_str()
            ),
        )?;
        return Ok(Status::OK);
    }

    let page = if let Some(name) = cmd_arg {
        let Some(sub) = find_subcommand(name) else {
            return Err(CliError::UsageText(format_usage_text(&format_args!(
                "`blaze man`: unknown command `{name}`"
            ))));
        };
        render_text(erased.handle(), "cannot render subcommand man page", |out| {
            render_man_into(sub.spec, &["blaze", sub.name], &opts, out)
        })?
    } else {
        render_text(erased.handle(), "cannot render top-level man page", |out| {
            render_man_into(&BLAZE_APP, &["blaze"], &opts, out)
        })?
    };

    out.write_all(cx, page.as_bytes())?;
    Ok(Status::OK)
}

/// `blaze __complete --shell <fish|nushell|bash|zsh> [--index <N>] [--line <str>] [-- <words...>]`
fn complete(
    cx: &Cx,
    args: &Args,
    fs: &Fs,
    env: Option<&Env>,
    clock: &Clock,
    out: &Out,
    heap: &'static Heap,
) -> Result<Status, CliError> {
    let frame = cx.frame();
    let alloc = heap.alloc();
    let Some(parsed) = parse_shell_args(cx, args, out, alloc)? else { return Ok(Status::OK) };

    let shell = parsed
        .opt("shell")
        .unwrap_or("fish")
        .parse::<Shell>()
        .map_err(|err| CliError::UsageText(format_usage_text(&format_args!("`blaze __complete` --shell: {err}"))))?;
    let explicit_index = parsed
        .opt_parse::<usize>("index")
        .map_err(parse_error_to_cli)?;

    if parsed.opt("line").is_some() && parsed.saw_passthrough() {
        return Err(CliError::Usage("use either --line or -- followed by words"));
    }
    let split_owned = match parsed.opt("line") {
        Some(line) if line.len() > MAX_LINE_BYTES => {
            return Err(CliError::Usage("completion line exceeds 16 KiB"));
        }
        Some(line) => Some(
            split_command_line_in(line, alloc)
                .map_err(|err| CliError::context("cannot split --line tokens", err))?,
        ),
        None => None,
    };

    let count = split_owned.as_ref().map_or_else(|| parsed.passthrough().len(), |tokens| tokens.len());
    if count > MAX_WORDS {
        return Err(CliError::Usage("too many completion words"));
    }
    let words = with alloc = alloc {
        let mut words = Scratch::new();
        if let Some(ref owned) = split_owned {
            words.try_extend_from_iter(owned.as_slice().iter().map(|tok| tok.as_str()))
        } else {
            words.try_extend_from_iter(parsed.passthrough().iter().copied())
        }
        .map_err(|err| CliError::context("cannot allocate completion words", err))?;
        words
    };

    // Fish may omit an empty current token, so len itself is a valid insertion point.
    let cursor_index = explicit_index.unwrap_or_else(|| words.len().saturating_sub(1));
    let Some(previous) = words.as_slice().get(..cursor_index) else {
        return Err(CliError::Usage("completion index exceeds the word count"));
    };
    if words.is_empty() {
        return Ok(Status::OK);
    }
    if words.as_slice().get(cursor_index).is_some_and(|word| word.len() > MAX_PATH_BYTES) {
        return Err(CliError::Usage("completion word exceeds 4096 bytes"));
    }
    // The generic planner treats the first word after `--` as a positional.
    // Blaze passes it to the guest. Never send it to a target provider, even
    // when the optional run directory was omitted. The parser distinguishes
    // a separator from an option value that happens to be `--`.
    // Stop at the last possible separator so a pending option immediately
    // before the cursor need not have a value yet.
    if let Some(last) = previous.iter().rposition(|word| *word == "--") {
        if let Some(args) = previous.get(1..=last) {
            match bstd::cli::parse_in(&BLAZE_APP, args, alloc).map_err(parse_error_to_cli)? {
                ParseOutcome::Matched(prefix) if !prefix.saw_passthrough() => {}
                ParseOutcome::Matched(_) | ParseOutcome::Help { .. } | ParseOutcome::Version { .. } => {
                    return Ok(Status::OK);
                }
            }
        }
    }
    let plan = plan_completions_in(&BLAZE_APP, words.as_slice(), cursor_index, alloc)
        .map_err(|err| CliError::context("cannot plan completions", err))?;

    let mut dynamic = with alloc = alloc { Scratch::new() };
    for need in plan.dynamic.as_slice() {
        resolve_dynamic_need(
            cx,
            fs,
            env,
            clock,
            previous,
            *need,
            &mut dynamic,
            frame,
            alloc,
            heap,
        );
    }

    // Static candidates already include an inline option. Dynamic providers
    // only see the value query, so restore the option on their results.
    if !dynamic.is_empty() && words.as_slice().get(cursor_index).is_some_and(|w| w.starts_with("--") && w.contains('=')) {
        if let CompleteTarget::OptValue { inline_flag: Some(flag), .. } =
            resolve_complete_target(&BLAZE_APP, words.as_slice(), cursor_index)
        {
            for candidate in dynamic.as_mut_slice() {
                let mut value = OwnString::try_from_str_in(flag, alloc)
                    .map_err(|err| CliError::context("cannot allocate completion flag", err))?;
                value.try_push_str(candidate.value.as_str())
                    .map_err(|err| CliError::context("cannot append completion value", err))?;
                candidate.value = value;
            }
        }
    }
    let mut rendered = render_text(alloc, "cannot format completion candidates", |out| {
        // Keep provider priority and the first description without rescanning the output.
        let mut seen = guard(BTreeSet::new(), alloc);
        with alloc = alloc {
            for candidate in plan.static_candidates.as_slice().iter().chain(dynamic.as_slice()) {
                let value = candidate.value.as_str();
                if safe_completion_word(value) && seen.0.try_insert(value).map_err(|refused| {
                    out.failure = Some(refused.why);
                    core::fmt::Error
                })? {
                    format_candidates_into(shell, core::slice::from_ref(candidate), out)?;
                }
            }
        }
        Ok(())
    })?;
    if !rendered.is_empty() {
        // The formatter escapes field separators. Strip remaining terminal controls in descriptions.
        if rendered.as_str().chars().any(|ch| ch.is_control() && !matches!(ch, '\n' | '\t')) {
            rendered = render_text(alloc, "cannot filter completion candidates", |out| {
                use core::fmt::Write;
                for ch in rendered.as_str().chars() {
                    if !ch.is_control() || matches!(ch, '\n' | '\t') {
                        out.write_char(ch)?;
                    }
                }
                Ok(())
            })?;
        }
        out.write_all(cx, rendered.as_bytes())?;
    }
    Ok(Status::OK)
}

// All supported scripts insert these as shell words. Reject syntax before
// rendering so a filename or cache entry cannot introduce another command.
fn safe_completion_word(value: &str) -> bool {
    !value.is_empty() && !value.starts_with('=') && value.chars().all(|ch| {
        ch.is_alphanumeric() || matches!(ch, '-' | '_' | '.' | '/' | ':' | '=' | '+' | '@' | ',')
    })
}

#[expect(clippy::too_many_arguments, reason = "dynamic completion dispatcher passes explicit capabilities and allocators")]
fn resolve_dynamic_need<'a>(
    cx: &Cx,
    fs: &Fs,
    env: Option<&Env>,
    clock: &Clock,
    words: &[&str],
    need: DynamicNeed<'_>,
    out: &mut Vec<Candidate<Alloc<'a>>>,
    frame: &Frame,
    alloc: Alloc<'a>,
    heap: &'static Heap,
) {
    match need.kind {
        "github-repo" => {
            resolve_github_repos(cx, fs, env, clock, need.query, out, frame, alloc, heap);
        }
        "run-target" => {
            resolve_run_targets(cx, fs, env, need.query, out, frame, alloc);
        }
        "workspace-package" => {
            resolve_workspace_packages(cx, fs, need.query, out, frame, alloc);
        }
        "workspace-bin" => {
            resolve_workspace_bins(cx, fs, words, need.query, out, frame, alloc);
        }
        "grant-shorthand" => {
            resolve_grant_shorthands(need.query, out, alloc);
        }
        "explain-code" => {
            resolve_explain_codes(need.query, out, alloc);
        }
        "blaze-command" => {
            resolve_blaze_commands(need.query, out, alloc);
        }
        _unknown_provider => {}
    }
}

// ---------------------------------------------------------------------------
// Dynamic provider: smart `blaze run` / `check` / `test` target completion
// (local workspace packages, dirs, `.rs` files first; then `BZIX01` pkg_index)
// ---------------------------------------------------------------------------

fn is_local_only_path_query(query: &str) -> bool {
    query.starts_with("~/")
        || query.starts_with("~\\")
        || query.starts_with('/')
        || query.starts_with("./")
        || query.starts_with("../")
        || edition::is_source_path(query)
}

fn resolve_local_dirs_and_rs<'a>(
    cx: &Cx,
    fs: &Fs,
    query: &str,
    out: &mut Vec<Candidate<Alloc<'a>>>,
    alloc: Alloc<'a>,
) {
    if query.starts_with('/') || query.starts_with("~/") || query.starts_with("~\\") {
        return;
    }

    let root = fs.root();
    let (dir_prefix, scan_rel, leaf_prefix) = match query.rsplit_once('/') {
        Some((parent, leaf)) => {
            let clean = parent.trim_start_matches("./").trim_end_matches('/');
            (Some(parent), if clean == "." { "" } else { clean }, leaf)
        }
        None => (None, "", query),
    };

    let Some(entries) = workspace_entries(cx, &root, scan_rel) else { return };
    let at = if scan_rel.is_empty() { InPackage::Root } else { InPackage::Beneath };
    let show_hidden = leaf_prefix.starts_with('.');
    let mut emitted = 0usize;
    for i in 0..entries.len().min(MAX_DIRECTORY_ENTRIES) {
        if emitted >= MAX_LOCAL_TARGET_ENTRIES {
            break;
        }
        let name = entries.name(i);
        let is_dir = matches!(entries.kind(i), EntryKind::Dir);
        if !in_package(name.as_bytes(), is_dir, at) {
            continue;
        }
        if !show_hidden && name.starts_with('.') {
            continue;
        }
        if !name.starts_with(leaf_prefix) {
            continue;
        }
        let desc = match entries.kind(i) {
            EntryKind::Dir => "directory",
            EntryKind::File if edition::is_bl_file(name) => "Blaze source file",
            EntryKind::File if edition::is_source_path(name) => "Rust source file",
            EntryKind::File | EntryKind::Link | EntryKind::Other | EntryKind::Gone | EntryKind::Unknown => continue,
        };
        // Protect the first path component, including an already typed directory.
        let guard_prefix = if dir_prefix.unwrap_or(name).starts_with('-') { "./" } else { "" };
        let sep = if dir_prefix.is_some() { "/" } else { "" };
        let prefix = dir_prefix.unwrap_or_default();
        let suffix = if is_dir { "/" } else { "" };
        let val = format_scratch(alloc, format_args!("{guard_prefix}{prefix}{sep}{name}{suffix}"));
        if safe_completion_word(val.as_str()) {
            push_grouped(out, val.as_str(), desc, "local", alloc);
            emitted += 1;
        }
    }
}

fn resolve_run_targets<'a>(
    cx: &Cx,
    fs: &Fs,
    env: Option<&Env>,
    query: &str,
    out: &mut Vec<Candidate<Alloc<'a>>>,
    frame: &Frame,
    alloc: Alloc<'a>,
) {
    let is_remote_prefix = query.len() >= 7
        && query.get(..7).is_some_and(|p| p.eq_ignore_ascii_case("github:"));
    let is_tilde_pkg = pkg_index::parse_tilde_query(query).is_some();

    // 1. Local workspace packages, directories, and `.rs` files ALWAYS appear first.
    if !is_remote_prefix && !is_tilde_pkg {
        if !query.contains('/') {
            resolve_workspace_packages(cx, fs, query, out, frame, alloc);
        }
        resolve_local_dirs_and_rs(cx, fs, query, out, alloc);
    }

    // 2. Curated + optional `~/.blaze/pkg-index.bzix` explicit `github:owner/repo` targets.
    if is_local_only_path_query(query) {
        return;
    }

    let overlay_bytes = pkg_index::load_home_pkg_index_bytes(cx, fs, env, frame);
    let overlay = overlay_bytes
        .as_ref()
        .and_then(|bytes| pkg_index::open_home_pkg_index(bytes.as_slice()));

    let mut matches = [PkgMatch::EMPTY; MAX_PKG_INDEX_CANDIDATES];
    let count = search_with_overlay(overlay, query, &mut matches);

    let mut desc = guard(Text::new(), alloc);
    for m in matches.iter().take(count) {
        // BZIX checks string offsets, but its targets can still be paths or flags.
        if !valid_github_target(m.entry.target) {
            continue;
        }
        desc.0.clear();
        let mut entry = m.entry;
        entry.summary = bstd::safety::truncate_utf8(entry.summary, MAX_DESC_BYTES);
        entry.alias = bstd::safety::truncate_utf8(entry.alias, MAX_DESC_BYTES);
        if let Err(err) = write_completion_description(entry, &mut desc) {
            bstd::error::ignored(err, Ignore::WorkspaceScanIo);
            desc.0.clear();
        }
        let description = bstd::safety::truncate_utf8(desc.as_str(), MAX_DESC_BYTES);
        push_grouped(out, m.entry.target, description, "packages", alloc);
    }
}

// ---------------------------------------------------------------------------
// Dynamic provider: cached `github:` repository completions
// ---------------------------------------------------------------------------

#[expect(clippy::too_many_arguments, reason = "explicit capabilities and allocators for cached GitHub completion")]
fn resolve_github_repos<'a>(
    cx: &Cx,
    fs: &Fs,
    env: Option<&Env>,
    clock: &Clock,
    query: &str,
    out: &mut Vec<Candidate<Alloc<'a>>>,
    frame: &Frame,
    alloc: Alloc<'a>,
    heap: &'static Heap,
) {
    if query.len() > MAX_GITHUB_QUERY_BYTES || query.chars().any(char::is_control) {
        return;
    }
    let cache = match completion_cache_dir(cx, fs, env) {
        Ok(dir) => dir,
        Err(err) => {
            bstd::error::ignored(err, Ignore::CompletionCacheIo);
            None
        }
    };
    let now_secs = clock.wall().secs();
    // Short queries (< 2 chars and no `owner/`) never hit the network: serve any matching cached
    // entries so Tab stays instant and never blocks.
    if query.chars().nth(1).is_none() && !query.contains('/') {
        if let Some(ref root) = cache {
            collect_cached_github_prefix(cx, root, query, now_secs, out, frame, alloc);
        }
        return;
    }

    let cache_dir = cache.map(|(root, path)| root.subdir(&path));
    let cache_leaf = github_cache_path(query, alloc);
    let mut stale_entry = None;
    if let (Some(dir), Some(leaf)) = (&cache_dir, &cache_leaf) {
        if let Some(entry) = read_github_cache(cx, dir, leaf, now_secs, frame, alloc) {
            if entry.key.as_str().strip_prefix("github-repo:") == Some(query) {
                match entry.freshness(now_secs, GITHUB_CACHE_STALE_GRACE_SECS) {
                    CacheFreshness::Fresh => {
                        with alloc = alloc { out.extend_from_iter(entry.candidates); }
                        return;
                    }
                    CacheFreshness::StaleUsable => stale_entry = Some(entry),
                    CacheFreshness::Expired => {}
                }
            }
        }
    }

    let Some(endpoint) = build_endpoint(
        RemoteProvider::GitHubRepo { insert_git_url: false },
        query,
        alloc,
    ) else {
        if let Some(entry) = stale_entry {
            with alloc = alloc { out.extend_from_iter(entry.candidates); }
        }
        return;
    };

    // Never issue live network requests inside simulated worlds.
    let fresh = if cx.is_simulated() {
        None
    } else {
        fetch_github_candidates_live(env, endpoint.url.as_str(), query, now_secs, alloc, heap)
    };
    if let Some(entry) = fresh {
        if let (Some(dir), Some(leaf)) = (&cache_dir, &cache_leaf) {
            match encode_cache_entry_in(&entry, alloc) {
                Ok(encoded) if encoded.len() <= MAX_CACHE_BYTES => {
                    if let Err(err) = dir.publish_unsynced(cx, leaf, Content::bytes(encoded.as_bytes()), Unsynced::No) {
                        bstd::error::ignored(err, Ignore::CompletionCacheIo);
                    }
                }
                Ok(_) => {}
                Err(err) => bstd::error::ignored(err, Ignore::CompletionCacheIo),
            }
        }
        with alloc = alloc { out.extend_from_iter(entry.candidates); }
        return;
    }

    // Timeout, offline, or simulated world: serve stale cache gracefully if available.
    if let Some(entry) = stale_entry {
        with alloc = alloc { out.extend_from_iter(entry.candidates); }
    }
}

fn completion_cache_dir(
    cx: &Cx,
    fs: &Fs,
    env: Option<&Env>,
) -> Result<Option<(Dir<ReadWrite>, Path)>, CliError> {
    let Some(root) = blaze_tool_rt::home::HomeRoot::from_env(env)? else { return Ok(None) };
    let dir = root.open_private(cx, fs)
        .map_err(|err| CliError::UsageText(format_usage_text(&err)))?;
    let path = Path::new(blaze_paths::home::names::COMPLETIONS)?;
    // Inspect the single component without listing every cached query.
    match dir.look(cx, &path)?.look.kind {
        EntryKind::Dir | EntryKind::Gone => Ok(Some((dir, path))),
        EntryKind::File | EntryKind::Link | EntryKind::Other | EntryKind::Unknown => {
            Err(CliError::Text { what: "expected a real completion cache directory" })
        }
    }
}

fn github_cache_path(query: &str, alloc: Alloc<'_>) -> Option<Path> {
    let name = match cache_filename_in("github-repo", query, alloc) {
        Ok(name) => name,
        Err(err) => {
            bstd::error::ignored(err, Ignore::CompletionCacheIo);
            return None;
        }
    };
    match Path::new(name.as_str()) {
        Ok(path) => Some(path),
        Err(err) => {
            bstd::error::ignored(err, Ignore::CompletionCacheIo);
            None
        }
    }
}

fn read_github_cache<'a>(
    cx: &Cx,
    dir: &Dir<ReadWrite>,
    leaf: &Path,
    now_secs: u64,
    frame: &Frame,
    alloc: Alloc<'a>,
) -> Option<CompletionCacheEntry<Alloc<'a>>> {
    let mut raw = Bytes::new_in(frame, "github completion cache read");
    match dir.read_range_confined(cx, leaf, 0, MAX_CACHE_BYTES + 1, &mut raw) {
        Ok(len) if len <= MAX_CACHE_BYTES => {}
        Ok(_) => return None,
        Err(err) if matches!(err.kind, FsKind::NotFound) => return None,
        Err(err) => {
            bstd::error::ignored(err, Ignore::CompletionCacheIo);
            return None;
        }
    }
    let text = match core::str::from_utf8(raw.as_slice()) {
        Ok(text) => text,
        Err(err) => {
            bstd::error::ignored(err, Ignore::CompletionCacheDecode);
            return None;
        }
    };
    let entry = match decode_cache_entry_in(text, alloc) {
        Ok(entry) => entry,
        Err(err) => {
            bstd::error::ignored(err, Ignore::CompletionCacheDecode);
            return None;
        }
    };
    let query = entry.key.as_str().strip_prefix("github-repo:")?;
    if entry.fetched_at_secs > now_secs || entry.ttl_secs > GITHUB_CACHE_TTL_SECS
        || matches!(entry.freshness(now_secs, GITHUB_CACHE_STALE_GRACE_SECS), CacheFreshness::Expired)
        || query.len() > MAX_GITHUB_QUERY_BYTES || query.chars().any(char::is_control)
        || github_cache_path(query, alloc)?.as_str() != leaf.as_str()
        || entry.candidates.len() > MAX_GITHUB_RESULTS
        || entry.candidates.as_slice().iter().any(|cand| {
            !valid_github_target(cand.value.as_str()) || cand.description.len() > MAX_DESC_BYTES
        })
    {
        return None;
    }
    Some(entry)
}

fn valid_github_target(value: &str) -> bool {
    let Some((owner, repo)) = value.strip_prefix("github:").and_then(|name| name.split_once('/')) else {
        return false;
    };
    [owner, repo].iter().all(|part| {
        !part.is_empty() && part.len() <= 255 && !matches!(*part, "." | "..")
            && part.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'-' | b'_'))
    })
}

fn collect_cached_github_prefix<'a>(
    cx: &Cx,
    cache: &(Dir<ReadWrite>, Path),
    query: &str,
    now_secs: u64,
    out: &mut Vec<Candidate<Alloc<'a>>>,
    frame: &Frame,
    alloc: Alloc<'a>,
) {
    let (root, path) = cache;
    let entries = match root.entries_confined(cx, path) {
        Ok(Some(e)) => e,
        Ok(None) => return,
        Err(err) => {
            bstd::error::ignored(err, Ignore::CompletionCacheIo);
            return;
        }
    };
    let cache_dir = root.subdir(path);
    let prefix = format_scratch(alloc, format_args!("github:{query}"));

    let mut scanned = 0usize;
    let mut added = 0usize;
    for i in 0..entries.len().min(MAX_DIRECTORY_ENTRIES) {
        if scanned >= MAX_WARM_CACHE_FILES || added >= MAX_WARM_CANDIDATES {
            break;
        }
        if entries.kind(i) != EntryKind::File {
            continue;
        }
        let name = entries.name(i);
        if !name.starts_with("github-repo-") || !name.ends_with(".comp") {
            continue;
        }
        let Ok(leaf) = Path::new(name) else {
            continue;
        };
        scanned += 1;
        let Some(entry) = read_github_cache(cx, &cache_dir, &leaf, now_secs, frame, alloc) else {
            continue;
        };
        for cand in entry.candidates {
            if added >= MAX_WARM_CANDIDATES {
                break;
            }
            if starts_with_ignore_ascii_case(cand.value.as_str(), prefix.as_str()) {
                if !out.as_slice().iter().rev().take(added).any(|prior| prior.value.as_str() == cand.value.as_str()) {
                    with alloc = alloc { out.push(cand); }
                    added += 1;
                }
            }
        }
    }
}

fn starts_with_ignore_ascii_case(haystack: &str, prefix: &str) -> bool {
    haystack
        .get(..prefix.len())
        .is_some_and(|head| head.eq_ignore_ascii_case(prefix))
}

fn fetch_github_candidates_live<'a>(
    env: Option<&Env>,
    url: &str,
    query: &str,
    now_secs: u64,
    alloc: Alloc<'a>,
    heap: &'static Heap,
) -> Option<CompletionCacheEntry<Alloc<'a>>> {
    use blaze_http::driver::Fetched;
    use blaze_http::{Method, Request, mailbox};

    let cert_file = optional_non_empty_env(env, "SSL_CERT_FILE", Ignore::CompletionNetworkFetch);
    let cert_dir = optional_non_empty_env(env, "SSL_CERT_DIR", Ignore::CompletionNetworkFetch);
    let token = optional_non_empty_env(env, "GITHUB_TOKEN", Ignore::CompletionNetworkFetch)
        .or_else(|| optional_non_empty_env(env, "GH_TOKEN", Ignore::CompletionNetworkFetch));

    if token.is_some_and(|value| value.len() > 4096 || !value.bytes().all(|b| b.is_ascii_graphic())) {
        return None;
    }
    let places = blaze_http::roots::Places {
        cert_file: cert_file.map(AsRef::as_ref),
        cert_dir: cert_dir.map(AsRef::as_ref),
    };
    let tls = match blaze_http::roots::system(places, heap.alloc()) {
        Ok(t) => t,
        Err(err) => {
            bstd::error::ignored(err, Ignore::CompletionNetworkFetch);
            return None;
        }
    };
    let shared = heap.shared();
    let config = blaze_http::Config::new(blaze_http::ConfigOpts {
        tls,
        user_agent: USER_AGENT,
        timeout: GITHUB_COMPLETE_TIMEOUT,
        alloc: shared,
    });
    let client = blaze_http::Client::new(config);
    let handle = match blaze_http::driver::Handle::spawn(client, 1) {
        Ok(h) => h,
        Err(err) => {
            bstd::error::ignored(err, Ignore::CompletionNetworkFetch);
            return None;
        }
    };

    let mut req_headers = OwnVec::with_capacity_in(2, shared);
    req_headers.push((
        OwnString::from_str_in("Accept", shared),
        OwnString::from_str_in("application/vnd.github+json", shared),
    ));
    if let Some(tok) = token {
        let mut auth = OwnString::from_str_in("Bearer ", shared);
        auth.push_str(tok);
        req_headers.push((OwnString::from_str_in("Authorization", shared), auth));
    }

    let request = Request {
        method: Method::Get,
        url: OwnString::from_str_in(url, shared),
        range: None,
        headers: req_headers,
        body: OwnVec::new_in(shared),
        gzip: false,
        most: GITHUB_RESPONSE_MAX_BYTES,
        https_only: true,
    };

    let (to, answers) = blaze_core::chan::unbounded::<(u64, Fetched<'static>)>();
    handle.fetch(request, GITHUB_COMPLETE_TIMEOUT, 1, &to);
    drop(to);

    let wait = GITHUB_COMPLETE_TIMEOUT.saturating_add(GITHUB_COMPLETE_WAIT_SLACK);
    let body = match mailbox::answer("github completion HTTPS answer", &answers, wait) {
        Ok(Some((1, Fetched::Answered { status: 200, body, .. }))) => body,
        Ok(Some((_, Fetched::Failed(err)))) => {
            bstd::error::ignored(err, Ignore::CompletionNetworkFetch);
            return None;
        }
        Ok(None | Some((_, Fetched::TimedOut | Fetched::Answered { .. }))) => return None,
        Err(err) => {
            bstd::error::ignored(err, Ignore::CompletionNetworkFetch);
            return None;
        }
    };

    let parsed = match parse_response(
        RemoteProvider::GitHubRepo { insert_git_url: false },
        body.as_slice(),
        alloc,
    ) {
        Ok(items) => guarded::guard(items, alloc),
        Err(err) => {
            bstd::error::ignored(err, Ignore::CompletionNetworkFetch);
            return None;
        }
    };

    let mut key = OwnString::from_str_in("github-repo:", alloc);
    key.push_str(query);
    let mut entry = CompletionCacheEntry {
        key,
        fetched_at_secs: now_secs,
        ttl_secs: GITHUB_CACHE_TTL_SECS,
        candidates: OwnVec::new_in(alloc),
    };
    for item in parsed.0.as_slice().iter().take(MAX_GITHUB_RESULTS) {
        let value = format_scratch(alloc, format_args!("github:{}", item.insert.as_str()));
        if valid_github_target(value.as_str()) {
            let mut desc = guard(Text::new(), alloc);
            push_truncated_str(&mut desc, item.detail.as_str(), MAX_DESC_BYTES);
            let sep = if desc.is_empty() { "" } else { " · " };
            let room = MAX_DESC_BYTES.saturating_sub(desc.0.len()).saturating_sub(sep.len());
            if !item.doc.is_empty() && room >= '…'.len_utf8() {
                with alloc = alloc { desc.0.push_str(sep); }
                push_truncated_str(&mut desc, item.doc.as_str(), room);
            }
            match Candidate::with_group_in(value.as_str(), desc.as_str(), "github", alloc) {
                Ok(candidate) => entry.candidates.push(candidate),
                Err(err) => bstd::error::ignored(err, Ignore::CompletionNetworkFetch),
            }
        }
    }
    Some(entry)
}

fn push_truncated_str(dst: &mut Guarded<'_, Text>, text: &str, max_bytes: usize) {
    if text.len() <= max_bytes {
        with alloc = dst.1 { dst.0.push_str(text); }
        return;
    }
    let Some(budget) = max_bytes.checked_sub('…'.len_utf8()) else { return };
    with alloc = dst.1 {
        dst.0.push_str(bstd::safety::truncate_utf8(text, budget));
        dst.0.push('…');
    }
}

#[cfg(test)]
#[test]
fn completion_words_and_description_bounds() {
    for word in ["", "=cmd", "$(x)", "a;b", "a\nb", "a\tb", "a b", "`cmd`", "a\\b"] {
        assert!(!safe_completion_word(word));
    }
    assert!(safe_completion_word("fs=ro:."));
    assert!(safe_completion_word("./café.rs"));
    for target in ["--flag", "../x", ".", "..", "github:user/name", "a=b", "/etc"] {
        assert!(!workspace_target(target));
    }
    assert!(workspace_target("café-cli"));
    assert!(!valid_github_target("github:../../a"));
    assert!(valid_github_target("github:owner/repo.rs"));
    let mut desc = guard(Text::new(), blaze_own::testing::heap().alloc());
    push_truncated_str(&mut desc, "ééé", 5);
    assert_eq!(desc.as_str(), "é…");
    push_truncated_str(&mut desc, "abc", 2);
    assert_eq!(desc.as_str(), "é…");
    let mut short = guard(Text::new(), blaze_own::testing::heap().alloc());
    push_truncated_str(&mut short, "\u{10000}a", 4);
    assert_eq!(short.as_str(), "…");
    push_truncated_str(&mut short, "é", 2);
    assert_eq!(short.as_str(), "…é");
}

// ---------------------------------------------------------------------------
// Dynamic provider: workspace packages & binary targets
// ---------------------------------------------------------------------------

fn read_manifest_text<'b>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    rel_path: &str,
    buf: &'b mut Bytes<'_>,
) -> Option<&'b str> {
    if !bounded_path(rel_path) {
        return None;
    }
    let path = match checkout::checked_path(rel_path) {
        Ok(path) => path,
        Err(err) => {
            bstd::error::ignored(err, Ignore::WorkspaceScanIo);
            return None;
        }
    };
    buf.clear();
    // One extra byte distinguishes an oversized file from an exact fit, even
    // if another process is replacing the manifest during completion.
    match root.read_range_confined(cx, &path, 0, MAX_MANIFEST_BYTES + 1, buf) {
        Ok(len) if len <= MAX_MANIFEST_BYTES => {}
        Ok(_) => return None,
        Err(err) => {
            bstd::error::ignored(err, Ignore::WorkspaceScanIo);
            return None;
        }
    }
    match core::str::from_utf8(buf.as_slice()) {
        Ok(text) => Some(text),
        Err(err) => {
            bstd::error::ignored(err, Ignore::WorkspaceScanIo);
            None
        }
    }
}

fn workspace_entries(cx: &Cx, root: &Dir<ReadWrite>, rel: &str) -> Option<bstd::fs::Entries> {
    if !bounded_path(rel) {
        return None;
    }
    let result = if rel.is_empty() {
        root.own_entries(cx).map(Some)
    } else {
        let path = match checkout::checked_path(rel) {
            Ok(path) => path,
            Err(err) => {
                bstd::error::ignored(err, Ignore::WorkspaceScanIo);
                return None;
            }
        };
        root.entries_confined(cx, &path)
    };
    match result {
        Ok(entries) => entries,
        Err(err) => {
            bstd::error::ignored(err, Ignore::WorkspaceScanIo);
            None
        }
    }
}

fn collect_member_dirs<'a>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    workspace: bstd::toml::Item<'_, '_, '_>,
    alloc: Alloc<'a>,
) -> Scratch<'a, Guarded<'a, Text>> {
    let mut dirs = with alloc = alloc { Scratch::new() };
    let Some(members) = workspace.get("members").filter(|v| v.is_array()) else { return dirs };
    fn normalize<'d>(item: bstd::toml::Item<'d, '_, '_>) -> Option<&'d str> {
        item.as_str().map(|s| s.trim_start_matches("./").trim_end_matches('/'))
    }
    let mut patterns = with alloc = alloc { Scratch::new() };
    for pattern in members.children().filter_map(normalize) {
        if !pattern.is_empty() {
            with alloc = alloc { patterns.push(pattern); }
        }
    }
    patterns.as_mut_slice().sort_unstable();
    patterns.dedup();
    let mut excluded = with alloc = alloc { Scratch::new() };
    if let Some(exclude) = workspace.get("exclude").filter(|v| v.is_array()) {
        for path in exclude.children().filter_map(normalize) {
            with alloc = alloc { excluded.push(path); }
        }
        excluded.as_mut_slice().sort_unstable();
    }
    // Empty or inaccessible globs still cost a directory walk.
    for &pattern in patterns.as_slice().iter().take(MAX_WORKSPACE_MEMBERS) {
        if dirs.len() >= MAX_WORKSPACE_MEMBERS {
            break;
        }
        let parent = if pattern == "*" { Some("") } else { pattern.strip_suffix("/*") };
        if let Some(parent) = parent {
            if parent.is_empty() && pattern != "*" || parent.contains(['*', '?', '[']) {
                continue;
            }
            let Some(entries) = workspace_entries(cx, root, parent) else { continue };
            for i in 0..entries.len().min(MAX_DIRECTORY_ENTRIES) {
                if dirs.len() >= MAX_WORKSPACE_MEMBERS {
                    break;
                }
                if entries.kind(i) != EntryKind::Dir {
                    continue;
                }
                let sep = if parent.is_empty() { "" } else { "/" };
                let member = format_scratch(alloc, format_args!("{parent}{sep}{}", entries.name(i)));
                if excluded.as_slice().binary_search(&member.as_str()).is_err() {
                    with alloc = alloc { dirs.push(member); }
                }
            }
        } else if !pattern.contains(['*', '?', '[']) && excluded.as_slice().binary_search(&pattern).is_err() {
            with alloc = alloc { dirs.push(format_scratch(alloc, format_args!("{pattern}"))); }
        }
    }
    dirs.as_mut_slice().sort_unstable_by(|a, b| a.as_str().cmp(b.as_str()));
    dirs.dedup_with(drop);
    dirs
}

fn visit_workspace(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    frame: &Frame,
    alloc: Alloc<'_>,
    mut visit: impl FnMut(Option<&str>, bstd::toml::Item<'_, '_, '_>, &str),
) {
    let mut buf = Bytes::new_in(frame, "completion manifest read");
    let Some(text) = read_manifest_text(cx, root, "Cargo.toml", &mut buf) else { return };
    let mut dirs = with alloc = alloc { Scratch::new() };
    let mut inspect = |dir: Option<&str>, manifest: bstd::toml::Item<'_, '_, '_>| {
        if let Some(name) = manifest.get("package").and_then(|p| p.get("name")).and_then(|v| v.as_str()) {
            visit(dir, manifest, name);
        }
    };
    if let Err(err) = bstd::toml::Document::with_parsed(text, bstd::toml::Limits::CARGO, alloc, |doc| {
        inspect(None, doc.root());
        if let Some(workspace) = doc.root().get("workspace") {
            dirs = collect_member_dirs(cx, root, workspace, alloc);
        }
    }) {
        bstd::error::ignored(err, Ignore::WorkspaceScanIo);
        return;
    }
    for dir in dirs.as_slice() {
        let path = format_scratch(alloc, format_args!("{}/Cargo.toml", dir.as_str()));
        let Some(text) = read_manifest_text(cx, root, path.as_str(), &mut buf) else { continue };
        if let Err(err) = bstd::toml::Document::with_parsed(text, bstd::toml::Limits::CARGO, alloc, |doc| {
            inspect(Some(dir.as_str()), doc.root());
        }) {
            bstd::error::ignored(err, Ignore::WorkspaceScanIo);
        }
    }
}

fn push_grouped<'a>(
    out: &mut Vec<Candidate<Alloc<'a>>>,
    name: &str,
    description: &str,
    group: &str,
    alloc: Alloc<'a>,
) {
    match Candidate::with_group_in(name, description, group, alloc) {
        Ok(candidate) => {
            with alloc = alloc { out.push(candidate); }
        }
        Err(err) => bstd::error::ignored(err, Ignore::WorkspaceScanIo),
    }
}

fn resolve_workspace_packages<'a>(
    cx: &Cx,
    fs: &Fs,
    query: &str,
    out: &mut Vec<Candidate<Alloc<'a>>>,
    frame: &Frame,
    alloc: Alloc<'a>,
) {
    visit_workspace(cx, &fs.root(), frame, alloc, |_, manifest, name| {
        if name.starts_with(query) && workspace_target(name) {
            let description = manifest.get("package").and_then(|p| p.get("description")).and_then(|v| v.as_str());
            let mut desc = guard(Text::new(), alloc);
            push_truncated_str(&mut desc, description.unwrap_or(""), MAX_DESC_BYTES);
            push_grouped(out, name, desc.as_str(), "packages", alloc);
        }
    });
}

// Manifest names are inserted as bare arguments, including at a run target.
fn workspace_target(name: &str) -> bool {
    !matches!(name, "" | "." | "..") && !name.starts_with('-') && name.len() <= 255
        && name.chars().all(|ch| ch.is_alphanumeric() || matches!(ch, '-' | '_' | '.'))
}

fn find_selected_package<'w>(words: &[&'w str]) -> Option<&'w str> {
    let mut args = words.iter().copied().take_while(|arg| *arg != "--");
    while let Some(tok) = args.next() {
        if tok == "-p" || tok == "--package" {
            return args.next().filter(|value| !value.is_empty() && !value.starts_with('-'));
        }
        if let Some(val) = tok.strip_prefix("--package=") {
            return (!val.is_empty()).then_some(val);
        }
        if let Some(val) = tok.strip_prefix("-p").filter(|v| !v.is_empty()) {
            let package = val.strip_prefix('=').unwrap_or(val);
            return (!package.is_empty()).then_some(package);
        }
    }
    None
}

#[cfg(test)]
#[test]
fn package_selection_stops_at_guest_arguments() {
    assert_eq!(find_selected_package(&["run", "-p", "--", "guest"]), None);
    assert_eq!(find_selected_package(&["run", "--", "-p", "guest"]), None);
    assert_eq!(find_selected_package(&["build", "-p=demo"]), Some("demo"));
    assert_eq!(find_selected_package(&["build", "--package=demo"]), Some("demo"));
}

fn has_main(cx: &Cx, root: &Dir<ReadWrite>, dir: &str) -> bool {
    workspace_entries(cx, root, dir).is_some_and(|entries| {
        (0..entries.len().min(MAX_DIRECTORY_ENTRIES)).any(|i| {
            matches!(entries.name(i), "main.bl" | "main.rs") && entries.kind(i) == EntryKind::File
        })
    })
}

fn resolve_workspace_bins<'a>(
    cx: &Cx,
    fs: &Fs,
    words: &[&str],
    query: &str,
    out: &mut Vec<Candidate<Alloc<'a>>>,
    frame: &Frame,
    alloc: Alloc<'a>,
) {
    let root = fs.root();
    let selected = find_selected_package(words);
    let mut probes = MAX_WORKSPACE_BINS;
    let limit = out.len().saturating_add(MAX_WORKSPACE_BINS);
    visit_workspace(cx, &root, frame, alloc, |dir, manifest, name| {
        if out.len() >= limit || selected.is_some_and(|wanted| wanted != name) {
            return;
        }
        if let Some(bins) = manifest.get("bin").filter(|v| v.is_array()) {
            for bin in bins.children() {
                if out.len() >= limit {
                    return;
                }
                if let Some(target) = bin.get("name").and_then(|v| v.as_str())
                    .filter(|s| s.starts_with(query) && workspace_target(s))
                {
                    push_grouped(out, target, "binary target", "bins", alloc);
                }
            }
        }
        if out.len() >= limit
            || manifest.get("package").and_then(|p| p.get("autobins")).and_then(|v| v.as_bool()) == Some(false)
        {
            return;
        }
        let mut src = match dir {
            Some(dir) => format_scratch(alloc, format_args!("{dir}/src")),
            None => format_scratch(alloc, format_args!("src")),
        };
        if name.starts_with(query) && workspace_target(name) && has_main(cx, &root, src.as_str()) {
            push_grouped(out, name, "default binary", "bins", alloc);
        }
        with alloc = alloc { src.0.push_str("/bin"); }
        let Some(entries) = workspace_entries(cx, &root, src.as_str()) else { return };
        for i in 0..entries.len().min(MAX_DIRECTORY_ENTRIES) {
            if out.len() >= limit {
                break;
            }
            let entry = entries.name(i);
            if !entry.starts_with(query) {
                continue;
            }
            match entries.kind(i) {
                EntryKind::File => {
                    if let Some((stem, _)) = edition::strip_source_ext(entry)
                        .filter(|(s, _)| s.starts_with(query) && workspace_target(s))
                    {
                        push_grouped(out, stem, "src/bin target", "bins", alloc);
                    }
                }
                EntryKind::Dir => {
                    if probes == 0 || !workspace_target(entry) {
                        continue;
                    }
                    probes -= 1;
                    let subdir = format_scratch(alloc, format_args!("{}/{entry}", src.as_str()));
                    if has_main(cx, &root, subdir.as_str()) {
                        push_grouped(out, entry, "src/bin target", "bins", alloc);
                    }
                }
                EntryKind::Link | EntryKind::Other | EntryKind::Gone | EntryKind::Unknown => {}
            }
        }
    });
}

// ---------------------------------------------------------------------------
// Static-table dynamic providers: grants, explain codes, commands
// ---------------------------------------------------------------------------

const GRANT_SHORTHANDS: &[(&str, &str)] = &[
    ("all", "Grant all host capabilities"),
    ("net", "Allow network access"),
    ("time", "Allow wall-clock and monotonic clock access"),
    ("env", "Allow reading environment variables"),
    ("env-write", "Allow modifying environment variables"),
    ("proc", "Allow spawning child processes"),
    ("fs=ro:.", "Allow read-only filesystem access to current directory"),
    ("fs=rw:.", "Allow read-write filesystem access to current directory"),
];

fn resolve_grant_shorthands<'a>(
    query: &str,
    out: &mut Vec<Candidate<Alloc<'a>>>,
    alloc: Alloc<'a>,
) {
    for &(name, desc) in GRANT_SHORTHANDS {
        if name.starts_with(query) {
            push_grouped(out, name, desc, "grants", alloc);
        }
    }
}

const EXPLAIN_CODES: &[(&str, &str)] = &[
    ("0", "Clean check, run, or clean exit status"),
    ("1", "Error found, failed test, or command failure"),
    ("2", "Usage or invocation error"),
    ("3", "Check incomplete (a stage did not run whole)"),
    ("4", "Check incomplete (some items could not be checked)"),
    ("101", "Program panicked"),
    ("125", "Blaze did not start the program or test suite"),
    ("E0308", "Mismatched types"),
    ("E0425", "Cannot find value in this scope"),
    ("E0599", "No method named `...` found for type"),
];

fn resolve_explain_codes<'a>(
    query: &str,
    out: &mut Vec<Candidate<Alloc<'a>>>,
    alloc: Alloc<'a>,
) {
    for &(code, desc) in EXPLAIN_CODES {
        if starts_with_ignore_ascii_case(code, query) {
            push_grouped(out, code, desc, "codes", alloc);
        }
    }
}

fn resolve_blaze_commands<'a>(
    query: &str,
    out: &mut Vec<Candidate<Alloc<'a>>>,
    alloc: Alloc<'a>,
) {
    for sub in BLAZE_APP.subcommands {
        if sub.hidden {
            continue;
        }
        if sub.name.starts_with(query) {
            push_grouped(out, sub.name, sub.about, "commands", alloc);
        }
    }
}

/// Process entry for `blaze man`.
pub fn man_main() -> bstd::entry::Exit {
    blaze_tool_rt::entry::main(SiblingTool::Man, |cx, args, io, heap| {
        man(cx, args, &io.need_fs()?, io.env().as_ref(), &io.need_out()?, heap)
    })
}

/// Process entry for `blaze completions`.
pub fn completions_main() -> bstd::entry::Exit {
    blaze_tool_rt::entry::main(SiblingTool::Completions, |cx, args, io, heap| {
        completions(cx, args, &io.need_fs()?, io.env().as_ref(), &io.need_out()?, heap)
    })
}

/// Process entry for `blaze __complete`.
pub fn complete_main() -> bstd::entry::Exit {
    blaze_tool_rt::entry::main(SiblingTool::Complete, |cx, args, io, heap| {
        complete(cx, args, &io.need_fs()?, io.env().as_ref(), &io.need_clock()?, &io.need_out()?, heap)
    })
}

#[cfg(test)]
mod tests {
    use blaze_own::{Erased, String as OwnString, Vec as OwnVec};
    use bstd::cli::cache::{CompletionCacheEntry, cache_filename_in, encode_cache_entry_in};
    use bstd::cli::complete::Candidate;
    use bstd::fs::{Content, Durable};
    use bstd::io::{Io, Limits, SimWorld};
    use bstd::mem::{Bytes, TASK_FRAME};
    use bstd::path::Path;
    use bstd::test::BUDGET;

    use super::{Text, complete, completions, guard, man};

    fn sim_with(args: &[&str], envs: &[(&str, &str)]) -> Io {
        let mut world = SimWorld::new(42, Limits::USUAL);
        world.args = args.iter().map(|&s| s.into()).collect();
        for &(k, v) in envs {
            world.env.push((k.into(), v.into()));
        }
        Io::simulated(world)
    }

    fn check_stdout(io: &Io, check: impl FnOnce(&str)) {
        let Some(()) = io.script(|host| {
            let Ok(text) = core::str::from_utf8(&host.out) else { panic!("invalid stdout UTF-8") };
            check(text);
        }) else { panic!("expected a simulated host") };
    }

    #[test]
    fn reject_ambiguous_install_roots_and_shell_syntax_in_tokens() {
        for raw in ["", "/", "///", "relative", "/home/../etc", "/h/./x", "/h\n"] {
            assert!(super::install_base(raw).is_err(), "{raw:?}");
        }
        assert!(matches!(super::install_base("/h/"), Ok("/h")));
        let mut spec = super::BLAZE_APP;
        assert!(super::validate_tokens(&spec).is_ok());
        spec.name = "bad;command";
        assert!(super::validate_tokens(&spec).is_err());
    }

    #[test]
    fn direct_and_dispatched_completion_keep_guest_flags_after_separator() -> Result<(), super::CliError> {
        use blaze_tool_rt::sibling::{SiblingTool, normalize_tool_argv};

        let tool = SiblingTool::Complete;
        let sub = tool.subcommand();
        let direct = [tool.binary_name(), "--shell", "bash", "--", "blaze", "run", "--help"];
        let dispatched = [tool.binary_name(), sub, "--shell", "bash", "--", "blaze", "run", "--help"];
        for raw in [direct.as_slice(), dispatched.as_slice()] {
            let argv = normalize_tool_argv(sub, &[sub], raw, blaze_own::testing::heap().alloc());
            let io = sim_with(argv.as_slice(), &[]);
            let Ok(cx) = io.cx(BUDGET, TASK_FRAME) else { panic!("create test context") };
            let args = io.need_args()?;
            let erased = Erased::new(cx.frame());
            let Some(parsed) = super::parse_shell_args(&cx, &args, &io.need_out()?, erased.handle())? else {
                panic!("guest --help is a completion word");
            };
            assert_eq!(parsed.passthrough(), &["blaze", "run", "--help"]);
            check_stdout(&io, |out| assert!(out.is_empty()));
        }
        Ok(())
    }

    #[test]
    fn first_guest_word_is_not_a_run_target() -> Result<(), super::CliError> {
        let heap = blaze_own::testing::heap();
        let io = sim_with(&["blaze", "__complete", "--", "blaze", "run", "--", "rg"], &[]);
        let Ok(cx) = io.cx(BUDGET, TASK_FRAME) else { panic!("create test context") };
        complete(
            &cx, &io.need_args()?, &io.need_fs()?,
            io.env().as_ref(), &io.need_clock()?, &io.need_out()?, heap,
        )?;
        check_stdout(&io, |out| assert!(out.is_empty()));
        Ok(())
    }

    #[test]
    fn completion_rejects_out_of_bounds_cursor_and_conflicting_input() -> Result<(), super::CliError> {
        let heap = blaze_own::testing::heap();
        for argv in [
            ["blaze", "__complete", "--index", "2", "--", "blaze"],
            ["blaze", "__complete", "--line", "blaze", "--", "blaze"],
        ] {
            let io = sim_with(&argv, &[]);
            let Ok(cx) = io.cx(BUDGET, TASK_FRAME) else { panic!("create test context") };
            assert!(complete(
                &cx, &io.need_args()?, &io.need_fs()?,
                io.env().as_ref(), &io.need_clock()?, &io.need_out()?, heap,
            ).is_err());
            check_stdout(&io, |out| assert!(out.is_empty()));
        }
        Ok(())
    }

    #[test]
    fn completion_rejects_oversized_lines_words_and_paths() -> Result<(), super::CliError> {
        let heap = blaze_own::testing::heap();
        for (chunk, count) in [
            ("x", super::MAX_LINE_BYTES + 1),
            ("x ", super::MAX_WORDS),
            ("x", super::MAX_PATH_BYTES + 1),
        ] {
            let alloc = heap.alloc();
            let mut line = guard(Text::new(), alloc);
            with alloc = alloc {
                for _ in 0..count {
                    line.0.push_str(chunk);
                }
            }
            let io = sim_with(&["blaze", "__complete", "--line", line.as_str()], &[]);
            drop(line);
            let Ok(cx) = io.cx(BUDGET, TASK_FRAME) else { panic!("create test context") };
            let result = complete(
                &cx, &io.need_args()?, &io.need_fs()?, io.env().as_ref(),
                &io.need_clock()?, &io.need_out()?, heap,
            );
            assert!(matches!(result, Err(super::CliError::Usage(_))));
            check_stdout(&io, |out| assert!(out.is_empty()));
        }
        let alloc = heap.alloc();
        let mut path = guard(Text::new(), alloc);
        with alloc = alloc {
            path.0.push_str("a");
            for _ in 1..super::MAX_PATH_DEPTH {
                path.0.push_str("/a");
            }
        }
        let at_limit = super::bounded_path(path.as_str());
        with alloc = alloc { path.0.push_str("/a"); }
        let past_limit = super::bounded_path(path.as_str());
        drop(path);
        assert!(at_limit);
        assert!(!past_limit);
        assert!(!super::bounded_path("a\0b"));
        Ok(())
    }

    #[test]
    fn completions_renders_and_installs_all_four_shells() -> Result<(), super::CliError> {
        let heap = blaze_own::testing::heap();

        // Direct stdout rendering for fish.
        let io = sim_with(&["blaze", "completions", "fish"], &[]);
        let Ok(cx) = io.cx(BUDGET, TASK_FRAME) else { panic!("create test context") };
        let status = completions(
            &cx,
            &io.need_args()?,
            &io.need_fs()?,
            io.env().as_ref(),
            &io.need_out()?,
            heap,
        )?;
        assert_eq!(status.0, 0);
        check_stdout(&io, |fish_out| {
            assert!(fish_out.contains("complete -c blaze"));
            assert!(fish_out.contains("__complete"));
        });

        // `--install` writes all 4 autoloaded shell completion files under HOME.
        let io = sim_with(&["blaze", "completions", "--install"], &[("HOME", "/h")]);
        let Ok(cx) = io.cx(BUDGET, TASK_FRAME) else { panic!("create test context") };
        let fs = io.need_fs()?;
        let status = completions(
            &cx,
            &io.need_args()?,
            &fs,
            io.env().as_ref(),
            &io.need_out()?,
            heap,
        )?;
        assert_eq!(status.0, 0);

        for rel in [
            "h/.config/fish/completions/blaze.fish",
            "h/.config/nushell/autoload/blaze.nu",
            "h/.local/share/bash-completion/completions/blaze",
            "h/.local/share/zsh/site-functions/_blaze",
        ] {
            let mut bytes = Bytes::new_in(cx.frame(), "check installed completion");
            fs.root()
                .read_all(&cx, &Path::new(rel)?, &mut bytes)?;
            assert!(!bytes.as_slice().is_empty(), "{rel} should be non-empty");
        }
        Ok(())
    }

    #[test]
    fn man_renders_single_page_and_installs_all_pages() -> Result<(), super::CliError> {
        let heap = blaze_own::testing::heap();

        // Single subcommand man page on stdout.
        let io = sim_with(&["blaze", "man", "build"], &[]);
        let Ok(cx) = io.cx(BUDGET, TASK_FRAME) else { panic!("create test context") };
        let status = man(
            &cx,
            &io.need_args()?,
            &io.need_fs()?,
            io.env().as_ref(),
            &io.need_out()?,
            heap,
        )?;
        assert_eq!(status.0, 0);
        check_stdout(&io, |page| {
            assert!(page.contains(".TH BLAZE-BUILD 1 "));
            assert!(page.contains("\\-\\-jit"));
        });

        // `--install` writes blaze.1 and subcommand pages into $HOME/.local/share/man/man1.
        let io = sim_with(&["blaze", "man", "--install"], &[("HOME", "/h")]);
        let Ok(cx) = io.cx(BUDGET, TASK_FRAME) else { panic!("create test context") };
        let fs = io.need_fs()?;
        let status = man(
            &cx,
            &io.need_args()?,
            &fs,
            io.env().as_ref(),
            &io.need_out()?,
            heap,
        )?;
        assert_eq!(status.0, 0);

        for rel in [
            "h/.local/share/man/man1/blaze.1",
            "h/.local/share/man/man1/blaze-build.1",
            "h/.local/share/man/man1/blaze-completions.1",
            "h/.local/share/man/man1/blaze-man.1",
        ] {
            let mut bytes = Bytes::new_in(cx.frame(), "check installed man page");
            fs.root()
                .read_all(&cx, &Path::new(rel)?, &mut bytes)?;
            assert!(
                core::str::from_utf8(bytes.as_slice()).is_ok_and(|text| text.contains(".TH ")),
                "{rel} should contain roff .TH header"
            );
        }
        Ok(())
    }

    #[test]
    fn dynamic_complete_resolves_workspace_grants_explain_and_cached_github() -> Result<(), super::CliError> {
        let heap = blaze_own::testing::heap();

        // 1. Workspace packages and bins via Nushell `--line` protocol.
        let io = sim_with(
            &["blaze", "__complete", "--shell", "nushell", "--line", "blaze build -p ap"],
            &[("HOME", "/h")],
        );
        let Ok(cx) = io.cx(BUDGET, TASK_FRAME) else { panic!("create test context") };
        let fs = io.need_fs()?;
        fs.root()
            .publish(
                &cx,
                &Path::new("Cargo.toml")?,
                Content::bytes(b"[workspace]\nmembers = [\"crates/*\"]\n"),
                Durable::No,
            )?;
        fs.root()
            .publish(
                &cx,
                &Path::new("crates/app/Cargo.toml")?,
                Content::bytes(b"[package]\nname = \"app-cli\"\ndescription = \"Main app\"\n\n[[bin]]\nname = \"run-app\"\n"),
                Durable::No,
            )?;

        let status = complete(
            &cx,
            &io.need_args()?,
            &fs,
            io.env().as_ref(),
            &io.need_clock()?,
            &io.need_out()?,
            heap,
        )?;
        assert_eq!(status.0, 0);
        check_stdout(&io, |out| assert!(out.contains("app-cli\tMain app\n")));

        // 2. Cached `github:` repo completion served directly from `$HOME/.blaze/completions/`.
        let io_gh = sim_with(
            &[
                "blaze",
                "__complete",
                "--shell",
                "fish",
                "--index",
                "2",
                "--",
                "blaze",
                "run",
                "github:rip",
            ],
            &[("HOME", "/h")],
        );
        let Ok(cx_gh) = io_gh.cx(BUDGET, TASK_FRAME) else { panic!("create test context") };
        let fs_gh = io_gh.need_fs()?;
        let clock_gh = io_gh.need_clock()?;
        let erased = Erased::new(cx_gh.frame());
        let Ok(fname) = cache_filename_in("github-repo", "rip", erased.handle()) else {
            panic!("create cache filename");
        };
        let mut cands = OwnVec::new_in(erased.handle());
        let Ok(candidate) = Candidate::with_group_in(
            "github:BurntSushi/ripgrep",
            "★ 52k · Rust",
            "github",
            erased.handle(),
        ) else { panic!("create GitHub candidate") };
        cands.push(candidate);
        let entry = CompletionCacheEntry {
            key: OwnString::from_str_in("github-repo:rip", erased.handle()),
            fetched_at_secs: clock_gh.wall().secs(),
            ttl_secs: 600,
            candidates: cands,
        };
        let Ok(encoded) = encode_cache_entry_in(&entry, erased.handle()) else {
            panic!("encode completion cache entry");
        };
        let cache_rel = super::format_scratch(
            erased.handle(),
            format_args!("h/{}/{}", blaze_paths::home::COMPLETIONS, fname.as_str()),
        );
        fs_gh
            .root()
            .publish(
                &cx_gh,
                &Path::new(cache_rel.as_str())?,
                Content::bytes(encoded.as_bytes()),
                Durable::No,
            )?;

        let status = complete(
            &cx_gh,
            &io_gh.need_args()?,
            &fs_gh,
            io_gh.env().as_ref(),
            &clock_gh,
            &io_gh.need_out()?,
            heap,
        )?;
        assert_eq!(status.0, 0);
        check_stdout(&io_gh, |out| assert!(out.contains("github:BurntSushi/ripgrep\t★ 52k · Rust\n")));

        // 3. Grant shorthands via Bash protocol (values only, no tab descriptions).
        let io_grant = sim_with(
            &[
                "blaze",
                "__complete",
                "--shell",
                "bash",
                "--index",
                "3",
                "--",
                "blaze",
                "run",
                "--grant",
                "fs=",
            ],
            &[],
        );
        let Ok(cx_g) = io_grant.cx(BUDGET, TASK_FRAME) else { panic!("create test context") };
        let status = complete(
            &cx_g,
            &io_grant.need_args()?,
            &io_grant.need_fs()?,
            io_grant.env().as_ref(),
            &io_grant.need_clock()?,
            &io_grant.need_out()?,
            heap,
        )?;
        assert_eq!(status.0, 0);
        check_stdout(&io_grant, |grant_out| {
            assert!(grant_out.contains("fs=ro:.\n"));
            assert!(grant_out.contains("fs=rw:.\n"));
            assert!(!grant_out.contains('\t'));
        });

        let inline = sim_with(
            &["blaze", "__complete", "--shell", "bash", "--", "blaze", "run", "--grant=fs="],
            &[],
        );
        let Ok(cx) = inline.cx(BUDGET, TASK_FRAME) else { panic!("create test context") };
        complete(
            &cx,
            &inline.need_args()?,
            &inline.need_fs()?,
            inline.env().as_ref(),
            &inline.need_clock()?,
            &inline.need_out()?,
            heap,
        )?;
        check_stdout(&inline, |out| assert_eq!(out, "--grant=fs=ro:.\n--grant=fs=rw:.\n"));
        Ok(())
    }

    #[test]
    fn completions_all_four_shells_wire_dynamic_complete() -> Result<(), super::CliError> {
        let heap = blaze_own::testing::heap();

        for shell_name in ["zsh", "bash", "fish", "nushell"] {
            let io = sim_with(&["blaze", "completions", shell_name], &[]);
            let Ok(cx) = io.cx(BUDGET, TASK_FRAME) else { panic!("create test context") };
            let status = completions(
                &cx,
                &io.need_args()?,
                &io.need_fs()?,
                io.env().as_ref(),
                &io.need_out()?,
                heap,
            )?;
            assert_eq!(status.0, 0);
            check_stdout(&io, |script| {
                assert!(
                    script.contains("__complete"),
                    "{shell_name} completion script must invoke `blaze __complete`"
                );
                if shell_name == "nushell" {
                    assert!(script.contains("export extern \"blaze run\""));
                    assert!(script.contains("value:"));
                    assert!(script.contains("description:"));
                }
                if shell_name == "zsh" {
                    assert!(script.contains("_describe -t dynamic 'completions' entries -U"));
                }
            });
        }
        Ok(())
    }

    #[test]
    fn dynamic_complete_run_target_expands_pkg_index_and_prefers_local_first() -> Result<(), super::CliError> {
        let heap = blaze_own::testing::heap();

        // 1. `blaze run rg`, `blaze run ripg`, `blaze run github:ripg`, `blaze run ~ripg`,
        //    and `blaze check ripg` / `blaze test fd` expand in-place to explicit targets.
        for (cmd, token, expected) in [
            ("run", "rg", "github:BurntSushi/ripgrep\t52k★ fast regex search (rg)\n"),
            ("run", "ripg", "github:BurntSushi/ripgrep\t52k★ fast regex search (rg)\n"),
            ("run", "github:ripg", "github:BurntSushi/ripgrep\t52k★ fast regex search (rg)\n"),
            ("run", "~ripg", "github:BurntSushi/ripgrep\t52k★ fast regex search (rg)\n"),
            ("check", "ripg", "github:BurntSushi/ripgrep\t52k★ fast regex search (rg)\n"),
            ("test", "fd", "github:sharkdp/fd\t36k★ fast find alternative\n"),
        ] {
            let io = sim_with(
                &[
                    "blaze",
                    "__complete",
                    "--shell",
                    "zsh",
                    "--index",
                    "2",
                    "--",
                    "blaze",
                    cmd,
                    token,
                ],
                &[("HOME", "/h")],
            );
            let Ok(cx) = io.cx(BUDGET, TASK_FRAME) else { panic!("create test context") };
            let status = complete(
                &cx,
                &io.need_args()?,
                &io.need_fs()?,
                io.env().as_ref(),
                &io.need_clock()?,
                &io.need_out()?,
                heap,
            )?;
            assert_eq!(status.0, 0);
            check_stdout(&io, |out_str| {
                assert!(
                    out_str.contains(expected),
                    "expected `{expected}` for `blaze {cmd} {token}`, got:\n{out_str}"
                );
            });
        }

        // 2. Local workspace packages, dirs, and `.rs` files appear BEFORE pkg_index entries.
        let io_local = sim_with(
            &[
                "blaze",
                "__complete",
                "--shell",
                "fish",
                "--index",
                "2",
                "--",
                "blaze",
                "run",
                "rg",
            ],
            &[("HOME", "/h")],
        );
        let Ok(cx_l) = io_local.cx(BUDGET, TASK_FRAME) else { panic!("create test context") };
        let fs_l = io_local.need_fs()?;
        fs_l.root()
            .publish(
                &cx_l,
                &Path::new("rg-demo.rs")?,
                Content::bytes(b"fn main() {}\n"),
                Durable::No,
            )?;
        fs_l.root()
            .publish(
                &cx_l,
                &Path::new("rg-local/Cargo.toml")?,
                Content::bytes(b"[package]\nname = \"rg-local\"\n"),
                Durable::No,
            )?;

        let status = complete(
            &cx_l,
            &io_local.need_args()?,
            &fs_l,
            io_local.env().as_ref(),
            &io_local.need_clock()?,
            &io_local.need_out()?,
            heap,
        )?;
        assert_eq!(status.0, 0);
        check_stdout(&io_local, |local_out| {
            let Some(rs_pos) = local_out.find("rg-demo.rs\tRust source file\n") else {
                panic!("missing local .rs");
            };
            let Some(dir_pos) = local_out.find("rg-local/\tdirectory\n") else {
                panic!("missing local dir");
            };
            let Some(pkg_pos) = local_out
                .find("github:BurntSushi/ripgrep\t52k★ fast regex search (rg)\n") else {
                panic!("missing pkg_index ripgrep");
            };
            assert!(rs_pos < pkg_pos && dir_pos < pkg_pos, "local targets must precede remote targets:\n{local_out}");
        });

        // 3. Optional `~/.blaze/pkg-index.bzix` live overlay is served by `blaze __complete`.
        let io_ov = sim_with(
            &[
                "blaze",
                "__complete",
                "--shell",
                "nushell",
                "--line",
                "blaze run livepkg",
            ],
            &[("HOME", "/h")],
        );
        let Ok(cx_ov) = io_ov.cx(BUDGET, TASK_FRAME) else { panic!("create test context") };
        let fs_ov = io_ov.need_fs()?;
        let Ok(bzix) = blaze_fetch::pkg_index::encode_pkg_index_in(
            &[blaze_fetch::pkg_index::PkgEntry::new(
                "livepkg",
                "github:ix-dev/livepkg",
                12_000,
                "from cdn pkg-index.bzix",
            )],
            heap.alloc(),
        ) else { panic!("encode BZIX01") };
        let idx_rel = super::format_scratch(
            heap.alloc(),
            format_args!("h/{}/{}", blaze_paths::home::ROOT, blaze_tool_rt::pkg_index::PKG_INDEX_NAME),
        );
        fs_ov
            .root()
            .publish(
                &cx_ov,
                &Path::new(idx_rel.as_str())?,
                Content::bytes(bzix.as_slice()),
                Durable::No,
            )?;

        let status = complete(
            &cx_ov,
            &io_ov.need_args()?,
            &fs_ov,
            io_ov.env().as_ref(),
            &io_ov.need_clock()?,
            &io_ov.need_out()?,
            heap,
        )?;
        assert_eq!(status.0, 0);
        check_stdout(&io_ov, |out| {
            assert!(
                out.contains("github:ix-dev/livepkg\t12k★ from cdn pkg-index.bzix\n"),
                "overlay entry missing:\n{out}"
            );
        });
        Ok(())
    }
}
