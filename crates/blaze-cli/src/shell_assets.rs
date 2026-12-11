//! `blaze completions`, `blaze man`, and `blaze __complete` — shell completion script
//! generation/installation, groff/mandoc manual page generation/installation, and dynamic
//! completion resolution (cached `github:` repos, workspace packages/bins, capability grant
//! shorthands, explain codes, and subcommands), all driven from `blaze_cli_spec::blaze_app::BLAZE_APP`
//! via `bstd::cli` and `bstd::fs` (zero `unsafe`).

#[cfg(feature = "fetch")]
use core::time::Duration;

use blaze_build_script::served::{InPackage, in_package};
use blaze_cli_spec::blaze_app::{BLAZE_APP, find_subcommand};
use blaze_cli_spec::remote::{RemoteProvider, build_endpoint};
#[cfg(feature = "fetch")]
use blaze_cli_spec::remote::parse_response;
use blaze_fetch::pkg_index::{PkgMatch, search_with_overlay, write_completion_description};
use blaze_own::{Alloc, Erased, Heap, String as OwnString, Vec as OwnVec};
use bstd::Cx;
use bstd::args::Args;
use bstd::cli::cache::{
    CacheFreshness, CompletionCacheEntry, MAX_CACHE_BYTES, cache_filename_in,
    decode_cache_entry_in, encode_cache_entry_in,
};
use bstd::cli::complete::{
    Candidate, DynamicNeed, Shell, format_candidates_into, plan_completions_in,
    render_completions_in, split_command_line_in,
};
use bstd::cli::man::{ManOptions, render_all_man_pages_in, render_man_in};
use bstd::cli::{ParseOutcome, parse_in};
use bstd::clock::Clock;
use bstd::entry::Status;
use bstd::env::Env;
use bstd::fs::{Content, Dir, EntryKind, Fs, FsKind, ReadWrite, Unsynced};
use bstd::mem::{Bytes, Frame};
use bstd::out::Out;
use bstd::path::Path;

use crate::CliError;

/// Freshness TTL for cached `github:` repository completion queries (10 minutes).
const GITHUB_CACHE_TTL_SECS: u64 = 600;

/// Stale-while-offline grace period for cached `github:` completion queries (24 hours).
const GITHUB_CACHE_STALE_GRACE_SECS: u64 = 86_400;

/// Tight network timeout for interactive Tab completion so Tab never hangs.
#[cfg(feature = "fetch")]
const GITHUB_COMPLETE_TIMEOUT: Duration = Duration::from_millis(1500);

/// Channel wait slack past [`GITHUB_COMPLETE_TIMEOUT`] for `blaze-http` reply delivery.
#[cfg(feature = "fetch")]
const GITHUB_COMPLETE_WAIT_SLACK: Duration = Duration::from_millis(300);

/// Maximum bytes accepted from a GitHub repository search response during Tab completion.
#[cfg(feature = "fetch")]
const GITHUB_RESPONSE_MAX_BYTES: u64 = 256 * 1024;

/// Maximum workspace members scanned during `-p` / `--bin` dynamic completion.
const MAX_WORKSPACE_MEMBERS: usize = 512;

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

/// Maximum display length of a GitHub candidate description in shell Tab menus.
#[cfg(feature = "fetch")]
const MAX_GITHUB_DESC_BYTES: usize = 84;

/// User-Agent header for GitHub repository completion lookups.
#[cfg(feature = "fetch")]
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
    let mut s = OwnString::new_in(heap.alloc());
    let _ = core::fmt::write(&mut s, msg);
    CliError::ShellAssets(s)
}

fn non_empty_env<'e>(env: Option<&'e Env>, name: &str) -> Result<Option<&'e str>, CliError> {
    Ok(crate::env_var(env, name)?.filter(|v| !v.is_empty()))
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
    non_empty_env(env, "HOME")?.ok_or_else(|| {
        shell_err(format_args!("{what}: HOME environment variable is not set"), heap)
    })
}

fn xdg_config_home<'a>(env: Option<&'a Env>, home: &'a str, alloc: Alloc<'a>) -> Result<OwnString<Alloc<'a>>, CliError> {
    if let Some(dir) = non_empty_env(env, "XDG_CONFIG_HOME")? {
        return Ok(OwnString::from_str_in(dir.trim_end_matches('/'), alloc));
    }
    let mut out = OwnString::new_in(alloc);
    out.push_str(home.trim_end_matches('/'));
    out.push_str("/.config");
    Ok(out)
}

fn xdg_data_home<'a>(env: Option<&'a Env>, home: &'a str, alloc: Alloc<'a>) -> Result<OwnString<Alloc<'a>>, CliError> {
    if let Some(dir) = non_empty_env(env, "XDG_DATA_HOME")? {
        return Ok(OwnString::from_str_in(dir.trim_end_matches('/'), alloc));
    }
    let mut out = OwnString::new_in(alloc);
    out.push_str(home.trim_end_matches('/'));
    out.push_str("/.local/share");
    Ok(out)
}

/// Opens `abs_dir` as a writable [`Dir`] via `bstd::fs::Fs::home`, preferring `home` as the base
/// tree when `abs_dir` sits beneath it (so both native macOS/Linux and `SimWorld` work identically).
fn open_abs_dir(
    cx: &Cx,
    fs: &Fs,
    home: Option<&str>,
    abs_dir: &str,
    heap: &'static Heap,
) -> Result<Dir<ReadWrite>, CliError> {
    let trimmed = abs_dir.trim_end_matches('/');
    if let Some(h) = home.map(|v| v.trim_end_matches('/')).filter(|v| !v.is_empty())
        && let Some(rel_with_slash) = trimmed.strip_prefix(h)
        && let Some(rel) = rel_with_slash.strip_prefix('/')
        && !rel.is_empty()
    {
        let rel_path = Path::new(rel)?;
        return fs.home(cx, h, &rel_path).map_err(|err| {
            shell_err(format_args!("cannot open directory `{abs_dir}`: {err}"), heap)
        });
    }

    let Some(rel) = trimmed.strip_prefix('/') else {
        return Err(shell_err(
            format_args!("expected absolute directory path, got `{abs_dir}`"),
            heap,
        ));
    };
    if rel.is_empty() {
        return Err(shell_err(format_args!("cannot write directly into `/`"), heap));
    }
    let rel_path = Path::new(rel)?;
    fs.home(cx, "/", &rel_path).map_err(|err| {
        shell_err(format_args!("cannot open directory `{abs_dir}`: {err}"), heap)
    })
}

/// Opens an absolute OR checkout-relative output directory via `bstd::fs::Fs`.
fn open_target_dir(
    cx: &Cx,
    fs: &Fs,
    home: Option<&str>,
    raw_dir: &str,
    frame: &Frame,
    heap: &'static Heap,
) -> Result<Dir<ReadWrite>, CliError> {
    if raw_dir.starts_with('/') {
        return open_abs_dir(cx, fs, home, raw_dir, heap);
    }
    match crate::checkout::checkout(Some(raw_dir), frame)? {
        crate::checkout::Checkout::Here => Ok(fs.root()),
        crate::checkout::Checkout::Under(rel) => Ok(fs.open_dir(cx, &rel)?),
    }
}

/// Atomically publishes `bytes` to `abs_dir/filename` via `bstd::fs::Dir::publish_unsynced`.
fn publish_in_abs_dir(
    cx: &Cx,
    fs: &Fs,
    home: Option<&str>,
    abs_dir: &str,
    filename: &str,
    bytes: &[u8],
    heap: &'static Heap,
) -> Result<(), CliError> {
    let dir = open_abs_dir(cx, fs, home, abs_dir, heap)?;
    let leaf = Path::new(filename)?;
    dir.publish_unsynced(cx, &leaf, Content::bytes(bytes), Unsynced::No)
        .map_err(|err| {
            shell_err(format_args!("cannot write `{abs_dir}/{filename}`: {err}"), heap)
        })?;
    Ok(())
}

fn render_blaze_completions_in<'a>(
    shell: Shell,
    alloc: Alloc<'a>,
) -> Result<OwnString<Alloc<'a>>, CliError> {
    let script = render_completions_in(&BLAZE_APP, shell, alloc)
        .map_err(|_| CliError::Text { what: "cannot allocate completion script" })?;
    if shell == Shell::Zsh {
        // Pass `-U` to Zsh `_describe` so in-place alias expansion (e.g. `blaze run rg<Tab>`
        // or `blaze run ~ripg<Tab>` -> `github:BurntSushi/ripgrep`) is not filtered out by Zsh.
        const OLD: &str = "_describe -t dynamic 'completions' entries\n";
        const NEW: &str = "_describe -t dynamic 'completions' entries -U\n";
        if let Some(pos) = script.as_str().find(OLD) {
            let mut patched = OwnString::new_in(alloc);
            patched.push_str(&script.as_str()[..pos]);
            patched.push_str(NEW);
            patched.push_str(&script.as_str()[pos + OLD.len()..]);
            return Ok(patched);
        }
    }
    Ok(script)
}

/// `blaze completions [fish|nushell|bash|zsh] [--install]`
pub(crate) fn completions(
    cx: &Cx,
    args: &Args,
    fs: &Fs,
    env: Option<&Env>,
    out: &Out,
    heap: &'static Heap,
) -> Result<Status, CliError> {
    let frame = cx.frame();
    let mut argv: OwnVec<&str, &Frame> = OwnVec::with_capacity_in(args.len(), frame);
    argv.extend(args.each());
    let erased = Erased::new(frame);
    let parsed = match parse_in(&BLAZE_APP, argv.as_slice().get(1..).unwrap_or(&[]), erased.handle()) {
        Ok(ParseOutcome::Matched(m)) => m,
        Ok(ParseOutcome::Help { .. } | ParseOutcome::Version { .. }) => return Ok(Status::OK),
        Err(err) => return Err(crate::parse_error_to_cli(err)),
    };

    let install = parsed.flag("install");
    let shell_arg = parsed.positional(0);

    if !install {
        let Some(raw_shell) = shell_arg else {
            return Err(CliError::Usage(
                "`blaze completions` requires `<fish|nushell|bash|zsh>` or `--install`",
            ));
        };
        let shell = raw_shell
            .parse::<Shell>()
            .map_err(|_| CliError::Usage("unknown shell (expected fish, nushell, bash, or zsh)"))?;
        let script = render_blaze_completions_in(shell, erased.handle())?;
        out.write_all(cx, script.as_bytes())?;
        return Ok(Status::OK);
    }

    let home = require_home(env, "`blaze completions --install`", heap)?;
    let xdg_config = xdg_config_home(env, home, erased.handle())?;
    let xdg_data = xdg_data_home(env, home, erased.handle())?;

    let all_shells = [Shell::Fish, Shell::Nushell, Shell::Bash, Shell::Zsh];
    let selected_single: [Shell; 1];
    let shells: &[Shell] = match shell_arg {
        Some(raw) => {
            let s = raw.parse::<Shell>().map_err(|_| {
                CliError::Usage("unknown shell (expected fish, nushell, bash, or zsh)")
            })?;
            selected_single = [s];
            &selected_single
        }
        None => &all_shells,
    };

    for &shell in shells {
        let script = render_blaze_completions_in(shell, erased.handle())?;
        let (dir_abs, filename): (OwnString<Alloc<'_>>, &str) = match shell {
            Shell::Fish => {
                let mut d = OwnString::from_str_in(xdg_config.as_str(), erased.handle());
                d.push_str("/fish/completions");
                (d, "blaze.fish")
            }
            Shell::Nushell => {
                let mut d = OwnString::from_str_in(xdg_config.as_str(), erased.handle());
                d.push_str("/nushell/autoload");
                (d, "blaze.nu")
            }
            Shell::Bash => {
                let mut d = OwnString::from_str_in(xdg_data.as_str(), erased.handle());
                d.push_str("/bash-completion/completions");
                (d, "blaze")
            }
            Shell::Zsh => {
                let mut d = OwnString::from_str_in(xdg_data.as_str(), erased.handle());
                d.push_str("/zsh/site-functions");
                (d, "_blaze")
            }
        };
        publish_in_abs_dir(
            cx,
            fs,
            Some(home),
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
    let site_rel = Path::new("site-functions")?;
    let zsh_rel = Path::new("zsh")?;
    for (share_root, full_dir) in [
        ("/opt/homebrew/share", "/opt/homebrew/share/zsh/site-functions"),
        ("/usr/local/share", "/usr/local/share/zsh/site-functions"),
    ] {
        let zsh_dir = match fs.home(cx, share_root, &zsh_rel) {
            Ok(d) => d,
            Err(err) => {
                bstd::error::ignored(err, Ignore::OptionalZshSiteDir);
                continue;
            }
        };
        let exists_as_dir = match zsh_dir.stat(cx, &site_rel) {
            Ok(Some(meta)) => meta.dir,
            Ok(None) => false,
            Err(err) => {
                bstd::error::ignored(err, Ignore::OptionalZshSiteDir);
                false
            }
        };
        if !exists_as_dir {
            continue;
        }
        let site_dir = zsh_dir.subdir(&site_rel);
        match site_dir.publish_unsynced(cx, &leaf, Content::bytes(script_bytes), Unsynced::No) {
            Ok(_) => {
                out.line(cx, format_args!("installed zsh completion: {full_dir}/_blaze"))?;
            }
            Err(err) => {
                bstd::error::ignored(err, Ignore::OptionalZshSiteDir);
            }
        }
    }
    Ok(())
}

/// `blaze man [command] [--out-dir <dir>] [--install]`
pub(crate) fn man(
    cx: &Cx,
    args: &Args,
    fs: &Fs,
    env: Option<&Env>,
    out: &Out,
    heap: &'static Heap,
) -> Result<Status, CliError> {
    let frame = cx.frame();
    let mut argv: OwnVec<&str, &Frame> = OwnVec::with_capacity_in(args.len(), frame);
    argv.extend(args.each());
    let erased = Erased::new(frame);
    let parsed = match parse_in(&BLAZE_APP, argv.as_slice().get(1..).unwrap_or(&[]), erased.handle()) {
        Ok(ParseOutcome::Matched(m)) => m,
        Ok(ParseOutcome::Help { .. } | ParseOutcome::Version { .. }) => return Ok(Status::OK),
        Err(err) => return Err(crate::parse_error_to_cli(err)),
    };

    let install = parsed.flag("install");
    let out_dir = parsed.opt("out-dir");
    let cmd_arg = parsed.positional(0);

    if install && out_dir.is_some() {
        return Err(CliError::Usage(
            "`blaze man`: pass either `--install` or `--out-dir <dir>`, not both",
        ));
    }

    let source = bstd::mem::format_in!(frame, "blaze {}", crate::BLAZE_VERSION.trim());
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
        let home_opt = non_empty_env(env, "HOME")?;
        let target_label: OwnString<Alloc<'_>> = if install {
            let home = require_home(env, "`blaze man --install`", heap)?;
            let mut dir = xdg_data_home(env, home, erased.handle())?;
            dir.push_str("/man/man1");
            dir
        } else {
            OwnString::from_str_in(out_dir.unwrap_or("."), erased.handle())
        };

        let dir = open_target_dir(cx, fs, home_opt, target_label.as_str(), frame, heap)?;
        let pages = render_all_man_pages_in(&BLAZE_APP, &opts, erased.handle())
            .map_err(|_| CliError::Text { what: "cannot allocate man pages" })?;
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
            return Err(CliError::UsageText(crate::format_usage_text(&format_args!(
                "`blaze man`: unknown command `{name}`"
            ))));
        };
        render_man_in(sub.spec, &["blaze", sub.name], &opts, erased.handle())
            .map_err(|_| CliError::Text { what: "cannot allocate subcommand man page" })?
    } else {
        render_man_in(&BLAZE_APP, &["blaze"], &opts, erased.handle())
            .map_err(|_| CliError::Text { what: "cannot allocate top-level man page" })?
    };

    out.write_all(cx, page.as_bytes())?;
    Ok(Status::OK)
}

/// `blaze __complete --shell <fish|nushell|bash|zsh> [--index <N>] [--line <str>] [-- <words...>]`
pub(crate) fn complete(
    cx: &Cx,
    args: &Args,
    fs: &Fs,
    env: Option<&Env>,
    clock: &Clock,
    out: &Out,
    heap: &'static Heap,
) -> Result<Status, CliError> {
    let frame = cx.frame();
    let mut argv: OwnVec<&str, &Frame> = OwnVec::with_capacity_in(args.len(), frame);
    argv.extend(args.each());
    let erased = Erased::new(frame);
    let alloc = erased.handle();

    let parsed = match parse_in(&BLAZE_APP, argv.as_slice().get(1..).unwrap_or(&[]), alloc) {
        Ok(ParseOutcome::Matched(m)) => m,
        Ok(ParseOutcome::Help { .. } | ParseOutcome::Version { .. }) => return Ok(Status::OK),
        Err(err) => return Err(crate::parse_error_to_cli(err)),
    };

    let shell = parsed
        .opt("shell")
        .unwrap_or("fish")
        .parse::<Shell>()
        .map_err(|_| CliError::Usage("`blaze __complete`: unknown --shell value"))?;
    let explicit_index = parsed
        .opt_parse::<usize>("index")
        .map_err(crate::parse_error_to_cli)?;

    let split_owned = match parsed.opt("line") {
        Some(line) => Some(
            split_command_line_in(line, alloc)
                .map_err(|_| CliError::Text { what: "cannot split --line tokens" })?,
        ),
        None => None,
    };

    let mut words: OwnVec<&str, Alloc<'_>> = OwnVec::new_in(alloc);
    if let Some(ref owned) = split_owned {
        for tok in owned.as_slice() {
            words.push(tok.as_str());
        }
    } else {
        for &tok in parsed.passthrough() {
            words.push(tok);
        }
    }

    if words.is_empty() {
        return Ok(Status::OK);
    }

    let cursor_index = explicit_index.unwrap_or_else(|| words.len().saturating_sub(1));
    let plan = plan_completions_in(&BLAZE_APP, words.as_slice(), cursor_index, alloc)
        .map_err(|_| CliError::Text { what: "cannot plan completions" })?;

    let mut merged: OwnVec<Candidate<Alloc<'_>>, Alloc<'_>> = OwnVec::new_in(alloc);
    for cand in plan.static_candidates {
        push_unique_candidate(&mut merged, cand);
    }

    for need in plan.dynamic.as_slice() {
        resolve_dynamic_need(
            cx,
            fs,
            env,
            clock,
            words.as_slice(),
            *need,
            &mut merged,
            frame,
            alloc,
            heap,
        );
    }

    let mut rendered = OwnString::new_in(alloc);
    if format_candidates_into(shell, merged.as_slice(), &mut rendered).is_err() {
        return Err(CliError::Text { what: "cannot format completion candidates" });
    }
    if !rendered.is_empty() {
        out.write_all(cx, rendered.as_bytes())?;
    }
    Ok(Status::OK)
}

fn push_unique_candidate<'a>(
    out: &mut OwnVec<Candidate<Alloc<'a>>, Alloc<'a>>,
    cand: Candidate<Alloc<'a>>,
) {
    if out.as_slice().iter().any(|existing| existing.value.as_str() == cand.value.as_str()) {
        return;
    }
    out.push(cand);
}

#[expect(clippy::too_many_arguments, reason = "dynamic completion dispatcher passes explicit capabilities and allocators")]
fn resolve_dynamic_need<'a>(
    cx: &Cx,
    fs: &Fs,
    env: Option<&Env>,
    clock: &Clock,
    words: &[&str],
    need: DynamicNeed<'_>,
    out: &mut OwnVec<Candidate<Alloc<'a>>, Alloc<'a>>,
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
        "workspace-example" => {
            resolve_workspace_examples(cx, fs, words, need.query, out, frame, alloc);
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
        _ => {}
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
    out: &mut OwnVec<Candidate<Alloc<'a>>, Alloc<'a>>,
    alloc: Alloc<'a>,
) {
    if query.starts_with('/') || query.starts_with("~/") || query.starts_with("~\\") {
        return;
    }

    let root = fs.root();
    let (dir_prefix, scan_rel, leaf_prefix) = match query.rsplit_once('/') {
        Some((parent, leaf)) => {
            let clean = parent.trim_start_matches("./").trim_end_matches('/');
            (Some(parent), clean, leaf)
        }
        None => (None, "", query),
    };

    let entries = if scan_rel.is_empty() {
        match root.own_entries(cx) {
            Ok(e) => e,
            Err(err) => {
                bstd::error::ignored(err, Ignore::WorkspaceScanIo);
                return;
            }
        }
    } else {
        let Ok(path) = Path::new(scan_rel) else {
            return;
        };
        match root.entries(cx, &path) {
            Ok(Some(e)) => e,
            Ok(None) => return,
            Err(err) => {
                bstd::error::ignored(err, Ignore::WorkspaceScanIo);
                return;
            }
        }
    };

    let at = if scan_rel.is_empty() { InPackage::Root } else { InPackage::Beneath };
    let show_hidden = leaf_prefix.starts_with('.');
    let mut emitted = 0usize;
    for i in 0..entries.len() {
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
        match entries.kind(i) {
            EntryKind::Dir => {
                let mut val = OwnString::new_in(alloc);
                if let Some(prefix) = dir_prefix {
                    val.push_str(prefix);
                    val.push('/');
                }
                val.push_str(name);
                val.push('/');
                if let Ok(cand) = Candidate::with_group_in(val.as_str(), "directory", "local", alloc) {
                    push_unique_candidate(out, cand);
                    emitted += 1;
                }
            }
            EntryKind::File if edition::is_source_path(name) => {
                let mut val = OwnString::new_in(alloc);
                if let Some(prefix) = dir_prefix {
                    val.push_str(prefix);
                    val.push('/');
                }
                val.push_str(name);
                let desc = if edition::is_bl_file(name) { "Blaze source file" } else { "Rust source file" };
                if let Ok(cand) =
                    Candidate::with_group_in(val.as_str(), desc, "local", alloc)
                {
                    push_unique_candidate(out, cand);
                    emitted += 1;
                }
            }
            _ => {}
        }
    }
}

fn resolve_run_targets<'a>(
    cx: &Cx,
    fs: &Fs,
    env: Option<&Env>,
    query: &str,
    out: &mut OwnVec<Candidate<Alloc<'a>>, Alloc<'a>>,
    frame: &Frame,
    alloc: Alloc<'a>,
) {
    let is_remote_prefix = query.len() >= 7
        && query.get(..7).is_some_and(|p| p.eq_ignore_ascii_case("github:"));
    let is_tilde_pkg = crate::pkg_picker::parse_tilde_query(query).is_some();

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

    let overlay_bytes = crate::pkg_picker::load_home_pkg_index_bytes(cx, fs, env, frame);
    let overlay = overlay_bytes
        .as_ref()
        .and_then(|bytes| crate::pkg_picker::open_home_pkg_index(bytes.as_slice()));

    let mut matches = [PkgMatch::EMPTY; MAX_PKG_INDEX_CANDIDATES];
    let count = search_with_overlay(overlay, query, &mut matches);

    let mut desc = OwnString::new_in(alloc);
    for m in matches.get(..count).unwrap_or(&[]) {
        desc.clear();
        let _ = write_completion_description(m.entry, &mut desc);
        if let Ok(cand) = Candidate::with_group_in(m.entry.target, desc.as_str(), "packages", alloc) {
            push_unique_candidate(out, cand);
        }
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
    out: &mut OwnVec<Candidate<Alloc<'a>>, Alloc<'a>>,
    frame: &Frame,
    alloc: Alloc<'a>,
    heap: &'static Heap,
) {
    let home = optional_non_empty_env(env, "HOME", Ignore::CompletionCacheIo);
    let cache_dir = home.and_then(|h| {
        let rel = Path::new(blaze_paths::home::COMPLETIONS).ok()?;
        match fs.home(cx, h, &rel) {
            Ok(d) => Some(d),
            Err(err) => {
                bstd::error::ignored(err, Ignore::CompletionCacheIo);
                None
            }
        }
    });

    // Short queries (< 2 chars and no `owner/`) never hit the network: serve any matching cached
    // entries so Tab stays instant and never blocks.
    if query.len() < 2 && !query.contains('/') {
        if let Some(ref dir) = cache_dir {
            collect_cached_github_prefix(cx, dir, query, out, frame, alloc);
        }
        return;
    }

    let now_secs = clock.wall().secs();
    let cache_file = cache_filename_in("github-repo", query, alloc).ok();
    let mut stale_entry: Option<CompletionCacheEntry<Alloc<'a>>> = None;

    if let (Some(dir), Some(fname)) = (&cache_dir, &cache_file)
        && let Ok(leaf) = Path::new(fname.as_str())
    {
        let mut raw = Bytes::new_in(frame, "github completion cache read");
        match dir.read_all(cx, &leaf, &mut raw) {
            Ok(_) => {
                if raw.as_slice().len() <= MAX_CACHE_BYTES
                    && let Ok(text) = core::str::from_utf8(raw.as_slice())
                {
                    match decode_cache_entry_in(text, alloc) {
                        Ok(entry) => match entry.freshness(now_secs, GITHUB_CACHE_STALE_GRACE_SECS) {
                            CacheFreshness::Fresh => {
                                for cand in entry.candidates {
                                    push_unique_candidate(out, cand);
                                }
                                return;
                            }
                            CacheFreshness::StaleUsable => {
                                stale_entry = Some(entry);
                            }
                            CacheFreshness::Expired => {}
                        },
                        Err(err) => {
                            bstd::error::ignored(err, Ignore::CompletionCacheDecode);
                        }
                    }
                }
            }
            Err(err) if matches!(err.kind, FsKind::NotFound) => {}
            Err(err) => {
                bstd::error::ignored(err, Ignore::CompletionCacheIo);
            }
        }
    }

    let Some(endpoint) = build_endpoint(
        RemoteProvider::GitHubRepo { insert_git_url: false },
        query,
        alloc,
    ) else {
        if let Some(entry) = stale_entry {
            for cand in entry.candidates {
                push_unique_candidate(out, cand);
            }
        }
        return;
    };

    // Never issue live network requests inside simulated worlds.
    if !cx.is_simulated()
        && let Some(fresh_candidates) =
            fetch_github_candidates_live(env, endpoint.url.as_str(), alloc, heap)
    {
        if let (Some(dir), Some(fname)) = (&cache_dir, &cache_file)
            && let Ok(leaf) = Path::new(fname.as_str())
        {
            let mut key = OwnString::from_str_in("github-repo:", alloc);
            key.push_str(query);
            let mut to_store = OwnVec::new_in(alloc);
            for c in fresh_candidates.as_slice() {
                if let Ok(copy) = Candidate::with_group_in(
                    c.value.as_str(),
                    c.description.as_str(),
                    c.group.as_ref().map_or("github", OwnString::as_str),
                    alloc,
                ) {
                    to_store.push(copy);
                }
            }
            let entry = CompletionCacheEntry {
                key,
                fetched_at_secs: now_secs,
                ttl_secs: GITHUB_CACHE_TTL_SECS,
                candidates: to_store,
            };
            if let Ok(encoded) = encode_cache_entry_in(&entry, alloc)
                && let Err(err) =
                    dir.publish_unsynced(cx, &leaf, Content::bytes(encoded.as_bytes()), Unsynced::No)
            {
                bstd::error::ignored(err, Ignore::CompletionCacheIo);
            }
        }
        for cand in fresh_candidates {
            push_unique_candidate(out, cand);
        }
        return;
    }

    // Timeout, offline, or simulated world: serve stale cache gracefully if available.
    if let Some(entry) = stale_entry {
        for cand in entry.candidates {
            push_unique_candidate(out, cand);
        }
    }
}

fn collect_cached_github_prefix<'a>(
    cx: &Cx,
    cache_dir: &Dir<ReadWrite>,
    query: &str,
    out: &mut OwnVec<Candidate<Alloc<'a>>, Alloc<'a>>,
    frame: &Frame,
    alloc: Alloc<'a>,
) {
    let entries = match cache_dir.own_entries(cx) {
        Ok(e) => e,
        Err(err) => {
            bstd::error::ignored(err, Ignore::CompletionCacheIo);
            return;
        }
    };
    let mut prefix = OwnString::from_str_in("github:", alloc);
    prefix.push_str(query);

    let mut scanned = 0usize;
    let mut added = 0usize;
    for i in 0..entries.len() {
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
        let mut raw = Bytes::new_in(frame, "warm github cache read");
        if cache_dir.read_all(cx, &leaf, &mut raw).is_err() || raw.as_slice().len() > MAX_CACHE_BYTES
        {
            continue;
        }
        let Ok(text) = core::str::from_utf8(raw.as_slice()) else {
            continue;
        };
        let Ok(entry) = decode_cache_entry_in(text, alloc) else {
            continue;
        };
        for cand in entry.candidates {
            if added >= MAX_WARM_CANDIDATES {
                break;
            }
            if starts_with_ignore_ascii_case(cand.value.as_str(), prefix.as_str()) {
                let before = out.len();
                push_unique_candidate(out, cand);
                if out.len() > before {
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

#[cfg(feature = "fetch")]
fn fetch_github_candidates_live<'a>(
    env: Option<&Env>,
    url: &str,
    alloc: Alloc<'a>,
    heap: &'static Heap,
) -> Option<OwnVec<Candidate<Alloc<'a>>, Alloc<'a>>> {
    use blaze_http::driver::Fetched;
    use blaze_http::{Method, Request, mailbox};

    let cert_file = optional_non_empty_env(env, "SSL_CERT_FILE", Ignore::CompletionNetworkFetch);
    let cert_dir = optional_non_empty_env(env, "SSL_CERT_DIR", Ignore::CompletionNetworkFetch);
    let token = optional_non_empty_env(env, "GITHUB_TOKEN", Ignore::CompletionNetworkFetch)
        .or_else(|| optional_non_empty_env(env, "GH_TOKEN", Ignore::CompletionNetworkFetch));

    let places = blaze_http::roots::Places {
        cert_file: cert_file.map(std::ffi::OsStr::new),
        cert_dir: cert_dir.map(std::ffi::OsStr::new),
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
        Ok(_) => return None,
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
        Ok(items) => items,
        Err(err) => {
            bstd::error::ignored(err, Ignore::CompletionNetworkFetch);
            return None;
        }
    };

    let mut out = OwnVec::new_in(alloc);
    for item in parsed {
        let mut value = OwnString::from_str_in("github:", alloc);
        value.push_str(item.insert.as_str());
        let mut desc = OwnString::new_in(alloc);
        if !item.detail.is_empty() {
            desc.push_str(item.detail.as_str());
        }
        if !item.doc.is_empty() {
            if !desc.is_empty() {
                desc.push_str(" · ");
            }
            let room = MAX_GITHUB_DESC_BYTES.saturating_sub(desc.len());
            if room > 4 {
                push_truncated_str(&mut desc, item.doc.as_str(), room);
            }
        }
        if let Ok(cand) = Candidate::with_group_in(value.as_str(), desc.as_str(), "github", alloc) {
            out.push(cand);
        }
    }
    Some(out)
}

#[cfg(not(feature = "fetch"))]
fn fetch_github_candidates_live<'a>(
    _env: Option<&Env>,
    _url: &str,
    _alloc: Alloc<'a>,
    _heap: &'static Heap,
) -> Option<OwnVec<Candidate<Alloc<'a>>, Alloc<'a>>> {
    None
}

#[cfg(feature = "fetch")]
fn push_truncated_str(dst: &mut OwnString<Alloc<'_>>, text: &str, max_bytes: usize) {
    if text.len() <= max_bytes {
        dst.push_str(text);
        return;
    }
    let mut take = max_bytes.saturating_sub(1);
    while take > 0 && !text.is_char_boundary(take) {
        take -= 1;
    }
    if let Some(prefix) = text.get(..take) {
        dst.push_str(prefix);
        dst.push('…');
    }
}

// ---------------------------------------------------------------------------
// Dynamic provider: workspace packages & binary targets
// ---------------------------------------------------------------------------

fn read_manifest_text<'a>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    rel_path: &str,
    frame: &Frame,
    alloc: Alloc<'a>,
) -> Option<OwnString<Alloc<'a>>> {
    let path = Path::new(rel_path).ok()?;
    match root.stat(cx, &path) {
        Ok(Some(m)) if !m.dir && (m.len as usize) <= MAX_MANIFEST_BYTES => {}
        Ok(_) => return None,
        Err(err) => {
            bstd::error::ignored(err, Ignore::WorkspaceScanIo);
            return None;
        }
    }
    let mut buf = Bytes::new_in(frame, "completion manifest read");
    match root.read_all(cx, &path, &mut buf) {
        Ok(_) => core::str::from_utf8(buf.as_slice())
            .ok()
            .map(|text| OwnString::from_str_in(text, alloc)),
        Err(err) => {
            bstd::error::ignored(err, Ignore::WorkspaceScanIo);
            None
        }
    }
}

fn parse_toml_quoted_value(raw: &str) -> Option<&str> {
    let trimmed = raw.trim();
    let quote = trimmed.as_bytes().first().copied()?;
    if quote != b'"' && quote != b'\'' {
        return None;
    }
    let rest = trimmed.get(1..)?;
    let end = rest.find(quote as char)?;
    rest.get(..end)
}

fn extract_package_meta(toml: &str) -> (Option<&str>, Option<&str>) {
    let mut in_package = false;
    let mut name: Option<&str> = None;
    let mut description: Option<&str> = None;

    for raw_line in toml.lines() {
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        if line.starts_with('[') {
            in_package = line == "[package]" || line.starts_with("[package]");
            continue;
        }
        if !in_package {
            continue;
        }
        if let Some((key, val)) = line.split_once('=') {
            let k = key.trim();
            if k == "name" && name.is_none() {
                name = parse_toml_quoted_value(val);
            } else if k == "description" && description.is_none() {
                description = parse_toml_quoted_value(val);
            }
        }
    }
    (name, description)
}

fn extract_bin_names<'t, 'a>(toml: &'t str, alloc: Alloc<'a>) -> OwnVec<&'t str, Alloc<'a>> {
    let mut bins = OwnVec::new_in(alloc);
    let mut in_bin = false;
    for raw_line in toml.lines() {
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        if line.starts_with('[') {
            in_bin = line == "[[bin]]" || line.starts_with("[[bin]]");
            continue;
        }
        if !in_bin {
            continue;
        }
        if let Some((key, val)) = line.split_once('=')
            && key.trim() == "name"
            && let Some(name) = parse_toml_quoted_value(val)
        {
            bins.push(name);
        }
    }
    bins
}

fn extract_workspace_members<'t, 'a>(toml: &'t str, alloc: Alloc<'a>) -> OwnVec<&'t str, Alloc<'a>> {
    let mut members = OwnVec::new_in(alloc);
    let mut in_workspace = false;
    let mut in_members_array = false;

    for raw_line in toml.lines() {
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        if !in_members_array && line.starts_with('[') {
            in_workspace = line == "[workspace]" || line.starts_with("[workspace]");
            continue;
        }
        if !in_workspace {
            continue;
        }
        let scan = if in_members_array {
            line
        } else if let Some((key, val)) = line.split_once('=')
            && key.trim() == "members"
        {
            let Some(after_bracket) = val.trim().strip_prefix('[') else {
                continue;
            };
            in_members_array = true;
            after_bracket
        } else {
            continue;
        };

        let mut rest = scan;
        while !rest.is_empty() && members.len() < MAX_WORKSPACE_MEMBERS {
            let trimmed = rest.trim_start_matches(|c: char| c.is_ascii_whitespace() || c == ',');
            if trimmed.is_empty() || trimmed.starts_with('#') {
                break;
            }
            if trimmed.starts_with(']') {
                in_members_array = false;
                break;
            }
            if let Some(q) = trimmed.as_bytes().first().copied().filter(|&b| b == b'"' || b == b'\'')
                && let Some(after_q) = trimmed.get(1..)
                && let Some(end) = after_q.find(q as char)
            {
                if let Some(item) = after_q.get(..end)
                    && !item.is_empty()
                {
                    members.push(item);
                }
                rest = after_q.get(end + 1..).unwrap_or("");
            } else {
                break;
            }
        }
    }

    members
}

fn collect_member_dirs<'a>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    root_toml: &str,
    alloc: Alloc<'a>,
) -> OwnVec<OwnString<Alloc<'a>>, Alloc<'a>> {
    let mut dirs = OwnVec::new_in(alloc);
    let raw_members = extract_workspace_members(root_toml, alloc);

    for &pattern in raw_members.as_slice() {
        if dirs.len() >= MAX_WORKSPACE_MEMBERS {
            break;
        }
        let clean = pattern.trim_start_matches("./").trim_end_matches('/');
        if clean.is_empty() {
            continue;
        }
        if let Some(parent) = clean.strip_suffix("/*") {
            if parent.contains('*') || parent.contains('?') || parent.contains('[') {
                continue;
            }
            let Ok(parent_path) = Path::new(parent) else {
                continue;
            };
            let entries = match root.entries(cx, &parent_path) {
                Ok(Some(e)) => e,
                Ok(None) => continue,
                Err(err) => {
                    bstd::error::ignored(err, Ignore::WorkspaceScanIo);
                    continue;
                }
            };
            for i in 0..entries.len() {
                if dirs.len() >= MAX_WORKSPACE_MEMBERS {
                    break;
                }
                if entries.kind(i) != EntryKind::Dir {
                    continue;
                }
                let mut member = OwnString::from_str_in(parent, alloc);
                member.push('/');
                member.push_str(entries.name(i));
                dirs.push(member);
            }
        } else if !clean.contains('*') && !clean.contains('?') && !clean.contains('[') {
            dirs.push(OwnString::from_str_in(clean, alloc));
        }
    }

    dirs
}

fn resolve_workspace_packages<'a>(
    cx: &Cx,
    fs: &Fs,
    query: &str,
    out: &mut OwnVec<Candidate<Alloc<'a>>, Alloc<'a>>,
    frame: &Frame,
    alloc: Alloc<'a>,
) {
    let root = fs.root();
    let Some(root_toml) = read_manifest_text(cx, &root, "Cargo.toml", frame, alloc) else {
        return;
    };

    let (root_name, root_desc) = extract_package_meta(root_toml.as_str());
    if let Some(name) = root_name
        && name.starts_with(query)
        && let Ok(cand) = Candidate::with_group_in(name, root_desc.unwrap_or(""), "packages", alloc)
    {
        push_unique_candidate(out, cand);
    }

    let member_dirs = collect_member_dirs(cx, &root, root_toml.as_str(), alloc);
    for dir_name in member_dirs.as_slice() {
        let mut manifest_path = OwnString::from_str_in(dir_name.as_str(), alloc);
        manifest_path.push_str("/Cargo.toml");
        let Some(toml) = read_manifest_text(cx, &root, manifest_path.as_str(), frame, alloc) else {
            continue;
        };
        let (pkg_name, pkg_desc) = extract_package_meta(toml.as_str());
        if let Some(name) = pkg_name
            && name.starts_with(query)
            && let Ok(cand) =
                Candidate::with_group_in(name, pkg_desc.unwrap_or(""), "packages", alloc)
        {
            push_unique_candidate(out, cand);
        }
    }
}

fn find_selected_package<'w>(words: &[&'w str]) -> Option<&'w str> {
    let mut i = 0usize;
    while let Some(&tok) = words.get(i) {
        if tok == "--" {
            break;
        }
        if tok == "-p" || tok == "--package" {
            return words.get(i + 1).copied();
        }
        if let Some(val) = tok.strip_prefix("--package=") {
            return Some(val);
        }
        if let Some(val) = tok.strip_prefix("-p")
            && !val.is_empty()
        {
            return Some(val);
        }
        i += 1;
    }
    None
}

fn scan_bins_in_dir<'a>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    prefix_dir: Option<&str>,
    toml: &str,
    query: &str,
    out: &mut OwnVec<Candidate<Alloc<'a>>, Alloc<'a>>,
    alloc: Alloc<'a>,
) {
    for bin_name in extract_bin_names(toml, alloc) {
        if bin_name.starts_with(query)
            && let Ok(cand) = Candidate::with_group_in(bin_name, "binary target", "bins", alloc)
        {
            push_unique_candidate(out, cand);
        }
    }

    // Default binary target when `src/main.rs` exists.
    let main_rel = match prefix_dir {
        Some(dir) => {
            let mut s = OwnString::from_str_in(dir, alloc);
            s.push_str("/src/main.rs");
            s
        }
        None => OwnString::from_str_in("src/main.rs", alloc),
    };
    if let Ok(main_path) = Path::new(main_rel.as_str())
        && matches!(root.stat(cx, &main_path), Ok(Some(meta)) if !meta.dir)
        && let (Some(pkg_name), _) = extract_package_meta(toml)
        && pkg_name.starts_with(query)
        && let Ok(cand) = Candidate::with_group_in(pkg_name, "default binary (src/main.rs)", "bins", alloc)
    {
        push_unique_candidate(out, cand);
    }

    // Auto-discovered `src/bin/*.rs` and `src/bin/*/main.rs`.
    let bin_dir_rel = match prefix_dir {
        Some(dir) => {
            let mut s = OwnString::from_str_in(dir, alloc);
            s.push_str("/src/bin");
            s
        }
        None => OwnString::from_str_in("src/bin", alloc),
    };
    if let Ok(bin_dir_path) = Path::new(bin_dir_rel.as_str())
        && let Ok(Some(entries)) = root.entries(cx, &bin_dir_path)
    {
        for i in 0..entries.len() {
            let entry_name = entries.name(i);
            match entries.kind(i) {
                EntryKind::File => {
                    if let Some((stem, _)) = edition::strip_source_ext(entry_name)
                        && stem.starts_with(query)
                        && let Ok(cand) = Candidate::with_group_in(stem, "src/bin target", "bins", alloc)
                    {
                        push_unique_candidate(out, cand);
                    }
                }
                EntryKind::Dir => {
                    let has_main = ["main.bl", "main.rs"].into_iter().any(|main_file| {
                        let mut sub_main = OwnString::from_str_in(bin_dir_rel.as_str(), alloc);
                        sub_main.push('/');
                        sub_main.push_str(entry_name);
                        sub_main.push('/');
                        sub_main.push_str(main_file);
                        Path::new(sub_main.as_str())
                            .ok()
                            .is_some_and(|p| matches!(root.stat(cx, &p), Ok(Some(meta)) if !meta.dir))
                    });
                    if has_main
                        && entry_name.starts_with(query)
                        && let Ok(cand) =
                            Candidate::with_group_in(entry_name, "src/bin target", "bins", alloc)
                    {
                        push_unique_candidate(out, cand);
                    }
                }
                _ => {}
            }
        }
    }
}

fn resolve_workspace_bins<'a>(
    cx: &Cx,
    fs: &Fs,
    words: &[&str],
    query: &str,
    out: &mut OwnVec<Candidate<Alloc<'a>>, Alloc<'a>>,
    frame: &Frame,
    alloc: Alloc<'a>,
) {
    let root = fs.root();
    let Some(root_toml) = read_manifest_text(cx, &root, "Cargo.toml", frame, alloc) else {
        return;
    };

    let selected_pkg = find_selected_package(words);
    let (root_pkg, _) = extract_package_meta(root_toml.as_str());
    if selected_pkg.is_none() || selected_pkg == root_pkg {
        scan_bins_in_dir(cx, &root, None, root_toml.as_str(), query, out, alloc);
    }

    let member_dirs = collect_member_dirs(cx, &root, root_toml.as_str(), alloc);
    for dir_name in member_dirs.as_slice() {
        let mut manifest_path = OwnString::from_str_in(dir_name.as_str(), alloc);
        manifest_path.push_str("/Cargo.toml");
        let Some(toml) = read_manifest_text(cx, &root, manifest_path.as_str(), frame, alloc) else {
            continue;
        };
        if let Some(wanted) = selected_pkg {
            let (pkg_name, _) = extract_package_meta(toml.as_str());
            if pkg_name != Some(wanted) {
                continue;
            }
        }
        scan_bins_in_dir(cx, &root, Some(dir_name.as_str()), toml.as_str(), query, out, alloc);
    }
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
    out: &mut OwnVec<Candidate<Alloc<'a>>, Alloc<'a>>,
    alloc: Alloc<'a>,
) {
    for &(name, desc) in GRANT_SHORTHANDS {
        if name.starts_with(query)
            && let Ok(cand) = Candidate::with_group_in(name, desc, "grants", alloc)
        {
            push_unique_candidate(out, cand);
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
    out: &mut OwnVec<Candidate<Alloc<'a>>, Alloc<'a>>,
    alloc: Alloc<'a>,
) {
    for &(code, desc) in EXPLAIN_CODES {
        if starts_with_ignore_ascii_case(code, query)
            && let Ok(cand) = Candidate::with_group_in(code, desc, "codes", alloc)
        {
            push_unique_candidate(out, cand);
        }
    }
}

fn resolve_blaze_commands<'a>(
    query: &str,
    out: &mut OwnVec<Candidate<Alloc<'a>>, Alloc<'a>>,
    alloc: Alloc<'a>,
) {
    for sub in BLAZE_APP.subcommands {
        if sub.hidden {
            continue;
        }
        if sub.name.starts_with(query)
            && let Ok(cand) = Candidate::with_group_in(sub.name, sub.about, "commands", alloc)
        {
            push_unique_candidate(out, cand);
        }
    }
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

    use super::{complete, completions, man};

    fn sim_with(args: &[&str], envs: &[(&str, &str)]) -> Io {
        let mut world = SimWorld::new(42, Limits::USUAL);
        world.args = args.iter().map(|&s| s.into()).collect();
        for &(k, v) in envs {
            world.env.push((k.into(), v.into()));
        }
        Io::simulated(world)
    }

    fn stdout_of(io: &Io) -> std::string::String {
        let out = io.script(|host| host.out.clone()).expect("sim host");
        std::string::String::from_utf8(out).expect("utf8")
    }

    #[test]
    fn completions_renders_and_installs_all_four_shells() {
        let heap = blaze_own::testing::heap();

        // Direct stdout rendering for fish.
        let io = sim_with(&["blaze", "completions", "fish"], &[]);
        let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
        let status = match completions(
            &cx,
            &io.need_args().expect("args"),
            &io.need_fs().expect("fs"),
            io.env().as_ref(),
            &io.need_out().expect("out"),
            heap,
        ) {
            Ok(s) => s,
            Err(e) => panic!("fish completions: {e}"),
        };
        assert_eq!(status.0, 0);
        let fish_out = stdout_of(&io);
        assert!(fish_out.contains("complete -c blaze"));
        assert!(fish_out.contains("__complete"));

        // `--install` writes all 4 autoloaded shell completion files under HOME.
        let io = sim_with(&["blaze", "completions", "--install"], &[("HOME", "/h")]);
        let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
        let fs = io.need_fs().expect("fs");
        let status = match completions(
            &cx,
            &io.need_args().expect("args"),
            &fs,
            io.env().as_ref(),
            &io.need_out().expect("out"),
            heap,
        ) {
            Ok(s) => s,
            Err(e) => panic!("install completions: {e}"),
        };
        assert_eq!(status.0, 0);

        for rel in [
            "h/.config/fish/completions/blaze.fish",
            "h/.config/nushell/autoload/blaze.nu",
            "h/.local/share/bash-completion/completions/blaze",
            "h/.local/share/zsh/site-functions/_blaze",
        ] {
            let mut bytes = Bytes::new_in(cx.frame(), "check installed completion");
            fs.root()
                .read_all(&cx, &Path::new(rel).expect("path"), &mut bytes)
                .unwrap_or_else(|e| panic!("missing {rel}: {e}"));
            assert!(!bytes.as_slice().is_empty(), "{rel} should be non-empty");
        }
    }

    #[test]
    fn man_renders_single_page_and_installs_all_pages() {
        let heap = blaze_own::testing::heap();

        // Single subcommand man page on stdout.
        let io = sim_with(&["blaze", "man", "build"], &[]);
        let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
        let status = match man(
            &cx,
            &io.need_args().expect("args"),
            &io.need_fs().expect("fs"),
            io.env().as_ref(),
            &io.need_out().expect("out"),
            heap,
        ) {
            Ok(s) => s,
            Err(e) => panic!("man build: {e}"),
        };
        assert_eq!(status.0, 0);
        let page = stdout_of(&io);
        assert!(page.contains(".TH BLAZE-BUILD 1 "));
        assert!(page.contains("\\-\\-jit"));

        // `--install` writes blaze.1 and subcommand pages into $HOME/.local/share/man/man1.
        let io = sim_with(&["blaze", "man", "--install"], &[("HOME", "/h")]);
        let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
        let fs = io.need_fs().expect("fs");
        let status = match man(
            &cx,
            &io.need_args().expect("args"),
            &fs,
            io.env().as_ref(),
            &io.need_out().expect("out"),
            heap,
        ) {
            Ok(s) => s,
            Err(e) => panic!("man --install: {e}"),
        };
        assert_eq!(status.0, 0);

        for rel in [
            "h/.local/share/man/man1/blaze.1",
            "h/.local/share/man/man1/blaze-build.1",
            "h/.local/share/man/man1/blaze-completions.1",
            "h/.local/share/man/man1/blaze-man.1",
        ] {
            let mut bytes = Bytes::new_in(cx.frame(), "check installed man page");
            fs.root()
                .read_all(&cx, &Path::new(rel).expect("path"), &mut bytes)
                .unwrap_or_else(|e| panic!("missing {rel}: {e}"));
            assert!(
                core::str::from_utf8(bytes.as_slice()).expect("utf8").contains(".TH "),
                "{rel} should contain roff .TH header"
            );
        }
    }

    #[test]
    fn dynamic_complete_resolves_workspace_grants_explain_and_cached_github() {
        let heap = blaze_own::testing::heap();

        // 1. Workspace packages and bins via Nushell `--line` protocol.
        let io = sim_with(
            &["blaze", "__complete", "--shell", "nushell", "--line", "blaze build -p ap"],
            &[("HOME", "/h")],
        );
        let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
        let fs = io.need_fs().expect("fs");
        fs.root()
            .publish(
                &cx,
                &Path::new("Cargo.toml").expect("p"),
                Content::bytes(b"[workspace]\nmembers = [\"crates/*\"]\n"),
                Durable::No,
            )
            .expect("write root Cargo.toml");
        fs.root()
            .publish(
                &cx,
                &Path::new("crates/app/Cargo.toml").expect("p"),
                Content::bytes(b"[package]\nname = \"app-cli\"\ndescription = \"Main app\"\n\n[[bin]]\nname = \"run-app\"\n"),
                Durable::No,
            )
            .expect("write member Cargo.toml");

        let status = match complete(
            &cx,
            &io.need_args().expect("args"),
            &fs,
            io.env().as_ref(),
            &io.need_clock().expect("clock"),
            &io.need_out().expect("out"),
            heap,
        ) {
            Ok(s) => s,
            Err(e) => panic!("__complete -p: {e}"),
        };
        assert_eq!(status.0, 0);
        assert!(stdout_of(&io).contains("app-cli\tMain app\n"));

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
        let cx_gh = io_gh.cx(BUDGET, TASK_FRAME).expect("cx");
        let fs_gh = io_gh.need_fs().expect("fs");
        let clock_gh = io_gh.need_clock().expect("clock");
        let erased = Erased::new(cx_gh.frame());
        let fname = cache_filename_in("github-repo", "rip", erased.handle()).expect("fname");
        let mut cands = OwnVec::new_in(erased.handle());
        cands.push(
            Candidate::with_group_in(
                "github:BurntSushi/ripgrep",
                "★ 52k · Rust",
                "github",
                erased.handle(),
            )
            .expect("cand"),
        );
        let entry = CompletionCacheEntry {
            key: OwnString::from_str_in("github-repo:rip", erased.handle()),
            fetched_at_secs: clock_gh.wall().secs(),
            ttl_secs: 600,
            candidates: cands,
        };
        let encoded = encode_cache_entry_in(&entry, erased.handle()).expect("encode");
        let cache_rel = format!("h/{}/{}", blaze_paths::home::COMPLETIONS, fname.as_str());
        fs_gh
            .root()
            .publish(
                &cx_gh,
                &Path::new(&cache_rel).expect("cache path"),
                Content::bytes(encoded.as_bytes()),
                Durable::No,
            )
            .expect("seed cache");

        let status = match complete(
            &cx_gh,
            &io_gh.need_args().expect("args"),
            &fs_gh,
            io_gh.env().as_ref(),
            &clock_gh,
            &io_gh.need_out().expect("out"),
            heap,
        ) {
            Ok(s) => s,
            Err(e) => panic!("__complete github:: {e}"),
        };
        assert_eq!(status.0, 0);
        assert!(stdout_of(&io_gh).contains("github:BurntSushi/ripgrep\t★ 52k · Rust\n"));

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
        let cx_g = io_grant.cx(BUDGET, TASK_FRAME).expect("cx");
        let status = match complete(
            &cx_g,
            &io_grant.need_args().expect("args"),
            &io_grant.need_fs().expect("fs"),
            io_grant.env().as_ref(),
            &io_grant.need_clock().expect("clock"),
            &io_grant.need_out().expect("out"),
            heap,
        ) {
            Ok(s) => s,
            Err(e) => panic!("__complete --grant: {e}"),
        };
        assert_eq!(status.0, 0);
        let grant_out = stdout_of(&io_grant);
        assert!(grant_out.contains("fs=ro:.\n"));
        assert!(grant_out.contains("fs=rw:.\n"));
        assert!(!grant_out.contains('\t'));
    }

    #[test]
    fn completions_all_four_shells_wire_dynamic_complete() {
        let heap = blaze_own::testing::heap();

        for shell_name in ["zsh", "bash", "fish", "nushell"] {
            let io = sim_with(&["blaze", "completions", shell_name], &[]);
            let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
            let status = completions(
                &cx,
                &io.need_args().expect("args"),
                &io.need_fs().expect("fs"),
                io.env().as_ref(),
                &io.need_out().expect("out"),
                heap,
            )
            .unwrap_or_else(|e| panic!("completions {shell_name} failed: {e}"));
            assert_eq!(status.0, 0);
            let script = stdout_of(&io);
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
        }
    }

    #[test]
    fn dynamic_complete_run_target_expands_pkg_index_and_prefers_local_first() {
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
            let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
            let status = complete(
                &cx,
                &io.need_args().expect("args"),
                &io.need_fs().expect("fs"),
                io.env().as_ref(),
                &io.need_clock().expect("clock"),
                &io.need_out().expect("out"),
                heap,
            )
            .unwrap_or_else(|e| panic!("__complete {cmd} {token}: {e}"));
            assert_eq!(status.0, 0);
            let out_str = stdout_of(&io);
            assert!(
                out_str.contains(expected),
                "expected `{expected}` for `blaze {cmd} {token}`, got:\n{out_str}"
            );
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
        let cx_l = io_local.cx(BUDGET, TASK_FRAME).expect("cx");
        let fs_l = io_local.need_fs().expect("fs");
        fs_l.root()
            .publish(
                &cx_l,
                &Path::new("rg-demo.rs").expect("p"),
                Content::bytes(b"fn main() {}\n"),
                Durable::No,
            )
            .expect("write local .rs");
        fs_l.root()
            .publish(
                &cx_l,
                &Path::new("rg-local/Cargo.toml").expect("p"),
                Content::bytes(b"[package]\nname = \"rg-local\"\n"),
                Durable::No,
            )
            .expect("write local dir");

        let status = match complete(
            &cx_l,
            &io_local.need_args().expect("args"),
            &fs_l,
            io_local.env().as_ref(),
            &io_local.need_clock().expect("clock"),
            &io_local.need_out().expect("out"),
            heap,
        ) {
            Ok(s) => s,
            Err(e) => panic!("__complete local + pkg_index: {e}"),
        };
        assert_eq!(status.0, 0);
        let local_out = stdout_of(&io_local);
        let rs_pos = local_out.find("rg-demo.rs\tRust source file\n").expect("local .rs");
        let dir_pos = local_out.find("rg-local/\tdirectory\n").expect("local dir");
        let pkg_pos = local_out
            .find("github:BurntSushi/ripgrep\t52k★ fast regex search (rg)\n")
            .expect("pkg_index ripgrep");
        assert!(rs_pos < pkg_pos && dir_pos < pkg_pos, "local targets must precede remote targets:\n{local_out}");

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
        let cx_ov = io_ov.cx(BUDGET, TASK_FRAME).expect("cx");
        let fs_ov = io_ov.need_fs().expect("fs");
        let bzix = blaze_fetch::pkg_index::encode_pkg_index_in(
            &[blaze_fetch::pkg_index::PkgEntry::new(
                "livepkg",
                "github:ix-dev/livepkg",
                12_000,
                "from cdn pkg-index.bzix",
            )],
            heap.alloc(),
        )
        .expect("encode BZIX01");
        let idx_rel = format!("h/{}/{}", blaze_paths::home::ROOT, crate::pkg_picker::PKG_INDEX_NAME);
        fs_ov
            .root()
            .publish(
                &cx_ov,
                &Path::new(&idx_rel).expect("p"),
                Content::bytes(bzix.as_slice()),
                Durable::No,
            )
            .expect("write pkg-index.bzix");

        let status = match complete(
            &cx_ov,
            &io_ov.need_args().expect("args"),
            &fs_ov,
            io_ov.env().as_ref(),
            &io_ov.need_clock().expect("clock"),
            &io_ov.need_out().expect("out"),
            heap,
        ) {
            Ok(s) => s,
            Err(e) => panic!("__complete overlay: {e}"),
        };
        assert_eq!(status.0, 0);
        assert!(
            stdout_of(&io_ov).contains("github:ix-dev/livepkg\t12k★ from cdn pkg-index.bzix\n"),
            "overlay entry missing:\n{}",
            stdout_of(&io_ov)
        );
    }
}


/// The `[[example]]` names a manifest writes.
fn extract_example_names<'t, 'a>(toml: &'t str, alloc: Alloc<'a>) -> OwnVec<&'t str, Alloc<'a>> {
    let mut names = OwnVec::new_in(alloc);
    let mut in_example = false;
    for raw_line in toml.lines() {
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        if line.starts_with('[') {
            in_example = line.starts_with("[[example]]");
            continue;
        }
        if !in_example {
            continue;
        }
        if let Some((key, val)) = line.split_once('=')
            && key.trim() == "name"
            && let Some(name) = parse_toml_quoted_value(val)
        {
            names.push(name);
        }
    }
    names
}

/// A package's example targets: the `[[example]]` names, `examples/<name>.rs` and
/// `examples/<name>/main.rs`.
fn scan_examples_in_dir<'a>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    prefix_dir: Option<&str>,
    toml: &str,
    query: &str,
    out: &mut OwnVec<Candidate<Alloc<'a>>, Alloc<'a>>,
    alloc: Alloc<'a>,
) {
    for name in extract_example_names(toml, alloc) {
        if name.starts_with(query)
            && let Ok(cand) = Candidate::with_group_in(name, "example target", "examples", alloc)
        {
            push_unique_candidate(out, cand);
        }
    }

    let examples_rel = match prefix_dir {
        Some(dir) => {
            let mut s = OwnString::from_str_in(dir, alloc);
            s.push_str("/examples");
            s
        }
        None => OwnString::from_str_in("examples", alloc),
    };
    if let Ok(examples_path) = Path::new(examples_rel.as_str())
        && let Ok(Some(entries)) = root.entries(cx, &examples_path)
    {
        for i in 0..entries.len() {
            let entry_name = entries.name(i);
            match entries.kind(i) {
                EntryKind::File => {
                    if let Some(stem) = entry_name.strip_suffix(".rs")
                        && stem.starts_with(query)
                        && let Ok(cand) = Candidate::with_group_in(stem, "examples/ target", "examples", alloc)
                    {
                        push_unique_candidate(out, cand);
                    }
                }
                EntryKind::Dir => {
                    let mut sub_main = OwnString::from_str_in(examples_rel.as_str(), alloc);
                    sub_main.push('/');
                    sub_main.push_str(entry_name);
                    sub_main.push_str("/main.rs");
                    if let Ok(sub_main_path) = Path::new(sub_main.as_str())
                        && matches!(root.stat(cx, &sub_main_path), Ok(Some(meta)) if !meta.dir)
                        && entry_name.starts_with(query)
                        && let Ok(cand) = Candidate::with_group_in(entry_name, "examples/ target", "examples", alloc)
                    {
                        push_unique_candidate(out, cand);
                    }
                }
                _ => {}
            }
        }
    }
}

fn resolve_workspace_examples<'a>(
    cx: &Cx,
    fs: &Fs,
    words: &[&str],
    query: &str,
    out: &mut OwnVec<Candidate<Alloc<'a>>, Alloc<'a>>,
    frame: &Frame,
    alloc: Alloc<'a>,
) {
    let root = fs.root();
    let Some(root_toml) = read_manifest_text(cx, &root, "Cargo.toml", frame, alloc) else {
        return;
    };
    let selected_pkg = find_selected_package(words);
    let (root_pkg, _) = extract_package_meta(root_toml.as_str());
    if selected_pkg.is_none() || selected_pkg == root_pkg {
        scan_examples_in_dir(cx, &root, None, root_toml.as_str(), query, out, alloc);
    }
    let member_dirs = collect_member_dirs(cx, &root, root_toml.as_str(), alloc);
    for dir_name in member_dirs.as_slice() {
        let mut manifest_path = OwnString::from_str_in(dir_name.as_str(), alloc);
        manifest_path.push_str("/Cargo.toml");
        let Some(toml) = read_manifest_text(cx, &root, manifest_path.as_str(), frame, alloc) else {
            continue;
        };
        if let Some(wanted) = selected_pkg {
            let (pkg_name, _) = extract_package_meta(toml.as_str());
            if pkg_name != Some(wanted) {
                continue;
            }
        }
        scan_examples_in_dir(cx, &root, Some(dir_name.as_str()), toml.as_str(), query, out, alloc);
    }
}
