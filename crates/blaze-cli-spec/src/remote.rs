//! Pure `#![no_std]`, zero-unsafe, sans-IO remote package & repository autocomplete engine.
//!
//! Detects remote completion contexts from shell input (`git clone`, `gh repo`, `cargo add/install`,
//! `npm/bun/pnpm/yarn`, `brew`), builds percent-encoded API endpoints, and parses JSON responses
//! with a zero-dependency streaming recursive-descent scanner over explicit `blaze_own::Alloc<'a>`.

use core::fmt::{self, Write as _};

use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, DropWith, FixedString, LinearGuard, replace_linear, take_option};

const MAX_JSON_DEPTH: usize = 64;

/// Remote registry or hosting provider powering live autocomplete.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RemoteProvider {
    /// GitHub repository search (`git clone` inserts full `.git` URL; `gh repo` inserts `owner/repo`).
    GitHubRepo { insert_git_url: bool },
    /// crates.io package search (`cargo add`, `cargo install`).
    CratesIo,
    /// npm registry search (`npm`, `bun`, `pnpm`, `yarn`).
    NpmRegistry,
    /// Homebrew formula lookup (`brew install`, `brew info`).
    Homebrew,
}

impl RemoteProvider {
    /// Placeholder hint shown when the user's query is empty or too short to fire a request.
    pub const fn hint(self) -> &'static str {
        match self {
            Self::GitHubRepo { .. } => {
                "Search GitHub repos (e.g. ripgrep, BurntSushi/ripgrep)..."
            }
            Self::CratesIo => "Search crates.io packages (e.g. serde, tokio)...",
            Self::NpmRegistry => "Search npm packages (e.g. zod, typescript)...",
            Self::Homebrew => "Search Homebrew formulae (e.g. ripgrep, jq)...",
        }
    }
}

/// Active remote completion context parsed from the command line before the cursor.
pub struct RemoteContext<'a> {
    pub provider: RemoteProvider,
    pub query: String,
    /// Byte offset in `line_before_cursor` where the active query token begins.
    pub replace_start: usize,
    /// Helpful placeholder shown when `query` is empty or too short.
    pub hint: &'static str,
    alloc: Alloc<'a>,
}

impl fmt::Debug for RemoteContext<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RemoteContext")
            .field("provider", &self.provider)
            .field("query", &self.query.as_str())
            .field("replace_start", &self.replace_start)
            .field("hint", &self.hint)
            .finish()
    }
}

impl PartialEq for RemoteContext<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.provider == other.provider
            && self.query == other.query
            && self.replace_start == other.replace_start
            && self.hint == other.hint
    }
}

impl Eq for RemoteContext<'_> {}

impl Drop for RemoteContext<'_> {
    fn drop(&mut self) {
        replace_linear(&mut self.query, String::new()).drop_with(self.alloc);
    }
}

impl<'a> RemoteContext<'a> {
    pub fn clone_in<'b>(&self, alloc: Alloc<'b>) -> RemoteContext<'b> {
        with alloc = alloc {
            RemoteContext {
                provider: self.provider,
                query: String::from_str(&self.query),
                replace_start: self.replace_start,
                hint: self.hint,
                alloc,
            }
        }
    }
}

/// Concrete remote API endpoint and cache key derived from `(provider, query)`.
pub struct RemoteEndpoint<'a> {
    pub url: String,
    /// Relative GitHub API path for `gh api <path>` when authenticated via `gh` CLI.
    pub gh_api_path: Option<String>,
    pub cache_key: String,
    alloc: Alloc<'a>,
}

impl fmt::Debug for RemoteEndpoint<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RemoteEndpoint")
            .field("url", &self.url.as_str())
            .field("gh_api_path", &self.gh_api_path.as_deref())
            .field("cache_key", &self.cache_key.as_str())
            .finish()
    }
}

impl PartialEq for RemoteEndpoint<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.url == other.url
            && self.gh_api_path == other.gh_api_path
            && self.cache_key == other.cache_key
    }
}

impl Eq for RemoteEndpoint<'_> {}

impl Drop for RemoteEndpoint<'_> {
    fn drop(&mut self) {
        replace_linear(&mut self.url, String::new()).drop_with(self.alloc);
        take_option(&mut self.gh_api_path).drop_with(self.alloc);
        replace_linear(&mut self.cache_key, String::new()).drop_with(self.alloc);
    }
}

impl<'a> RemoteEndpoint<'a> {
    pub fn clone_in<'b>(&self, alloc: Alloc<'b>) -> RemoteEndpoint<'b> {
        with alloc = alloc {
            RemoteEndpoint {
                url: String::from_str(&self.url),
                gh_api_path: self.gh_api_path.as_deref().map(|s| String::from_str(s)),
                cache_key: String::from_str(&self.cache_key),
                alloc,
            }
        }
    }
}

/// One remote autocomplete candidate parsed from a provider response.
pub struct RemoteCandidate<'a> {
    pub label: String,
    pub insert: String,
    pub detail: String,
    pub doc: String,
    pub owner_login: Option<String>,
    pub avatar_url: Option<String>,
    pub popularity: u64,
    alloc: Alloc<'a>,
}

impl fmt::Debug for RemoteCandidate<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RemoteCandidate")
            .field("label", &self.label.as_str())
            .field("insert", &self.insert.as_str())
            .field("detail", &self.detail.as_str())
            .field("doc", &self.doc.as_str())
            .field("owner_login", &self.owner_login.as_deref())
            .field("avatar_url", &self.avatar_url.as_deref())
            .field("popularity", &self.popularity)
            .finish()
    }
}

impl PartialEq for RemoteCandidate<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.label == other.label
            && self.insert == other.insert
            && self.detail == other.detail
            && self.doc == other.doc
            && self.owner_login == other.owner_login
            && self.avatar_url == other.avatar_url
            && self.popularity == other.popularity
    }
}

impl Eq for RemoteCandidate<'_> {}

impl Drop for RemoteCandidate<'_> {
    fn drop(&mut self) {
        replace_linear(&mut self.label, String::new()).drop_with(self.alloc);
        replace_linear(&mut self.insert, String::new()).drop_with(self.alloc);
        replace_linear(&mut self.detail, String::new()).drop_with(self.alloc);
        replace_linear(&mut self.doc, String::new()).drop_with(self.alloc);
        take_option(&mut self.owner_login).drop_with(self.alloc);
        take_option(&mut self.avatar_url).drop_with(self.alloc);
    }
}

impl<'a> RemoteCandidate<'a> {
    fn empty(alloc: Alloc<'a>) -> Self {
        Self {
            label: String::new(),
            insert: String::new(),
            detail: String::new(),
            doc: String::new(),
            owner_login: None,
            avatar_url: None,
            popularity: 0,
            alloc,
        }
    }

    pub fn clone_in<'b>(&self, alloc: Alloc<'b>) -> RemoteCandidate<'b> {
        with alloc = alloc {
            RemoteCandidate {
                label: String::from_str(&self.label),
                insert: String::from_str(&self.insert),
                detail: String::from_str(&self.detail),
                doc: String::from_str(&self.doc),
                owner_login: self.owner_login.as_deref().map(|s| String::from_str(s)),
                avatar_url: self.avatar_url.as_deref().map(|s| String::from_str(s)),
                popularity: self.popularity,
                alloc,
            }
        }
    }
}

#[derive(Clone, Copy)]
struct Token<'s> {
    raw: &'s str,
    start: usize,
}

/// Inspect `line_before_cursor` and return a [`RemoteContext`] if the cursor is positioned on a
/// remote package or repository argument.
pub fn detect_remote_context<'a>(
    line_before_cursor: &str,
    alloc: Alloc<'a>,
) -> Option<RemoteContext<'a>> {
    let (seg_start, seg) = current_command_segment(line_before_cursor);
    let (tokens, trailing_ws) = with alloc = alloc { tokenize_segment(seg_start, seg) };
    let mut tokens = LinearGuard::new(tokens, |tokens| tokens.drop_with(alloc));

    let (active_text, replace_start) = if trailing_ws {
        ("", line_before_cursor.len())
    } else {
        let last = tokens.pop()?;
        (last.raw, last.start)
    };

    if active_text.starts_with('-') || is_local_path_or_url(active_text) {
        return None;
    }

    let completed = tokens.as_slice();
    let cmd_idx = skip_env_and_wrappers(completed);
    let cmd_tok = completed.get(cmd_idx)?;
    let cmd_name = cmd_tok.raw.rsplit('/').next().unwrap_or(cmd_tok.raw);
    let rest = &completed[cmd_idx + 1..];

    let (provider, query_text, final_replace_start) = match cmd_name {
        "git" => (detect_git(rest)?, active_text, replace_start),
        "gh" => (detect_gh(rest)?, active_text, replace_start),
        "cargo" => (detect_cargo(rest)?, active_text, replace_start),
        "npm" | "bun" | "pnpm" => (detect_js_pkg(rest, active_text, false)?, active_text, replace_start),
        "yarn" => (detect_js_pkg(rest, active_text, true)?, active_text, replace_start),
        "brew" => (detect_brew(rest)?, active_text, replace_start),
        "blaze" => {
            let (provider, query, offset) = detect_blaze(rest, active_text)?;
            (provider, query, replace_start + offset)
        }
        _ => return None,
    };

    Some(RemoteContext {
        provider,
        query: with alloc = alloc { String::from_str(query_text) },
        alloc,
        replace_start: final_replace_start,
        hint: provider.hint(),
    })
}

fn current_command_segment(line: &str) -> (usize, &str) {
    let bytes = line.as_bytes();
    let mut seg_start = 0usize;
    let mut in_single = false;
    let mut in_double = false;
    let mut escaped = false;
    let mut i = 0usize;

    while i < bytes.len() {
        let b = bytes[i];
        if escaped {
            escaped = false;
            i += 1;
            continue;
        }
        if in_single {
            if b == b'\'' {
                in_single = false;
            }
            i += 1;
            continue;
        }
        if in_double {
            if b == b'\\' {
                escaped = true;
            } else if b == b'"' {
                in_double = false;
            }
            i += 1;
            continue;
        }
        match b {
            b'\\' => {
                escaped = true;
                i += 1;
            }
            b'\'' => {
                in_single = true;
                i += 1;
            }
            b'"' => {
                in_double = true;
                i += 1;
            }
            b';' => {
                seg_start = i + 1;
                i += 1;
            }
            b'|' => {
                if i + 1 < bytes.len() && bytes[i + 1] == b'|' {
                    seg_start = i + 2;
                    i += 2;
                } else {
                    seg_start = i + 1;
                    i += 1;
                }
            }
            b'&' if i + 1 < bytes.len() && bytes[i + 1] == b'&' => {
                seg_start = i + 2;
                i += 2;
            }
            _ => {
                i += 1;
            }
        }
    }

    (seg_start, &line[seg_start..])
}

fn tokenize_segment<'s>(
    seg_start: usize,
    seg: &'s str,
) -> (Vec<Token<'s>>, bool) using alloc: Alloc<'_> {
    let bytes = seg.as_bytes();
    let mut tokens = Vec::new();
    let mut i = 0usize;
    let mut ended_with_ws = true;

    while i < bytes.len() {
        while i < bytes.len() && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if i >= bytes.len() {
            ended_with_ws = true;
            break;
        }
        ended_with_ws = false;
        let tok_start = i;
        let mut in_single = false;
        let mut in_double = false;
        let mut escaped = false;

        while i < bytes.len() {
            let b = bytes[i];
            if escaped {
                escaped = false;
                i += 1;
                continue;
            }
            if in_single {
                if b == b'\'' {
                    in_single = false;
                }
                i += 1;
                continue;
            }
            if in_double {
                if b == b'\\' {
                    escaped = true;
                } else if b == b'"' {
                    in_double = false;
                }
                i += 1;
                continue;
            }
            match b {
                b'\\' => {
                    escaped = true;
                    i += 1;
                }
                b'\'' => {
                    in_single = true;
                    i += 1;
                }
                b'"' => {
                    in_double = true;
                    i += 1;
                }
                b if b.is_ascii_whitespace() => {
                    ended_with_ws = true;
                    break;
                }
                _ => {
                    i += 1;
                }
            }
        }

        let raw = &seg[tok_start..i];
        tokens.push(Token {
            raw,
            start: seg_start + tok_start,
        });
    }

    (tokens, ended_with_ws)
}

fn is_env_assignment(tok: &str) -> bool {
    let Some(eq) = tok.find('=') else {
        return false;
    };
    if eq == 0 {
        return false;
    }
    let name = tok[..eq].as_bytes();
    let first_ok = name[0].is_ascii_alphabetic() || name[0] == b'_';
    first_ok && name[1..].iter().all(|b| b.is_ascii_alphanumeric() || *b == b'_')
}

fn skip_env_and_wrappers(tokens: &[Token<'_>]) -> usize {
    let mut idx = 0usize;
    while idx < tokens.len() {
        let raw = tokens[idx].raw;
        if is_env_assignment(raw) {
            idx += 1;
            continue;
        }
        match raw {
            "sudo" => {
                idx += 1;
                while idx < tokens.len() && tokens[idx].raw.starts_with('-') {
                    let flag = tokens[idx].raw;
                    idx += 1;
                    if matches!(flag, "-u" | "-g" | "-C" | "-h" | "-p" | "-r" | "-t" | "-T" | "-D")
                        && idx < tokens.len()
                    {
                        idx += 1;
                    }
                }
            }
            "env" => {
                idx += 1;
                while idx < tokens.len() && tokens[idx].raw.starts_with('-') {
                    let flag = tokens[idx].raw;
                    idx += 1;
                    if matches!(flag, "-u" | "-C" | "-S" | "--unset" | "--chdir")
                        && idx < tokens.len()
                    {
                        idx += 1;
                    }
                }
            }
            "time" => {
                idx += 1;
                while idx < tokens.len() && tokens[idx].raw.starts_with('-') {
                    idx += 1;
                }
            }
            _ => break,
        }
    }
    idx
}

fn is_local_path_or_url(tok: &str) -> bool {
    tok.starts_with("./")
        || tok.starts_with("../")
        || tok.starts_with('/')
        || tok.starts_with("~/")
        || tok.starts_with("file://")
        || tok.starts_with("http://")
        || tok.starts_with("https://")
        || tok.starts_with("ssh://")
        || tok.starts_with("git://")
        || tok.starts_with("git@")
}

/// Walk completed arguments after a subcommand, returning the number of positional arguments seen
/// so far, or `None` if the active token is being consumed as the value of a preceding flag.
fn count_positionals(args: &[Token<'_>], takes_value: impl Fn(&str) -> bool) -> Option<usize> {
    let mut pos = 0usize;
    let mut after_double_dash = false;
    let mut expecting_value = false;

    for tok in args {
        if expecting_value {
            expecting_value = false;
            continue;
        }
        if after_double_dash {
            pos += 1;
            continue;
        }
        if tok.raw == "--" {
            after_double_dash = true;
            continue;
        }
        if tok.raw.starts_with('-') && tok.raw.len() > 1 {
            if !tok.raw.contains('=') && takes_value(tok.raw) {
                expecting_value = true;
            }
            continue;
        }
        pos += 1;
    }

    if expecting_value {
        return None;
    }
    Some(pos)
}

fn is_git_global_value_flag(flag: &str) -> bool {
    matches!(
        flag,
        "-C" | "-c"
            | "--git-dir"
            | "--work-tree"
            | "--namespace"
            | "--super-prefix"
            | "--config-env"
    )
}

fn is_git_clone_value_flag(flag: &str) -> bool {
    matches!(
        flag,
        "-b" | "--branch"
            | "--depth"
            | "-o"
            | "--origin"
            | "-c"
            | "--config"
            | "--reference"
            | "--reference-if-able"
            | "--filter"
            | "-j"
            | "--jobs"
            | "--separate-git-dir"
            | "-u"
            | "--upload-pack"
            | "--template"
            | "--shallow-since"
            | "--shallow-exclude"
            | "--server-option"
            | "--bundle-uri"
            | "--revision"
    )
}

fn detect_git(rest: &[Token<'_>]) -> Option<RemoteProvider> {
    let mut i = 0usize;
    while i < rest.len() && rest[i].raw.starts_with('-') {
        let flag = rest[i].raw;
        i += 1;
        if !flag.contains('=') && is_git_global_value_flag(flag) {
            if i >= rest.len() {
                return None;
            }
            i += 1;
        }
    }
    let sub = rest.get(i)?.raw;
    if sub != "clone" {
        return None;
    }
    let pos = count_positionals(&rest[i + 1..], is_git_clone_value_flag)?;
    if pos != 0 {
        return None;
    }
    Some(RemoteProvider::GitHubRepo {
        insert_git_url: true,
    })
}

fn is_gh_repo_value_flag(flag: &str) -> bool {
    matches!(
        flag,
        "-u" | "--upstream-remote-name"
            | "--org"
            | "--fork-name"
            | "--remote-name"
            | "-b"
            | "--branch"
            | "-q"
            | "--jq"
            | "-t"
            | "--template"
            | "--json"
    )
}

fn detect_gh(rest: &[Token<'_>]) -> Option<RemoteProvider> {
    if rest.len() < 2 || rest[0].raw != "repo" {
        return None;
    }
    if !matches!(rest[1].raw, "clone" | "view" | "fork") {
        return None;
    }
    let pos = count_positionals(&rest[2..], is_gh_repo_value_flag)?;
    if pos != 0 {
        return None;
    }
    Some(RemoteProvider::GitHubRepo {
        insert_git_url: false,
    })
}

fn is_cargo_value_flag(flag: &str) -> bool {
    matches!(
        flag,
        "--features"
            | "-F"
            | "--git"
            | "--path"
            | "--rev"
            | "--branch"
            | "--tag"
            | "--version"
            | "--target"
            | "--bin"
            | "--example"
            | "--root"
            | "--registry"
            | "--index"
            | "--manifest-path"
            | "-p"
            | "--package"
            | "--profile"
            | "--target-dir"
            | "--rename"
            | "--config"
            | "-j"
            | "--jobs"
            | "-Z"
            | "--color"
    )
}

fn detect_cargo(rest: &[Token<'_>]) -> Option<RemoteProvider> {
    let mut i = 0usize;
    if rest.first().is_some_and(|first| first.raw.starts_with('+')) {
        i = 1;
    }
    let sub = rest.get(i)?.raw;
    if !matches!(sub, "add" | "install") {
        return None;
    }
    let _pos = count_positionals(&rest[i + 1..], is_cargo_value_flag)?;
    Some(RemoteProvider::CratesIo)
}

fn is_js_pkg_value_flag(flag: &str) -> bool {
    matches!(
        flag,
        "--registry"
            | "--prefix"
            | "--cwd"
            | "--filter"
            | "-F"
            | crate::FLAG_WORKSPACE
            | "-w"
            | "--tag"
            | "--config"
            | "--cache"
    )
}

fn detect_js_pkg(
    rest: &[Token<'_>],
    active_text: &str,
    yarn_only_add: bool,
) -> Option<RemoteProvider> {
    if active_text.starts_with("file:") || active_text.starts_with("git+") {
        return None;
    }
    let sub = rest.first()?.raw;
    let valid_sub = if yarn_only_add {
        sub == "add"
    } else {
        matches!(sub, "install" | "i" | "add")
    };
    if !valid_sub {
        return None;
    }
    let _pos = count_positionals(&rest[1..], is_js_pkg_value_flag)?;
    Some(RemoteProvider::NpmRegistry)
}

fn is_brew_value_flag(flag: &str) -> bool {
    matches!(flag, "--cc" | "--env" | "--os" | "--arch")
}

fn detect_brew(rest: &[Token<'_>]) -> Option<RemoteProvider> {
    let sub = rest.first()?.raw;
    if !matches!(sub, "install" | "info") {
        return None;
    }
    let _pos = count_positionals(&rest[1..], is_brew_value_flag)?;
    Some(RemoteProvider::Homebrew)
}

fn detect_blaze<'s>(rest: &[Token<'_>], active_text: &'s str) -> Option<(RemoteProvider, &'s str, usize)> {
    let sub = rest.first()?.raw;
    if !matches!(sub, "run" | "check" | "build" | "test") {
        return None;
    }
    let spec = crate::blaze_app::find_subcommand(sub)?.spec;
    // Keep ordinary value-taking options in sync with the parser's command spec.
    let pos = count_positionals(&rest[1..], |flag| {
        spec.opts.iter().any(|opt| {
            if opt.default_missing_value.is_some() || opt.rest_until_flag {
                return false;
            }
            if let Some(long) = flag.strip_prefix("--") {
                long == opt.long
            } else {
                flag.strip_prefix('-').is_some_and(|tail| tail.chars().eq(opt.short))
            }
        })
    })?;
    if pos != 0 {
        return None;
    }
    const PREFIX: &str = "github:";
    let query = active_text.strip_prefix(PREFIX)?;
    Some((RemoteProvider::GitHubRepo { insert_git_url: false }, query, PREFIX.len()))
}

/// Build the remote API URL, optional `gh api` path, and cache key for `(provider, query)`.
///
/// Returns `None` if `query` (after trimming) is empty or shorter than 2 bytes (except GitHub
/// `owner/` queries where `owner` is non-empty).
pub fn build_endpoint<'a>(
    provider: RemoteProvider,
    query: &str,
    alloc: Alloc<'a>,
) -> Option<RemoteEndpoint<'a>> {
    with alloc = alloc { endpoint(provider, query.trim()) }
}

fn endpoint<'a>(provider: RemoteProvider, q: &str) -> Option<RemoteEndpoint<'a>> using alloc: Alloc<'a> {
    if q.len() < 2 {
        return None;
    }
    let (prefix, suffix, namespace) = match provider {
        RemoteProvider::GitHubRepo { insert_git_url } => {
            let split = q.split_once('/').map(|(owner, rest)| (owner.trim(), rest.trim()));
            if split.is_some_and(|(owner, _)| owner.is_empty()) {
                return None;
            }
            let mut path = String::from_str("search/repositories?q=");
            if let Some((owner, rest)) = split {
                if !rest.is_empty() {
                    push_percent_encoded(&mut path, rest);
                    path.push('+');
                }
                path.push_str("user:");
                push_percent_encoded(&mut path, owner);
            } else {
                push_percent_encoded(&mut path, q);
            }
            path.push_str("&sort=stars&per_page=10");

            let mut url = String::from_str("https://api.github.com/");
            url.push_str(&path);
            let mut cache_key = String::from_str(if insert_git_url { "github-git:" } else { "github:" });
            cache_key.push_str(q);
            return Some(RemoteEndpoint { url, gh_api_path: Some(path), cache_key, alloc });
        }
        RemoteProvider::CratesIo => ("https://crates.io/api/v1/crates?q=", "&per_page=10", "crates:"),
        RemoteProvider::NpmRegistry => ("https://registry.npmjs.org/-/v1/search?text=", "&size=10", "npm:"),
        RemoteProvider::Homebrew => ("https://formulae.brew.sh/api/formula/", ".json", "brew:"),
    };
    let mut url = String::from_str(prefix);
    push_percent_encoded(&mut url, q);
    url.push_str(suffix);
    let mut cache_key = String::from_str(namespace);
    cache_key.push_str(q);
    Some(RemoteEndpoint { url, gh_api_path: None, cache_key, alloc })
}

fn push_percent_encoded(out: &mut String, s: &str) using alloc: Alloc<'_> {
    const HEX: &[u8; 16] = b"0123456789ABCDEF";
    for &b in s.as_bytes() {
        if b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.' | b'~') {
            out.push(b as char);
        } else {
            out.push('%');
            out.push(HEX[(b >> 4) as usize] as char);
            out.push(HEX[(b & 0x0F) as usize] as char);
        }
    }
}

/// Format a count compactly for detail badges (`950` -> `"950"`, `12_400` -> `"12.4k"`,
/// `340_000_000` -> `"340M"`).
pub fn format_compact_count(n: u64) -> FixedString<20> {
    // A u64 has at most 20 digits. Suffixes replace at least three digits.
    let mut out = FixedString::new();
    if n < 1_000 {
        write!(out, "{n}").expect("compact count fits 20 bytes");
        return out;
    }
    let (unit, suffix) = if n < 1_000_000 {
        (1_000u64, 'k')
    } else if n < 1_000_000_000 {
        (1_000_000u64, 'M')
    } else {
        (1_000_000_000u64, 'B')
    };
    let whole = n / unit;
    let tenth = (n % unit) / (unit / 10);
    if whole >= 100 || tenth == 0 {
        write!(out, "{whole}{suffix}").expect("compact count fits 20 bytes");
    } else {
        write!(out, "{whole}.{tenth}{suffix}").expect("compact count fits 20 bytes");
    }
    out
}

/// A response body that is not the JSON `provider` answers (an HTML error page, a cut-off body,
/// nesting past the scanner's bound): where in the `len` bytes the scanner stopped. Never read
/// as "no candidates", which looks like a query that matched nothing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RemoteParseError {
    pub provider: RemoteProvider,
    /// The byte the scanner stopped at.
    pub at: usize,
    /// The body's length.
    pub len: usize,
}

impl core::fmt::Display for RemoteParseError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "the {:?} response is not the JSON it answers: the scan stopped at byte {} of {}", self.provider, self.at, self.len)
    }
}

/// Parse a raw JSON HTTP response body for `provider` into completion candidates allocated in
/// `alloc`. A body that does not parse is [`RemoteParseError`], never the candidates read
/// before the scan stopped.
pub fn parse_response<'a>(
    provider: RemoteProvider,
    body: &[u8],
    alloc: Alloc<'a>,
) -> Result<Vec<RemoteCandidate<'a>>, RemoteParseError> {
    let mut out = Vec::new();
    let mut scanner = JsonScanner::new(body);
    let parsed = with alloc = alloc {
        let mut emit = |row| out.push(row);
        match provider {
            RemoteProvider::GitHubRepo { insert_git_url } => {
                scanner.visit_items("items", |sc| parse_github_item(sc, insert_git_url, &mut emit))
            }
            RemoteProvider::CratesIo => {
                scanner.visit_items("crates", |sc| parse_crate(sc, &mut emit))
            }
            RemoteProvider::NpmRegistry => {
                scanner.visit_items("objects", |sc| parse_npm_item(sc, &mut emit))
            }
            RemoteProvider::Homebrew => parse_formula(&mut scanner, &mut emit),
        }
    };
    if !parsed {
        out.drop_with(alloc);
        return Err(RemoteParseError { provider, at: scanner.pos, len: body.len() });
    }
    Ok(out)
}

// The CLI and shell consume the result by value. Each row owns its teardown
// capability so invalid, incomplete and already-emitted rows all clean up.
#[must_use]
fn parse_github_item<'a>(
    scanner: &mut JsonScanner<'_>,
    insert_git_url: bool,
    emit: &mut impl FnMut(RemoteCandidate<'a>),
) -> bool using alloc: Alloc<'a> {
    let mut row = RemoteCandidate::empty(alloc);
    let mut language = String::new();
    let ok = scanner.visit_object(|key, sc| match key {
        "full_name" => sc.read_text(&mut row.label),
        "clone_url" => sc.read_text(&mut row.insert),
        "description" => sc.read_text(&mut row.doc),
        "stargazers_count" => sc.read_count(&mut row.popularity),
        "language" => sc.read_text(&mut language),
        "owner" if sc.peek_non_ws() == Some(b'{') => {
            sc.visit_object(|key, sc| match key {
                "login" => sc.read_optional_text(&mut row.owner_login),
                "avatar_url" => sc.read_optional_text(&mut row.avatar_url),
                _ => sc.skip_value(),
            })
        }
        _ => sc.skip_value(),
    });
    if ok && !row.label.is_empty() {
        if !insert_git_url {
            row.insert.clear();
            row.insert.push_str(&row.label);
        } else if row.insert.is_empty() {
            row.insert.push_str("https://github.com/");
            row.insert.push_str(&row.label);
            row.insert.push_str(".git");
        }
        row.detail.push_str("★ ");
        row.detail.push_str(format_compact_count(row.popularity).as_str());
        if !language.is_empty() {
            row.detail.push_str(" · ");
            row.detail.push_str(&language);
        }
        if let Some(url) = &mut row.avatar_url {
            let suffix = if url.contains('?') { "&s=64" } else { "?s=64" };
            url.push_str(suffix);
        }
        emit(row);
    }
    language.free();
    ok
}

#[must_use]
fn parse_crate<'a>(
    scanner: &mut JsonScanner<'_>,
    emit: &mut impl FnMut(RemoteCandidate<'a>),
) -> bool using alloc: Alloc<'a> {
    let mut row = RemoteCandidate::empty(alloc);
    let mut stable = String::new();
    let mut max_ver = String::new();
    let mut newest = String::new();
    let ok = scanner.visit_object(|key, sc| match key {
        "name" => sc.read_text(&mut row.label),
        "max_stable_version" => sc.read_text(&mut stable),
        "max_version" => sc.read_text(&mut max_ver),
        "newest_version" => sc.read_text(&mut newest),
        "downloads" => sc.read_count(&mut row.popularity),
        "description" => sc.read_text(&mut row.doc),
        _ => sc.skip_value(),
    });
    if ok && !row.label.is_empty() {
        if let Some(ver) = [&stable, &max_ver, &newest].into_iter().find(|s| !s.is_empty()) {
            row.detail.push('v');
            row.detail.push_str(ver);
            row.detail.push_str(" · ");
        }
        row.detail.push_str(format_compact_count(row.popularity).as_str());
        row.insert.push_str(&row.label);
        emit(row);
    }
    stable.free();
    max_ver.free();
    newest.free();
    ok
}

#[must_use]
fn parse_npm_item<'a>(
    scanner: &mut JsonScanner<'_>,
    emit: &mut impl FnMut(RemoteCandidate<'a>),
) -> bool using alloc: Alloc<'a> {
    let mut row = RemoteCandidate::empty(alloc);
    let mut version = String::new();
    let ok = scanner.visit_object(|key, sc| match key {
        "package" if sc.peek_non_ws() == Some(b'{') => {
            sc.visit_object(|key, sc| match key {
                "name" => sc.read_text(&mut row.label),
                "version" => sc.read_text(&mut version),
                "description" => sc.read_text(&mut row.doc),
                _ => sc.skip_value(),
            })
        }
        "downloads" if sc.peek_non_ws() == Some(b'{') => {
            sc.visit_object(|key, sc| match key {
                "monthly" => sc.read_count(&mut row.popularity),
                _ => sc.skip_value(),
            })
        }
        _ => sc.skip_value(),
    });
    if ok && !row.label.is_empty() {
        if !version.is_empty() {
            row.detail.push('v');
            row.detail.push_str(&version);
        }
        row.insert.push_str(&row.label);
        emit(row);
    }
    version.free();
    ok
}

#[must_use]
fn parse_formula<'a>(
    scanner: &mut JsonScanner<'_>,
    emit: &mut impl FnMut(RemoteCandidate<'a>),
) -> bool using alloc: Alloc<'a> {
    let mut row = RemoteCandidate::empty(alloc);
    let mut stable = String::new();
    let ok = scanner.visit_object(|key, sc| match key {
        "name" => sc.read_text(&mut row.label),
        "desc" => sc.read_text(&mut row.doc),
        "versions" if sc.peek_non_ws() == Some(b'{') => {
            sc.visit_object(|key, sc| match key {
                "stable" => sc.read_text(&mut stable),
                _ => sc.skip_value(),
            })
        }
        _ => sc.skip_value(),
    });
    if ok && !row.label.is_empty() {
        if !stable.is_empty() {
            row.detail.push('v');
            row.detail.push_str(&stable);
            row.detail.push_str(" · ");
        }
        row.detail.push_str("brew");
        row.insert.push_str(&row.label);
        emit(row);
    }
    stable.free();
    ok
}

/// Minimal, zero-unsafe, `#![no_std]` streaming recursive-descent JSON scanner.
///
/// Unescaped object keys are borrowed directly from the input slice with zero allocation;
/// skipped values allocate nothing and enforce a nesting depth ceiling (`MAX_JSON_DEPTH`).
struct JsonScanner<'b> {
    input: &'b [u8],
    pos: usize,
    depth: usize,
}

impl<'b> JsonScanner<'b> {
    fn new(input: &'b [u8]) -> Self {
        let pos = if input.starts_with(&[0xEF, 0xBB, 0xBF]) {
            3
        } else {
            0
        };
        Self {
            input,
            pos,
            depth: 0,
        }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.input.len() {
            match self.input[self.pos] {
                b' ' | b'\t' | b'\n' | b'\r' => self.pos += 1,
                _ => break,
            }
        }
    }

    fn peek_non_ws(&mut self) -> Option<u8> {
        self.skip_ws();
        self.input.get(self.pos).copied()
    }

    fn expect_byte(&mut self, expected: u8) -> bool {
        self.skip_ws();
        if self.input.get(self.pos) == Some(&expected) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn consume_literal(&mut self, lit: &[u8]) -> bool {
        self.skip_ws();
        if self.input[self.pos..].starts_with(lit) {
            self.pos += lit.len();
            true
        } else {
            false
        }
    }

    fn visit_object(
        &mut self,
        mut on_entry: impl FnMut(&str, &mut Self) -> bool,
    ) -> bool using alloc: Alloc<'_> {
        if self.depth >= MAX_JSON_DEPTH || !self.expect_byte(b'{') {
            return false;
        }
        self.depth += 1;

        if self.peek_non_ws() == Some(b'}') {
            self.pos += 1;
            self.depth -= 1;
            return true;
        }

        let mut escaped = LinearGuard::new(String::new(), |key| key.drop_with(alloc));
        loop {
            let Some(key) = self.parse_key(&mut escaped) else {
                self.depth -= 1;
                return false;
            };
            if !self.expect_byte(b':') {
                self.depth -= 1;
                return false;
            }
            if !on_entry(key, self) {
                self.depth -= 1;
                return false;
            }
            match self.peek_non_ws() {
                Some(b',') => {
                    self.pos += 1;
                }
                Some(b'}') => {
                    self.pos += 1;
                    self.depth -= 1;
                    return true;
                }
                _ => {
                    self.depth -= 1;
                    return false;
                }
            }
        }
    }

    fn visit_items(
        &mut self,
        field: &str,
        mut on_item: impl FnMut(&mut Self) -> bool,
    ) -> bool using alloc: Alloc<'_> {
        self.visit_object(|key, sc| {
            if key == field && sc.peek_non_ws() == Some(b'[') {
                sc.visit_array(|sc| {
                    if sc.peek_non_ws() == Some(b'{') {
                        on_item(sc)
                    } else {
                        sc.skip_value()
                    }
                })
            } else {
                sc.skip_value()
            }
        })
    }

    fn visit_array(&mut self, mut on_elem: impl FnMut(&mut Self) -> bool) -> bool {
        if self.depth >= MAX_JSON_DEPTH || !self.expect_byte(b'[') {
            return false;
        }
        self.depth += 1;

        if self.peek_non_ws() == Some(b']') {
            self.pos += 1;
            self.depth -= 1;
            return true;
        }

        loop {
            if !on_elem(self) {
                self.depth -= 1;
                return false;
            }
            match self.peek_non_ws() {
                Some(b',') => {
                    self.pos += 1;
                }
                Some(b']') => {
                    self.pos += 1;
                    self.depth -= 1;
                    return true;
                }
                _ => {
                    self.depth -= 1;
                    return false;
                }
            }
        }
    }

    /// Read a JSON object key, borrowing directly when no escape sequences appear.
    fn parse_key<'s>(&mut self, escaped: &'s mut String) -> Option<&'s str>
    using alloc: Alloc<'_>
    where
        'b: 's,
    {
        self.skip_ws();
        if self.input.get(self.pos) != Some(&b'"') {
            return None;
        }
        let start = self.pos + 1;
        let mut i = start;
        while i < self.input.len() {
            let b = self.input[i];
            if b == b'"' {
                let s = core::str::from_utf8(&self.input[start..i]).ok()?;
                self.pos = i + 1;
                return Some(s);
            }
            if b == b'\\' {
                escaped.clear();
                self.decode_string(escaped)?;
                return Some(escaped.as_str());
            }
            if b < 0x20 {
                return None;
            }
            i += 1;
        }
        None
    }

    // Replace an earlier field on duplicate keys, including an explicit null.
    fn read_text(&mut self, text: &mut String) -> bool using alloc: Alloc<'_> {
        text.clear();
        if self.peek_non_ws() == Some(b'"') {
            self.decode_string(text).is_some()
        } else {
            self.skip_value()
        }
    }

    fn read_optional_text(&mut self, slot: &mut Option<String>) -> bool using alloc: Alloc<'_> {
        let text = crate::fill_missing(slot, String::new);
        let ok = self.read_text(text);
        if text.is_empty() {
            take_option(slot).drop_with(alloc);
        }
        ok
    }

    fn read_count(&mut self, count: &mut u64) -> bool {
        let Some(value) = self.parse_opt_u64() else {
            return false;
        };
        *count = value.unwrap_or(0);
        true
    }

    fn decode_string(&mut self, out: &mut String) -> Option<()> using alloc: Alloc<'_> {
        if !self.expect_byte(b'"') {
            return None;
        }
        let mut chunk_start = self.pos;

        while self.pos < self.input.len() {
            let b = self.input[self.pos];
            if b == b'"' {
                if self.pos > chunk_start {
                    let s = core::str::from_utf8(&self.input[chunk_start..self.pos]).ok()?;
                    out.push_str(s);
                }
                self.pos += 1;
                return Some(());
            }
            if b == b'\\' {
                if self.pos > chunk_start {
                    let s = core::str::from_utf8(&self.input[chunk_start..self.pos]).ok()?;
                    out.push_str(s);
                }
                self.pos += 1;
                let esc = *self.input.get(self.pos)?;
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'b' => out.push('\u{0008}'),
                    b'f' => out.push('\u{000C}'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        let code = self.parse_hex4()?;
                        if (0xD800..=0xDBFF).contains(&code) {
                            // High surrogate: consume paired low surrogate if present.
                            if self.input[self.pos..].starts_with(b"\\u") {
                                let saved = self.pos;
                                self.pos += 2;
                                if let Some(low) = self.parse_hex4().filter(|low| (0xDC00..=0xDFFF).contains(low))
                                {
                                    let combined = 0x10000
                                        + (((code as u32) - 0xD800) << 10)
                                        + ((low as u32) - 0xDC00);
                                    out.push(char::from_u32(combined).unwrap_or('\u{FFFD}'));
                                } else {
                                    self.pos = saved;
                                    out.push('\u{FFFD}');
                                }
                            } else {
                                out.push('\u{FFFD}');
                            }
                        } else if (0xDC00..=0xDFFF).contains(&code) {
                            out.push('\u{FFFD}');
                        } else {
                            out.push(char::from_u32(code as u32).unwrap_or('\u{FFFD}'));
                        }
                    }
                    _ => return None,
                }
                chunk_start = self.pos;
                continue;
            }
            if b < 0x20 {
                return None;
            }
            self.pos += 1;
        }
        None
    }

    fn parse_hex4(&mut self) -> Option<u16> {
        if self.pos + 4 > self.input.len() {
            return None;
        }
        let mut val = 0u16;
        for &b in &self.input[self.pos..self.pos + 4] {
            let digit = match b {
                b'0'..=b'9' => (b - b'0') as u16,
                b'a'..=b'f' => (b - b'a' + 10) as u16,
                b'A'..=b'F' => (b - b'A' + 10) as u16,
                _ => return None,
            };
            val = (val << 4) | digit;
        }
        self.pos += 4;
        Some(val)
    }

    /// Parse a non-negative integer into `u64`, `null` -> `Some(None)`, or skip other values.
    fn parse_opt_u64(&mut self) -> Option<Option<u64>> {
        match self.peek_non_ws()? {
            b'0'..=b'9' => {
                let mut val = 0u64;
                if self.input[self.pos] == b'0' {
                    self.pos += 1;
                } else {
                    while self.pos < self.input.len() && self.input[self.pos].is_ascii_digit() {
                        let d = (self.input[self.pos] - b'0') as u64;
                        val = val.saturating_mul(10).saturating_add(d);
                        self.pos += 1;
                    }
                }
                if !self.skip_number_fraction_and_exp() {
                    return None;
                }
                Some(Some(val))
            }
            b'n' => {
                if self.consume_literal(b"null") {
                    Some(None)
                } else {
                    None
                }
            }
            _ => {
                if self.skip_value() {
                    Some(None)
                } else {
                    None
                }
            }
        }
    }

    fn skip_number_fraction_and_exp(&mut self) -> bool {
        if self.pos < self.input.len() && self.input[self.pos] == b'.' {
            self.pos += 1;
            if self.pos >= self.input.len() || !self.input[self.pos].is_ascii_digit() {
                return false;
            }
            while self.pos < self.input.len() && self.input[self.pos].is_ascii_digit() {
                self.pos += 1;
            }
        }
        if self.pos < self.input.len() && matches!(self.input[self.pos], b'e' | b'E') {
            self.pos += 1;
            if self.pos < self.input.len() && matches!(self.input[self.pos], b'+' | b'-') {
                self.pos += 1;
            }
            if self.pos >= self.input.len() || !self.input[self.pos].is_ascii_digit() {
                return false;
            }
            while self.pos < self.input.len() && self.input[self.pos].is_ascii_digit() {
                self.pos += 1;
            }
        }
        true
    }

    fn skip_string(&mut self) -> bool {
        if !self.expect_byte(b'"') {
            return false;
        }
        while self.pos < self.input.len() {
            let b = self.input[self.pos];
            if b == b'"' {
                self.pos += 1;
                return true;
            }
            if b == b'\\' {
                self.pos += 1;
                if self.pos >= self.input.len() {
                    return false;
                }
                let esc = self.input[self.pos];
                self.pos += 1;
                if esc == b'u' && self.parse_hex4().is_none() {
                    return false;
                }
                continue;
            }
            if b < 0x20 {
                return false;
            }
            self.pos += 1;
        }
        false
    }

    fn skip_number(&mut self) -> bool {
        self.skip_ws();
        if self.pos < self.input.len() && self.input[self.pos] == b'-' {
            self.pos += 1;
        }
        if self.pos >= self.input.len() {
            return false;
        }
        if self.input[self.pos] == b'0' {
            self.pos += 1;
        } else if self.input[self.pos].is_ascii_digit() {
            while self.pos < self.input.len() && self.input[self.pos].is_ascii_digit() {
                self.pos += 1;
            }
        } else {
            return false;
        }
        self.skip_number_fraction_and_exp()
    }

    fn skip_value(&mut self) -> bool {
        let Some(b) = self.peek_non_ws() else {
            return false;
        };
        match b {
            b'"' => self.skip_string(),
            b'{' => {
                if self.depth >= MAX_JSON_DEPTH {
                    return false;
                }
                self.pos += 1;
                self.depth += 1;
                if self.peek_non_ws() == Some(b'}') {
                    self.pos += 1;
                    self.depth -= 1;
                    return true;
                }
                loop {
                    if !self.skip_string() || !self.expect_byte(b':') || !self.skip_value() {
                        self.depth -= 1;
                        return false;
                    }
                    match self.peek_non_ws() {
                        Some(b',') => self.pos += 1,
                        Some(b'}') => {
                            self.pos += 1;
                            self.depth -= 1;
                            return true;
                        }
                        _ => {
                            self.depth -= 1;
                            return false;
                        }
                    }
                }
            }
            b'[' => {
                if self.depth >= MAX_JSON_DEPTH {
                    return false;
                }
                self.pos += 1;
                self.depth += 1;
                if self.peek_non_ws() == Some(b']') {
                    self.pos += 1;
                    self.depth -= 1;
                    return true;
                }
                loop {
                    if !self.skip_value() {
                        self.depth -= 1;
                        return false;
                    }
                    match self.peek_non_ws() {
                        Some(b',') => self.pos += 1,
                        Some(b']') => {
                            self.pos += 1;
                            self.depth -= 1;
                            return true;
                        }
                        _ => {
                            self.depth -= 1;
                            return false;
                        }
                    }
                }
            }
            b't' => self.consume_literal(b"true"),
            b'f' => self.consume_literal(b"false"),
            b'n' => self.consume_literal(b"null"),
            b'-' | b'0'..=b'9' => self.skip_number(),
            _ => false,
        }
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::{Erased, Inline};

    use super::*;

    fn with_test_alloc(f: impl FnOnce(Alloc<'_>)) {
        let buf = Inline::<65536>::new();
        let arena = Erased::new(&buf);
        f(arena.handle());
    }

    #[test]
    fn detect_git_clone_contexts() {
        with_test_alloc(|alloc| {
            let ctx = detect_remote_context("git clone ", alloc).expect("empty query");
            assert_eq!(
                ctx.provider,
                RemoteProvider::GitHubRepo {
                    insert_git_url: true
                }
            );
            assert_eq!(ctx.query.as_str(), "");
            assert_eq!(ctx.replace_start, 10);
            assert!(!ctx.hint.is_empty());

            let ctx = detect_remote_context("git clone rip", alloc).expect("query rip");
            assert_eq!(
                ctx.provider,
                RemoteProvider::GitHubRepo {
                    insert_git_url: true
                }
            );
            assert_eq!(ctx.query.as_str(), "rip");
            assert_eq!(ctx.replace_start, 10);

            let ctx = detect_remote_context("git clone --depth 1 rip", alloc).expect("value flag");
            assert_eq!(ctx.query.as_str(), "rip");
            assert_eq!(ctx.replace_start, 20);

            let ctx = detect_remote_context(
                "git clone --recursive -b main --single-branch tokio-rs/",
                alloc,
            )
            .expect("mixed flags");
            assert_eq!(ctx.query.as_str(), "tokio-rs/");
            assert_eq!(ctx.replace_start, 46);

            let ctx =
                detect_remote_context("git clone --depth=1 rip", alloc).expect("inline flag value");
            assert_eq!(ctx.query.as_str(), "rip");
            assert_eq!(ctx.replace_start, 20);

            // Typing a value for a value-taking flag must NOT trigger repo search.
            assert!(detect_remote_context("git clone --depth ", alloc).is_none());
            assert!(detect_remote_context("git clone --depth 1", alloc).is_none());
            assert!(detect_remote_context("git clone -b ma", alloc).is_none());

            // Second positional arg (destination directory) must NOT trigger.
            assert!(
                detect_remote_context("git clone https://github.com/a/b.git dest_dir", alloc)
                    .is_none()
            );
            assert!(detect_remote_context("git clone rip dest_dir", alloc).is_none());

            // Local paths, explicit URLs, and flags must NOT trigger.
            assert!(detect_remote_context("git clone ./local", alloc).is_none());
            assert!(detect_remote_context("git clone ../local", alloc).is_none());
            assert!(detect_remote_context("git clone /tmp/repo", alloc).is_none());
            assert!(detect_remote_context("git clone ~/repo", alloc).is_none());
            assert!(detect_remote_context("git clone file:///tmp/repo", alloc).is_none());
            assert!(detect_remote_context("git clone http://example.com/a", alloc).is_none());
            assert!(detect_remote_context("git clone https://github.com/a/b", alloc).is_none());
            assert!(detect_remote_context("git clone git@github.com:a/b.git", alloc).is_none());
            assert!(detect_remote_context("git clone --dep", alloc).is_none());
            assert!(detect_remote_context("git clone", alloc).is_none());
        });
    }

    #[test]
    fn detect_segments_env_wrappers_and_other_providers() {
        with_test_alloc(|alloc| {
            let line = "echo 'a | b' && FOO=bar sudo env BAR=1 time git clone rip";
            let ctx = detect_remote_context(line, alloc).expect("chained wrapped git clone");
            assert_eq!(
                ctx.provider,
                RemoteProvider::GitHubRepo {
                    insert_git_url: true
                }
            );
            assert_eq!(ctx.query.as_str(), "rip");
            assert_eq!(&line[ctx.replace_start..], "rip");

            let ctx = detect_remote_context("gh repo clone ", alloc).expect("gh repo clone");
            assert_eq!(
                ctx.provider,
                RemoteProvider::GitHubRepo {
                    insert_git_url: false
                }
            );
            assert_eq!(ctx.query.as_str(), "");
            assert_eq!(ctx.replace_start, 14);

            let ctx =
                detect_remote_context("gh repo view BurntSushi/rip", alloc).expect("gh repo view");
            assert_eq!(
                ctx.provider,
                RemoteProvider::GitHubRepo {
                    insert_git_url: false
                }
            );
            assert_eq!(ctx.query.as_str(), "BurntSushi/rip");

            let ctx = detect_remote_context("gh repo fork tok", alloc).expect("gh repo fork");
            assert_eq!(
                ctx.provider,
                RemoteProvider::GitHubRepo {
                    insert_git_url: false
                }
            );
            assert_eq!(ctx.query.as_str(), "tok");
            assert!(detect_remote_context("gh repo clone a/b local_dir", alloc).is_none());

            let ctx = detect_remote_context("cargo add ser", alloc).expect("cargo add");
            assert_eq!(ctx.provider, RemoteProvider::CratesIo);
            assert_eq!(ctx.query.as_str(), "ser");
            assert_eq!(ctx.replace_start, 10);

            let ctx = detect_remote_context("cargo add --features derive serde tok", alloc)
                .expect("cargo add multi");
            assert_eq!(ctx.provider, RemoteProvider::CratesIo);
            assert_eq!(ctx.query.as_str(), "tok");
            assert!(detect_remote_context("cargo add -F ser", alloc).is_none());
            assert!(detect_remote_context("cargo add --path ./foo", alloc).is_none());

            let ctx =
                detect_remote_context("cargo install --locked rip", alloc).expect("cargo install");
            assert_eq!(ctx.provider, RemoteProvider::CratesIo);
            assert_eq!(ctx.query.as_str(), "rip");

            let ctx = detect_remote_context("bun add zod", alloc).expect("bun add");
            assert_eq!(ctx.provider, RemoteProvider::NpmRegistry);
            assert_eq!(ctx.query.as_str(), "zod");
            assert_eq!(ctx.replace_start, 8);

            for cmd in [
                "npm install react",
                "npm i -D typ",
                "npm add vit",
                "bun install @types/no",
                "bun i hono",
                "pnpm add esbuild",
                "pnpm install astro",
                "pnpm i solid",
                "yarn add drizzle",
            ] {
                let ctx = detect_remote_context(cmd, alloc).expect(cmd);
                assert_eq!(ctx.provider, RemoteProvider::NpmRegistry, "{cmd}");
            }
            assert!(detect_remote_context("yarn install zod", alloc).is_none());

            let ctx = detect_remote_context("brew install rip", alloc).expect("brew install");
            assert_eq!(ctx.provider, RemoteProvider::Homebrew);
            assert_eq!(ctx.query.as_str(), "rip");

            let ctx = detect_remote_context("brew info jq", alloc).expect("brew info");
            assert_eq!(ctx.provider, RemoteProvider::Homebrew);
            assert_eq!(ctx.query.as_str(), "jq");
        });
    }

    #[test]
    fn build_endpoints_and_percent_encoding() {
        with_test_alloc(|alloc| {
            assert!(
                build_endpoint(
                    RemoteProvider::GitHubRepo {
                        insert_git_url: true
                    },
                    "",
                    alloc
                )
                .is_none()
            );
            assert!(
                build_endpoint(
                    RemoteProvider::GitHubRepo {
                        insert_git_url: true
                    },
                    "a",
                    alloc
                )
                .is_none()
            );
            assert!(
                build_endpoint(
                    RemoteProvider::GitHubRepo {
                        insert_git_url: true
                    },
                    "/foo",
                    alloc
                )
                .is_none()
            );
            assert!(build_endpoint(RemoteProvider::CratesIo, "s", alloc).is_none());

            let ep = build_endpoint(
                RemoteProvider::GitHubRepo {
                    insert_git_url: true,
                },
                "ripgrep",
                alloc,
            )
            .expect("ripgrep");
            assert_eq!(
                ep.gh_api_path.as_deref(),
                Some("search/repositories?q=ripgrep&sort=stars&per_page=10")
            );
            assert_eq!(
                ep.url.as_str(),
                "https://api.github.com/search/repositories?q=ripgrep&sort=stars&per_page=10"
            );

            let ep = build_endpoint(
                RemoteProvider::GitHubRepo {
                    insert_git_url: false,
                },
                "tokio-rs/",
                alloc,
            )
            .expect("tokio-rs/");
            assert_eq!(
                ep.gh_api_path.as_deref(),
                Some("search/repositories?q=user:tokio-rs&sort=stars&per_page=10")
            );
            assert_eq!(
                ep.url.as_str(),
                "https://api.github.com/search/repositories?q=user:tokio-rs&sort=stars&per_page=10"
            );

            let ep = build_endpoint(
                RemoteProvider::GitHubRepo {
                    insert_git_url: true,
                },
                "BurntSushi/rip",
                alloc,
            )
            .expect("BurntSushi/rip");
            assert_eq!(
                ep.gh_api_path.as_deref(),
                Some("search/repositories?q=rip+user:BurntSushi&sort=stars&per_page=10")
            );

            let ep = build_endpoint(RemoteProvider::CratesIo, "serde json", alloc).expect("crates");
            assert_eq!(
                ep.url.as_str(),
                "https://crates.io/api/v1/crates?q=serde%20json&per_page=10"
            );
            assert!(ep.gh_api_path.is_none());

            let ep = build_endpoint(RemoteProvider::NpmRegistry, "@types/node", alloc).expect("npm");
            assert_eq!(
                ep.url.as_str(),
                "https://registry.npmjs.org/-/v1/search?text=%40types%2Fnode&size=10"
            );
            assert!(ep.gh_api_path.is_none());

            let ep = build_endpoint(RemoteProvider::Homebrew, "café", alloc).expect("utf8 brew");
            assert_eq!(
                ep.url.as_str(),
                "https://formulae.brew.sh/api/formula/caf%C3%A9.json"
            );
            assert!(ep.gh_api_path.is_none());
        });
    }

    #[test]
    fn format_compact_counts() {
        assert_eq!(format_compact_count(0).as_str(), "0");
        assert_eq!(format_compact_count(950).as_str(), "950");
        assert_eq!(format_compact_count(1_000).as_str(), "1k");
        assert_eq!(format_compact_count(12_400).as_str(), "12.4k");
        assert_eq!(format_compact_count(52_431).as_str(), "52.4k");
        assert_eq!(format_compact_count(150_200).as_str(), "150k");
        assert_eq!(format_compact_count(1_500_000).as_str(), "1.5M");
        assert_eq!(format_compact_count(340_000_000).as_str(), "340M");
        assert_eq!(format_compact_count(2_300_000_000).as_str(), "2.3B");
        assert_eq!(format_compact_count(u64::MAX).as_str(), "18446744073B");
    }

    #[test]
    fn duplicate_text_fields_replace_even_with_null() {
        with_test_alloc(|alloc| {
            let body = br#"{"items":[
                {"full_name":"skip","full_name":null},
                {"full_name":"old","full_name":"new","language":"Rust","language":null,
                 "owner":{"login":"old","login":null,"avatar_url":"old","avatar_url":""}}
            ]}"#;
            let rows = parse_response(RemoteProvider::GitHubRepo { insert_git_url: false }, body, alloc)
                .expect("duplicate keys");
            assert_eq!(rows.len(), 1);
            assert_eq!(rows[0].label.as_str(), "new");
            assert_eq!(rows[0].detail.as_str(), "★ 0");
            assert!(rows[0].owner_login.is_none());
            assert!(rows[0].avatar_url.is_none());
            rows.drop_with(alloc);
        });
    }

    #[test]
    fn parse_github_response_with_escapes_and_unicode() {
        with_test_alloc(|alloc| {
            let body = br#"{
                "total_count": 2,
                "incomplete_results": false,
                "items": [
                    {
                        "id": 123,
                        "full\u005Fname": "BurntSushi/ripgrep",
                        "clone_url": "https://github.com/BurntSushi/ripgrep.git",
                        "description": "Fast \"grep\" tool \u2728 \uD83E\uDD80\\n",
                        "stargazers_count": 52431,
                        "language": "Rust",
                        "topics": ["rust", "search"],
                        "owner": {
                            "login": "BurntSushi",
                            "avatar_url": "https://avatars.githubusercontent.com/u/456674?v=4",
                            "site_admin": false
                        }
                    },
                    {
                        "full_name": "foo/bar",
                        "description": null,
                        "stargazers_count": 850,
                        "language": null,
                        "owner": {
                            "login": "foo",
                            "avatar_url": "https://avatars.githubusercontent.com/u/1"
                        }
                    }
                ]
            }"#;

            let git_items = parse_response(
                RemoteProvider::GitHubRepo {
                    insert_git_url: true,
                },
                body,
                alloc,
            )
            .expect("the search body parses");
            assert_eq!(git_items.len(), 2);
            assert_eq!(git_items[0].label.as_str(), "BurntSushi/ripgrep");
            assert_eq!(
                git_items[0].insert.as_str(),
                "https://github.com/BurntSushi/ripgrep.git"
            );
            assert_eq!(git_items[0].detail.as_str(), "★ 52.4k · Rust");
            assert_eq!(git_items[0].doc.as_str(), "Fast \"grep\" tool ✨ 🦀\\n");
            assert_eq!(
                git_items[0].owner_login.as_deref(),
                Some("BurntSushi")
            );
            assert_eq!(
                git_items[0].avatar_url.as_deref(),
                Some("https://avatars.githubusercontent.com/u/456674?v=4&s=64")
            );
            assert_eq!(git_items[0].popularity, 52431);

            // Fallback clone_url synthesized from full_name, no language, avatar without '?'.
            assert_eq!(
                git_items[1].insert.as_str(),
                "https://github.com/foo/bar.git"
            );
            assert_eq!(git_items[1].detail.as_str(), "★ 850");
            assert_eq!(git_items[1].doc.as_str(), "");
            assert_eq!(
                git_items[1].avatar_url.as_deref(),
                Some("https://avatars.githubusercontent.com/u/1?s=64")
            );

            // gh repo mode inserts owner/repo slug.
            let gh_items = parse_response(
                RemoteProvider::GitHubRepo {
                    insert_git_url: false,
                },
                body,
                alloc,
            )
            .expect("the search body parses");
            assert_eq!(gh_items[0].insert.as_str(), "BurntSushi/ripgrep");
            assert_eq!(gh_items[1].insert.as_str(), "foo/bar");
            gh_items.drop_with(alloc);
            git_items.drop_with(alloc);
        });
    }

    #[test]
    fn parse_crates_npm_and_homebrew_responses() {
        with_test_alloc(|alloc| {
            let crates_body = br#"{
                "crates": [
                    {
                        "name": "serde",
                        "max_stable_version": "1.0.219",
                        "max_version": "1.0.219",
                        "newest_version": "1.0.219",
                        "downloads": 340000000,
                        "description": "A generic serialization\/deserialization framework"
                    },
                    {
                        "name": "prerelease-crate",
                        "max_stable_version": null,
                        "max_version": "0.1.0-alpha.1",
                        "downloads": 12400,
                        "description": "Alpha crate"
                    }
                ]
            }"#;
            let crates = parse_response(RemoteProvider::CratesIo, crates_body, alloc).expect("the crates body parses");
            assert_eq!(crates.len(), 2);
            assert_eq!(crates[0].label.as_str(), "serde");
            assert_eq!(crates[0].insert.as_str(), "serde");
            assert_eq!(crates[0].detail.as_str(), "v1.0.219 · 340M");
            assert_eq!(
                crates[0].doc.as_str(),
                "A generic serialization/deserialization framework"
            );
            assert_eq!(crates[0].popularity, 340_000_000);
            assert_eq!(crates[1].detail.as_str(), "v0.1.0-alpha.1 · 12.4k");

            let npm_body = br#"{
                "objects": [
                    {
                        "package": {
                            "name": "zod",
                            "version": "3.24.2",
                            "description": "TypeScript-first schema validation"
                        },
                        "score": { "final": 0.91 }
                    }
                ]
            }"#;
            let npm = parse_response(RemoteProvider::NpmRegistry, npm_body, alloc).expect("the npm body parses");
            assert_eq!(npm.len(), 1);
            assert_eq!(npm[0].label.as_str(), "zod");
            assert_eq!(npm[0].insert.as_str(), "zod");
            assert_eq!(npm[0].detail.as_str(), "v3.24.2");
            assert_eq!(npm[0].doc.as_str(), "TypeScript-first schema validation");

            let brew_body = br#"{
                "name": "ripgrep",
                "full_name": "ripgrep",
                "desc": "Search tool like grep and The Silver Searcher",
                "versions": { "stable": "14.1.1", "head": "HEAD", "bottle": true }
            }"#;
            let brew = parse_response(RemoteProvider::Homebrew, brew_body, alloc).expect("the brew body parses");
            assert_eq!(brew.len(), 1);
            assert_eq!(brew[0].label.as_str(), "ripgrep");
            assert_eq!(brew[0].insert.as_str(), "ripgrep");
            assert_eq!(brew[0].detail.as_str(), "v14.1.1 · brew");
            assert_eq!(
                brew[0].doc.as_str(),
                "Search tool like grep and The Silver Searcher"
            );

            // A JSON answer with no candidates (a rate-limit message) is no candidates.
            let empty = parse_response(
                RemoteProvider::GitHubRepo { insert_git_url: true },
                br#"{"message":"API rate limit exceeded"}"#,
                alloc,
            ).expect("a rate-limit answer is JSON");
            assert!(empty.is_empty());
            empty.drop_with(alloc);
            brew.drop_with(alloc);
            npm.drop_with(alloc);
            crates.drop_with(alloc);
        });
    }

    /// A body that is not the provider's JSON is refused where the scan stopped, never read as
    /// "nothing matched" or as the candidates read before it stopped. Fails with
    /// `parse_response`'s old `let _ = scanner.visit_object(..)` back in each parser.
    #[test]
    fn a_body_that_does_not_parse_is_refused_where_it_stopped() {
        with_test_alloc(|alloc| {
            let count = |rows: Vec<RemoteCandidate<'_>>| {
                let len = rows.len();
                rows.drop_with(alloc);
                len
            };
            let html = b"<html>404</html>";
            assert_eq!(
                parse_response(RemoteProvider::Homebrew, html, alloc).map(count),
                Err(RemoteParseError { provider: RemoteProvider::Homebrew, at: 0, len: html.len() })
            );
            let deep = b"{\"a\":[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]}";
            assert!(parse_response(RemoteProvider::Homebrew, deep, alloc).map(count).is_err(), "nesting past the bound");
            // Cut off after one whole candidate: the one read before the cut is not answered.
            let cut = br#"{"crates": [{"name": "serde", "max_version": "1.0.0", "downloads": 1}, {"name": "ser"#;
            let refused = parse_response(RemoteProvider::CratesIo, cut, alloc).map(count);
            assert!(matches!(refused, Err(RemoteParseError { provider: RemoteProvider::CratesIo, len, .. }) if len == cut.len()), "{refused:?}");
        });
    }

    #[test]
    fn detect_blaze_github_prefix_across_commands() {
        with_test_alloc(|alloc| {
            for sub in ["run", "check", "build", "test"] {
                let mut line = FixedString::<64>::new();
                write!(line, "blaze {sub} github:Burnt").expect("short command");
                let ctx = detect_remote_context(line.as_str(), alloc)
                    .expect("expected GitHub remote context for blaze");
                assert_eq!(
                    ctx.provider,
                    RemoteProvider::GitHubRepo { insert_git_url: false }
                );
                assert_eq!(ctx.query.as_str(), "Burnt");
                assert_eq!(&line.as_str()[ctx.replace_start..], "Burnt");
            }

            // Options with values before `github:` are skipped cleanly.
            let with_opts = "blaze run -p app --grant net --stack-protector none github:tokio-rs/tok";
            let ctx = detect_remote_context(with_opts, alloc).expect("opts before github:");
            assert_eq!(ctx.query.as_str(), "tokio-rs/tok");
            assert_eq!(&with_opts[ctx.replace_start..], "tokio-rs/tok");

            // Local path without `github:` prefix or non-target subcommand does not trigger remote search.
            assert!(detect_remote_context("blaze run ./local", alloc).is_none());
            assert!(detect_remote_context("blaze run ", alloc).is_none());
            assert!(detect_remote_context("blaze gc github:rip", alloc).is_none());
            assert!(detect_remote_context("blaze run -p github:rip", alloc).is_none());
        });
    }
}
