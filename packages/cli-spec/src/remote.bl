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
    #[blaze::consumes]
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
    #[blaze::consumes]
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

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<RemoteCandidate<'static>>() == 160);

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
    #[blaze::consumes]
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

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Token<'static>>() == 24);

/// Inspect `line_before_cursor` and return a [`RemoteContext`] if the cursor is positioned on a
/// remote package or repository argument.
pub fn detect_remote_context<'a>(
    line_before_cursor: &str,
    alloc: Alloc<'a>,
) -> Option<RemoteContext<'a>> {
    let mut tokens = LinearGuard::new(Vec::<Token<'_>>::new(), |tokens| tokens.drop_with(alloc));
    let trailing_ws = scan_command_words(line_before_cursor, |start, raw| {
        with alloc = alloc { tokens.push(Token { raw, start }) }
    })?;

    let (active_text, replace_start) = if trailing_ws {
        ("", line_before_cursor.len())
    } else {
        let last = tokens.pop()?;
        (last.raw, last.start)
    };

    if active_text.starts_with('-') || active_text.chars().any(char::is_control) || is_local_path_or_url(active_text) {
        return None;
    }

    let completed = tokens.as_slice();
    let cmd_idx = skip_env_and_wrappers(completed);
    let command = completed.get(cmd_idx..)?;
    let (cmd_tok, rest) = command.split_first()?;
    let cmd_name = cmd_tok.raw.rsplit('/').next()?;

    let (provider, query_text, final_replace_start) = match cmd_name {
        "git" => (detect_git(rest)?, active_text, replace_start),
        "gh" => (detect_gh(rest)?, active_text, replace_start),
        "cargo" => (detect_cargo(rest)?, active_text, replace_start),
        "npm" | "bun" | "pnpm" => (detect_js_pkg(rest, active_text, false)?, active_text, replace_start),
        "yarn" => (detect_js_pkg(rest, active_text, true)?, active_text, replace_start),
        "brew" => (detect_brew(rest)?, active_text, replace_start),
        "blaze" => {
            let (provider, query, offset) = with alloc = alloc {
                detect_blaze(command, active_text)?
            };
            (provider, query, replace_start.checked_add(offset)?)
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

fn current_command_segment(line: &str) -> Option<(usize, &str)> {
    let bytes = line.as_bytes();
    let mut seg_start = 0usize;
    let mut in_single = false;
    let mut in_double = false;
    let mut escaped = false;
    let mut i = 0usize;

    while let Some(&b) = bytes.get(i) {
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
            b';' | b'\n' | b'\r' => {
                seg_start = i + 1;
                i += 1;
            }
            b'|' => {
                if bytes.get(i + 1) == Some(&b'|') {
                    seg_start = i + 2;
                    i += 2;
                } else {
                    seg_start = i + 1;
                    i += 1;
                }
            }
            b'>' | b'<' if bytes.get(i + 1) == Some(&b'&') => {
                i += 2;
            }
            b'>' if bytes.get(i + 1) == Some(&b'|') => {
                i += 2;
            }
            b'&' if bytes.get(i + 1) != Some(&b'>') => {
                i += if bytes.get(i + 1) == Some(&b'&') { 2 } else { 1 };
                seg_start = i;
            }
            _ => {
                i += 1;
            }
        }
    }

    Some((seg_start, line.get(seg_start..)?))
}

/// Visit raw arguments of the last command with absolute byte offsets, excluding
/// redirections and their operands. Returns true for a fresh argument slot.
pub fn visit_command_words<'s>(line: &'s str, visit: impl FnMut(usize, &'s str)) -> bool {
    scan_command_words(line, visit) == Some(true)
}

/// None means the cursor belongs to a redirection, even before its operand starts.
fn scan_command_words<'s>(line: &'s str, mut visit: impl FnMut(usize, &'s str)) -> Option<bool> {
    let (base, segment) = current_command_segment(line)?;
    let mut start = None;
    let mut quote = None;
    let mut escaped = false;
    let mut operand = false;
    let mut chars = segment.char_indices();
    while let Some((i, c)) = chars.next() {
        if escaped {
            escaped = false;
        } else if c == '\\' && quote != Some('\'') {
            escaped = true;
        } else if let Some(q) = quote {
            if q == c {
                quote = None;
            }
        } else if c == '\'' || c == '"' {
            quote = Some(c);
        } else if matches!(c, ' ' | '\t' | '<' | '>' | '&') {
            let redirect = matches!(c, '<' | '>' | '&');
            if let Some(s) = start.take() {
                let word = segment.get(s..i)?;
                let descriptor = matches!(c, '<' | '>') && word.bytes().all(|b| b.is_ascii_digit());
                if !operand && !descriptor {
                    visit(base + s, word);
                }
                operand = false;
            }
            if redirect {
                let rest = chars.as_str();
                let suffix = match c {
                    '&' if rest.starts_with(">>") => 2,
                    '<' if rest.starts_with("<<") || rest.starts_with("<-") => 2,
                    '>' if rest.starts_with(['>', '&', '|']) => 1,
                    '<' if rest.starts_with(['<', '&', '>']) => 1,
                    '&' if rest.starts_with('>') => 1,
                    _ => 0,
                };
                for _ in 0..suffix {
                    chars.next()?;
                }
                operand = true;
            }
            continue;
        }
        start.get_or_insert(i);
    }
    if operand {
        None
    } else if let Some(s) = start {
        visit(base + s, segment.get(s..)?);
        Some(false)
    } else {
        Some(true)
    }
}

fn is_env_assignment(tok: &str) -> bool {
    let Some((name, _)) = tok.split_once('=') else {
        return false;
    };
    let Some((&first, rest)) = name.as_bytes().split_first() else {
        return false;
    };
    let first_ok = first.is_ascii_alphabetic() || first == b'_';
    first_ok && rest.iter().all(|b| b.is_ascii_alphanumeric() || *b == b'_')
}

fn skip_env_and_wrappers(tokens: &[Token<'_>]) -> usize {
    let mut idx = 0usize;
    while let Some(token) = tokens.get(idx) {
        let raw = token.raw;
        if is_env_assignment(raw) {
            idx += 1;
            continue;
        }
        match raw {
            "sudo" => {
                idx += 1;
                while let Some(token) = tokens.get(idx) {
                    let flag = token.raw;
                    if !flag.starts_with('-') {
                        break;
                    }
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
                while let Some(token) = tokens.get(idx) {
                    let flag = token.raw;
                    if !flag.starts_with('-') {
                        break;
                    }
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
                while tokens.get(idx).is_some_and(|token| token.raw.starts_with('-')) {
                    idx += 1;
                }
            }
            _ => break,
        }
    }
    idx
}

fn is_local_path_or_url(tok: &str) -> bool {
    tok.contains(['\\', '\'', '"'])
        || tok.contains("://")
        || tok.as_bytes().get(1) == Some(&b':')
        || tok.starts_with("./")
        || tok.starts_with("../")
        || tok.starts_with('/')
        || tok.starts_with("~/")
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
    while let Some(token) = rest.get(i) {
        let flag = token.raw;
        if !flag.starts_with('-') {
            break;
        }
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
    let pos = count_positionals(rest.get(i + 1..)?, is_git_clone_value_flag)?;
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
    if rest.first()?.raw != "repo" {
        return None;
    }
    if !matches!(rest.get(1)?.raw, "clone" | "view" | "fork") {
        return None;
    }
    let pos = count_positionals(rest.get(2..)?, is_gh_repo_value_flag)?;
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
    let _pos = count_positionals(rest.get(i + 1..)?, is_cargo_value_flag)?;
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
    let _pos = count_positionals(rest.get(1..)?, is_js_pkg_value_flag)?;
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
    let _pos = count_positionals(rest.get(1..)?, is_brew_value_flag)?;
    Some(RemoteProvider::Homebrew)
}

fn detect_blaze<'s>(
    completed: &[Token<'_>],
    active_text: &'s str,
) -> Option<(RemoteProvider, &'s str, usize)> using alloc: Alloc<'_> {
    use crate::blaze_app::{CompleteTarget, resolve_blaze_target};
    use bstd::cli::ValueCompleter;

    if !active_text.contains(':') {
        return None;
    }
    let mut words = Vec::new();
    for token in completed {
        words.push(crate::explain::strip_outer_quotes(token.raw));
    }
    words.push(active_text);
    let target = resolve_blaze_target(words.as_mut_slice());
    words.free();
    let Some(CompleteTarget::Positional { positional: Some(pos), .. }) = target else {
        return None;
    };
    for &completer in pos.completers {
        if let ValueCompleter::Prefixed { prefix, kind: "github-repo" } = completer {
            if let Some(query) = active_text.strip_prefix(prefix) {
                return Some((RemoteProvider::GitHubRepo { insert_git_url: false }, query, prefix.len()));
            }
        }
    }
    None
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
    if q.len() < 2 || q.chars().any(char::is_control) {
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
    for &b in s.as_bytes() {
        if b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.' | b'~') {
            out.push(char::from(b));
        } else {
            out.push('%');
            for digit in [b >> 4, b & 0x0F] {
                let ascii = if digit < 10 { b'0' + digit } else { b'A' + (digit - 10) };
                out.push(char::from(ascii));
            }
        }
    }
}

/// Format a count compactly for detail badges (`950` -> `"950"`, `12_400` -> `"12.4k"`,
/// `340_000_000` -> `"340M"`).
pub fn format_compact_count(n: u64) -> FixedString<20> {
    // A u64 has at most 20 digits. Suffixes replace at least three digits.
    // FixedString retains any write refusal in the returned value.
    let mut out = FixedString::new();
    if n < 1_000 {
        let _ = write!(out, "{n}");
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
        let _ = write!(out, "{whole}{suffix}");
    } else {
        let _ = write!(out, "{whole}.{tenth}{suffix}");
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
    if !parsed || scanner.peek_non_ws().is_some() || out.iter().any(|row| {
        // Names are inserted verbatim as one shell argument. Git clone URLs
        // are built from the validated name, never copied from the response.
        row.label.starts_with('-')
            || row.label.split('/').any(|part| matches!(part, "" | "." | ".."))
            || !row.label.chars().all(|c| c.is_alphanumeric() || matches!(c, '-' | '_' | '.' | '+' | '@' | '/'))
    }) {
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
        "description" => sc.read_text(&mut row.doc),
        "stargazers_count" => sc.read_count(&mut row.popularity),
        "language" => sc.read_text(&mut language),
        "owner" => {
            take_option(&mut row.owner_login).drop_with(alloc);
            take_option(&mut row.avatar_url).drop_with(alloc);
            sc.visit_optional_object(|key, sc| match key {
                "login" => sc.read_optional_text(&mut row.owner_login),
                "avatar_url" => sc.read_optional_text(&mut row.avatar_url),
                _ => sc.skip_value(),
            })
        }
        _ => sc.skip_value(),
    });
    if ok && !row.label.is_empty() {
        if insert_git_url {
            row.insert.push_str("https://github.com/");
            row.insert.push_str(&row.label);
            row.insert.push_str(".git");
        } else {
            row.insert.push_str(&row.label);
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
        "package" => {
            replace_linear(&mut row.label, String::new()).drop_with(alloc);
            replace_linear(&mut row.doc, String::new()).drop_with(alloc);
            replace_linear(&mut version, String::new()).drop_with(alloc);
            sc.visit_optional_object(|key, sc| match key {
                "name" => sc.read_text(&mut row.label),
                "version" => sc.read_text(&mut version),
                "description" => sc.read_text(&mut row.doc),
                _ => sc.skip_value(),
            })
        }
        "downloads" => {
            row.popularity = 0;
            sc.visit_optional_object(|key, sc| match key {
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
        "versions" => {
            replace_linear(&mut stable, String::new()).drop_with(alloc);
            sc.visit_optional_object(|key, sc| match key {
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

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<JsonScanner<'static>>() == 32);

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
        while let Some(&byte) = self.input.get(self.pos) {
            match byte {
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
        if self.input.get(self.pos..).is_some_and(|rest| rest.starts_with(lit)) {
            self.pos += lit.len();
            true
        } else {
            false
        }
    }

    fn visit_optional_object(
        &mut self,
        on_entry: impl FnMut(&str, &mut Self) -> bool,
    ) -> bool using alloc: Alloc<'_> {
        if self.peek_non_ws() == Some(b'{') {
            self.visit_object(on_entry)
        } else {
            self.skip_value()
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
                Some(_) | None => {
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
        // A provider message may omit the results field. If present, it
        // must be one array of objects, never multiple concatenated pages.
        let mut seen = false;
        self.visit_object(|key, sc| {
            if key != field {
                return sc.skip_value();
            }
            if seen {
                return false;
            }
            seen = true;
            sc.visit_array(|sc| on_item(sc))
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
                Some(_) | None => {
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
        while let Some(&b) = self.input.get(i) {
            if b == b'"' {
                let Ok(s) = core::str::from_utf8(self.input.get(start..i)?) else {
                    return None;
                };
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
            self.scan_string(|chunk| {
                for ch in chunk.chars() {
                    text.push(if ch.is_control() { ' ' } else { ch });
                }
            }).is_some()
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
        self.scan_string(|chunk| out.push_str(chunk))
    }

    fn scan_string(&mut self, mut emit: impl FnMut(&str)) -> Option<()> {
        if !self.expect_byte(b'"') {
            return None;
        }
        let mut chunk_start = self.pos;

        while let Some(&b) = self.input.get(self.pos) {
            if matches!(b, b'"' | b'\\') {
                if self.pos > chunk_start {
                    let Ok(s) = core::str::from_utf8(self.input.get(chunk_start..self.pos)?) else {
                        return None;
                    };
                    emit(s);
                }
                self.pos += 1;
                if b == b'"' {
                    return Some(());
                }
                let esc = *self.input.get(self.pos)?;
                self.pos += 1;
                let ch = match esc {
                    b'"' | b'\\' | b'/' => char::from(esc),
                    b'b' => '\u{0008}',
                    b'f' => '\u{000C}',
                    b'n' => '\n',
                    b'r' => '\r',
                    b't' => '\t',
                    b'u' => {
                        let code = self.parse_hex4()?;
                        if (0xD800..=0xDBFF).contains(&code) {
                            if !self.input.get(self.pos..)?.starts_with(b"\\u") {
                                return None;
                            }
                            self.pos += 2;
                            let low = self.parse_hex4().filter(|low| (0xDC00..=0xDFFF).contains(low))?;
                            let combined = 0x10000
                                + ((u32::from(code) - 0xD800) << 10)
                                + (u32::from(low) - 0xDC00);
                            char::from_u32(combined)?
                        } else {
                            char::from_u32(u32::from(code))?
                        }
                    }
                    _ => return None,
                };
                emit(ch.encode_utf8(&mut [0; 4]));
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
        let end = self.pos.checked_add(4)?;
        let mut val = 0u16;
        for &b in self.input.get(self.pos..end)? {
            let digit = match b {
                b'0'..=b'9' => u16::from(b - b'0'),
                b'a'..=b'f' => u16::from(b - b'a' + 10),
                b'A'..=b'F' => u16::from(b - b'A' + 10),
                _ => return None,
            };
            val = (val << 4) | digit;
        }
        self.pos = end;
        Some(val)
    }

    /// Only a complete unsigned integer token in range contributes a count.
    /// Other valid values clear the count. Malformed JSON fails the scan.
    fn parse_opt_u64(&mut self) -> Option<Option<u64>> {
        let first = self.peek_non_ws()?;
        let start = self.pos;
        if !self.skip_value() {
            return None;
        }
        if !first.is_ascii_digit() {
            return Some(None);
        }
        let Ok(token) = core::str::from_utf8(self.input.get(start..self.pos)?) else {
            return None;
        };
        match token.parse::<u64>() {
            Ok(count) => Some(Some(count)),
            Err(_) => Some(None),
        }
    }

    fn skip_digits(&mut self) -> bool {
        let start = self.pos;
        while self.input.get(self.pos).is_some_and(u8::is_ascii_digit) {
            self.pos += 1;
        }
        self.pos > start
    }

    fn skip_number_fraction_and_exp(&mut self) -> bool {
        if self.input.get(self.pos) == Some(&b'.') {
            self.pos += 1;
            if !self.skip_digits() {
                return false;
            }
        }
        if matches!(self.input.get(self.pos).copied(), Some(b'e' | b'E')) {
            self.pos += 1;
            if matches!(self.input.get(self.pos).copied(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            return self.skip_digits();
        }
        true
    }

    fn skip_string(&mut self) -> bool {
        self.scan_string(|_| {}).is_some()
    }

    fn skip_number(&mut self) -> bool {
        self.skip_ws();
        if self.input.get(self.pos) == Some(&b'-') {
            self.pos += 1;
        }
        if self.input.get(self.pos) == Some(&b'0') {
            self.pos += 1;
        } else if !self.skip_digits() {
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
                        Some(_) | None => {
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
                        Some(_) | None => {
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
    use core::fmt::Write as _;

    use blaze_own::cap::Vec;
    use blaze_own::{Alloc, DropWith, Erased, FixedString, Inline};

    use super::{
        RemoteCandidate, RemoteParseError, RemoteProvider, build_endpoint, detect_remote_context,
        format_compact_count, parse_response,
    };
    use crate::test_support::{must_ok, must_some};

    fn with_test_alloc(f: impl FnOnce(Alloc<'_>)) {
        let buf = Inline::<65536>::new();
        let arena = Erased::new(&buf);
        f(arena.handle());
    }

    #[test]
    fn detect_git_clone_contexts() {
        with_test_alloc(|alloc| {
            let ctx = must_some(detect_remote_context("git clone ", alloc));
            assert_eq!(
                ctx.provider,
                RemoteProvider::GitHubRepo {
                    insert_git_url: true
                }
            );
            assert_eq!(ctx.query.as_str(), "");
            assert_eq!(ctx.replace_start, 10);
            assert!(!ctx.hint.is_empty());

            let ctx = must_some(detect_remote_context("git clone rip", alloc));
            assert_eq!(
                ctx.provider,
                RemoteProvider::GitHubRepo {
                    insert_git_url: true
                }
            );
            assert_eq!(ctx.query.as_str(), "rip");
            assert_eq!(ctx.replace_start, 10);

            let ctx = must_some(detect_remote_context("git clone --depth 1 rip", alloc));
            assert_eq!(ctx.query.as_str(), "rip");
            assert_eq!(ctx.replace_start, 20);

            let ctx = must_some(detect_remote_context(
                "git clone --recursive -b main --single-branch tokio-rs/",
                alloc,
            ));
            assert_eq!(ctx.query.as_str(), "tokio-rs/");
            assert_eq!(ctx.replace_start, 46);

            let ctx = must_some(detect_remote_context("git clone --depth=1 rip", alloc));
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
            assert!(detect_remote_context("git clone './local", alloc).is_none());
            assert!(detect_remote_context("git clone C:\\local", alloc).is_none());
            assert!(detect_remote_context("echo done & git clone rip", alloc).is_some());
            assert!(detect_remote_context(r"echo \>& git clone rip", alloc).is_some());
            assert!(detect_remote_context("echo >& git clone rip", alloc).is_none());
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
    fn redirects_do_not_consume_remote_arguments_or_offer_remote_destinations() {
        with_test_alloc(|alloc| {
            for line in [
                "npm install >", "npm install >> ", "npm install <in", "npm install 2> err",
                "npm install&>>log", "npm install &> 'two words", "npm install 2>&1",
                "npm install >|out", "npm install >file\\ name",
            ] {
                assert!(detect_remote_context(line, alloc).is_none(), "{line}");
            }
            for line in [
                "git clone>out rip", "git clone 2>> 'two words' rip", "git clone 2>&1 rip",
                "echo α | <in git clone &>out rip", "git clone --depth 2>err 1 rip",
            ] {
                let ctx = must_some(detect_remote_context(line, alloc));
                assert_eq!(ctx.query.as_str(), "rip");
                assert_eq!(line.get(ctx.replace_start..), Some("rip"));
            }
            for line in ["git clone '>' rip", r"git clone \> rip", "git clone repo>out rip"] {
                assert!(detect_remote_context(line, alloc).is_none(), "{line}");
            }
        });
    }

    #[test]
    fn detect_segments_env_wrappers_and_other_providers() {
        with_test_alloc(|alloc| {
            let line = "echo 'a | b' && FOO=bar sudo env BAR=1 time git clone rip";
            let ctx = must_some(detect_remote_context(line, alloc));
            assert_eq!(
                ctx.provider,
                RemoteProvider::GitHubRepo {
                    insert_git_url: true
                }
            );
            assert_eq!(ctx.query.as_str(), "rip");
            assert_eq!(&line[ctx.replace_start..], "rip");

            let ctx = must_some(detect_remote_context("gh repo clone ", alloc));
            assert_eq!(
                ctx.provider,
                RemoteProvider::GitHubRepo {
                    insert_git_url: false
                }
            );
            assert_eq!(ctx.query.as_str(), "");
            assert_eq!(ctx.replace_start, 14);

            let ctx = must_some(detect_remote_context("gh repo view BurntSushi/rip", alloc));
            assert_eq!(
                ctx.provider,
                RemoteProvider::GitHubRepo {
                    insert_git_url: false
                }
            );
            assert_eq!(ctx.query.as_str(), "BurntSushi/rip");

            let ctx = must_some(detect_remote_context("gh repo fork tok", alloc));
            assert_eq!(
                ctx.provider,
                RemoteProvider::GitHubRepo {
                    insert_git_url: false
                }
            );
            assert_eq!(ctx.query.as_str(), "tok");
            assert!(detect_remote_context("gh repo clone a/b local_dir", alloc).is_none());

            let ctx = must_some(detect_remote_context("cargo add ser", alloc));
            assert_eq!(ctx.provider, RemoteProvider::CratesIo);
            assert_eq!(ctx.query.as_str(), "ser");
            assert_eq!(ctx.replace_start, 10);

            let ctx = must_some(detect_remote_context("cargo add --features derive serde tok", alloc));
            assert_eq!(ctx.provider, RemoteProvider::CratesIo);
            assert_eq!(ctx.query.as_str(), "tok");
            assert!(detect_remote_context("cargo add -F ser", alloc).is_none());
            assert!(detect_remote_context("cargo add --path ./foo", alloc).is_none());

            let ctx = must_some(detect_remote_context("cargo install --locked rip", alloc));
            assert_eq!(ctx.provider, RemoteProvider::CratesIo);
            assert_eq!(ctx.query.as_str(), "rip");

            let ctx = must_some(detect_remote_context("bun add zod", alloc));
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
                let Some(ctx) = detect_remote_context(cmd, alloc) else {
                    panic!("expected a remote context for {cmd}");
                };
                assert_eq!(ctx.provider, RemoteProvider::NpmRegistry, "{cmd}");
            }
            assert!(detect_remote_context("yarn install zod", alloc).is_none());

            let ctx = must_some(detect_remote_context("brew install rip", alloc));
            assert_eq!(ctx.provider, RemoteProvider::Homebrew);
            assert_eq!(ctx.query.as_str(), "rip");

            let ctx = must_some(detect_remote_context("brew info jq", alloc));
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

            let ep = must_some(build_endpoint(
                RemoteProvider::GitHubRepo {
                    insert_git_url: true,
                },
                "ripgrep",
                alloc,
            ));
            assert_eq!(
                ep.gh_api_path.as_deref(),
                Some("search/repositories?q=ripgrep&sort=stars&per_page=10")
            );
            assert_eq!(
                ep.url.as_str(),
                "https://api.github.com/search/repositories?q=ripgrep&sort=stars&per_page=10"
            );

            let ep = must_some(build_endpoint(
                RemoteProvider::GitHubRepo {
                    insert_git_url: false,
                },
                "tokio-rs/",
                alloc,
            ));
            assert_eq!(
                ep.gh_api_path.as_deref(),
                Some("search/repositories?q=user:tokio-rs&sort=stars&per_page=10")
            );
            assert_eq!(
                ep.url.as_str(),
                "https://api.github.com/search/repositories?q=user:tokio-rs&sort=stars&per_page=10"
            );

            let ep = must_some(build_endpoint(
                RemoteProvider::GitHubRepo {
                    insert_git_url: true,
                },
                "BurntSushi/rip",
                alloc,
            ));
            assert_eq!(
                ep.gh_api_path.as_deref(),
                Some("search/repositories?q=rip+user:BurntSushi&sort=stars&per_page=10")
            );

            let ep = must_some(build_endpoint(RemoteProvider::CratesIo, "serde json", alloc));
            assert_eq!(
                ep.url.as_str(),
                "https://crates.io/api/v1/crates?q=serde%20json&per_page=10"
            );
            assert!(ep.gh_api_path.is_none());

            let ep = must_some(build_endpoint(RemoteProvider::NpmRegistry, "@types/node", alloc));
            assert_eq!(
                ep.url.as_str(),
                "https://registry.npmjs.org/-/v1/search?text=%40types%2Fnode&size=10"
            );
            assert!(ep.gh_api_path.is_none());

            let ep = must_some(build_endpoint(RemoteProvider::Homebrew, "café", alloc));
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
    fn malformed_result_arrays_never_publish_partial_candidates() {
        with_test_alloc(|alloc| {
            for body in [
                br#"{"crates":{}}"#.as_slice(),
                br#"{"crates":[{"name":"serde"},null]}"#.as_slice(),
                br#"{"crates":[{"name":"serde"}],"cr\u0061tes":[]}"#.as_slice(),
            ] {
                let result = parse_response(RemoteProvider::CratesIo, body, alloc);
                assert!(result.map(|rows| rows.drop_with(alloc)).is_err());
            }
        });
    }

    #[test]
    fn duplicate_fields_replace_even_with_null_or_non_integer_counts() {
        with_test_alloc(|alloc| {
            let body = br#"{"items":[
                {"full_name":"skip","full_name":null},
                {"full_name":"old","full_name":"new","language":"Rust","language":null,
                 "stargazers_count":42,"stargazers_count":3.5,
                 "owner":{"login":"old","login":null,"avatar_url":"old","avatar_url":""}},
                {"full_name":"exp","stargazers_count":2e3},
                {"full_name":"overflow","stargazers_count":18446744073709551616},
                {"full_name":"max","stargazers_count":18446744073709551615}
            ]}"#;
            let rows = must_ok(parse_response(
                RemoteProvider::GitHubRepo { insert_git_url: false },
                body,
                alloc,
            ));
            assert_eq!(rows.len(), 4);
            assert_eq!(rows[1].popularity, 0);
            assert_eq!(rows[2].popularity, 0);
            assert_eq!(rows[3].popularity, u64::MAX);
            assert_eq!(rows[0].label.as_str(), "new");
            assert_eq!(rows[0].detail.as_str(), "★ 0");
            assert!(rows[0].owner_login.is_none());
            assert!(rows[0].avatar_url.is_none());
            rows.drop_with(alloc);
        });
    }

    #[test]
    fn duplicate_nested_objects_replace_all_of_their_fields() {
        with_test_alloc(|alloc| {
            let github = br#"{"items":[
                {"full_name":"a","owner":{"login":"old","avatar_url":"url"},"owner":{"login":"new"}},
                {"full_name":"b","owner":{"login":"old","avatar_url":"url"},"owner":null}
            ]}"#;
            let rows = must_ok(parse_response(
                RemoteProvider::GitHubRepo { insert_git_url: false }, github, alloc,
            ));
            assert_eq!(rows.len(), 2);
            let first = must_some(rows.as_slice().first());
            assert_eq!(first.owner_login.as_deref(), Some("new"));
            assert!(first.avatar_url.is_none());
            let last = must_some(rows.as_slice().last());
            assert!(last.owner_login.is_none() && last.avatar_url.is_none());
            rows.drop_with(alloc);

            let npm = br#"{"objects":[
                {"package":{"name":"old","description":"old","version":"1"},"package":{"name":"new"},
                 "downloads":{"monthly":99},"downloads":{}},
                {"package":{"name":"skip"},"package":null},
                {"package":{"name":"other"},"downloads":{"monthly":99},"downloads":null}
            ]}"#;
            let rows = must_ok(parse_response(RemoteProvider::NpmRegistry, npm, alloc));
            assert_eq!(rows.len(), 2);
            let first = must_some(rows.as_slice().first());
            assert_eq!(first.label.as_str(), "new");
            assert!(first.doc.is_empty() && first.detail.is_empty());
            assert!(rows.iter().all(|row| row.popularity == 0));
            rows.drop_with(alloc);

            for body in [
                br#"{"name":"a","versions":{"stable":"1"},"versions":null}"#.as_slice(),
                br#"{"name":"a","versions":{"stable":"1"},"versions":{"head":"HEAD"}}"#.as_slice(),
            ] {
                let rows = must_ok(parse_response(RemoteProvider::Homebrew, body, alloc));
                assert_eq!(must_some(rows.as_slice().first()).detail.as_str(), "brew");
                rows.drop_with(alloc);
            }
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
                        "clone_url": "https://example.invalid/other.git; echo ignored",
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

            let git_items = must_ok(parse_response(
                RemoteProvider::GitHubRepo {
                    insert_git_url: true,
                },
                body,
                alloc,
            ));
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

            // URL synthesized from full_name, no language, avatar without '?'.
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
            let gh_items = must_ok(parse_response(
                RemoteProvider::GitHubRepo {
                    insert_git_url: false,
                },
                body,
                alloc,
            ));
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
            let crates = must_ok(parse_response(RemoteProvider::CratesIo, crates_body, alloc));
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
            let npm = must_ok(parse_response(RemoteProvider::NpmRegistry, npm_body, alloc));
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
            let brew = must_ok(parse_response(RemoteProvider::Homebrew, brew_body, alloc));
            assert_eq!(brew.len(), 1);
            assert_eq!(brew[0].label.as_str(), "ripgrep");
            assert_eq!(brew[0].insert.as_str(), "ripgrep");
            assert_eq!(brew[0].detail.as_str(), "v14.1.1 · brew");
            assert_eq!(
                brew[0].doc.as_str(),
                "Search tool like grep and The Silver Searcher"
            );

            // A JSON answer with no candidates (a rate-limit message) is no candidates.
            let empty = must_ok(parse_response(
                RemoteProvider::GitHubRepo { insert_git_url: true },
                br#"{"message":"API rate limit exceeded"}"#,
                alloc,
            ));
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
            let valid = b"{\"crates\":[{\"name\":\"serde\"}]} \r\n\t";
            assert_eq!(parse_response(RemoteProvider::CratesIo, valid, alloc).map(count), Ok(1));
            let extra = b"{\"crates\":[{\"name\":\"serde\"}]} \r\n\t{}";
            assert_eq!(
                parse_response(RemoteProvider::CratesIo, extra, alloc).map(count),
                Err(RemoteParseError { provider: RemoteProvider::CratesIo, at: valid.len(), len: extra.len() })
            );
            for invalid in [
                br#"{"crates":[{"name":"bad","downloads":1e+}]}"#.as_slice(),
                br#"{"crates":[],"other":"\q"}"#.as_slice(),
                br#"{"crates":[],"other":"\uD800"}"#.as_slice(),
                br#"{"crates":[{"name":"\uDC00"}]}"#.as_slice(),
                br#"{"crates":[{"name":"bad\u001bname"}]}"#.as_slice(),
                br#"{"crates":[{"name":"bad;echo"}]}"#.as_slice(),
                b"{\"crates\":[],\"other\":\"\xff\"}".as_slice(),
            ] {
                assert!(parse_response(RemoteProvider::CratesIo, invalid, alloc).map(count).is_err());
            }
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
                must_ok(write!(line, "blaze {sub} github:Burnt"));
                let Some(ctx) = detect_remote_context(line.as_str(), alloc) else {
                    panic!("expected a remote context for blaze {sub}");
                };
                assert_eq!(
                    ctx.provider,
                    RemoteProvider::GitHubRepo { insert_git_url: false }
                );
                assert_eq!(ctx.query.as_str(), "Burnt");
                assert_eq!(&line.as_str()[ctx.replace_start..], "Burnt");
            }

            // Options with values before `github:` are skipped cleanly.
            let with_opts = "blaze run -p app --grant net --stack-protector none github:tokio-rs/tok";
            let ctx = must_some(detect_remote_context(with_opts, alloc));
            assert_eq!(ctx.query.as_str(), "tokio-rs/tok");
            assert_eq!(&with_opts[ctx.replace_start..], "tokio-rs/tok");

            // Local path without `github:` prefix or non-target subcommand does not trigger remote search.
            assert!(detect_remote_context("blaze run ./local", alloc).is_none());
            assert!(detect_remote_context("blaze run ", alloc).is_none());
            assert!(detect_remote_context("blaze gc github:rip", alloc).is_none());
            assert!(detect_remote_context("blaze run -p github:rip", alloc).is_none());
            assert!(detect_remote_context("blaze run -- github:rip", alloc).is_none());
            assert!(detect_remote_context("blaze run '--' github:rip", alloc).is_none());
            let value = "blaze run --bin -- github:rip";
            let ctx = must_some(detect_remote_context(value, alloc));
            assert_eq!(&value[ctx.replace_start..], "rip");
            assert!(detect_remote_context("blaze run\u{3000}github:rip", alloc).is_none());
            let line = "echo ok\nblaze -p '雪 | 空' engine-check\tgithub:run";
            let ctx = must_some(detect_remote_context(line, alloc));
            assert_eq!(&line[ctx.replace_start..], "run");
            assert_eq!(ctx.query.as_str(), "run");
        });
    }
}
