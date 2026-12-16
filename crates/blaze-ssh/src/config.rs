//! Sans-IO OpenSSH `ssh_config(5)` parser, `Include` loader state machine, wildcard matcher,
//! and effective host resolver (`Host`, `HostName`, `User`, `Port`, `IdentityFile`, `ProxyJump`,
//! `ProxyCommand`, `ForwardAgent`, `Include`).

use blaze_own::Alloc;

use crate::{Guarded, List, Text};

/// Explicit bounds for parsing untrusted OpenSSH config files (rule `bounded-progress`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConfigLimits {
    /// Maximum number of bytes accepted from a single config file.
    pub max_file_bytes: usize,
    /// Maximum `Include` nesting depth (prevents cycles).
    pub max_include_depth: u8,
    /// Maximum total files loaded including root + all `Include` targets.
    pub max_files: u16,
    /// Maximum host/match blocks retained.
    pub max_blocks: usize,
    /// Pass this value as the limit to [`SshConfig::list_hosts`]. Parsing retains
    /// all patterns for resolution and does not store this limit.
    pub max_hosts: usize,
}

impl ConfigLimits {
    pub const SHIPPED: Self = Self {
        max_file_bytes: 1 << 20, // 1 MiB
        max_include_depth: 8,
        max_files: 64,
        max_blocks: 4096,
        max_hosts: 512,
    };
}

/// One pattern inside a `Host` directive (possibly negated with `!`).
#[derive(Debug, PartialEq, Eq)]
pub struct HostPattern<'a> {
    pub negated: bool,
    pub pattern: Text<'a>,
}

/// One `Host ...` stanza from an OpenSSH config file.
#[derive(Debug, PartialEq, Eq)]
pub struct HostBlock<'a> {
    pub patterns: List<'a, HostPattern<'a>>,
    pub hostname: Option<Text<'a>>,
    pub user: Option<Text<'a>>,
    pub port: Option<u16>,
    pub identity_files: List<'a, Text<'a>>,
    pub proxy_jump: Option<Text<'a>>,
    pub proxy_command: Option<Text<'a>>,
    pub forward_agent: Option<bool>,
}

impl<'a> HostBlock<'a> {
    fn new() -> Self using alloc: Alloc<'a> {
        Self {
            patterns: List::new(),
            hostname: None,
            user: None,
            port: None,
            identity_files: List::new(),
            proxy_jump: None,
            proxy_command: None,
            forward_agent: None,
        }
    }

    fn matches(&self, host: &str) -> bool {
        let mut positive = false;
        for pat in self.patterns.iter() {
            if glob_match(pat.pattern.as_str(), host) {
                if pat.negated {
                    return false;
                }
                positive = true;
            }
        }
        positive
    }
}

/// Effective SSH connection parameters resolved for a specific host alias (OpenSSH first-match-wins).
#[derive(Debug, PartialEq, Eq)]
pub struct ResolvedHost<'a> {
    pub alias: Text<'a>,
    pub hostname: Option<Text<'a>>,
    pub user: Option<Text<'a>>,
    pub port: Option<u16>,
    pub identity_files: List<'a, Text<'a>>,
    pub proxy_jump: Option<Text<'a>>,
    pub proxy_command: Option<Text<'a>>,
    pub forward_agent: Option<bool>,
}

/// Concise host entry for shell completion & connection pickers.
#[derive(Debug, PartialEq, Eq)]
pub struct HostSummary<'a> {
    pub alias: Text<'a>,
    pub hostname: Option<Text<'a>>,
    pub user: Option<Text<'a>>,
    pub port: Option<u16>,
    pub proxy_jump: Option<Text<'a>>,
}

/// Parsed OpenSSH configuration (root file + any resolved `Include` fragments).
#[derive(Debug)]
pub struct SshConfig<'a> {
    pub blocks: List<'a, HostBlock<'a>>,
    pub includes: List<'a, Text<'a>>,
}

impl<'a> SshConfig<'a> {
    /// Resolve effective OpenSSH parameters for `alias` (first matching directive wins per OpenSSH).
    pub fn resolve(&self, alias: &str) -> ResolvedHost<'a> using alloc: Alloc<'a> {
        self.resolve_fields(alias, true)
    }

    fn resolve_fields(&self, alias: &str, full: bool) -> ResolvedHost<'a> using alloc: Alloc<'a> {
        let mut out = ResolvedHost {
            alias: Text::from_str(alias),
            hostname: None,
            user: None,
            port: None,
            identity_files: List::new(),
            proxy_jump: None,
            proxy_command: None,
            forward_agent: None,
        };
        if alias.len() > MAX_HOST_BYTES || !valid_atom(alias, false) {
            return out;
        }
        for blk in self.blocks.iter() {
            if !blk.matches(alias) {
                continue;
            }
            if out.hostname.is_none() {
                if let Some(h) = &blk.hostname {
                    out.hostname = expand_host_tokens(h.as_str(), alias);
                }
            }
            if out.user.is_none() {
                if let Some(u) = &blk.user {
                    out.user = Some(Text::from_str(u.as_str()));
                }
            }
            if out.port.is_none() {
                out.port = blk.port;
            }
            if full {
                for id in blk.identity_files.iter() {
                    out.identity_files.push(Text::from_str(id.as_str()));
                }
            }
            if out.proxy_jump.is_none() && out.proxy_command.is_none() {
                if let Some(pj) = &blk.proxy_jump {
                    out.proxy_jump = Some(Text::from_str(pj.as_str()));
                } else if let Some(pc) = &blk.proxy_command {
                    out.proxy_command = Some(Text::from_str(pc.as_str()));
                }
            }
            if out.forward_agent.is_none() {
                out.forward_agent = blk.forward_agent;
            }
        }
        out
    }

    /// Enumerate all concrete (non-wildcard, non-negated) host aliases defined across stanzas,
    /// each paired with its resolved `HostName`/`User`/`Port`/`ProxyJump`.
    pub fn list_hosts(&self, limit: usize, alloc: Alloc<'a>) -> List<'a, HostSummary<'a>> {
        let mut out = with alloc = alloc { List::new() };
        let mut seen = with alloc = alloc { Guarded::guard(blaze_own::cap::BTreeSet::new()) };
        for blk in self.blocks.iter() {
            for pat in blk.patterns.iter() {
                if out.len() >= limit {
                    return out;
                }
                let raw = pat.pattern.as_str();
                if pat.negated || raw.is_empty() || raw.contains('*') || raw.contains('?') {
                    continue;
                }
                let fresh = with alloc = alloc { seen.data_mut().insert(raw) };
                if !fresh {
                    continue;
                }
                let resolved = with alloc = alloc { self.resolve_fields(raw, false) };
                out.push(HostSummary {
                    alias: resolved.alias,
                    hostname: resolved.hostname,
                    user: resolved.user,
                    port: resolved.port,
                    proxy_jump: resolved.proxy_jump,
                });
            }
        }
        out
    }
}

/// Parse a single OpenSSH config text buffer in-place (sans-IO, zero panics).
/// Reject the entire file on control characters or lines over 64 KiB so a
/// skipped stanza header cannot change the scope of later directives.
pub fn parse_config<'a>(text: &str, limits: ConfigLimits, alloc: Alloc<'a>) -> SshConfig<'a> {
    with alloc = alloc { parse(text, limits) }
}

fn parse<'a>(text: &str, limits: ConfigLimits) -> SshConfig<'a> using alloc: Alloc<'a> {
    let mut blocks = List::new();
    let mut includes = List::new();
    if limits.max_files == 0 || text.len() > limits.max_file_bytes
        || text.lines().any(|line| {
            line.len() > 64 * 1024 || line.chars().any(|c| c.is_control() && c != '\t')
        })
    {
        return SshConfig { blocks, includes };
    }

    // Directives before any `Host` line apply globally (equivalent to `Host *`).
    let mut current: Option<HostBlock<'a>> = None;
    let mut in_match_block = false;

    for raw_line in text.lines() {
        let line = strip_comment(raw_line).trim();
        if line.is_empty() {
            continue;
        }
        let Some((key_raw, val_raw)) = split_directive(line) else {
            continue;
        };
        if key_raw.eq_ignore_ascii_case("include") {
            // A detached fragment cannot inherit conditional Host or Match scope.
            if in_match_block || current.as_ref().is_some_and(|blk| {
                blk.patterns.len() != 1 || blk.patterns[0].negated
                    || blk.patterns[0].pattern.as_str() != "*"
            }) {
                continue;
            }
            for tok in split_ssh_tokens(val_raw).iter() {
                let path = tok.as_str();
                if includes.len() < usize::from(limits.max_files)
                    && !path.contains('\\') && !path.split('/').any(|part| part == "..")
                    && !path.starts_with('-') && path.len() <= 4096
                {
                    includes.push(Text::from_str(tok.as_str()));
                }
            }
            continue;
        }
        if key_raw.eq_ignore_ascii_case("host") || key_raw.eq_ignore_ascii_case("match") {
            if let Some(prev) = current.take() {
                if blocks.len() < limits.max_blocks {
                    blocks.push(prev);
                }
            }
            in_match_block = key_raw.eq_ignore_ascii_case("match") || blocks.len() >= limits.max_blocks;
            if in_match_block {
                continue;
            }
            let mut blk = HostBlock::new();
            for tok in split_ssh_tokens(val_raw).iter() {
                let s = tok.as_str();
                let pattern = s.strip_prefix('!').unwrap_or(s);
                if !valid_atom(pattern, true) || pattern.len() > MAX_HOST_BYTES {
                    in_match_block = true;
                    break;
                }
                if let Some(rest) = s.strip_prefix('!') {
                    if !rest.is_empty() {
                        blk.patterns.push(HostPattern {
                            negated: true,
                            pattern: Text::from_str(rest),
                        });
                    }
                } else if !s.is_empty() {
                    blk.patterns.push(HostPattern {
                        negated: false,
                        pattern: Text::from_str(s),
                    });
                }
            }
            if !in_match_block {
                current = Some(blk);
            }
            continue;
        }
        if in_match_block {
            continue;
        }
        let blk = current.get_or_insert_with(|| {
            let mut global = HostBlock::new();
            global.patterns.push(HostPattern {
                negated: false,
                pattern: Text::from_str("*"),
            });
            global
        });
        let val = unquote(val_raw.trim());
        if val.is_empty() || val.chars().any(char::is_control) {
            continue;
        }
        if !key_raw.eq_ignore_ascii_case("proxycommand")
            && !(key_raw.eq_ignore_ascii_case("identityfile") && val_raw.starts_with('"')
                && val_raw.ends_with('"') && !val.contains('"') && !val.starts_with('-'))
            && !valid_atom(val, false)
        {
            continue;
        }
        if key_raw.eq_ignore_ascii_case("hostname") {
            if blk.hostname.is_none() && val.len() <= MAX_HOST_BYTES {
                blk.hostname = Some(Text::from_str(val));
            }
        } else if key_raw.eq_ignore_ascii_case("user") {
            if blk.user.is_none() {
                blk.user = Some(Text::from_str(val));
            }
        } else if key_raw.eq_ignore_ascii_case("port") {
            if blk.port.is_none() {
                blk.port = parse_port(val);
            }
        } else if key_raw.eq_ignore_ascii_case("identityfile") {
            blk.identity_files.push(Text::from_str(val));
        } else if key_raw.eq_ignore_ascii_case("proxyjump") {
            if blk.proxy_jump.is_none() && blk.proxy_command.is_none() {
                blk.proxy_jump = Some(Text::from_str(val));
            }
        } else if key_raw.eq_ignore_ascii_case("proxycommand") {
            if blk.proxy_command.is_none() && blk.proxy_jump.is_none() {
                blk.proxy_command = Some(Text::from_str(val));
            }
        } else if key_raw.eq_ignore_ascii_case("forwardagent") && blk.forward_agent.is_none() {
            if val.eq_ignore_ascii_case("yes") || val.eq_ignore_ascii_case("true") {
                blk.forward_agent = Some(true);
            } else if val.eq_ignore_ascii_case("no") || val.eq_ignore_ascii_case("false") {
                blk.forward_agent = Some(false);
            }
        }
    }

    if let Some(last) = current {
        if blocks.len() < limits.max_blocks {
            blocks.push(last);
        }
    }

    SshConfig { blocks, includes }
}

/// Sans-IO multi-file OpenSSH config loader supporting recursive `Include` directives with
/// strict depth & file count caps (rule `sans-io-cores`, `bounded-progress`).
pub struct ConfigLoader<'a> {
    limits: ConfigLimits,
    queue: List<'a, (Text<'a>, u8)>,
    pending: Option<(Text<'a>, u8)>,
    requests_left: u16,
    files_loaded: u16,
    blocks: List<'a, HostBlock<'a>>,
    includes: List<'a, Text<'a>>,
}

/// Next action requested by [`ConfigLoader::poll`].
pub enum LoadStep<'a> {
    /// Driver should read the requested include glob/path (relative to `~/.ssh/` if not absolute)
    /// and pass all matching file texts via [`ConfigLoader::feed_files`].
    NeedInclude(Text<'a>),
    /// All config files have been parsed into a single merged [`SshConfig`].
    Done(SshConfig<'a>),
}

impl<'a> ConfigLoader<'a> {
    pub fn new(root_text: &str, limits: ConfigLimits, alloc: Alloc<'a>) -> Self {
        let parsed = parse_config(root_text, limits, alloc);
        let queue = with alloc = alloc {
            let mut queue = List::new();
            for inc in parsed.includes.iter() {
                queue.push((Text::from_str(inc.as_str()), 1));
            }
            queue
        };
        Self {
            limits,
            queue,
            pending: None,
            requests_left: limits.max_files.saturating_sub(1),
            files_loaded: 1,
            blocks: parsed.blocks,
            includes: parsed.includes,
        }
    }

    pub fn poll(&mut self) -> LoadStep<'a> {
        if let Some((pattern, _depth)) = &self.pending {
            let saved = with alloc = self.queue.alloc() { Text::from_str(pattern.as_str()) };
            return LoadStep::NeedInclude(saved);
        }
        while let Some((pattern, depth)) = self.queue.data_mut().pop() {
            if self.requests_left > 0 && depth <= self.limits.max_include_depth
                && self.files_loaded < self.limits.max_files
            {
                self.requests_left -= 1;
                let saved = with alloc = self.queue.alloc() { Text::from_str(pattern.as_str()) };
                self.pending = Some((saved, depth));
                return LoadStep::NeedInclude(pattern);
            }
        }
        with alloc = self.queue.alloc() {
            LoadStep::Done(SshConfig {
                blocks: core::mem::replace(&mut self.blocks, List::new()),
                includes: core::mem::replace(&mut self.includes, List::new()),
            })
        }
    }

    /// Supply one batch per request. Only the loader determines nesting depth.
    pub fn feed_files(&mut self, contents: &[&str], next_depth: u8) {
        let _ = next_depth;
        let Some((_pattern, depth)) = self.pending.take() else { return };
        let alloc = self.queue.alloc();
        for &text in contents {
            if self.files_loaded >= self.limits.max_files {
                break;
            }
            self.files_loaded = self.files_loaded.saturating_add(1);
            let mut parsed = parse_config(text, self.limits, alloc);
            // Move the bounded prefix in source order without shifting each remaining block.
            let blocks = parsed.blocks.data_mut();
            blocks.truncate(self.limits.max_blocks.saturating_sub(self.blocks.len()));
            blocks.reverse();
            while let Some(blk) = blocks.pop() {
                self.blocks.push(blk);
            }
            if depth < self.limits.max_include_depth {
                let includes = parsed.includes.data_mut();
                includes.truncate(usize::from(self.requests_left).saturating_sub(self.queue.len()));
                includes.reverse();
                while let Some(inc) = includes.pop() {
                    self.queue.push((inc, depth + 1));
                }
            }
        }
    }
}

/// OpenSSH-style wildcard glob matcher (`*` matches 0+ chars, `?` matches any single char).
pub fn glob_match(pattern: &str, text: &str) -> bool {
    let mut pattern = pattern.chars();
    let mut text = text.chars();
    let mut star = None;
    while let Some(ch) = text.clone().next() {
        match pattern.next() {
            Some('*') => star = Some((pattern.clone(), text.clone())),
            Some(p) if p == '?' || p.eq_ignore_ascii_case(&ch) => {
                let _ = text.next();
            }
            Some(_) | None => {
                let Some((suffix, consumed)) = &mut star else { return false };
                if consumed.next().is_none() {
                    return false;
                }
                pattern = suffix.clone();
                text = consumed.clone();
            }
        }
    }
    pattern.all(|ch| ch == '*')
}

const MAX_HOST_BYTES: usize = 1024;

fn valid_atom(value: &str, pattern: bool) -> bool {
    !value.is_empty() && !value.starts_with('-')
        && value.chars().all(|c| {
            c.is_alphanumeric() || "._-:@%,[]+~/".contains(c)
                || (pattern && (c == '*' || c == '?'))
        })
}

pub(crate) fn parse_port(value: &str) -> Option<u16> {
    if !value.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    match value.parse::<u16>() {
        Ok(0) | Err(_) => None,
        Ok(port) => Some(port),
    }
}

fn expand_host_tokens<'a>(raw: &str, alias: &str) -> Option<Text<'a>> using alloc: Alloc<'a> {
    if raw.len() > MAX_HOST_BYTES {
        return None;
    }
    if !raw.contains('%') {
        return Some(Text::from_str(raw));
    }
    let mut out = Text::from_str("");
    let mut chars = raw.chars();
    while let Some(c) = chars.next() {
        if c == '%' {
            match chars.next() {
                Some('h') => {
                    if alias.len() > MAX_HOST_BYTES - out.len() {
                        return None;
                    }
                    out.data_mut().push_str(alias);
                }
                Some('%') => out.data_mut().push('%'),
                Some(other) => {
                    out.data_mut().push('%');
                    out.data_mut().push(other);
                }
                None => out.data_mut().push('%'),
            }
        } else {
            out.data_mut().push(c);
        }
        if out.len() > MAX_HOST_BYTES {
            return None;
        }
    }
    Some(out)
}

fn strip_comment(line: &str) -> &str {
    let mut in_quotes = false;
    for (idx, b) in line.bytes().enumerate() {
        if b == b'"' {
            in_quotes = !in_quotes;
        } else if b == b'#' && !in_quotes {
            return &line[..idx];
        }
    }
    line
}

fn split_directive(line: &str) -> Option<(&str, &str)> {
    let bytes = line.as_bytes();
    let mut i = 0;
    while i < bytes.len() && !bytes[i].is_ascii_whitespace() && bytes[i] != b'=' {
        i += 1;
    }
    if i == 0 {
        return None;
    }
    let key = &line[..i];
    let mut rest = line[i..].trim_start();
    if let Some(after_eq) = rest.strip_prefix('=') {
        rest = after_eq.trim_start();
    }
    Some((key, rest))
}

fn unquote(s: &str) -> &str {
    if s.len() >= 2 && s.starts_with('"') && s.ends_with('"') {
        &s[1..s.len() - 1]
    } else {
        s
    }
}

fn split_ssh_tokens<'a>(raw: &str) -> List<'a, Text<'a>> using alloc: Alloc<'a> {
    let mut out = List::new();
    let mut cur = Text::from_str("");
    let mut in_quotes = false;
    for ch in raw.chars() {
        if ch == '"' {
            in_quotes = !in_quotes;
        } else if ch.is_whitespace() && !in_quotes {
            if !cur.is_empty() {
                out.push(core::mem::replace(&mut cur, Text::from_str("")));
            }
        } else {
            cur.data_mut().push(ch);
        }
    }
    if in_quotes {
        return List::new();
    }
    if !cur.is_empty() {
        out.push(cur);
    }
    out
}
