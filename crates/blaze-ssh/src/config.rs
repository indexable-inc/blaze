//! Sans-IO OpenSSH `ssh_config(5)` parser, `Include` loader state machine, wildcard matcher,
//! and effective host resolver (`Host`, `HostName`, `User`, `Port`, `IdentityFile`, `ProxyJump`,
//! `ProxyCommand`, `ForwardAgent`, `Include`).

use blaze_own::{Alloc, AllocFailure};

use crate::{Guarded, List, MAX_LINE_BYTES, Text};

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
        max_file_bytes: 1_048_576, // 1 MiB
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
    /// An invalid or overlong alias yields an empty alias and no resolved fields.
    pub fn resolve(&self, alias: &str) -> Result<ResolvedHost<'a>, AllocFailure>
    using alloc: Alloc<'a> {
        self.resolve_fields(alias, true)
    }

    fn unresolved() -> ResolvedHost<'a> using alloc: Alloc<'a> {
        ResolvedHost {
            alias: Text::guard(blaze_own::cap::String::new()),
            hostname: None,
            user: None,
            port: None,
            identity_files: List::new(),
            proxy_jump: None,
            proxy_command: None,
            forward_agent: None,
        }
    }

    fn resolve_fields(&self, alias: &str, full: bool) -> Result<ResolvedHost<'a>, AllocFailure>
    using alloc: Alloc<'a> {
        let mut out = Self::unresolved();
        if !valid_host(alias, false) {
            return Ok(out);
        }
        out.alias = Text::try_from_str(alias)?;
        for blk in self.blocks.iter() {
            if !blk.matches(alias) {
                continue;
            }
            if out.hostname.is_none() {
                if let Some(h) = &blk.hostname {
                    out.hostname = expand_host_tokens(h.as_str(), alias)?;
                }
            }
            if out.user.is_none() {
                if let Some(u) = &blk.user {
                    out.user = Some(Text::try_from_str(u.as_str())?);
                }
            }
            if out.port.is_none() {
                out.port = blk.port;
            }
            if full {
                for id in blk.identity_files.iter() {
                    out.identity_files.try_push(Text::try_from_str(id.as_str())?)?;
                }
            }
            if out.proxy_jump.is_none() && out.proxy_command.is_none() {
                if let Some(pj) = &blk.proxy_jump {
                    out.proxy_jump = Some(Text::try_from_str(pj.as_str())?);
                } else if let Some(pc) = &blk.proxy_command {
                    out.proxy_command = Some(Text::try_from_str(pc.as_str())?);
                }
            }
            if out.forward_agent.is_none() {
                out.forward_agent = blk.forward_agent;
            }
        }
        Ok(out)
    }

    /// Enumerate all concrete (non-wildcard, non-negated) host aliases defined across stanzas,
    /// each paired with its resolved `HostName`/`User`/`Port`/`ProxyJump`.
    /// Allocation refusal discards the partial list.
    pub fn list_hosts(&self, limit: usize, alloc: Alloc<'a>) -> List<'a, HostSummary<'a>> {
        with alloc = alloc {
            match self.try_list_hosts(limit) {
                Ok(hosts) => hosts,
                Err(_) => List::new(),
            }
        }
    }

    fn try_list_hosts(&self, limit: usize) -> Result<List<'a, HostSummary<'a>>, AllocFailure>
    using alloc: Alloc<'a> {
        let mut out = List::new();
        let mut seen = Guarded::guard(blaze_own::cap::BTreeSet::new());
        for blk in self.blocks.iter() {
            for pat in blk.patterns.iter() {
                if out.len() >= limit {
                    return Ok(out);
                }
                let raw = pat.pattern.as_str();
                if pat.negated || raw.is_empty() || raw.contains('*') || raw.contains('?') {
                    continue;
                }
                let fresh = seen.data_mut().try_insert(raw).map_err(|e| e.why)?;
                if !fresh {
                    continue;
                }
                let resolved = self.resolve_fields(raw, false)?;
                out.try_push(HostSummary {
                    alias: resolved.alias,
                    hostname: resolved.hostname,
                    user: resolved.user,
                    port: resolved.port,
                    proxy_jump: resolved.proxy_jump,
                })?;
            }
        }
        Ok(out)
    }
}

/// Parse a single OpenSSH config text buffer in-place (sans-IO, zero panics).
/// Reject the entire file on allocation refusal, control characters or lines over 64 KiB so a
/// skipped stanza header cannot change the scope of later directives.
pub fn parse_config<'a>(text: &str, limits: ConfigLimits, alloc: Alloc<'a>) -> SshConfig<'a> {
    with alloc = alloc {
        match parse(text, limits) {
            Ok(config) => config,
            Err(_) => SshConfig { blocks: List::new(), includes: List::new() },
        }
    }
}

fn parse<'a>(text: &str, limits: ConfigLimits) -> Result<SshConfig<'a>, AllocFailure>
using alloc: Alloc<'a> {
    let mut blocks = List::new();
    let mut includes = List::new();
    if limits.max_files == 0 || text.len() > limits.max_file_bytes
        || text.lines().any(|line| {
            line.len() > MAX_LINE_BYTES || line.chars().any(|c| c.is_control() && c != '\t')
        })
    {
        return Ok(SshConfig { blocks, includes });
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
                blk.patterns.len() != 1 || !blk.patterns.as_slice().first().is_some_and(|pat| {
                    !pat.negated && pat.pattern.as_str() == "*"
                })
            }) {
                continue;
            }
            for tok in split_ssh_tokens(val_raw)?.iter() {
                let path = tok.as_str();
                if includes.len() < usize::from(limits.max_files)
                    && !path.contains('\\') && !path.split('/').any(|part| part == "..")
                    && !path.starts_with('-') && !path.chars().any(char::is_control)
                    && path.len() <= 4096
                {
                    includes.try_push(Text::try_from_str(tok.as_str())?)?;
                }
            }
            continue;
        }
        if key_raw.eq_ignore_ascii_case("host") || key_raw.eq_ignore_ascii_case("match") {
            if let Some(prev) = current.take() {
                if blocks.len() < limits.max_blocks {
                    blocks.try_push(prev)?;
                }
            }
            in_match_block = key_raw.eq_ignore_ascii_case("match") || blocks.len() >= limits.max_blocks;
            if in_match_block {
                continue;
            }
            let mut blk = HostBlock::new();
            for tok in split_ssh_tokens(val_raw)?.iter() {
                let s = tok.as_str();
                let pattern = s.strip_prefix('!').unwrap_or(s);
                if !valid_host(pattern, true) {
                    in_match_block = true;
                    break;
                }
                blk.patterns.try_push(HostPattern {
                    negated: s.starts_with('!'),
                    pattern: Text::try_from_str(pattern)?,
                })?;
            }
            if !in_match_block {
                current = Some(blk);
            }
            continue;
        }
        if in_match_block {
            continue;
        }
        let blk = match &mut current {
            Some(blk) => blk,
            slot @ None => {
                let mut global = HostBlock::new();
                global.patterns.try_push(HostPattern {
                    negated: false,
                    pattern: Text::try_from_str("*")?,
                })?;
                slot.insert(global)
            }
        };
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
            if blk.hostname.is_none() && valid_host(val, false) {
                blk.hostname = Some(Text::try_from_str(val)?);
            }
        } else if key_raw.eq_ignore_ascii_case("user") {
            if blk.user.is_none() {
                blk.user = Some(Text::try_from_str(val)?);
            }
        } else if key_raw.eq_ignore_ascii_case("port") {
            if blk.port.is_none() {
                blk.port = parse_port(val);
            }
        } else if key_raw.eq_ignore_ascii_case("identityfile") {
            // Each retained identity consumes at least one byte of the checked file.
            blk.identity_files.try_push(Text::try_from_str(val)?)?;
        } else if key_raw.eq_ignore_ascii_case("proxyjump") {
            if blk.proxy_jump.is_none() && blk.proxy_command.is_none() && valid_jump_chain(val) {
                blk.proxy_jump = Some(Text::try_from_str(val)?);
            }
        } else if key_raw.eq_ignore_ascii_case("proxycommand") {
            if blk.proxy_command.is_none() && blk.proxy_jump.is_none() {
                blk.proxy_command = Some(Text::try_from_str(val)?);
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
            blocks.try_push(last)?;
        }
    }

    Ok(SshConfig { blocks, includes })
}

/// Sans-IO multi-file OpenSSH config loader supporting recursive `Include` directives with
/// strict depth & file count caps (rule `sans-io-cores`, `bounded-progress`).
/// Allocation refusal clears the loader and the next result is an empty configuration.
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
        with alloc = alloc {
            match Self::try_new(root_text, limits) {
                Ok(loader) => loader,
                Err(_) => Self::empty(limits),
            }
        }
    }

    fn empty(limits: ConfigLimits) -> Self using alloc: Alloc<'a> {
        Self {
            limits,
            queue: List::new(),
            pending: None,
            requests_left: 0,
            files_loaded: 0,
            blocks: List::new(),
            includes: List::new(),
        }
    }

    fn try_new(root_text: &str, limits: ConfigLimits) -> Result<Self, AllocFailure>
    using alloc: Alloc<'a> {
        let parsed = parse(root_text, limits)?;
        let requests_left = limits.max_files.saturating_sub(1);
        let queue = {
            let mut queue = List::new();
            if limits.max_include_depth > 0 {
                // poll pops from the back. Keep the last requests when the root fills the cap.
                let skip = parsed.includes.len().saturating_sub(usize::from(requests_left));
                for inc in parsed.includes.iter().skip(skip) {
                    queue.try_push((Text::try_from_str(inc.as_str())?, 1))?;
                }
            }
            queue
        };
        Ok(Self {
            limits,
            queue,
            pending: None,
            requests_left,
            files_loaded: 1,
            blocks: parsed.blocks,
            includes: parsed.includes,
        })
    }

    pub fn poll(&mut self) -> LoadStep<'a> {
        with alloc = self.queue.alloc() {
            match self.try_poll() {
                Ok(step) => step,
                Err(_) => {
                    *self = Self::empty(self.limits);
                    LoadStep::Done(SshConfig { blocks: List::new(), includes: List::new() })
                }
            }
        }
    }

    fn try_poll(&mut self) -> Result<LoadStep<'a>, AllocFailure> using alloc: Alloc<'a> {
        if let Some((pattern, _depth)) = &self.pending {
            let saved = Text::try_from_str(pattern.as_str())?;
            return Ok(LoadStep::NeedInclude(saved));
        }
        while let Some((pattern, depth)) = self.queue.data_mut().pop() {
            if self.requests_left > 0 && depth <= self.limits.max_include_depth
                && self.files_loaded < self.limits.max_files
            {
                self.requests_left = self.requests_left.saturating_sub(1);
                let saved = Text::try_from_str(pattern.as_str())?;
                self.pending = Some((saved, depth));
                return Ok(LoadStep::NeedInclude(pattern));
            }
        }
        Ok(LoadStep::Done(SshConfig {
            blocks: core::mem::replace(&mut self.blocks, List::new()),
            includes: core::mem::replace(&mut self.includes, List::new()),
        }))
    }

    /// Supply one batch per request. Only the loader determines nesting depth.
    pub fn feed_files(&mut self, contents: &[&str], _next_depth: u8) {
        with alloc = self.queue.alloc() {
            if self.try_feed(contents).is_err() {
                *self = Self::empty(self.limits);
            }
        }
    }

    fn try_feed(&mut self, contents: &[&str]) -> Result<(), AllocFailure> using alloc: Alloc<'a> {
        let Some((_pattern, depth)) = self.pending.take() else { return Ok(()) };
        for &text in contents {
            if self.files_loaded >= self.limits.max_files {
                break;
            }
            self.files_loaded = self.files_loaded.saturating_add(1);
            let mut parsed = parse(text, self.limits)?;
            // Move the bounded prefix in source order without shifting each remaining block.
            let blocks = parsed.blocks.data_mut();
            blocks.truncate(self.limits.max_blocks.saturating_sub(self.blocks.len()));
            blocks.reverse();
            while let Some(blk) = blocks.pop() {
                self.blocks.try_push(blk)?;
            }
            let child = depth.checked_add(1).filter(|d| *d <= self.limits.max_include_depth);
            if let Some(child_depth) = child {
                let includes = parsed.includes.data_mut();
                includes.truncate(usize::from(self.requests_left).saturating_sub(self.queue.len()));
                includes.reverse();
                while let Some(inc) = includes.pop() {
                    self.queue.try_push((inc, child_depth))?;
                }
            }
        }
        Ok(())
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

fn valid_host(value: &str, pattern: bool) -> bool {
    value.len() <= MAX_HOST_BYTES && valid_atom(value, pattern)
        && !value.contains(['@', ',', '/', '~'])
}

#[blaze::pure]
pub(crate) fn valid_ipv6(value: &str) -> bool {
    // A link-local address can include a numeric scope or an interface name.
    let address = if let Some((address, zone)) = value.split_once('%') {
        if zone.is_empty() || !zone.bytes().all(|b| b.is_ascii_alphanumeric()
            || matches!(b, b'-' | b'_' | b'.' | b'~'))
        {
            return false;
        }
        address
    } else {
        value
    };
    address.parse::<core::net::Ipv6Addr>().is_ok()
}

// Validate each hop independently. A user or URI prefix must never hide an
// option-like hostname. IPv6 addresses with a port require brackets.
fn valid_jump_chain(value: &str) -> bool {
    value.split(',').all(|hop| {
        let target = if let Some((scheme, authority)) = hop.split_once("://") {
            if !scheme.eq_ignore_ascii_case("ssh") {
                return false;
            }
            authority.strip_suffix('/').unwrap_or(authority)
        } else {
            hop
        };
        let endpoint = if let Some((user, endpoint)) = target.split_once('@') {
            if !valid_atom(user, false) || user.contains([':', '/', '[', ']']) {
                return false;
            }
            endpoint
        } else {
            target
        };
        if let Some(rest) = endpoint.strip_prefix('[') {
            let Some((ip, suffix)) = rest.split_once(']') else { return false };
            return valid_ipv6(ip)
                && (suffix.is_empty() || suffix.strip_prefix(':').and_then(parse_port).is_some());
        }
        if endpoint.contains(['[', ']']) {
            return false;
        }
        if let Some((host, port)) = endpoint.split_once(':') {
            return (valid_host(host, false) && parse_port(port).is_some())
                || valid_ipv6(endpoint);
        }
        valid_host(endpoint, false)
    })
}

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

fn expand_host_tokens<'a>(raw: &str, alias: &str) -> Result<Option<Text<'a>>, AllocFailure>
using alloc: Alloc<'a> {
    if raw.len() > MAX_HOST_BYTES {
        return Ok(None);
    }
    if !raw.contains('%') {
        return Text::try_from_str(raw).map(Some);
    }
    let mut out = Text::guard(blaze_own::cap::String::new());
    let mut chars = raw.chars().peekable();
    while let Some(c) = chars.next() {
        let remaining = MAX_HOST_BYTES.saturating_sub(out.len());
        if c == '%' && chars.peek() == Some(&'h') {
            if alias.len() > remaining {
                return Ok(None);
            }
            let _ = chars.next();
            out.data_mut().try_push_str(alias)?;
        } else {
            if c.len_utf8() > remaining {
                return Ok(None);
            }
            if c == '%' && chars.peek() == Some(&'%') {
                let _ = chars.next();
            }
            out.data_mut().try_push(c)?;
        }
    }
    Ok(Some(out))
}

fn strip_comment(line: &str) -> &str {
    let mut in_quotes = false;
    let comment = line.split_once(|c: char| {
        if c == '"' {
            in_quotes = !in_quotes;
        }
        c == '#' && !in_quotes
    });
    comment.map_or(line, |(prefix, _)| prefix)
}

fn split_directive(line: &str) -> Option<(&str, &str)> {
    let i = line.find(|c: char| c.is_ascii_whitespace() || c == '=').unwrap_or(line.len());
    if i == 0 {
        return None;
    }
    let key = line.get(..i)?;
    let mut rest = line.get(i..)?.trim_start();
    if let Some(after_eq) = rest.strip_prefix('=') {
        rest = after_eq.trim_start();
    }
    Some((key, rest))
}

fn unquote(s: &str) -> &str {
    s.strip_prefix('"').and_then(|inner| inner.strip_suffix('"')).unwrap_or(s)
}

fn split_ssh_tokens<'a>(raw: &str) -> Result<List<'a, Text<'a>>, AllocFailure>
using alloc: Alloc<'a> {
    let mut out = List::new();
    // Each token is nonempty and consumes disjoint input, bounding both count and bytes.
    if raw.len() > MAX_LINE_BYTES {
        return Ok(out);
    }
    let mut cur = Text::guard(blaze_own::cap::String::new());
    let mut in_quotes = false;
    for ch in raw.chars() {
        if ch == '"' {
            in_quotes = !in_quotes;
        } else if ch.is_whitespace() && !in_quotes {
            if !cur.is_empty() {
                let empty = Text::guard(blaze_own::cap::String::new());
                out.try_push(core::mem::replace(&mut cur, empty))?;
            }
        } else {
            cur.data_mut().try_push(ch)?;
        }
    }
    if in_quotes {
        return Ok(List::new());
    }
    if !cur.is_empty() {
        out.try_push(cur)?;
    }
    Ok(out)
}

#[test]
fn invalid_aliases_and_directives_never_reach_resolved_fields() {
    let alloc = blaze_own::testing::heap().alloc();
    let cfg = parse_config(
        "Include \"bad\tpath\"\nHost *\n User ops\n IdentityFile \"bad\tkey\"\n HostName user@host\n",
        ConfigLimits::SHIPPED,
        alloc,
    );
    assert!(cfg.includes.is_empty());
    for alias in ["a\0b", "a\rb", "a\nb", "a\tb", "user@host", "a,b", "-option"] {
        let Ok(host) = (with alloc = alloc { cfg.resolve(alias) }) else { panic!("allocation") };
        assert!(host.alias.is_empty() && host.user.is_none());
    }
    let Ok(host) = (with alloc = alloc { cfg.resolve("api") }) else { panic!("allocation") };
    assert!(host.identity_files.is_empty() && host.hostname.is_none());
    assert_eq!(host.user.as_ref().map(|u| u.as_str()), Some("ops"));
}

#[test]
fn proxy_jump_checks_each_user_host_and_port() {
    assert!(valid_jump_chain("ssh://ops@relay:22,admin@[::1]:2222,db"));
    assert!(valid_jump_chain("SSH://relay:22/,admin@[fe80::1%en0]:2222"));
    assert!(!valid_jump_chain("[fe80::1%]:22"));
    for bad in ["relay,-option", "ops@-option", "jump,,db", "@db", "u@v@db", "db:0",
        "db:65536", "db:", "[bad]:22", "db/path", "relay,db\0"] {
        assert!(!valid_jump_chain(bad));
    }
    let alloc = blaze_own::testing::heap().alloc();
    let cfg = parse_config("Host *\n ProxyJump relay,-option", ConfigLimits::SHIPPED, alloc);
    let Ok(host) = (with alloc = alloc { cfg.resolve("api") }) else { panic!("allocation") };
    assert!(host.proxy_jump.is_none());
}
