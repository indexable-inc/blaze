//! Parsing of Git references, `HEAD`, `packed-refs`, `.git/config`, `logs/refs/stash`,
//! worktree pointers (`gitdir:` / `commondir`), and in-progress operation state (`git_state`).

#![blaze::sans_io]

use blaze_git_fetch::Oid;
use blaze_memchr::{memchr, memchr_iter};
use blaze_own::{Alloc, cap::String};

use crate::{
    ErrorKind, GitError, GitFile, RepoState,
    guarded::{Guarded, guard},
};

/// Parsed content of `.git/HEAD`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HeadFile<'a> {
    /// Symbolic ref (`ref: refs/heads/main`), path trimmed of whitespace.
    Symbolic(&'a str),
    /// Detached commit OID.
    Detached(Oid),
}

/// Parse `.git/HEAD` bytes.
pub fn parse_head(bytes: &[u8]) -> Result<HeadFile<'_>, GitError> {
    parse_ref(bytes, GitFile::Head)
}

/// Parse a loose ref file (either 40-hex OID or symbolic `ref: ...`).
pub fn parse_loose_ref(bytes: &[u8]) -> Result<HeadFile<'_>, GitError> {
    parse_ref(bytes, GitFile::Ref)
}

fn parse_ref(bytes: &[u8], file: GitFile) -> Result<HeadFile<'_>, GitError> {
    let malformed = |at| GitError { file, at, kind: ErrorKind::Malformed };
    let text = core::str::from_utf8(bytes).map_err(|e| malformed(crate::offset(e.valid_up_to())))?;
    let trimmed = text.strip_suffix("\r\n").or_else(|| text.strip_suffix('\n')).unwrap_or(text);
    if let Some(target) = trimmed.strip_prefix("ref:") {
        let ref_name = target.trim_start_matches(|c| c == ' ' || c == '\t');
        if !valid_ref_name(ref_name.as_bytes()) {
            return Err(malformed(4));
        }
        return Ok(HeadFile::Symbolic(ref_name));
    }
    if trimmed.len() != 40 {
        return Err(malformed(0));
    }
    Oid::parse_hex(trimmed.as_bytes()).filter(|oid| *oid != crate::storage::ZERO_OID)
        .map(HeadFile::Detached).ok_or_else(|| malformed(0))
}

/// Validate Git ref syntax, including one-level names such as HEAD.
pub fn ref_name_safe(name: &str) -> bool {
    crate::valid_worktree_path(name.as_bytes())
        && name != "@"
        && !name.contains("..")
        && !name.contains("@{")
        && !name.bytes().any(|b| b <= b' ' || b == 127 || b"~^?*[".contains(&b))
        && name.split('/').all(|part| !part.starts_with('.') && !part.ends_with(".lock"))
}

pub(crate) fn valid_ref_name(name: &[u8]) -> bool {
    name.starts_with(b"refs/") && core::str::from_utf8(name).is_ok_and(ref_name_safe)
}

/// Parse a `.git` file pointing to a worktree/submodule gitdir (`gitdir: <path>`).
pub fn parse_gitdir_file(bytes: &[u8]) -> Result<&str, GitError> {
    let text = core::str::from_utf8(bytes)
        .map_err(|e| GitError {
            file: GitFile::GitPointer,
            at: crate::offset(e.valid_up_to()),
            kind: ErrorKind::Malformed,
        })?;
    let first = text.strip_suffix("\r\n").or_else(|| text.strip_suffix('\n')).unwrap_or(text);
    let target = first
        .strip_prefix("gitdir:")
        .map(|s| s.trim_start_matches(|c| c == ' ' || c == '\t'))
        .filter(|s| !s.is_empty() && s.len() <= crate::MAX_PATH_BYTES && !s.bytes().any(|b| matches!(b, 0 | b'\r' | b'\n')))
        .ok_or(GitError { file: GitFile::GitPointer, at: 0, kind: ErrorKind::Malformed })?;
    Ok(target)
}

pub(crate) fn packed_record(line: &[u8]) -> Option<(Oid, &str)> {
    let name = line.get(41..)?;
    if line.get(40) != Some(&b' ') || !valid_ref_name(name) {
        return None;
    }
    let oid = Oid::parse_hex(line.get(..40)?)?;
    if oid == crate::storage::ZERO_OID {
        return None;
    }
    Some((oid, core::str::from_utf8(name).ok()?))
}

/// Look up `ref_name` in `.git/packed-refs` bytes using SIMD newline scanning.
pub fn lookup_packed_ref(packed_refs: &[u8], ref_name: &str) -> Option<Oid> {
    let target = ref_name.as_bytes();
    for line in crate::metadata_lines(packed_refs) {
        if !matches!(line.first().copied(), Some(b'#' | b'^'))
            && line.get(40) == Some(&b' ') && line.get(41..) == Some(target)
        {
            return packed_record(line).map(|(oid, _)| oid);
        }
    }
    None
}

/// Find a tag name in `packed-refs` whose direct OID or peeled `^<oid>` matches `target_oid`.
///
/// Returns the tag short name (stripped of `refs/tags/`).
pub fn find_packed_tag_for_oid<'p>(packed_refs: &'p [u8], target_oid: Oid) -> Option<&'p str> {
    let mut last_tag = None;
    for line in crate::metadata_lines(packed_refs) {
        let previous = last_tag.take();
        if let Some(peeled) = line.strip_prefix(b"^") {
            if peeled.len() == 40 && Oid::parse_hex(peeled) == Some(target_oid) && previous.is_some() {
                return previous;
            }
        } else if let Some((oid, name)) = packed_record(line) {
            last_tag = name.strip_prefix("refs/tags/");
            if oid == target_oid && last_tag.is_some() {
                return last_tag;
            }
        }
    }
    None
}

/// Count stash entries in `logs/refs/stash` using SIMD newline scanning.
pub fn count_stashes(stash_log: &[u8]) -> u32 {
    if stash_log.is_empty() {
        return 0;
    }
    let mut count = 0u32;
    let mut start = 0usize;
    for nl in memchr_iter(b'\n', stash_log) {
        if nl > start {
            count = count.saturating_add(1);
        }
        start = nl + 1;
    }
    if start < stash_log.len() {
        count = count.saturating_add(1);
    }
    count
}

/// Relevant subset of `.git/config` for Starship prompt and status computation.
pub struct RepoConfig<'a> {
    pub filemode: bool,
    pub bare: bool,
    pub autocrlf: AutoCrlf,
    /// Configured upstream remote for the queried branch (`[branch "<name>"] remote = ...`).
    pub branch_remote: Option<Guarded<'a, String>>,
    /// Configured upstream merge ref for the queried branch (`[branch "<name>"] merge = ...`).
    pub branch_merge: Option<Guarded<'a, String>>,
    /// Optional `core.excludesfile` path if set in repo config.
    pub excludes_file: Option<Guarded<'a, String>>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AutoCrlf {
    False,
    True,
    Input,
}

impl<'a> RepoConfig<'a> {
    pub fn default_config() -> RepoConfig<'a> {
        RepoConfig {
            filemode: true,
            bare: false,
            autocrlf: AutoCrlf::False,
            branch_remote: None,
            branch_merge: None,
            excludes_file: None,
        }
    }

    /// Resolve the local tracking ref path (e.g. `refs/remotes/origin/main`) and display
    /// `(remote, short_branch)` from `[branch "<current>"]` settings.
    pub fn upstream_ref(&self, alloc: Alloc<'a>) -> Option<UpstreamRef<'a>> {
        let remote = self.branch_remote.as_ref()?.0.as_str();
        let merge = self.branch_merge.as_ref()?.0.as_str();
        if !valid_ref_name(merge.as_bytes()) || (remote != "." && !ref_name_safe(remote)) {
            return None;
        }
        let short_branch = merge.strip_prefix("refs/heads/").unwrap_or(merge);
        with alloc = alloc {
            let ref_path = if remote != "." && merge.starts_with("refs/heads/") {
                let mut s = guard(String::from_str("refs/remotes/"), alloc);
                s.0.push_str(remote);
                s.0.push('/');
                s.0.push_str(short_branch);
                s
            } else {
                config_string(merge)
            };
            if !valid_ref_name(ref_path.0.as_str().as_bytes()) {
                return None;
            }
            Some(UpstreamRef {
                remote: config_string(remote),
                branch: config_string(short_branch),
                ref_path,
            })
        }
    }
}

/// Resolved upstream tracking reference.
pub struct UpstreamRef<'a> {
    pub remote: Guarded<'a, String>,
    pub branch: Guarded<'a, String>,
    pub ref_path: Guarded<'a, String>,
}

fn config_string<'a>(value: &str) -> Guarded<'a, String> using alloc: Alloc<'a> {
    guard(String::from_str(value), alloc)
}

/// Parse `.git/config` in a single pass, extracting `[core]` settings and `[branch "<branch>"]`.
pub fn parse_config<'a>(bytes: &[u8], branch: Option<&str>, alloc: Alloc<'a>) -> RepoConfig<'a> {
    with alloc = alloc {
        parse_config_inner(bytes, branch)
    }
}

fn parse_config_inner<'a>(bytes: &[u8], branch: Option<&str>) -> RepoConfig<'a> using alloc: Alloc<'a> {
    let mut cfg = RepoConfig::default_config();

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Section {
        Other,
        Core,
        TargetBranch,
    }
    let mut section = Section::Other;

    for line in crate::metadata_lines(bytes) {
        let line = trim_ws(line);
        if matches!(line.first().copied(), None | Some(b'#' | b';')) {
            continue;
        }

        if let Some(rest) = line.strip_prefix(b"[") {
            section = Section::Other;
            let Some(header) = memchr(b']', rest).and_then(|close| rest.get(..close)) else {
                continue;
            };
            let header = trim_ws(header);
            if header.eq_ignore_ascii_case(b"core") {
                section = Section::Core;
            } else if branch.is_some_and(|name| parse_branch_section(header) == Some(name.as_bytes())) {
                section = Section::TargetBranch;
            }
            continue;
        }

        if section == Section::Other {
            continue;
        }

        let mut fields = line.splitn(2, |&byte| byte == b'=');
        let (Some(key), Some(value)) = (fields.next(), fields.next()) else {
            continue;
        };
        let key = trim_ws(key);
        let val = strip_config_value(value);

        match section {
            Section::Core => {
                if key.eq_ignore_ascii_case(b"filemode") {
                    if let Some(b) = parse_bool(val) {
                        cfg.filemode = b;
                    }
                } else if key.eq_ignore_ascii_case(b"bare") {
                    if let Some(b) = parse_bool(val) {
                        cfg.bare = b;
                    }
                } else if key.eq_ignore_ascii_case(b"autocrlf") {
                    if val.eq_ignore_ascii_case(b"input") {
                        cfg.autocrlf = AutoCrlf::Input;
                    } else if let Some(b) = parse_bool(val) {
                        cfg.autocrlf = if b { AutoCrlf::True } else { AutoCrlf::False };
                    }
                } else if key.eq_ignore_ascii_case(b"excludesfile") {
                    cfg.excludes_file = config_path(val);
                }
            }
            Section::TargetBranch => {
                if key.eq_ignore_ascii_case(b"remote") {
                    cfg.branch_remote = config_path(val);
                } else if key.eq_ignore_ascii_case(b"merge") {
                    cfg.branch_merge = config_path(val);
                }
            }
            Section::Other => {}
        }
    }

    cfg
}

fn config_path<'a>(val: &[u8]) -> Option<Guarded<'a, String>> using alloc: Alloc<'a> {
    if val.is_empty() || val.len() > crate::MAX_PATH_BYTES || val.contains(&0) {
        return None;
    }
    match core::str::from_utf8(val) {
        Ok(s) => Some(config_string(s)),
        Err(_) => None,
    }
}

fn parse_branch_section(header: &[u8]) -> Option<&[u8]> {
    if !header.get(..6)?.eq_ignore_ascii_case(b"branch") {
        return None;
    }
    trim_ws(header.get(6..)?).strip_prefix(b"\"")?.strip_suffix(b"\"")
}

fn trim_ws(mut b: &[u8]) -> &[u8] {
    while let Some((&first, rest)) = b.split_first() {
        if first == b' ' || first == b'\t' {
            b = rest;
        } else {
            break;
        }
    }
    while let Some((&last, rest)) = b.split_last() {
        if last == b' ' || last == b'\t' {
            b = rest;
        } else {
            break;
        }
    }
    b
}

/// Strip inline comments (`#` or `;` outside quotes) and surrounding quotes from a config value.
fn strip_config_value(raw: &[u8]) -> &[u8] {
    let mut in_quotes = false;
    let mut escaped = false;
    let mut end = raw.len();
    for (i, &b) in raw.iter().enumerate() {
        if escaped {
            escaped = false;
            continue;
        }
        match b {
            b'\\' if in_quotes => escaped = true,
            b'"' => in_quotes = !in_quotes,
            b'#' | b';' if !in_quotes => {
                end = i;
                break;
            }
            _ => {}
        }
    }
    let trimmed = trim_ws(raw.get(..end).unwrap_or(raw));
    trimmed.strip_prefix(b"\"").and_then(|s| s.strip_suffix(b"\"")).unwrap_or(trimmed)
}

fn parse_bool(val: &[u8]) -> Option<bool> {
    if val.eq_ignore_ascii_case(b"true")
        || val.eq_ignore_ascii_case(b"yes")
        || val.eq_ignore_ascii_case(b"on")
        || val == b"1"
    {
        Some(true)
    } else if val.eq_ignore_ascii_case(b"false")
        || val.eq_ignore_ascii_case(b"no")
        || val.eq_ignore_ascii_case(b"off")
        || val == b"0"
    {
        Some(false)
    } else {
        None
    }
}

/// Marker files inspected to determine [`RepoState`].
#[derive(Clone, Copy, Default)]
pub struct StateFiles<'a> {
    pub rebase_merge_msgnum: Option<&'a [u8]>,
    pub rebase_merge_end: Option<&'a [u8]>,
    pub rebase_merge_interactive: bool,
    pub rebase_apply_rebasing: bool,
    pub rebase_apply_applying: bool,
    pub rebase_apply_next: Option<&'a [u8]>,
    pub rebase_apply_last: Option<&'a [u8]>,
    pub merge_head: bool,
    pub cherry_pick_head: bool,
    pub revert_head: bool,
    pub bisect_log: bool,
}

/// A rebase/am progress counter (`msgnum`, `end`, `next`, `last`). `Ok(None)` when the file does
/// not exist; a file that exists but is not one decimal line is an error naming it (it used to
/// read as "no counter").
fn parse_u32_line(bytes: Option<&[u8]>) -> Result<Option<u32>, GitError> {
    let Some(bytes) = bytes else {
        return Ok(None);
    };
    core::str::from_utf8(bytes)
        .ok()
        .and_then(|text| text.trim().parse::<u32>().ok())
        .map(Some)
        .ok_or(GitError { file: GitFile::RepoStateFile, at: 0, kind: ErrorKind::Malformed })
}

/// Determine the repository's active operation state in Git's exact precedence order. A
/// progress counter file that exists but does not hold a number is an error.
pub fn detect_repo_state(files: &StateFiles<'_>) -> Result<RepoState, GitError> {
    if files.rebase_merge_msgnum.is_some()
        || files.rebase_merge_end.is_some()
        || files.rebase_merge_interactive
    {
        return Ok(RepoState::Rebase {
            interactive: files.rebase_merge_interactive,
            step: parse_u32_line(files.rebase_merge_msgnum)?,
            total: parse_u32_line(files.rebase_merge_end)?,
        });
    }
    if files.rebase_apply_rebasing
        || files.rebase_apply_applying
        || files.rebase_apply_next.is_some()
        || files.rebase_apply_last.is_some()
    {
        let step = parse_u32_line(files.rebase_apply_next)?;
        let total = parse_u32_line(files.rebase_apply_last)?;
        return Ok(if files.rebase_apply_rebasing {
            RepoState::Rebase { interactive: false, step, total }
        } else if files.rebase_apply_applying {
            RepoState::Am { step, total }
        } else {
            RepoState::AmOrRebase { step, total }
        });
    }
    Ok(if files.merge_head {
        RepoState::Merge
    } else if files.cherry_pick_head {
        RepoState::CherryPick
    } else if files.revert_head {
        RepoState::Revert
    } else if files.bisect_log {
        RepoState::Bisect
    } else {
        RepoState::Clean
    })
}

#[cfg(test)]
mod tests {
    use super::{StateFiles, detect_repo_state};
    use crate::{ErrorKind, GitFile, RepoState};

    #[test]
    fn ref_records_require_complete_names_and_oids() {
        for name in [
            "/refs/a", "refs//a", "refs/a..b", "refs/a.lock/b", "refs/a.lock", "refs/a.",
            "refs/.git/a", "refs/a\\b", "refs/a\0b", "refs/a@{b", "refs/a:b", "refs/a b",
        ] {
            assert!(!super::ref_name_safe(name));
        }
        assert!(super::parse_head(b"ref: refs/heads/a.b\r\n").is_ok());
        assert!(super::parse_head(b"ref: config\n").is_err());
        assert!(super::parse_head(&[b'0'; 40]).is_err());
        assert!(super::packed_record(b"0000000000000000000000000000000000000000 refs/heads/a").is_none());
        assert!(super::parse_loose_ref(b"ref: refs/heads/a\nextra").is_err());
        assert!(super::parse_gitdir_file(b"gitdir: ../repo/.git\n").is_ok());
        assert!(super::parse_gitdir_file(b"gitdir: repo\0extra").is_err());
        let packed = b"1111111111111111111111111111111111111111 refs/tags/a\n^2222222222222222222222222222222222222222x";
        assert_eq!(super::find_packed_tag_for_oid(packed, super::Oid([0x22; 20])), None);
        assert_eq!(super::find_packed_tag_for_oid(&packed[..packed.len() - 1], super::Oid([0x22; 20])), Some("a"));
    }

    /// Class: a state file that exists but cannot be read as its format is an error naming it,
    /// not "absent". Removing the cause (a numeric line, or no file) removes the error.
    #[test]
    fn corrupt_rebase_counters_are_errors() {
        let ok = StateFiles { rebase_apply_next: Some(b"3\n"), rebase_apply_last: Some(b"7\n"), ..StateFiles::default() };
        assert_eq!(
            detect_repo_state(&ok),
            Ok(RepoState::AmOrRebase { step: Some(3), total: Some(7) })
        );
        let absent = StateFiles { rebase_apply_rebasing: true, ..StateFiles::default() };
        assert_eq!(
            detect_repo_state(&absent),
            Ok(RepoState::Rebase { interactive: false, step: None, total: None })
        );
        let corrupt = StateFiles { rebase_apply_next: Some(b"three\n"), ..StateFiles::default() };
        let err = detect_repo_state(&corrupt).unwrap_err();
        assert_eq!((err.file, err.kind), (GitFile::RepoStateFile, ErrorKind::Malformed));
        let corrupt_merge = StateFiles { rebase_merge_end: Some(b"\xff"), ..StateFiles::default() };
        assert!(detect_repo_state(&corrupt_merge).is_err());
    }
}
