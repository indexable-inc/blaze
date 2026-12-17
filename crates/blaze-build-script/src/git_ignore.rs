//! Git's per-checkout ignore rules, sans-IO.
//!
//! The matcher deliberately stops at the checkout's own `.gitignore` files and the served
//! repository's `info/exclude`. A bare `git status` may also consult the machine's
//! `core.excludesFile` and `~/.config/git/ignore`, but those are machine facts and would make a
//! script's answer depend on who served the same checkout. The served answer therefore follows
//! the checkout-only subset by design.

use blaze_own::Alloc;
use blaze_own::cap::BTreeMap;

use crate::git::{GitFiles, Refused, join};
use crate::guarded::{Guarded, GuardedString, Scratch, guard};

/// One rule of an ignore file, parsed once.
struct Rule<'a> {
    negated: bool,
    only_directory: bool,
    pattern: Scratch<'a, u8>,
}

type Folders<'a> = BTreeMap<GuardedString<'a>, Scratch<'a, Rule<'a>>>;

/// The ignore rules of one status computation (E2, 2026-11-20): `info/exclude` and each folder's
/// `.gitignore`, every file read through [`GitFiles::read`] and parsed on its first ask, then
/// asked of every path below it. Before, each path asked read `info/exclude` and every
/// `.gitignore` from the root down again (tempo's edit: 11% of the command's opens), so n
/// untracked paths in one folder read its `.gitignore` n times; now once.
///
/// git's precedence is unchanged: `info/exclude` first, then each `.gitignore` from the root
/// down to the path's folder, a later file overriding an earlier one and, within a file, the
/// last matching line winning. A missing file is still asked (the reader records the absence)
/// and kept as no rule. Held for one computation only: it is never a cache between commands.
pub(crate) struct Ignores<'a> {
    /// `info/exclude`'s rules; `None` until first asked.
    exclude: Option<Scratch<'a, Rule<'a>>>,
    /// Each folder's `.gitignore` rules (empty: absent, or no rule), by the folder's path from
    /// the worktree's root (`""` the root), sorted by bytes.
    folders: Guarded<'a, Folders<'a>>,
    /// The ignore files read (a file absent counts): what the tests count.
    pub(crate) files_read: u32,
}

impl<'a> Ignores<'a> {
    pub(crate) fn new() -> Self using alloc: Alloc<'a> {
        Ignores { exclude: None, folders: guard(BTreeMap::new(), alloc), files_read: 0 }
    }

    /// The rules of the file `path`, read and parsed.
    fn parse(&mut self, path: &str, files: &mut impl GitFiles) -> Scratch<'a, Rule<'a>> using alloc: Alloc<'a> {
        let mut bytes = Scratch::new();
        let mut rules = Scratch::new();
        self.files_read = self.files_read.saturating_add(1);
        if files.read(path, &mut bytes) {
            for line in lines(&bytes) {
                if let Some((negated, pattern, only_directory)) = rule(line) {
                    let mut owned = Scratch::with_capacity(pattern.len());
                    owned.extend_from_slice(pattern);
                    rules.push(Rule { negated, only_directory, pattern: owned });
                }
            }
        }
        rules
    }

    /// A lookup never shifts previously cached folders, even when incremental
    /// status visits them in reverse order.
    fn folder_rule(&mut self, work: &str, base: &str, path: &str, directory: bool, files: &mut impl GitFiles) -> Result<Option<bool>, Refused> using alloc: Alloc<'a> {
        if let Some(rules) = self.folders.0.get(base) {
            return last_of(rules, base, path, directory);
        }
        let ignore = join(&join(work, base).0, ".gitignore");
        let rules = self.parse(&ignore.0, files);
        let result = last_of(&rules, base, path, directory)?;
        drop(self.folders.0.insert(GuardedString::from_str(base), rules));
        Ok(result)
    }

    /// Whether `path` (from the worktree's root) is ignored by the repository's served ignore
    /// files, in git's precedence (the type's docs).
    pub(crate) fn ignored(&mut self, work: &str, common: &str, path: &str, directory: bool, files: &mut impl GitFiles) -> Result<bool, Refused> using alloc: Alloc<'a> {
        let mut answer = false;
        if self.exclude.is_none() {
            let info = join(common, "info/exclude");
            let rules = self.parse(&info.0, files);
            self.exclude = Some(rules);
        }
        if let Some(rules) = &self.exclude {
            answer = last_of(rules, "", path, directory)?.unwrap_or(false);
        }
        let parent = path.rsplit_once('/').map_or("", |(base, _)| base);
        // The root's file, then each folder down to the path's own.
        let ends = core::iter::once(0).chain(parent.match_indices('/').map(|(at, _)| at)).chain((!parent.is_empty()).then_some(parent.len()));
        for end in ends {
            let base = parent.get(..end).ok_or(Refused::QuotedPath)?;
            if let Some(value) = self.folder_rule(work, base, path, directory, files)? {
                answer = value;
            }
        }
        Ok(answer)
    }
}

/// The last rule of `rules` (one file's, relative to `base`) that matches `path`.
fn last_of(rules: &[Rule<'_>], base: &str, path: &str, directory: bool) -> Result<Option<bool>, Refused> {
    for rule in rules.iter().rev() {
        if rule.only_directory && !directory {
            continue;
        }
        if matches(&rule.pattern, base, path)? {
            return Ok(Some(!rule.negated));
        }
    }
    Ok(None)
}

/// The last rule in `text` that matches `path`, relative to `base` (the rule table's tests).
#[cfg(test)]
pub(crate) fn last(text: &[u8], base: &str, path: &str, directory: bool) -> Option<bool> {
    let mut answer = None;
    for line in lines(text) {
        let Some((negated, pattern, only_directory)) = rule(line) else { continue };
        if only_directory && !directory {
            continue;
        }
        if matches(pattern, base, path).expect("table row within ignore match budget") {
            answer = Some(!negated);
        }
    }
    answer
}

fn lines(text: &[u8]) -> impl Iterator<Item = &[u8]> {
    text.strip_prefix(b"\xef\xbb\xbf").unwrap_or(text).split(|byte| *byte == b'\n')
}

fn rule(line: &[u8]) -> Option<(bool, &[u8], bool)> {
    let mut line = line.strip_suffix(b"\r").unwrap_or(line);
    while let Some(prefix) = line.strip_suffix(b" ") {
        if prefix.iter().rev().take_while(|&&b| b == b'\\').count() % 2 == 1 {
            break;
        }
        line = prefix;
    }
    if line.starts_with(b"#") {
        return None;
    }
    let mut negated = false;
    if let Some(rest) = line.strip_prefix(b"!") {
        negated = true;
        line = rest;
    } else if line.starts_with(b"\\!") {
        line = line.strip_prefix(b"\\")?;
    }
    if line.is_empty() {
        return None;
    }
    let only_directory = line.ends_with(b"/");
    if only_directory {
        line = line.strip_suffix(b"/")?;
    }
    Some((negated, line, only_directory))
}

/// The walk has already decided each ancestor. A slashless rule applies to
/// the basename alone, and cannot match the folder that supplied the rule.
pub(crate) fn matches(pattern: &[u8], base: &str, path: &str) -> Result<bool, Refused> {
    let relative = if base.is_empty() {
        path
    } else {
        let Some(rest) = path.strip_prefix(base).and_then(|rest| rest.strip_prefix('/')) else {
            return Ok(false);
        };
        rest
    };
    if pattern.contains(&b'/') {
        let pattern = pattern.strip_prefix(b"/").unwrap_or(pattern);
        path_match(pattern, relative.as_bytes(), &mut Budget::new(pattern, relative.as_bytes()))
    } else {
        let name = relative.rsplit_once('/').map_or(relative, |(_, name)| name).as_bytes();
        segment_match(pattern, name, &mut Budget::new(pattern, name))
    }
}

/// Only the latest star can require a retry. Even that can rescan a long
/// near-match many times. Charge both levels to the same linear budget and
/// refuse on exhaustion, keeping it distinct from a proven mismatch.
struct Budget(usize);

impl Budget {
    fn new(pattern: &[u8], path: &[u8]) -> Self {
        Self(pattern.len().saturating_add(path.len()).saturating_mul(64))
    }

    fn spend(&mut self, bytes: usize) -> Result<(), Refused> {
        self.0 = self.0.checked_sub(bytes).ok_or(Refused::IgnoreMatchLimit)?;
        Ok(())
    }
}

fn segment<'a>(text: &'a [u8], budget: &mut Budget) -> Result<(&'a [u8], &'a [u8]), Refused> {
    let end = text.iter().position(|byte| *byte == b'/').unwrap_or(text.len());
    budget.spend(end + 1)?;
    let (part, rest) = text.split_at_checked(end).ok_or(Refused::IgnoreMatchLimit)?;
    Ok((part, rest.strip_prefix(b"/").unwrap_or(rest)))
}

/// A middle ** consumes zero or more segments. A final ** requires
/// at least one. All other tokens consume precisely one segment here.
fn path_match(mut pattern: &[u8], mut path: &[u8], budget: &mut Budget) -> Result<bool, Refused> {
    if pattern.ends_with(b"/") {
        return Ok(false);
    }
    let mut retry = None;
    while !path.is_empty() {
        if !pattern.is_empty() {
            let (part, after) = segment(pattern, budget)?;
            // A separator consumes an unpaired escape. Paired backslashes
            // still match literal backslashes in the directory name.
            let part = if !after.is_empty() && part.iter().rev().take_while(|&&b| b == b'\\').count() % 2 == 1 {
                part.strip_suffix(b"\\").ok_or(Refused::IgnoreMatchLimit)?
            } else {
                part
            };
            if part == b"**" {
                if after.is_empty() {
                    return Ok(true);
                }
                retry = Some((after, path));
                pattern = after;
                continue;
            }
            let (name, next) = segment(path, budget)?;
            if segment_match(part, name, budget)? {
                pattern = after;
                path = next;
                continue;
            }
        }
        let Some((after, from)) = retry else { return Ok(false) };
        let (_, next) = segment(from, budget)?;
        retry = Some((after, next));
        path = next;
        pattern = after;
    }
    Ok(pattern.is_empty())
}

/// Bytewise, including on UTF-8 paths. No byte position indexes a str.
fn segment_match(mut pattern: &[u8], mut path: &[u8], budget: &mut Budget) -> Result<bool, Refused> {
    let mut retry = None;
    while let Some((&byte, rest)) = path.split_first() {
        budget.spend(1)?;
        if let Some((&token, after)) = pattern.split_first() {
            let next = match token {
                b'*' => {
                    retry = Some((after, path));
                    pattern = after;
                    continue;
                }
                b'?' => Some(after),
                b'\\' => after.strip_prefix(&[byte]),
                b'[' => class(after, byte, budget)?,
                literal => (literal == byte).then_some(after),
            };
            if let Some(next) = next {
                pattern = next;
                path = rest;
                continue;
            }
        }
        let Some((after, from)) = retry else { return Ok(false) };
        let Some((_, next)) = from.split_first() else { return Ok(false) };
        path = next;
        retry = Some((after, path));
        pattern = after;
    }
    budget.spend(pattern.len())?;
    Ok(pattern.iter().all(|byte| *byte == b'*'))
}

fn class<'a>(mut body: &'a [u8], byte: u8, budget: &mut Budget) -> Result<Option<&'a [u8]>, Refused> {
    let negated = matches!(body.first(), Some(b'!' | b'^'));
    if negated {
        let Some((_, rest)) = body.split_first() else { return Ok(None) };
        body = rest;
    }
    let mut first = true;
    let mut found = false;
    while let Some((&head, tail)) = body.split_first() {
        budget.spend(1)?;
        if !first && head == b']' {
            return Ok((found != negated).then_some(tail));
        }
        first = false;
        if let Some(name) = body.strip_prefix(b"[:") {
            let end = name.iter().position(|b| *b == b']').unwrap_or(name.len());
            budget.spend(end)?;
            if end == name.len() {
                return Ok(None);
            }
            let Some((class_name, rest)) = name.split_at_checked(end) else { return Ok(None) };
            found |= match class_name {
                b"alnum:" => byte.is_ascii_alphanumeric(),
                b"alpha:" => byte.is_ascii_alphabetic(),
                b"blank:" => matches!(byte, b' ' | b'\t'),
                b"cntrl:" => byte.is_ascii_control(),
                b"digit:" => byte.is_ascii_digit(),
                b"graph:" => byte.is_ascii_graphic(),
                b"lower:" => byte.is_ascii_lowercase(),
                b"print:" => byte.is_ascii_graphic() || byte == b' ',
                b"punct:" => byte.is_ascii_punctuation(),
                b"space:" => byte.is_ascii_whitespace() || byte == 11,
                b"upper:" => byte.is_ascii_uppercase(),
                b"xdigit:" => byte.is_ascii_hexdigit(),
                _ => return Ok(None),
            };
            let Some(next) = rest.strip_prefix(b"]") else { return Ok(None) };
            body = next;
        } else {
            let Some((&low, after)) = body.strip_prefix(b"\\").unwrap_or(body).split_first() else {
                return Ok(None);
            };
            if after.starts_with(b"-") && after.get(1) != Some(&b']') {
                let Some(high) = after.strip_prefix(b"-") else { return Ok(None) };
                let Some((&high, rest)) = high.strip_prefix(b"\\").unwrap_or(high).split_first() else {
                    return Ok(None);
                };
                // Git tests the first literal before interpreting the dash.
                found |= byte == low || (low < byte && byte <= high);
                body = rest;
            } else {
                found |= low == byte;
                body = after;
            }
        }
    }
    Ok(None)
}

#[cfg(test)]
mod tests {
    use super::last;

    #[test]
    fn gitignore_rules_match_the_table() {
        let rows = [
            ("# comment\n\n*.tmp", "a.tmp", false, true),
            ("*.tmp", "dir/a.tmp", false, true),
            ("/a.tmp", "dir/a.tmp", false, false),
            ("/a.tmp", "a.tmp", false, true),
            ("build/", "build", true, true),
            ("build/", "build/file", false, false),
            ("a/**/b", "a/b", false, true),
            ("a/**/b", "a/x/y/b", false, true),
            ("abc/**", "abc", true, false),
            ("abc/**", "abc/x", false, true),
            ("**/cache", "cache", true, true),
            ("**/cache", "a/cache", true, true),
            ("file[0-9]", "file7", false, true),
            ("file?", "file7", false, true),
            (r"foo\ bar", "foo bar", false, true),
            (r"foo\/bar", "foo/bar", false, true),
            (r"foo\\/bar", r"foo\/bar", false, true),
            (r"foo\\/", r"foo\", true, true),
            ("[z-a]", "z", false, true),
            (r"\#literal", "#literal", false, true),
            ("*.log\n!important.log", "important.log", false, false),
        ];
        for (patterns, path, directory, expected) in rows {
            assert_eq!(last(patterns.as_bytes(), "", path, directory).unwrap_or(false), expected, "{patterns:?} {path:?}");
        }
    }

    #[test]
    fn later_lines_override_earlier_lines() {
        assert_eq!(last(b"*.tmp\n!important.tmp", "", "important.tmp", false), Some(false));
        assert_eq!(last(b"!important.tmp\n*.tmp", "", "important.tmp", false), Some(true));
    }
}
