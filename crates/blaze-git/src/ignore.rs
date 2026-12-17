//! Sans-IO `.gitignore` and `info/exclude` rule parser and matcher (`gitignore(5)`).
//!
//! Pre-parses each ignore file once into compact rules in the caller's allocator and matches
//! paths with zero allocations. Supports negation (`!`), directory-only rules (trailing `/`),
//! anchored rules (leading or interior `/`), `**` double-star globs, `*`, `?`, `[a-z]` / `[!a-z]`
//! character classes, backslash escaping, and trailing-space trimming.

#![blaze::sans_io]

use blaze_memchr::memchr;
use blaze_own::{Alloc, cap::{String, Vec}, planted::Planted};

use crate::guarded::{Guarded, Scratch, guard};
use crate::{GitStatusPlant, Limits};

/// One compiled `.gitignore` rule.
struct IgnoreRule<'a> {
    negated: bool,
    only_dir: bool,
    anchored: bool,
    /// True if the pattern contains no glob metacharacters (`*`, `?`, `[`, `\`), enabling O(1)
    /// byte-equality fast path.
    literal: bool,
    /// The pattern's bytes as written (git matches ignore patterns bytewise; need not be UTF-8).
    pattern: Scratch<'a, u8>,
}

/// Rules parsed from one `.gitignore` or `info/exclude` file, scoped to `base_dir` (`""` = root).
struct IgnoreFile<'a> {
    base_dir: Guarded<'a, String>,
    rules: Scratch<'a, IgnoreRule<'a>>,
}

/// Hierarchical ignore rule table for one status computation.
pub struct IgnoreStack<'a> {
    exclude: Option<Scratch<'a, IgnoreRule<'a>>>,
    /// Global/config excludesfile rules if supplied by driver.
    global_exclude: Option<Scratch<'a, IgnoreRule<'a>>>,
    /// Per-folder `.gitignore` files, sorted by `base_dir` bytes.
    folders: Guarded<'a, Vec<IgnoreFile<'a>>>,
    total_rules: u32,
    max_rules: u32,
    remaining_bytes: usize,
    pub rules_capped: bool,
}

impl<'a> IgnoreStack<'a> {
    pub fn new(limits: Limits, alloc: Alloc<'a>) -> IgnoreStack<'a> {
        IgnoreStack {
            exclude: None,
            global_exclude: None,
            folders: guard(Vec::new(), alloc),
            total_rules: 0,
            max_rules: limits.most_ignore_rules.min(Limits::SHIPPED.most_ignore_rules),
            remaining_bytes: Limits::SHIPPED.most_object_bytes as usize,
            rules_capped: false,
        }
    }

    pub fn set_info_exclude(&mut self, bytes: &[u8], plant: impl Planted<GitStatusPlant>) {
        let alloc = self.folders.1;
        let rules = with alloc = alloc { self.parse_rules(bytes, plant) };
        self.exclude = Some(rules);
    }

    pub fn set_global_exclude(&mut self, bytes: &[u8], plant: impl Planted<GitStatusPlant>) {
        let alloc = self.folders.1;
        let rules = with alloc = alloc { self.parse_rules(bytes, plant) };
        self.global_exclude = Some(rules);
    }

    pub fn add_folder_gitignore(
        &mut self,
        base_dir: &str,
        bytes: &[u8],
        plant: impl Planted<GitStatusPlant>,
    ) {
        if !base_dir.is_empty() && !crate::valid_entry_path(base_dir.as_bytes(), 0o040000) {
            self.rules_capped = true;
            return;
        }
        let alloc = self.folders.1;
        with alloc = alloc {
            let rules = self.parse_rules(bytes, plant);
            match self.folders.0.binary_search_by(|f| f.base_dir.0.as_bytes().cmp(base_dir.as_bytes())) {
                Ok(at) => self.folders.0[at].rules = rules,
                Err(at) => {
                    if rules.is_empty() {
                        return;
                    }
                    if base_dir.len() > self.remaining_bytes {
                        self.rules_capped = true;
                        return;
                    }
                    self.remaining_bytes -= base_dir.len();
                    self.folders.0.insert_shift(
                        at,
                        IgnoreFile {
                            base_dir: guard(String::from_str(base_dir), alloc),
                            rules,
                        },
                    );
                }
            }
        }
    }

    fn parse_rules(
        &mut self,
        bytes: &[u8],
        plant: impl Planted<GitStatusPlant>,
    ) -> Scratch<'a, IgnoreRule<'a>> using alloc: Alloc<'a> {
        let mut out = Scratch::new();
        for line in crate::metadata_lines(bytes) {
            if line.len() > self.remaining_bytes {
                self.rules_capped = true;
                break;
            }
            self.remaining_bytes -= line.len();
            if let Some(rule) = parse_rule_line(line, plant) {
                if self.total_rules >= self.max_rules {
                    self.rules_capped = true;
                    break;
                }
                self.total_rules += 1;
                out.push(rule);
            }
        }
        out
    }

    /// Whether `path` (worktree-relative, `/`-separated) is ignored according to Git's precedence:
    /// global excludes -> `info/exclude` -> root `.gitignore` -> ... -> parent `.gitignore`.
    /// Within each file, the last matching rule wins.
    pub fn is_ignored(&self, path: &str, is_dir: bool) -> bool {
        let mut ignored = false;

        for rules in [&self.global_exclude, &self.exclude].into_iter().flatten() {
            if let Some(val) = eval_rules(rules, "", path, is_dir) {
                ignored = val;
            }
        }

        // Root first, then each directory prefix in increasing order of precedence.
        for end in core::iter::once(0).chain(blaze_memchr::memchr_iter(b'/', path.as_bytes())) {
            let base = &path[..end];
            if let Ok(idx) = self.folders.0.binary_search_by(|f| f.base_dir.0.as_bytes().cmp(base.as_bytes()))
            {
                if let Some(val) = eval_rules(&self.folders.0[idx].rules, base, path, is_dir) {
                    ignored = val;
                }
            }
        }
        ignored
    }
}

fn eval_rules(rules: &[IgnoreRule<'_>], base: &str, path: &str, is_dir: bool) -> Option<bool> {
    let rel = if base.is_empty() {
        path
    } else {
        path.strip_prefix(base)?.strip_prefix('/')?
    };
    let mut matched = None;
    for rule in rules {
        if rule.only_dir && !is_dir {
            continue;
        }
        if rule_matches(rule, rel) {
            matched = Some(!rule.negated);
        }
    }
    matched
}

fn parse_rule_line<'a>(
    raw: &[u8],
    plant: impl Planted<GitStatusPlant>,
) -> Option<IgnoreRule<'a>> using alloc: Alloc<'a> {
    // Strip UTF-8 BOM on line 1 if present.
    let raw = raw.strip_prefix(&[0xef, 0xbb, 0xbf]).unwrap_or(raw);
    if raw.is_empty() || raw[0] == b'#' {
        return None;
    }
    // Trim unescaped trailing spaces.
    let mut end = raw.len();
    while end > 0 && raw[end - 1] == b' ' {
        let mut backslashes = 0usize;
        let mut k = end - 1;
        while k > 0 && raw[k - 1] == b'\\' {
            backslashes += 1;
            k -= 1;
        }
        if backslashes % 2 == 1 {
            break;
        }
        end -= 1;
    }
    let line = &raw[..end];
    if line.is_empty() {
        return None;
    }

    let (negated, rest) = if line[0] == b'!' {
        if plant.has(GitStatusPlant::IgnoreNegation) {
            return None;
        }
        (true, &line[1..])
    } else {
        (false, line)
    };
    if rest.is_empty() {
        return None;
    }

    // Git matches ignore patterns as bytes, so a line that is not UTF-8 (a Latin-1 name, say) is
    // still a rule; it used to be dropped silently.
    let (only_dir, without_trailing) = match rest.strip_suffix(b"/") {
        Some(s) => (true, s),
        None => (false, rest),
    };
    if without_trailing.is_empty() {
        return None;
    }

    let anchored = without_trailing.contains(&b'/');
    let stripped = without_trailing.strip_prefix(b"/").unwrap_or(without_trailing);
    if stripped.is_empty() {
        return None;
    }

    let literal = !stripped.iter().any(|&b| matches!(b, b'*' | b'?' | b'[' | b'\\'));
    let mut pattern = Scratch::with_capacity(stripped.len());
    pattern.extend_from_slice(stripped);
    Some(IgnoreRule {
        negated,
        only_dir,
        anchored,
        literal,
        pattern,
    })
}

fn rule_matches(rule: &IgnoreRule<'_>, rel: &str) -> bool {
    let pat = rule.pattern.as_slice();
    let target = rel.as_bytes();
    if rule.literal {
        return if rule.anchored {
            target == pat
        } else {
            let basename = match target.iter().rposition(|&b| b == b'/') {
                Some(i) => &target[i + 1..],
                None => target,
            };
            basename == pat
        };
    }

    if rule.anchored {
        glob_match(pat, target)
    } else {
        // Non-anchored pattern without `/` matches the basename (or any component if it has `**`).
        let basename = match target.iter().rposition(|&b| b == b'/') {
            Some(i) => &target[i + 1..],
            None => target,
        };
        glob_match(pat, basename)
    }
}

/// Iterative glob matcher supporting `*`, `?`, `[...]`, `\x`, and `**` path-segment wildcards.
///
/// Bounded linear-like backtracking; never recurses on arbitrary untrusted patterns.
pub fn glob_match(pat: &[u8], text: &[u8]) -> bool {
    // Only the latest **/ needs a retry point. It can absorb every complete
    // segment that a retry of an earlier **/ could have skipped.
    let mut globstar = None;
    let mut pi = 0usize;
    let mut ti = 0usize;
    let mut star_pi: Option<usize> = None;
    let mut star_ti: usize = 0;

    while ti < text.len() {
        // Handle `**` segment wildcard.
        if pi + 1 < pat.len() && pat[pi] == b'*' && pat[pi + 1] == b'*' {
            let at_start = pi == 0 || pat[pi - 1] == b'/';
            let after = pi + 2;
            let at_end = after == pat.len() || pat[after] == b'/';
            if at_start && at_end {
                if after == pat.len() {
                    // Trailing `**` matches everything remaining.
                    return true;
                }
                // `**/` matches zero or more path segments.
                pi = after + 1;
                globstar = Some((pi, ti));
                star_pi = None;
                continue;
            }
        }

        if pi < pat.len() {
            match pat[pi] {
                b'\\' if pi + 1 < pat.len() => {
                    if text[ti] == pat[pi + 1] {
                        pi += 2;
                        ti += 1;
                        continue;
                    }
                }
                b'*' => {
                    star_pi = Some(pi);
                    star_ti = ti;
                    pi += 1;
                    continue;
                }
                b'?' if text[ti] != b'/' => {
                    pi += 1;
                    ti += 1;
                    continue;
                }
                b'[' if text[ti] != b'/' => {
                    if let Some((true, next_pi)) = match_char_class(pat, pi + 1, text[ti]) {
                        pi = next_pi;
                        ti += 1;
                        continue;
                    }
                }
                b if b == text[ti] => {
                    pi += 1;
                    ti += 1;
                    continue;
                }
                _ => {}
            }
        }

        if let Some(sp) = star_pi {
            // Single `*` never crosses `/`.
            if text[star_ti] != b'/' {
                star_ti += 1;
                ti = star_ti;
                pi = sp + 1;
                continue;
            }
        }
        if let Some((resume, start)) = globstar {
            if let Some(slash) = memchr(b'/', &text[start..]) {
                ti = start + slash + 1;
                pi = resume;
                globstar = Some((pi, ti));
                star_pi = None;
                continue;
            }
        }
        return false;
    }

    // Consume trailing `*` or `/**` or `**`.
    while pi < pat.len() {
        if pat[pi] == b'*' {
            pi += 1;
        } else if pat[pi..].starts_with(b"/**") && pi + 3 == pat.len() {
            pi += 3;
        } else {
            break;
        }
    }
    pi == pat.len()
}

fn match_char_class(pat: &[u8], mut i: usize, ch: u8) -> Option<(bool, usize)> {
    if i >= pat.len() {
        return None;
    }
    let negated = pat[i] == b'!' || pat[i] == b'^';
    if negated {
        i += 1;
    }
    let mut matched = false;
    let mut first = true;
    while i < pat.len() {
        if pat[i] == b']' && !first {
            return Some((if negated { !matched } else { matched }, i + 1));
        }
        first = false;
        let lo = if pat[i] == b'\\' && i + 1 < pat.len() {
            i += 1;
            pat[i]
        } else {
            pat[i]
        };
        if i + 2 < pat.len() && pat[i + 1] == b'-' && pat[i + 2] != b']' {
            let hi = pat[i + 2];
            if ch >= lo && ch <= hi {
                matched = true;
            }
            i += 3;
        } else {
            if ch == lo {
                matched = true;
            }
            i += 1;
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use blaze_own::planted::NoPlant;

    use super::IgnoreStack;
    use crate::Limits;

    #[test]
    fn globstar_retries_at_segment_boundaries() {
        assert!(super::glob_match(b"**/a*/**/b", b"x/abc/y/z/b"));
        assert!(super::glob_match(b"**/**/**/**/**/**/**/**/**/**/**/**/**/**/**/**/**/x", b"x"));
        assert!(!super::glob_match(b"**/a*/**/b", b"x/abc/y/zb"));
    }

    /// Class: an ignore line that is not UTF-8 is still a rule, matched bytewise as git does
    /// (it used to be dropped). `\xe9*` matches a basename whose first byte is 0xE9, the lead
    /// byte of U+9000..U+9FFF in UTF-8; the UTF-8 line `x*` beside it keeps working.
    #[test]
    fn non_utf8_ignore_lines_are_rules() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut stack = IgnoreStack::new(Limits::SHIPPED, alloc);
        stack.add_folder_gitignore("", b"\xe9*\nx*\n", NoPlant);
        assert!(stack.is_ignored("\u{9000}.txt", false), "a non-UTF-8 rule must match bytewise");
        assert!(stack.is_ignored("dir/\u{9fff}", false));
        assert!(stack.is_ignored("x.log", false));
        assert!(!stack.is_ignored("\u{e9}.txt", false), "U+00E9 is C3 A9, not a 0xE9 lead byte");
    }
}
