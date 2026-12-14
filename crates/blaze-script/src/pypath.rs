//! Paths as Python's `os.path` and `glob` treat them on a POSIX system, so a ported script
//! finds the same files and names them the same way: [`normpath`], [`join`], [`abspath`],
//! [`relpath`], [`glob`] and the [`fnmatch`] it matches names with, [`pure_path`], a path
//! as `pathlib.Path` writes it, and [`rglob`], `Path.rglob`'s walk.

use std::path::{Path, PathBuf};

/// `os.path.normpath`: `.` and empty parts dropped, `a/..` folded, a leading `/` kept (two when
/// there were exactly two), `.` for nothing.
pub fn normpath(path: &str) -> String {
    if path.is_empty() {
        return ".".to_owned();
    }
    let slashes = if path.starts_with("//") && !path.starts_with("///") {
        2
    } else {
        usize::from(path.starts_with('/'))
    };
    let mut parts: Vec<&str> = Vec::new();
    for part in path.split('/') {
        if part.is_empty() || part == "." {
            continue;
        }
        if part != ".." || (slashes == 0 && parts.is_empty()) || parts.last() == Some(&"..") {
            parts.push(part);
        } else if !parts.is_empty() {
            parts.pop();
        }
    }
    let joined = format!("{}{}", "/".repeat(slashes), parts.join("/"));
    if joined.is_empty() { ".".to_owned() } else { joined }
}

/// `str(pathlib.PurePosixPath(path))`: empty and `.` parts dropped (`..` kept), no trailing `/`,
/// a leading `/` kept (two when there were exactly two), `.` for nothing.
pub fn pure_path(path: &str) -> String {
    let root = if path.starts_with("//") && !path.starts_with("///") {
        "//"
    } else if path.starts_with('/') {
        "/"
    } else {
        ""
    };
    let parts: Vec<&str> = path.split('/').filter(|it| !it.is_empty() && *it != ".").collect();
    match (root, parts.is_empty()) {
        ("", true) => ".".to_owned(),
        (root, _) => format!("{root}{}", parts.join("/")),
    }
}

/// `os.path.join(a, b)`: `b` alone when it is absolute.
pub fn join(a: &str, b: &str) -> String {
    if b.starts_with('/') || a.is_empty() {
        b.to_owned()
    } else if a.ends_with('/') {
        format!("{a}{b}")
    } else {
        format!("{a}/{b}")
    }
}

/// `os.path.abspath`: joined to the working directory, then normalized.
pub fn abspath(path: &str) -> String {
    if path.starts_with('/') {
        return normpath(path);
    }
    let here = std::env::current_dir().unwrap_or_else(|e| crate::fail("abspath", &format!("working directory: {e}")));
    let here = here.to_str().unwrap_or_else(|| crate::fail("abspath", "working directory is not UTF-8"));
    normpath(&join(here, path))
}

/// `os.path.relpath(path, start)`.
pub fn relpath(path: &str, start: &str) -> String {
    let path = abspath(path);
    let start = abspath(start);
    let path: Vec<&str> = path.split('/').filter(|it| !it.is_empty()).collect();
    let start: Vec<&str> = start.split('/').filter(|it| !it.is_empty()).collect();
    let common = path.iter().zip(&start).take_while(|(a, b)| a == b).count();
    let mut out: Vec<&str> = vec![".."; start.len() - common];
    out.extend(&path[common..]);
    if out.is_empty() { ".".to_owned() } else { out.join("/") }
}

/// `fnmatch.fnmatchcase(name, pattern)`: `*` any run, `?` any one character, `[abc]`, `[a-z]`
/// and `[!a]` one of a set (a `[` with no `]` after it is itself).
pub fn fnmatch(name: &str, pattern: &str) -> bool {
    // Search literal runs directly, without retrying a long common prefix at each offset.
    if !pattern.contains(['?', '[']) {
        let Some((prefix, rest)) = pattern.split_once('*') else { return name == pattern };
        let Some(mut tail) = name.strip_prefix(prefix) else { return false };
        let mut parts = rest.rsplitn(2, '*');
        let Some(suffix) = parts.next() else { return false };
        let Some(body) = tail.strip_suffix(suffix) else { return false };
        tail = body;
        if let Some(middle) = parts.next() {
            for literal in middle.split('*') {
                let Some((_, after)) = tail.split_once(literal) else { return false };
                tail = after;
            }
        }
        return true;
    }
    // Each non-star token consumes exactly one character. Anchor both ends, then take
    // the earliest occurrence of each middle run, leaving maximal room for the rest.
    let chars: Vec<char> = pattern.chars().collect();
    let mut rest = chars.as_slice();
    let mut tokens = Vec::new();
    let mut may_have_set = true;
    while let Some((&c, after)) = rest.split_first() {
        rest = after;
        match c {
            '*' => tokens.push(Token::Star),
            '?' => tokens.push(Token::Any),
            '[' if may_have_set => {
                if let Some(class) = set(rest) {
                    rest = class.after;
                    tokens.push(Token::Class(class));
                } else {
                    // A failed set can only leave a leading literal ']' or no ']' at all.
                    may_have_set = false;
                    tokens.push(Token::Literal('['));
                }
            }
            c => tokens.push(Token::Literal(c)),
        }
    }
    let chars: Vec<char> = name.chars().collect();
    let mut tail = chars.as_slice();
    let mut runs = tokens.split(|t| matches!(t, Token::Star));
    let Some(prefix) = runs.next() else { return false };
    if !accepts(prefix, tail) {
        return false;
    }
    tail = &tail[prefix.len()..];
    let Some(suffix) = runs.next_back() else { return tail.is_empty() };
    let Some(end) = tail.len().checked_sub(suffix.len()) else { return false };
    if !accepts(suffix, &tail[end..]) {
        return false;
    }
    tail = &tail[..end];
    for run in runs.filter(|run| !run.is_empty()) {
        let Some(at) = tail.windows(run.len()).position(|window| accepts(run, window)) else { return false };
        tail = &tail[at + run.len()..];
    }
    true
}

enum Token<'a> {
    Star,
    Any,
    Literal(char),
    Class(Set<'a>),
}

fn accepts(run: &[Token<'_>], name: &[char]) -> bool {
    run.len() <= name.len() && run.iter().zip(name).all(|(token, c)| match token {
        Token::Star => false,
        Token::Any => true,
        Token::Literal(literal) => literal == c,
        Token::Class(class) => class.holds(*c),
    })
}

/// A `[...]` of a pattern: its characters and ranges, whether a `!` negates it, and the
/// pattern after its `]`.
struct Set<'p> {
    negated: bool,
    body: &'p [char],
    after: &'p [char],
}

impl Set<'_> {
    fn holds(&self, c: char) -> bool {
        let body = self.body;
        let mut i = 0;
        let mut found = false;
        while i < body.len() {
            if i + 2 < body.len() && body[i + 1] == '-' {
                found |= body[i] <= c && c <= body[i + 2];
                i += 3;
            } else {
                found |= body[i] == c;
                i += 1;
            }
        }
        found != self.negated
    }
}

/// The set after a `[`; `None` when no `]` ends it.
fn set(pattern: &[char]) -> Option<Set<'_>> {
    let negated = pattern.first() == Some(&'!');
    let body_start = usize::from(negated);
    // A `]` first in the set is one of its characters.
    let search_from = body_start + usize::from(pattern.get(body_start) == Some(&']'));
    let end = search_from + pattern[search_from.min(pattern.len())..].iter().position(|c| *c == ']')?;
    Some(Set { negated, body: &pattern[body_start..end], after: &pattern[end + 1..] })
}

fn has_magic(s: &str) -> bool {
    s.contains(['*', '?', '['])
}

/// `glob.glob(pattern)`, not recursive and without hidden names. Return matches in
/// deterministic text order. Inaccessible directories and names outside the UTF-8
/// domain of this matcher yield no matches.
pub fn glob(pattern: &str) -> Vec<String> {
    let Some(first) = pattern.find(['*', '?', '[']) else {
        let path = Path::new(pattern);
        let there = if pattern.ends_with('/') { path.is_dir() } else { path.symlink_metadata().is_ok() };
        return if there { vec![pattern.to_owned()] } else { vec![] };
    };
    let prefix = &pattern[..first];
    let start = prefix.rfind('/').map_or(0, |at| at + 1);
    let head = &pattern[..start];
    let trimmed = head.trim_end_matches('/');
    let dir = if trimmed.is_empty() { head } else { trimmed };
    let mut dirs = vec![dir.to_owned()];
    let mut parts = pattern[start..].split('/').filter(|part| !part.is_empty()).peekable();
    while let Some(base) = parts.next() {
        let dirs_only = parts.peek().is_some() || pattern.ends_with('/');
        let mut out = Vec::new();
        for dir in dirs {
            if has_magic(base) {
                let listed = std::fs::read_dir(if dir.is_empty() { "." } else { dir.as_str() });
                let Ok(listed) = listed else { continue };
                for entry in listed.flatten() {
                    let name = entry.file_name();
                    let Some(name) = name.to_str() else { continue };
                    if name.starts_with('.') && !base.starts_with('.') {
                        continue;
                    }
                    if fnmatch(name, base) && (!dirs_only || entry.path().is_dir()) {
                        out.push(join(&dir, name));
                    }
                }
            } else {
                let path = join(&dir, base);
                let there = if dirs_only { Path::new(&path).is_dir() } else { Path::new(&path).symlink_metadata().is_ok() };
                if there {
                    out.push(path);
                }
            }
        }
        dirs = out;
        if dirs.is_empty() {
            break;
        }
    }
    if pattern.ends_with('/') {
        for dir in &mut dirs {
            dir.push('/');
        }
    }
    dirs.sort();
    dirs
}

/// Every path under `top` (not `top` itself) whose file name `matches`, files and directories
/// alike, as Python 3.13's `Path(top).rglob(pattern)` walks: hidden directories are entered, a
/// symlinked directory is not, and a directory that cannot be listed is passed over. Results
/// are in path component order, as in Python's `sorted()`.
pub fn rglob(top: &Path, matches: impl Fn(&str) -> bool) -> Vec<PathBuf> {
    let mut out = Vec::new();
    let mut dirs = vec![top.to_path_buf()];
    while let Some(dir) = dirs.pop() {
        let Ok(entries) = std::fs::read_dir(&dir) else { continue };
        for entry in entries.filter_map(Result::ok) {
            let path = entry.path();
            if entry.file_type().is_ok_and(|it| it.is_dir()) {
                dirs.push(path.clone());
            }
            // Traverse every directory, even when its own name cannot be matched as text.
            if entry.file_name().to_str().is_some_and(&matches) {
                out.push(path);
            }
        }
    }
    out.sort();
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rglob_walks_as_pythons_rglob() {
        let top = crate::TempDir::new("blaze-script-rglob-").unwrap();
        let at = |rel: &str| top.path().join(rel);
        for dir in ["a/.hidden", "a-b", "real"] {
            std::fs::create_dir_all(at(dir)).unwrap();
        }
        for file in ["x.rs", "a/y.rs", "a/.hidden/z.rs", "a-b/w.rs", "real/v.rs", "a/not.txt"] {
            std::fs::write(at(file), "").unwrap();
        }
        #[cfg(unix)]
        std::os::unix::fs::symlink(at("real"), at("a/linked")).unwrap();
        let mut found = rglob(top.path(), |name| name.ends_with(".rs"));
        found.sort();
        let rel: Vec<String> =
            found.iter().map(|it| it.strip_prefix(top.path()).unwrap().display().to_string().replace(std::path::MAIN_SEPARATOR, "/")).collect();
        // Part by part, as Python sorts paths: `a/..` before `a-b/..`, where text puts `-` first.
        assert_eq!(rel, ["a/.hidden/z.rs", "a/y.rs", "a-b/w.rs", "real/v.rs", "x.rs"]);
    }

    // Each expectation is what Python 3.13's os.path and fnmatch give.
    #[test]
    fn paths_are_pythons() {
        assert_eq!(normpath(""), ".");
        assert_eq!(normpath("a/./b/../c/"), "a/c");
        assert_eq!(normpath("../a/../../b"), "../../b");
        assert_eq!(normpath("/../a"), "/a");
        assert_eq!(normpath("//a//b"), "//a/b");
        assert_eq!(normpath("///a"), "/a");
        assert_eq!(relpath("/r/crates/x", "/r"), "crates/x");
        assert_eq!(relpath("/r", "/r"), ".");
        assert_eq!(relpath("/a/b", "/a/c/d"), "../../b");
        assert_eq!(join("a", "/b"), "/b");
        assert_eq!(join("a/", "b"), "a/b");
        for (path, said) in [("", "."), (".", "."), ("./a//b/", "a/b"), ("a/./../b", "a/../b"), ("//x", "//x"), ("///x", "/x"), ("/", "/")] {
            assert_eq!(pure_path(path), said, "{path:?}");
        }
    }

    #[test]
    fn names_match_as_fnmatch_matches_them() {
        assert!(fnmatch("blaze-x", "*"));
        assert!(fnmatch("a.rs", "*.rs") && !fnmatch("a.rsx", "*.rs"));
        assert!(fnmatch("ab", "a?") && !fnmatch("a", "a?"));
        assert!(fnmatch("b", "[abc]") && !fnmatch("d", "[abc]"));
        assert!(fnmatch("d", "[!abc]") && !fnmatch("a", "[!abc]"));
        assert!(fnmatch("m", "[a-z]") && !fnmatch("M", "[a-z]"));
        assert!(fnmatch("]", "[]]") && fnmatch("[x", "[x"));
        assert!(fnmatch("fooéa.x", "f**[!x]?é*?.x"));
        assert!(!fnmatch("aba", "ab*ba"));
        assert!(!fnmatch(&"a".repeat(256), &format!("{}z", "*a".repeat(100))));
        assert!(fnmatch("", &"*".repeat(50_000)));
    }

    #[test]
    fn a_glob_finds_what_python_finds() {
        let root = crate::TempDir::for_test("blaze-script-glob-");
        for dir in ["crates/a", "crates/b", "crates/.hidden", "tools/x"] {
            std::fs::create_dir_all(root.join(dir)).unwrap();
        }
        std::fs::write(root.join("crates/README.md"), "").unwrap();
        let at = root.path().to_string_lossy().into_owned();
        let mut found = glob(&format!("{at}/crates/*"));
        found.sort();
        let named: Vec<String> = found.iter().map(|it| relpath(it, &at)).collect();
        assert_eq!(named, ["crates/README.md", "crates/a", "crates/b"]);
        assert_eq!(glob(&format!("{at}/tools/x")), [format!("{at}/tools/x")]);
        assert!(glob(&format!("{at}/tools/none")).is_empty());
        let mut deep = glob(&format!("{at}/*/a"));
        deep.sort();
        assert_eq!(deep, [format!("{at}/crates/a")]);
    }
}
