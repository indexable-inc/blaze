//! A git commit's submodules, read from its record (sans-IO; decision D230,
//! docs/plan/design/git-dep-root.md): each gitlink (`0o160000` row, its pinned commit) that
//! `.gitmodules` at the same commit maps to a URL, resolved against the superproject's URL when
//! relative, and checked as [`crate::plan`] checks a lock's repository. A submodule pinned by a
//! gitlink is a locked source: its commit id is in the superproject's tree, which the lock's
//! commit pins, so its record is fetched as a [`Unit::Git`] of that commit and verified by it
//! (the fetch machine reads the answer's objects from the pinned commit down, as for the lock's
//! own commits). The URL is only where to ask; nothing of what it serves is taken on its word.
//!
//! Cargo's parity (`cargo::sources::git::utils::GitCheckout::update_submodules`, libgit2's
//! submodule list): a submodule is one `.gitmodules` names whose path has a gitlink; a gitlink
//! `.gitmodules` does not name, and an entry with no gitlink, are not fetched (the former stays
//! unpopulated in the served tree, and a read of it is refused by name there).

#![blaze::sans_io]

use blaze_git_fetch::Oid;
use blaze_own::{Alloc, DropWith, FixedString, LinearGuard, cap::Vec as CapVec};
use blaze_text::{Put, Show, Writes as _};

use crate::pack::{Mode, PackRefused, PackView};
use crate::plan::{Unit, repo_url};

/// The most submodules one record may name: a bound on a fetch's fan-out (rule 18).
pub const MOST_SUBMODULES: usize = 256;
/// The most bytes of `.gitmodules` read.
pub const MOST_GITMODULES: u64 = 1 << 20;

/// One submodule of a git commit: its path in the commit's tree, the commit its gitlink pins,
/// and the URL it is fetched from.
#[derive(Clone, Debug)]
pub struct Submodule<'v> {
    pub path: &'v str,
    pub commit: Oid,
    pub url: FixedString<520>,
}

impl Submodule<'_> {
    /// The unit that fetches it: its commit's record (key `SourceId::Git { commit }`, so a
    /// commit held by the lock or by another submodule is fetched once). It holds no package
    /// of the lock.
    pub fn unit(&self) -> Unit<'_, '_> {
        Unit::Git { repo: self.url.as_str(), commit: self.commit, packages: 0 }
    }
}

/// Why a commit's submodules cannot be read: each names the path or the line.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum SubmoduleRefused<'v> {
    /// `.gitmodules` did not decode, or is larger than [`MOST_GITMODULES`].
    Gitmodules(PackRefused),
    TooLarge { bytes: u64 },
    /// `.gitmodules` is not UTF-8.
    NotUtf8,
    /// A line of `.gitmodules` (1-based) of a form not read here: a continuation, an escape, an
    /// unclosed quote or section, a repeated path or URL key, an `[include]`.
    Line { line: u32 },
    /// Two entries of `.gitmodules` give one path.
    TwoEntries { path: &'v str },
    /// A gitlink row does not hold a 20-byte commit.
    Row { path: &'v str },
    /// The URL the submodule at `path` resolves to is not an `https://` repository URL
    /// [`crate::plan`] takes (an `ssh`/`git@` one, credentials, `..` past the host, a query).
    Url { path: &'v str },
    /// More than [`MOST_SUBMODULES`] submodules.
    TooMany,
}

impl Show for SubmoduleRefused<'_> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            SubmoduleRefused::Gitmodules(why) => {
                out.str("`.gitmodules` does not decode: ").show(why);
            }
            SubmoduleRefused::TooLarge { bytes } => {
                out.str("`.gitmodules` is ").int(*bytes).str(" bytes, past the ").int(MOST_GITMODULES).str(" read");
            }
            SubmoduleRefused::NotUtf8 => {
                out.str("`.gitmodules` is not UTF-8");
            }
            SubmoduleRefused::Line { line } => {
                out.str("`.gitmodules` line ").int(*line).str(" is of a form not read (a continuation, an escape, an unclosed quote or section, a repeated path or URL key, an include)");
            }
            SubmoduleRefused::TwoEntries { path } => {
                out.str("`.gitmodules` gives the path `").str(path).str("` twice");
            }
            SubmoduleRefused::Row { path } => {
                out.str("the gitlink `").str(path).str("` holds no 20-byte commit");
            }
            SubmoduleRefused::Url { path } => {
                out.str("the submodule `").str(path).str("` has a URL that is not an https repository URL (no credentials, query or `..` past the host)");
            }
            SubmoduleRefused::TooMany => {
                out.str("more than ").int(MOST_SUBMODULES).str(" submodules");
            }
        };
    }
}

/// The submodules of `view`, a git commit's record fetched from `parent` (the superproject's
/// URL, the lock's or a parent submodule's), sorted by path.
pub fn submodules<'v, 'a>(
    view: &PackView<'v>, parent: &str, alloc: Alloc<'a>,
) -> Result<LinearGuard<CapVec<Submodule<'v>>, impl FnOnce(CapVec<Submodule<'v>>) + use<'v, 'a>>, SubmoduleRefused<'v>> {
    let mut out = LinearGuard::new(CapVec::new(), move |v: CapVec<Submodule<'v>>| v.drop_with(alloc));
    if !view.entries().any(|entry| entry.mode == Mode::Submodule) {
        return Ok(out);
    }
    let Some(file) = view.find_entry(".gitmodules") else { return Ok(out) };
    if !matches!(file.mode, Mode::File | Mode::Exec) {
        return Err(SubmoduleRefused::Gitmodules(PackRefused::Form {
            why: ".gitmodules must be a regular file",
        }));
    }
    if file.raw_len > MOST_GITMODULES {
        return Err(SubmoduleRefused::TooLarge { bytes: file.raw_len });
    }
    let bytes = file.read_in(alloc).map_err(SubmoduleRefused::Gitmodules)?;
    // NotUtf8 is the dedicated public refusal for a malformed .gitmodules file.
    let Ok(text) = core::str::from_utf8(bytes.as_slice()) else {
        return Err(SubmoduleRefused::NotUtf8);
    };
    let mut entries = gitmodules(text, alloc)?;
    // Index the declarations once. Only paths with a gitlink participate in resolution.
    entries.as_mut_slice().sort_unstable_by(|a, b| a.0.cmp(b.0));
    let entries = entries.as_slice();
    for entry in view.entries().filter(|entry| entry.mode == Mode::Submodule) {
        let path = entry.path;
        let first = entries.partition_point(|pair| pair.0 < path);
        let Some(&(name, written)) = entries.get(first) else { continue };
        if name != path {
            continue;
        }
        if entries.get(first + 1).is_some_and(|next| next.0 == path) {
            return Err(SubmoduleRefused::TwoEntries { path });
        }
        let commit = Oid(entry.submodule_commit().ok_or(SubmoduleRefused::Row { path })?);
        let url = resolve_url(parent, written).ok_or(SubmoduleRefused::Url { path })?;
        if out.len() == MOST_SUBMODULES {
            return Err(SubmoduleRefused::TooMany);
        }
        with alloc = alloc { out.try_push(Submodule { path, commit, url }) }
            .map_err(|e| SubmoduleRefused::Gitmodules(PackRefused::Alloc(e.why)))?;
    }
    Ok(out)
}

/// `.gitmodules`'s `(path, url)` pairs, one a `[submodule "<name>"]` section that gives both
/// (git-config's form, the subset `.gitmodules` uses: sections, `key = value`, `#`/`;`
/// comments, a value in double quotes); a key of another section, or another key, is not read.
pub fn gitmodules<'t, 'a>(
    text: &'t str, alloc: Alloc<'a>,
) -> Result<LinearGuard<CapVec<(&'t str, &'t str)>, impl FnOnce(CapVec<(&'t str, &'t str)>) + use<'t, 'a>>, SubmoduleRefused<'static>> {
    let mut out = LinearGuard::new(CapVec::new(), move |v: CapVec<(&'t str, &'t str)>| v.drop_with(alloc));
    read_gitmodules(text, |pair| {
        with alloc = alloc { out.try_push(pair) }.map_err(|e| SubmoduleRefused::Gitmodules(PackRefused::Alloc(e.why)))
    })?;
    Ok(out)
}

fn read_gitmodules<'t>(
    text: &'t str,
    mut emit: impl FnMut((&'t str, &'t str)) -> Result<(), SubmoduleRefused<'static>>,
) -> Result<(), SubmoduleRefused<'static>> {
    let mut close = |section: Option<(Option<&'t str>, Option<&'t str>)>| {
        if let Some((Some(path), Some(url))) = section {
            emit((path, url))?;
        }
        Ok(())
    };
    let bytes = u64::try_from(text.len()).unwrap_or(u64::MAX);
    if bytes > MOST_GITMODULES {
        return Err(SubmoduleRefused::TooLarge { bytes });
    }
    // In a submodule section: the path and the url it gave so far.
    let mut section: Option<(Option<&'t str>, Option<&'t str>)> = None;
    for (at, raw) in text.split('\n').enumerate() {
        let line = u32::try_from(at + 1).unwrap_or(u32::MAX);
        let bad = SubmoduleRefused::Line { line };
        let raw = raw.strip_suffix('\r').unwrap_or(raw).trim();
        if raw.is_empty() || raw.starts_with('#') || raw.starts_with(';') {
            continue;
        }
        if let Some(head) = raw.strip_prefix('[') {
            let head = uncommented(head).ok_or(bad.clone())?;
            let head = head.strip_suffix(']').ok_or(bad.clone())?.trim();
            close(section.take())?;
            if let Some(name) = head.strip_prefix("submodule") {
                let name = name.trim().strip_prefix('"').and_then(|s| s.strip_suffix('"')).ok_or(bad.clone())?;
                if name.contains(['"', '\\']) {
                    return Err(bad);
                }
                section = Some((None, None));
            } else if head.eq_ignore_ascii_case("include") || head.starts_with("includeIf") {
                return Err(bad);
            }
            continue;
        }
        let Some((key, value)) = raw.split_once('=') else { continue };
        let Some((path, url)) = section.as_mut() else { continue };
        let value = value_of(value).ok_or(bad.clone())?;
        let slot = match key.trim() {
            key if key.eq_ignore_ascii_case("path") => {
                if crate::tree::bad_path(value).is_some() {
                    return Err(bad);
                }
                path
            }
            key if key.eq_ignore_ascii_case("url") => url,
            _ => continue,
        };
        if slot.replace(value).is_some() {
            return Err(bad);
        }
    }
    close(section.take())
}

/// `text` up to a `#` or `;` comment outside double quotes; `None` for an unclosed quote.
fn uncommented(text: &str) -> Option<&str> {
    let mut quoted = false;
    for (at, byte) in text.bytes().enumerate() {
        match byte {
            b'"' => quoted = !quoted,
            b'#' | b';' if !quoted => return Some(text.get(..at)?.trim_end()),
            _ => {}
        }
    }
    (!quoted).then_some(text.trim_end())
}

/// A value: trimmed, its comment cut, one pair of surrounding double quotes taken off; `None`
/// for what git-config would read otherwise (an escape, a continuation, an inner quote).
fn value_of(raw: &str) -> Option<&str> {
    let value = uncommented(raw)?.trim();
    if value.contains('\\') {
        return None;
    }
    let value = match value.strip_prefix('"') {
        Some(inner) => inner.strip_suffix('"')?,
        None => value,
    };
    (!value.contains('"') && !value.is_empty()).then_some(value)
}

/// The URL a submodule's `written` URL names, fetched from `parent`: an absolute one as it is,
/// a relative one (`./x`, `../x`, git's `resolve_relative_url`) against `parent` with its
/// trailing `/` dropped, each `../` taking one path part off (never the host). `None` when the
/// result is not a repository URL [`crate::plan`] takes.
pub fn resolve_url(parent: &str, written: &str) -> Option<FixedString<520>> {
    // repo_url accepts at most 512 bytes after the eight-byte https:// prefix.
    let mut url = FixedString::new();
    if !(written.starts_with("./") || written.starts_with("../")) {
        if !repo_url(written) {
            return None;
        }
        if url.try_push_str(written).is_err() { return None; }
        return Some(url);
    }
    let host_end = "https://".len() + parent.strip_prefix("https://")?.find('/')?;
    let mut base = parent.trim_end_matches('/');
    let mut rest = written;
    loop {
        if let Some(next) = rest.strip_prefix("./") {
            rest = next;
        } else if let Some(next) = rest.strip_prefix("../") {
            let cut = base.rfind('/')?;
            if cut < host_end {
                return None;
            }
            base = base.get(..cut)?;
            rest = next;
        } else {
            break;
        }
    }
    if url.try_push_str(base).is_err() || url.try_push_str("/").is_err() || url.try_push_str(rest).is_err() {
        return None;
    }
    repo_url(url.as_str()).then_some(url)
}
