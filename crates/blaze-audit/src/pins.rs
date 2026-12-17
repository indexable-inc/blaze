//! What `blaze.lock` pins by tree digest: each git source at its commit, and the advisory
//! database. blaze-units' `BlazeLock` reads and writes the rest of the file and hands these
//! two tables here, so their format has one home.
//!
//! ```toml
//! [git."https://github.com/o/r"]
//! 575ed6b8ceb79ffaf247ecf7e34333876b0d5be4 = "blake3:9f2c…"
//!
//! [advisories]
//! url = "https://github.com/rustsec/advisory-db"
//! commit = "0c2b…"
//! tree = "blake3:41aa…"
//! ```
//!
//! `[git."<url>"]` maps each commit of that repository the lock file pins (the whole id: 40 or
//! 64 lower-case hex digits) to the digest of its tree ([`crate::tree`]). The url is the one
//! `Cargo.lock` names after `git+`, without its query and commit. `[advisories]` is the
//! database `blaze audit` reads: its tree, and where it was fetched from when `blaze audit
//! fetch` fetched it (both `url` and `commit`, or neither). A digest is `<algo>:<hex>` in a
//! strong algorithm (blake3, sha256, sha512); md5 and sha1 are refused by name. Written with
//! sorted keys, so a write of the same pins is the same bytes.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use alloc::{borrow::ToOwned, format, string::{String, ToString}};
use alloc::alloc::Global;

use blaze_fetch::Digest;
use blaze_manifest::lock::is_git_url;
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, cap::Vec};
use blaze_toml::Item;

/// One git source's pin.
#[derive(Clone, PartialEq, Eq, Debug, PartialOrd, Ord)]
pub struct GitPin {
    pub url: String,
    /// The whole commit id, lower case.
    pub commit: String,
    pub tree: Digest,
}

/// The advisory database's pin.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct DatabasePin {
    /// Where `blaze audit fetch` fetched it from, and at which commit; none for a database a
    /// person placed and `blaze audit pin` recorded.
    pub from: Option<(String, String)>,
    pub tree: Digest,
}

/// The tree pins of a `blaze.lock`.
#[blaze::linear]
#[derive(PartialEq, Eq, Debug)]
pub struct SourcePins {
    /// Sorted by url, then commit; each (url, commit) once.
    pub git: Vec<GitPin>,
    pub advisories: Option<DatabasePin>,
}

impl Default for SourcePins {
    fn default() -> Self {
        Self { git: Vec::new(), advisories: None }
    }
}

impl DropWith<Alloc<'_>> for SourcePins {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.git.drop_with(alloc);
    }
}

/// Whether `commit` is a whole git object id as `blaze.lock` writes one: SHA-1's 40 or
/// SHA-256's 64 lower-case hex digits.
pub fn is_commit(commit: &str) -> bool {
    blaze_manifest::lock::is_git_commit(commit)
}

/// A TOML basic string.
fn quoted(text: &str) -> String {
    let mut out = blaze_own::String::new_in(Global);
    blaze_toml::write_string(text, &mut out);
    out.as_str().to_owned()
}

/// ` (line L, column C)`: where `item` is in `blaze.lock`.
fn place(item: &Item<'_, '_, '_>) -> String {
    let (line, col) = item.line_col();
    format!(" (line {line}, column {col})")
}

fn digest_of(text: &str, at: &str, bad: &impl Fn(String) -> String) -> Result<Digest, String> {
    Digest::parse(text).map_err(|why| bad(format!("has `{at}` = `{text}`, which is no strong digest: {why}")))
}

impl SourcePins {
    pub fn is_empty(&self) -> bool {
        self.git.is_empty() && self.advisories.is_none()
    }

    /// The pin of `url` at `commit`, if `blaze.lock` has one.
    pub fn git(&self, url: &str, commit: &str) -> Option<&GitPin> {
        let at = self.git.binary_search_by(|it| (it.url.as_str(), it.commit.as_str()).cmp(&(url, commit))).ok()?;
        self.git.get(at)
    }

    /// `pin` recorded, replacing the one of its url and commit.
    pub fn set_git(&mut self, pin: GitPin) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        match self.git.binary_search_by(|it| (it.url.as_str(), it.commit.as_str()).cmp(&(&pin.url, &pin.commit))) {
            Ok(at) => {
                if let Some(existing) = self.git.get_mut(at) {
                    *existing = pin;
                }
            }
            Err(at) => self.git.try_insert_shift(at, pin).map_err(|failure| failure.why)?,
        }
        Ok(())
    }

    /// The `[git]` table of `blaze.lock` at `path` (for errors): every value a strong digest
    /// under a whole commit. `bad` makes an error of what is wrong, naming the file and fix.
    pub fn parse_git(&mut self, value: Item<'_, '_, '_>, bad: &impl Fn(String) -> String) -> Result<(), String>
    using alloc: Alloc<'_> {
        if !value.is_table() {
            return Err(bad(format!("has `git`, which is not a table{}", place(&value))));
        }
        for commits in value.children() {
            let url = commits.key();
            if !is_git_url(url) {
                return Err(bad(format!("has `git.{}`, which is no url{}", quoted(url), place(&commits))));
            }
            if !commits.is_table() {
                return Err(bad(format!("has `git.{}`, which is not a table of commits{}", quoted(url), place(&commits))));
            }
            for tree in commits.children() {
                let commit = tree.key();
                let at = format!("git.{}.{commit}", quoted(url));
                if !is_commit(commit) {
                    return Err(bad(format!(
                        "has `{at}`, whose key is no whole commit id (40 or 64 lower-case hex digits){}",
                        place(&tree)
                    )));
                }
                let text = tree.as_str().ok_or_else(|| bad(format!("has `{at}`, which is not a string{}", place(&tree))))?;
                let tree = digest_of(text, &at, bad)?;
                self.set_git(GitPin { url: url.to_owned(), commit: commit.to_owned(), tree })
                    .map_err(|why| bad(format!("cannot record `{at}`: {why}")))?;
            }
        }
        Ok(())
    }

    /// The `[advisories]` table of `blaze.lock`.
    pub fn parse_advisories(&mut self, value: Item<'_, '_, '_>, bad: &impl Fn(String) -> String) -> Result<(), String> {
        if !value.is_table() {
            return Err(bad(format!("has `advisories`, which is not a table{}", place(&value))));
        }
        let (mut url, mut commit, mut tree) = (None, None, None);
        for value in value.children() {
            let key = value.key();
            let at = format!("advisories.{key}");
            let text = value.as_str().ok_or_else(|| bad(format!("has `{at}`, which is not a string{}", place(&value))))?;
            match key {
                "url" if is_git_url(text) => url = Some(text.to_owned()),
                "url" => return Err(bad(format!("has `{at}`, which is no git repository URL{}", place(&value)))),
                "commit" if is_commit(text) => commit = Some(text.to_owned()),
                "commit" => return Err(bad(format!("has `{at}` = `{text}`, which is no whole commit id{}", place(&value)))),
                "tree" => tree = Some(digest_of(text, &at, bad)?),
                other => {
                    return Err(bad(format!(
                        "has `advisories.{other}`, which is not known (`url`, `commit` and `tree` are){}",
                        place(&value)
                    )));
                }
            }
        }
        let Some(tree) = tree else {
            return Err(bad("has an `[advisories]` without its `tree`".to_owned()));
        };
        let from = match (url, commit) {
            (Some(url), Some(commit)) => Some((url, commit)),
            (None, None) => None,
            (Some(_), None) | (None, Some(_)) => {
                return Err(bad("has an `[advisories]` with one of `url` and `commit`: both or neither".to_owned()));
            }
        };
        self.advisories = Some(DatabasePin { from, tree });
        Ok(())
    }

    /// The two tables as `blaze.lock` holds them, each only when it has a pin, keys sorted.
    pub fn render(&self, out: &mut String) {
        let field = |out: &mut String, key: &str, value: &str| {
            out.push_str(key);
            out.push_str(" = ");
            out.push_str(&quoted(value));
            out.push('\n');
        };
        let mut url: Option<&str> = None;
        for pin in self.git.iter() {
            if url != Some(pin.url.as_str()) {
                out.push_str("\n[git.");
                out.push_str(&quoted(&pin.url));
                out.push_str("]\n");
                url = Some(&pin.url);
            }
            field(out, &pin.commit, &pin.tree.to_string());
        }
        if let Some(db) = &self.advisories {
            out.push_str("\n[advisories]\n");
            if let Some((_, commit)) = &db.from {
                field(out, "commit", commit);
            }
            field(out, "tree", &db.tree.to_string());
            if let Some((url, _)) = &db.from {
                field(out, "url", url);
            }
        }
    }

    /// What moved from `old` to `self`, one line each, as `blaze lock` says a pin's move.
    pub fn moves(&self, old: &SourcePins) -> Result<Vec<String>, AllocFailure> using alloc: Alloc<'_> {
        let mut said = crate::scratch(alloc);
        for pin in self.git.iter() {
            match old.git(&pin.url, &pin.commit) {
                None => said.try_push(format!("+ git {}#{:.12} {}", pin.url, pin.commit, pin.tree)).map_err(|e| e.why)?,
                Some(was) if was.tree != pin.tree => {
                    said.try_push(format!("~ git {}#{:.12} {} → {}", pin.url, pin.commit, was.tree, pin.tree))
                        .map_err(|e| e.why)?;
                }
                Some(_) => {}
            }
        }
        for pin in old.git.iter() {
            if self.git(&pin.url, &pin.commit).is_none() {
                said.try_push(format!("- git {}#{:.12}", pin.url, pin.commit)).map_err(|e| e.why)?;
            }
        }
        let change = match (&old.advisories, &self.advisories) {
            (None, Some(new)) => Some(format!("+ advisories {}", new.tree)),
            (Some(was), Some(new)) if was != new => Some(format!("~ advisories {} → {}", was.tree, new.tree)),
            (Some(_), None) => Some("- advisories".to_owned()),
            (None, None) | (Some(_), Some(_)) => None,
        };
        if let Some(line) = change {
            said.try_push(line).map_err(|e| e.why)?;
        }
        Ok(LinearGuard::dismiss(said))
    }
}
