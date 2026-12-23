//! Keep the exact input for stale checks. Only changed files survive a batch scan.
use crate::files::{RealDisk, at};
use crate::lines::{clipped, skips};
use crate::query::{Checks, FileSource};
use crate::storage::{Storage, publish, stage, verify, write_error};
use crate::{Error, Query, Render, Write};
use std::io::ErrorKind;
use std::path::Path;

pub(crate) struct Change {
    pub(crate) path: String,
    pub(crate) before: String,
    pub(crate) after: String,
    pub(crate) replacements: usize,
}

pub struct Edit<D> {
    disk: D,
    changes: Result<Vec<Change>, Error>,
    skipped: usize,
}

pub struct Summary {
    pub files: usize,
    pub replacements: usize,
    pub skipped: usize,
}

pub fn edit(path: &str) -> Edit<RealDisk> {
    Edit::new(RealDisk, path)
}

fn invalid(path: &str, reason: &str) -> Error {
    at(Path::new(path), Error::new(ErrorKind::InvalidInput, reason.to_owned()))
}

impl Change {
    fn apply(&mut self, old: &str, new: &str, once: bool) -> Result<(), Error> {
        if old.is_empty() {
            return Err(invalid(&self.path, "empty search text"));
        }
        // An overlapping second occurrence also makes the target ambiguous.
        let count = if once {
            let mut offset = 0;
            let mut line = 1;
            let mut count = 0;
            let mut locations = String::new();
            while let Some(next) = self.after[offset..].find(old) {
                let i = offset + next;
                line += self.after[offset..i].bytes().filter(|b| *b == b'\n').count();
                locations.push_str(if count == 0 { " at lines " } else { ", " });
                locations.push_str(&line.to_string());
                count += 1;
                offset = self.after.ceil_char_boundary(i + 1);
                if old.starts_with('\n') {
                    line += 1;
                }
            }
            if count != 1 {
                return Err(invalid(&self.path, &(count.to_string() + " matches" + &locations)));
            }
            count
        } else {
            self.after.matches(old).count()
        };
        if count != 0 {
            self.after = self.after.replace(old, new);
            self.replacements += count;
        }
        Ok(())
    }

    fn preview(&self, out: &mut dyn Write) -> Result<(), Error> {
        writeln!(
            out,
            "{} ({} replacement{})",
            self.path,
            self.replacements,
            plural(self.replacements)
        )?;
        let mut old = self.before.split_inclusive('\n');
        let mut new = self.after.split_inclusive('\n');
        let mut shown = 0;
        for number in 1usize.. {
            let pair = (old.next(), new.next());
            if pair == (None, None) {
                break;
            }
            if pair.0 == pair.1 {
                continue;
            }
            if shown == 4 {
                out.write_all("…\n".as_bytes())?;
                break;
            }
            for (sign, line) in [("-", pair.0), ("+", pair.1)] {
                if let Some(s) = line {
                    write!(out, "{}{} ", sign, number)?;
                    clipped(s.trim_end_matches('\n'), out)?;
                    if !s.ends_with('\n') {
                        out.write_all(b" [no newline]")?;
                    }
                    out.write_all(b"\n")?;
                }
            }
            shown += 1;
        }
        Ok(())
    }
}

impl<D: Storage> Edit<D> {
    pub(crate) fn batch(disk: D, changes: Vec<Change>, skipped: usize) -> Self {
        Self { disk, changes: Ok(changes), skipped }
    }

    pub fn new(disk: D, path: &str) -> Self {
        let changes =
            disk.load(Path::new(path)).map_err(|e| at(Path::new(path), e)).and_then(|bytes| {
                let before =
                    String::from_utf8(bytes).map_err(|_| invalid(path, "expected UTF-8 text"))?;
                Ok(Vec::from([Change {
                    path: path.into(),
                    after: before.clone(),
                    before,
                    replacements: 0,
                }]))
            });
        Self { disk, changes, skipped: 0 }
    }

    pub fn replace(self, old: &str, new: &str) -> Self {
        self.apply(old, new, true)
    }
    pub fn replace_all(self, old: &str, new: &str) -> Self {
        self.apply(old, new, false)
    }
    fn apply(mut self, old: &str, new: &str, once: bool) -> Self {
        self.changes = self.changes.and_then(|mut changes| {
            for change in &mut changes {
                change.apply(old, new, once)?;
            }
            Ok(changes)
        });
        self
    }

    fn finish(
        self,
        mut visit: impl FnMut(&D, &Change) -> Result<(), Error>,
    ) -> Result<Summary, Error> {
        let mut summary = Summary { files: 0, replacements: 0, skipped: self.skipped };
        for change in self.changes? {
            summary.replacements += change.replacements;
            if change.before != change.after {
                visit(&self.disk, &change)?;
                summary.files += 1;
            }
        }
        Ok(summary)
    }

    pub fn write(self) -> Result<Summary, Error> {
        if let Ok(changes) = &self.changes {
            if changes.len() > 1 {
                let changed: Vec<_> = changes.iter().filter(|c| c.before != c.after).collect();
                publish_batch(&self.disk, &changed)?;
                return self.finish(|_, _| Ok(()));
            }
        }
        self.finish(|disk, c| publish(disk, Path::new(&c.path), Some(&c.before), &c.after))
    }
}

// Reserve both directions before the first rename. Never roll back over a third party's edit.
fn publish_batch(disk: &impl Storage, changes: &[&Change]) -> Result<(), Error> {
    for c in changes {
        let path = Path::new(&c.path);
        verify(disk, path, &c.before).map_err(|e| at(path, e))?;
    }
    let mut staged = Vec::new();
    let mut backups = Vec::new();
    let mut written = 0;
    let result = (|| {
        for c in changes {
            let path = Path::new(&c.path);
            staged.push(stage(disk, path, &c.after)?);
            backups.push(stage(disk, path, &c.before)?);
        }
        for (c, temp) in changes.iter().zip(&staged) {
            let path = Path::new(&c.path);
            verify(disk, path, &c.before).map_err(|e| at(path, e))?;
            disk.rename(temp, path).map_err(|e| write_error(path, e))?;
            written += 1;
        }
        Ok(())
    })();
    let mut cleanup = Ok(());
    if result.is_err() {
        for (c, backup) in changes.iter().zip(&backups).take(written).rev() {
            let path = Path::new(&c.path);
            if let Err(e) = verify(disk, path, &c.after).and_then(|_| disk.rename(backup, path)) {
                cleanup = Err(at(backup, e));
            }
        }
    }
    let keep = if result.is_err() { written } else { 0 };
    for temp in staged.iter().skip(written).chain(backups.iter().skip(keep)) {
        if let Err(e) = disk.remove(temp) {
            cleanup = Err(at(temp, e));
        }
    }
    cleanup.and(result)
}

impl<D: Storage> Render for Edit<D> {
    fn render(self, out: &mut dyn Write) -> Result<(), Error> {
        self.finish(|_, c| c.preview(out))?.render(out)
    }
}

fn plural(n: usize) -> &'static str {
    if n == 1 { "" } else { "s" }
}

impl Render for Summary {
    fn render(self, out: &mut dyn Write) -> Result<(), Error> {
        write!(
            out,
            "{} replacement{} in {} file{}",
            self.replacements,
            plural(self.replacements),
            self.files,
            plural(self.files)
        )?;
        skips(self.skipped, out)
    }
}

pub struct Batch<S, P>(Query<S, P>);

impl<S: FileSource, P: Checks<S>> Query<S, P>
where
    S::Disk: Storage,
{
    pub fn edit(self) -> Batch<S, P> {
        Batch(self)
    }
}

impl<S: FileSource, P: Checks<S>> Batch<S, P>
where
    S::Disk: Storage,
{
    pub fn replace_all(self, old: &str, new: &str) -> Edit<S::Disk> {
        let disk = self.0.source.disk();
        let mut changes = Vec::new();
        let result = self.0.texts(|path, before| {
            if before.contains(old) {
                let mut change = Change { path, after: before.clone(), before, replacements: 0 };
                change.apply(old, new, false)?;
                changes.push(change);
            }
            Ok(true)
        });
        match result {
            Ok(skipped) => Edit::batch(disk, changes, skipped),
            Err(error) => Edit { disk, changes: Err(error), skipped: 0 },
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn preview_shows_the_final_result_and_omits_unchanged_files() {
        let plan = Edit {
            disk: RealDisk,
            skipped: 0,
            changes: Ok(Vec::from([
                Change {
                    path: "same".into(),
                    before: "a".into(),
                    after: "a".into(),
                    replacements: 0,
                },
                Change {
                    path: "changed".into(),
                    before: "a\nb".into(),
                    after: "a\nb".into(),
                    replacements: 0,
                },
            ])),
        };
        let mut out = Vec::new();
        plan.replace_all("b", "temp").replace_all("temp", "c").render(&mut out).unwrap();
        let s = String::from_utf8(out).unwrap();
        assert!(s.contains("changed") && s.contains("-2 b") && s.contains("+2 c"));
        assert!(
            s.contains("2 replacements in 1 file") && !s.contains("same") && !s.contains("temp")
        );
    }
}
