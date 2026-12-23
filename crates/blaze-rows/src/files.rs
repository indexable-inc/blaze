//! List entries first and read sizes only for survivors.
use crate::plan::Field;
use crate::query::{Checks, Error, Query, Source};
use core::cell::Cell;
use std::cmp::{Ordering, Reverse};
use std::fmt;
use std::fs;
use std::io::ErrorKind;
use std::ops::Neg;
use std::path::{Path, PathBuf};

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Size(pub u64);

impl PartialEq<u64> for Size {
    fn eq(&self, other: &u64) -> bool {
        self.0 == *other
    }
}

impl PartialOrd<u64> for Size {
    fn partial_cmp(&self, other: &u64) -> Option<Ordering> {
        Some(self.0.cmp(other))
    }
}

impl PartialEq<Size> for u64 {
    fn eq(&self, other: &Size) -> bool {
        *self == other.0
    }
}

impl PartialOrd<Size> for u64 {
    fn partial_cmp(&self, other: &Size) -> Option<Ordering> {
        Some(self.cmp(&other.0))
    }
}

impl core::ops::Div<Size> for u64 {
    type Output = u64;

    fn div(self, rhs: Size) -> u64 {
        self / rhs.0
    }
}

impl Neg for Size {
    type Output = Reverse<Self>;

    fn neg(self) -> Self::Output {
        Reverse(self)
    }
}

impl fmt::Display for Size {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut unit = "B";
        let mut scale = 1u64;
        for next in ["kB", "MB", "GB", "TB", "PB", "EB"] {
            if self.0 / scale < 1000 {
                break;
            }
            scale *= 1000;
            unit = next;
        }
        if scale == 1 {
            fmt::Display::fmt(&self.0, f)?;
        } else {
            let tenths = (u128::from(self.0) * 10 + u128::from(scale / 2)) / u128::from(scale);
            fmt::Display::fmt(&(tenths / 10), f)?;
            f.write_str(".")?;
            fmt::Display::fmt(&(tenths % 10), f)?;
        }
        f.write_str(" ")?;
        f.write_str(unit)
    }
}

#[derive(Debug)]
pub struct File {
    pub name: String,
    pub path: String,
    pub size: Size,
    pub is_dir: bool,
}

pub struct Entry<H = ()> {
    pub name: String,
    pub is_dir: bool,
    pub handle: H,
}

pub trait Disk {
    type Handle;
    fn list(&self, path: &Path) -> Result<Vec<Entry<Self::Handle>>, Error>;
    fn stat(&self, entry: &Entry<Self::Handle>) -> Result<u64, Error>;
}

#[derive(Clone, Copy)]
pub struct RealDisk;

impl Disk for RealDisk {
    type Handle = fs::DirEntry;
    fn list(&self, path: &Path) -> Result<Vec<Entry<Self::Handle>>, Error> {
        if !fs::symlink_metadata(path)?.is_dir() {
            return Err(Error::new(
                ErrorKind::NotADirectory,
                "expected a directory without following links",
            ));
        }
        fs::read_dir(path)?
            .map(|result| {
                let entry = result?;
                let name = entry.file_name().into_string().map_err(|name| {
                    Error::new(
                        ErrorKind::InvalidData,
                        String::from("non-UTF-8 entry ") + &name.to_string_lossy(),
                    )
                })?;
                let is_dir = entry.file_type().map_err(|error| at(&entry.path(), error))?.is_dir();
                Ok(Entry { name, is_dir, handle: entry })
            })
            .collect()
    }

    fn stat(&self, entry: &Entry<Self::Handle>) -> Result<u64, Error> {
        Ok(entry.handle.metadata()?.len())
    }
}

pub(crate) fn at(path: &Path, error: Error) -> Error {
    Error::new(error.kind(), path.display().to_string() + ": " + &error.to_string())
}

pub fn ls(path: impl AsRef<Path>) -> Query<Files<RealDisk>> {
    Query::new(Files::new(RealDisk, path, false))
}

pub fn walk(path: impl AsRef<Path>) -> Query<Files<RealDisk>> {
    Query::new(Files::new(RealDisk, path, true))
}

pub struct Files<D> {
    pub(crate) disk: D,
    root: PathBuf,
    recursive: bool,
}

impl<D> Files<D> {
    pub fn new(disk: D, path: impl AsRef<Path>, recursive: bool) -> Self {
        Self { disk, root: path.as_ref().to_owned(), recursive }
    }
}

enum Pending<H> {
    List(PathBuf),
    Visit(PathBuf, Vec<Entry<H>>),
}

impl<D: Disk> Source for Files<D> {
    type Row = File;
    type Entry = Entry<D::Handle>;
    type Size = Size;

    const FIELDS: &'static [Field] = &[Field::Entry(0), Field::Path, Field::Size, Field::Entry(1)];
    const STAT: bool = true;

    fn size(row: &File) -> Size {
        row.size
    }

    fn ordered(&self) -> Option<usize> {
        (!self.recursive).then_some(0)
    }

    fn explain(&self) -> String {
        let mut plan = String::from(if self.recursive { "walk " } else { "list " });
        plan.push_str(&self.root.to_string_lossy());
        plan
    }

    fn scan(
        self,
        tests: &impl Checks<Self>,
        cutoff: &Cell<Option<Size>>,
        mut emit: impl FnMut(File) -> bool,
    ) -> Result<(), Error> {
        let mut pending = Vec::from([Pending::List(self.root)]);
        while let Some(step) = pending.last_mut() {
            match step {
                Pending::List(dir) => {
                    let mut entries = self.disk.list(dir).map_err(|error| at(dir, error))?;
                    entries.sort_unstable_by(|a, b| b.name.cmp(&a.name));
                    *step = Pending::Visit(core::mem::take(dir), entries);
                }
                Pending::Visit(dir, entries) => {
                    let Some(entry) = entries.pop() else {
                        pending.pop();
                        continue;
                    };
                    if self.recursive && entry.name == ".git" {
                        continue;
                    }
                    let descend = self.recursive && entry.is_dir;
                    let make_path = || {
                        dir.join(&entry.name).into_os_string().into_string().map_err(|name| {
                            at(
                                Path::new(&name),
                                Error::new(ErrorKind::InvalidData, "non-UTF-8 path"),
                            )
                        })
                    };
                    let early = descend || tests.needs_path();
                    let mut path = if early { make_path()? } else { String::new() };
                    // Queue a directory even when its own row will be rejected.
                    let child = descend.then(|| PathBuf::from(&path));
                    let row = if tests.entry(&entry, &path) {
                        let size = if entry.is_dir {
                            Size(0)
                        } else {
                            Size(
                                self.disk
                                    .stat(&entry)
                                    .map_err(|error| at(&dir.join(&entry.name), error))?,
                            )
                        };
                        // Ties lose to earlier rows. Never skip an observable check.
                        let lost =
                            tests.can_prune() && cutoff.get().is_some_and(|last| size <= last);
                        if tests.sized(&entry, &path, size) && !lost {
                            if !early {
                                path = make_path()?;
                            }
                            Some(File { name: entry.name, path, size, is_dir: entry.is_dir })
                        } else {
                            None
                        }
                    } else {
                        None
                    };
                    if let Some(dir) = child {
                        pending.push(Pending::List(dir));
                    }
                    if let Some(row) = row {
                        if tests.row(&row) && !emit(row) {
                            break;
                        }
                    }
                }
            }
        }
        Ok(())
    }
}
