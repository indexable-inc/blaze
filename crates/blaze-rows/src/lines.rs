//! A file scan feeds the ordinary row planner. Only sort and explicit collection retain rows.
use crate::files::at;
use crate::query::{All, Checks, FileSource, Limited, Sorted, Then};
use crate::storage::Storage;
use crate::{Error, Query, Render, Source, Write};
use core::cell::Cell;
use std::io::ErrorKind;
use std::path::Path;
use std::rc::Rc;

pub struct Line {
    pub path: String,
    pub number: usize,
    pub text: String,
}

pub struct Scan<S, P> {
    input: Query<S, P>,
    skipped: Rc<Cell<usize>>,
}

impl<S: FileSource, P: Checks<S>> Query<S, P>
where
    S::Disk: Storage,
{
    pub fn lines(self) -> Lines<Scan<S, P>> {
        let skipped = Rc::new(Cell::new(0));
        Lines(Query::new(Scan { input: self, skipped: skipped.clone() }), skipped)
    }

    pub(crate) fn texts(
        self,
        mut visit: impl FnMut(String, String) -> Result<bool, Error>,
    ) -> Result<usize, Error> {
        let disk = self.source.disk();
        let mut skipped = 0;
        self.try_drive(|file| {
            if file.is_dir {
                return Ok(true);
            }
            let path = Path::new(&file.path);
            let bytes = match disk.load(path) {
                Ok(bytes) => bytes,
                Err(error) if error.kind() == ErrorKind::InvalidInput => return Ok(true),
                Err(error) => return Err(at(path, error)),
            };
            match String::from_utf8(bytes) {
                Ok(text) => visit(file.path, text),
                Err(_) => {
                    skipped += 1;
                    Ok(true)
                }
            }
        })?;
        Ok(skipped)
    }
}

impl<S: FileSource, P: Checks<S>> Source for Scan<S, P>
where
    S::Disk: Storage,
{
    type Row = Line;
    type Entry = ();
    type Size = ();
    fn size(_: &Line) {}
    fn explain(&self) -> String {
        self.input.explain() + "\nlines"
    }
    fn scan(
        self,
        tests: &impl Checks<Self>,
        _: &Cell<Option<()>>,
        mut emit: impl FnMut(Line) -> bool,
    ) -> Result<(), Error> {
        let n = self.input.texts(|path, text| {
            for (i, s) in text.lines().enumerate() {
                let row = Line { path: path.clone(), number: i + 1, text: s.into() };
                if tests.row(&row) && !emit(row) {
                    return Ok(false);
                }
            }
            Ok(true)
        })?;
        self.skipped.set(n);
        Ok(())
    }
}

pub struct Lines<S, P = All>(Query<S, P>, Rc<Cell<usize>>);
pub struct Collected {
    pub rows: Vec<Line>,
    pub skipped: usize,
}

pub struct Count {
    pub rows: usize,
    pub skipped: usize,
}

impl<S: Source<Row = Line>, P: Checks<S>> Lines<S, P> {
    pub fn r#where<F: Fn(&Line) -> bool>(self, f: F) -> Lines<S, Then<P, F>> {
        Lines(self.0.r#where(f), self.1)
    }
    pub fn sort<K: Ord, F: Fn(&Line) -> K>(self, key: F) -> Lines<Sorted<S, P, F>> {
        Lines(self.0.sort(key), self.1)
    }
    pub fn take(self, n: usize) -> Lines<Limited<S, P>> {
        Lines(self.0.take(n), self.1)
    }
    pub fn explain(&self) -> String {
        self.0.explain()
    }
    pub fn count(self) -> Result<Count, Error> {
        Ok(Count { rows: self.0.count()?, skipped: self.1.get() })
    }
    pub fn run(self) -> Result<Collected, Error> {
        Ok(Collected { rows: self.0.run()?, skipped: self.1.get() })
    }
}

pub(crate) fn skips(n: usize, out: &mut dyn Write) -> Result<(), Error> {
    if n != 0 {
        write!(out, ", skipped {} non-UTF-8 files", n)?;
    }
    Ok(())
}

impl Render for Collected {
    fn render(self, out: &mut dyn Write) -> Result<(), Error> {
        let n = self.rows.len();
        for line in self.rows {
            line.render(out)?;
            out.write_all(b"\n")?;
        }
        total(n, self.skipped, out)
    }
}

fn total(n: usize, skipped: usize, out: &mut dyn Write) -> Result<(), Error> {
    write!(out, "{} rows", n)?;
    skips(skipped, out)
}

impl Render for Count {
    fn render(self, out: &mut dyn Write) -> Result<(), Error> {
        self.rows.render(out)?;
        skips(self.skipped, out)
    }
}

pub(crate) fn clipped(s: &str, out: &mut dyn Write) -> Result<(), Error> {
    if let Some((end, _)) = s.char_indices().nth(200) {
        out.write_all(s[..end].as_bytes())?;
        out.write_all("…".as_bytes())
    } else {
        out.write_all(s.as_bytes())
    }
}

impl Render for Line {
    fn render(self, out: &mut dyn Write) -> Result<(), Error> {
        write!(out, "{}:{}: ", self.path, self.number)?;
        clipped(&self.text, out)
    }
}

impl<S: Source<Row = Line>, P: Checks<S>> Render for Lines<S, P> {
    fn render(self, out: &mut dyn Write) -> Result<(), Error> {
        let mut rows = 0usize;
        self.0.try_drive(|line| {
            line.render(out)?;
            out.write_all(b"\n")?;
            rows += 1;
            Ok(true)
        })?;
        total(rows, self.1.get(), out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn show_clips_at_a_character_and_accounts_for_binary_files() {
        let text = "é".repeat(201);
        let line = Line { path: "a".into(), number: 7, text };
        let mut out = Vec::new();
        Collected { rows: Vec::from([line]), skipped: 2 }.render(&mut out).unwrap();
        let s = String::from_utf8(out).unwrap();
        assert!(s.starts_with("a:7: é") && s.contains("…") && s.contains("skipped 2"));
    }
}
