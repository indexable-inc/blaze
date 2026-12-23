//! One project answer. The caller owns both the input and the backing storage.
use super::{Error, Query, Render, Source, Write, io};
use crate::query::Checks;
use core::cell::Cell;
use core::str;
use crate::edit::{Change, Edit, Summary};
use crate::files::RealDisk;

pub struct Replacement<'a> {
    pub file: &'a str,
    pub start: usize,
    pub end: usize,
    pub text: &'a str,
    original: &'a str,
}

pub struct Fix<'a> {
    pub label: &'a str,
    pub name: &'a str,
    pub kind: &'a str,
    pub scope: &'a str,
    pub outcome: &'a str,
    pub removed: &'a str,
    pub first: &'a str,
    pub edits: Vec<Replacement<'a>>,
}

pub struct Row<'a> {
    pub crate_name: &'a str,
    pub file: &'a str,
    pub line: u32,
    pub code: &'a str,
    pub message: &'a str,
    pub fixes: Vec<Fix<'a>>,
}

pub struct Answer<'a>(&'a [u8], Vec<&'a str>);

fn invalid() -> Error {
    io::ErrorKind::InvalidData.into()
}

fn word(bytes: &mut &[u8]) -> Result<u32, Error> {
    let (head, rest) = bytes.split_at_checked(4).ok_or_else(invalid)?;
    *bytes = rest;
    Ok(u32::from_le_bytes(head.try_into().map_err(|_| invalid())?))
}

fn field<'a>(bytes: &mut &'a [u8]) -> Result<&'a str, Error> {
    let n = word(bytes)? as usize;
    let (head, rest) = bytes.split_at_checked(n).ok_or_else(invalid)?;
    *bytes = rest;
    str::from_utf8(head).map_err(|_| invalid())
}

fn fixes<'a>(bytes: &mut &'a [u8], sources: &[&'a str]) -> Result<Vec<Fix<'a>>, Error> {
    let mut fixes = Vec::new();
    for _ in 0..word(bytes)? {
        let mut fix = Fix {
            label: field(bytes)?,
            name: field(bytes)?,
            kind: field(bytes)?,
            scope: field(bytes)?,
            outcome: field(bytes)?,
            removed: field(bytes)?,
            first: field(bytes)?,
            edits: Vec::new(),
        };
        for _ in 0..word(bytes)? {
            let edit = Replacement {
                file: field(bytes)?,
                start: word(bytes)? as usize,
                end: word(bytes)? as usize,
                text: field(bytes)?,
                original: *sources.get(word(bytes)? as usize).ok_or_else(invalid)?,
            };
            if edit.original.get(edit.start..edit.end).is_none() {
                return Err(invalid());
            }
            fix.edits.push(edit);
        }
        if fix.edits.is_empty() {
            return Err(invalid());
        }
        fixes.push(fix);
    }
    Ok(fixes)
}

fn decode<'a>(bytes: &mut &'a [u8], sources: &[&'a str]) -> Result<Row<'a>, Error> {
    Ok(Row {
        crate_name: field(bytes)?,
        file: field(bytes)?,
        line: word(bytes)?,
        code: field(bytes)?,
        message: field(bytes)?,
        fixes: fixes(bytes, sources)?,
    })
}

/// A single-use grant. A different operation or target cannot consume the answer.
pub struct Project<'a, R> {
    input: R,
    storage: &'a mut [u8],
}

type Rows<'a> = Result<Query<Answer<'a>>, Error>;

impl<'a, R: io::Read> Project<'a, R> {
    pub fn new(input: R, storage: &'a mut [u8]) -> Self {
        Self { input, storage }
    }

    pub fn check(self) -> Rows<'a> {
        self.receive("check", "")
    }

    pub fn build(self, bin: Option<&str>) -> Rows<'a> {
        self.receive("build", bin.unwrap_or(""))
    }

    pub fn test(self, filter: Option<&str>) -> Rows<'a> {
        self.receive("test", filter.unwrap_or(""))
    }

    pub fn sig(self, path: &str) -> Rows<'a> {
        self.receive("sig", path)
    }

    fn receive(self, operation: &str, target: &str) -> Rows<'a> {
        let Self { mut input, storage } = self;
        let mut size = [0; 4];
        input.read_exact(&mut size)?;
        let bytes = storage.get_mut(..u32::from_le_bytes(size) as usize).ok_or_else(invalid)?;
        input.read_exact(bytes)?;
        let mut rest: &[u8] = bytes;
        if field(&mut rest)? != operation || field(&mut rest)? != target {
            return Err(invalid());
        }
        let mut sources = Vec::new();
        for _ in 0..word(&mut rest)? {
            sources.push(field(&mut rest)?);
        }
        Ok(Query::new(Answer(rest, sources)))
    }
}

impl<'a> Source for Answer<'a> {
    type Row = Row<'a>;

    type Entry = ();
    type Size = ();
    fn size(_: &Self::Row) {}

    fn explain(&self) -> String {
        "project".into()
    }

    fn scan(
        self,
        tests: &impl Checks<Self>,
        _: &Cell<Option<()>>,
        mut emit: impl FnMut(Self::Row) -> bool,
    ) -> Result<(), Error> {
        let mut bytes = self.0;
        while !bytes.is_empty() {
            let row = decode(&mut bytes, &self.1)?;
            if tests.row(&row) && !emit(row) {
                break;
            }
        }
        Ok(())
    }
}

impl Render for Row<'_> {
    fn render(self, out: &mut dyn Write) -> Result<(), Error> {
        write!(
            out,
            "{} {}:{} {} {}",
            self.crate_name, self.file, self.line, self.code, self.message
        )?;
        let mut skipped = 0;
        let mut accept = None;
        for fix in self.fixes {
            if fix.outcome == "untried" {
                skipped += 1;
            }
            let automatic = fix.kind == "sure" && fix.outcome == "checks";
            if !automatic && accept.is_none() && (fix.outcome == "checks" || fix.outcome == "then") {
                accept = Some(fix.label);
            }
            let key = if automatic { "sure" } else { fix.label };
            write!(out, "\n  {}  {}  {}", key, fix.name, fix.outcome)?;
            if !fix.scope.is_empty() {
                write!(out, " ({})", fix.scope)?;
            }
            if !fix.removed.is_empty() {
                write!(out, " removes {}", fix.removed)?;
            }
            if !fix.first.is_empty() {
                write!(out, " {}", fix.first)?;
            }
        }
        if skipped != 0 {
            write!(out, "\n  {} not tried", skipped)?;
        }
        if let Some(label) = accept {
            write!(out, "\naccept: project.fix(\"{}:{}\", \"{}\")", self.file, self.line, label)?;
        }
        Ok(())
    }
}

pub struct Plan<'a> {
    edit: Edit<RealDisk>,
    left: Vec<Row<'a>>,
    overlaps: usize,
    next: Option<&'a str>,
}

pub struct Written {
    summary: Summary,
    overlaps: usize,
}

impl Render for Written {
    fn render(self, out: &mut dyn Write) -> Result<(), Error> {
        self.summary.render(out)?;
        show_overlaps(self.overlaps, out)
    }
}

fn show_overlaps(n: usize, out: &mut dyn Write) -> Result<(), Error> {
    if n != 0 {
        write!(out, "\nkept the first fix, skipped {} overlapping fixes", n)?;
    }
    Ok(())
}

impl Plan<'_> {
    pub fn write(self) -> Result<Written, Error> {
        if let Some(first) = self.next {
            return Err(Error::other(String::from("fix adds an error: ") + first));
        }
        Ok(Written { summary: self.edit.write()?, overlaps: self.overlaps })
    }
}

impl Render for Plan<'_> {
    fn render(self, out: &mut dyn Write) -> Result<(), Error> {
        self.edit.render(out)?;
        show_overlaps(self.overlaps, out)?;
        if let Some(first) = self.next {
            write!(out, "\nthen {}", first)?;
        }
        write!(out, "\n{} rows left unselected", self.left.len())?;
        for row in self.left {
            write!(out, "\n{}:{} {} {}", row.file, row.line, row.code, row.message)?;
        }
        Ok(())
    }
}

impl<'a> Query<Answer<'a>> {
    pub fn fix(self) -> Result<Plan<'a>, Error> {
        plan(self.run()?, None)
    }

    pub fn choice(self, location: &str, label: &str) -> Result<Plan<'a>, Error> {
        let (file, line) = location.rsplit_once(':').ok_or_else(invalid)?;
        let number = line.parse::<u32>().map_err(|_| invalid())?;
        plan(self.run()?, Some((file, number, label)))
    }
}

fn overlaps(a: &Replacement<'_>, b: &Replacement<'_>) -> bool {
    a.file == b.file && (a.start == b.start || (a.start < b.end && b.start < a.end))
}

fn plan<'a>(
    rows: Vec<Row<'a>>,
    choice: Option<(&str, u32, &str)>,
) -> Result<Plan<'a>, Error> {
    let mut left = Vec::new();
    let mut edits = Vec::new();
    let mut skipped = 0;
    let mut next = None;
    for mut row in rows {
        let index = row.fixes.iter().position(|f| {
            if let Some((file, line, label)) = choice {
                row.line == line && f.label == label && (row.file == file
                    || row.file.strip_suffix(file).is_some_and(|prefix| prefix.ends_with('/')))
            } else {
                f.kind == "sure" && f.outcome == "checks"
            }
        });
        let Some(i) = index else {
            left.push(row);
            continue;
        };
        let fix = row.fixes.remove(i);
        if choice.is_some() {
            if !edits.is_empty() {
                return Err(Error::other("ambiguous fix location, use the full file path"));
            }
            if fix.outcome == "then" {
                next = Some(fix.first);
            } else if fix.outcome != "checks" {
                return Err(Error::other("fix did not pass its check"));
            }
        }
        for (i, edit) in fix.edits.iter().enumerate() {
            if fix.edits[..i].iter().any(|e| overlaps(edit, e)) {
                return Err(invalid());
            }
        }
        if fix.edits.iter().any(|edit| edits.iter().any(|e| overlaps(edit, e))) {
            skipped += 1;
            left.push(row);
            continue;
        }
        edits.extend(fix.edits);
    }
    if choice.is_some() && edits.is_empty() {
        return Err(Error::other("no fix with that label at this location"));
    }
    // Offsets refer to the input. Later ranges cannot shift earlier ones.
    edits.sort_unstable_by(|a, b| a.file.cmp(b.file).then(b.start.cmp(&a.start)));
    let mut changes: Vec<Change> = Vec::new();
    for edit in edits {
        if changes.last().is_none_or(|c| c.path != edit.file) {
            changes.push(Change {
                path: edit.file.into(),
                before: edit.original.into(),
                after: edit.original.into(),
                replacements: 0,
            });
        }
        let c = changes.last_mut().ok_or_else(invalid)?;
        if c.before != edit.original {
            return Err(invalid());
        }
        c.after.replace_range(edit.start..edit.end, edit.text);
        c.replacements += 1;
    }
    Ok(Plan { edit: Edit::batch(RealDisk, changes, 0), left, overlaps: skipped, next })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn decode_source_index_and_validate_edit_boundaries() {
        let input = b"\x01\0\0\0\x01\0\0\0a\x02\0\0\0Ok\x04\0\0\0sure\x03\0\0\0app\x06\0\0\0checks\0\0\0\0\0\0\0\0\x01\0\0\0\x01\0\0\0b\0\0\0\0\x01\0\0\0\x05\0\0\0Ok(x)\0\0\0\0";
        assert!(fixes(&mut &input[..], &[]).is_err());
        assert!(fixes(&mut &input[..], &["é"]).is_err());
        let mut data = &input[..];
        let got = fixes(&mut data, &["x"]).unwrap();
        assert!(data.is_empty());
        assert_eq!(got[0].edits[0].text, "Ok(x)");
    }

    fn fault(start: usize, text: &'static str, kind: &'static str) -> Row<'static> {
        Row {
            crate_name: "app",
            file: "src/job.rs",
            line: 12,
            code: "E0308",
            message: "mismatch",
            fixes: vec![Fix {
                label: "a",
                name: text,
                kind,
                scope: "app",
                outcome: "checks",
                removed: "E0308",
                first: "",
                edits: vec![Replacement {
                    file: "src/job.rs", start, end: start + 1, text, original: "a b c",
                }],
            }],
        }
    }

    #[test]
    fn fixes_use_original_offsets_and_keep_the_first_overlap() {
        let rows = vec![
            fault(0, "Ok(a)", "sure"),
            fault(0, "Some(a)", "sure"),
            fault(2, "b?", "choice"),
            fault(4, "Ok(c)", "sure"),
        ];
        let mut out = Vec::new();
        plan(rows, None).unwrap().render(&mut out).unwrap();
        let s = String::from_utf8(out).unwrap();
        assert!(s.contains("Ok(a) b Ok(c)") && s.contains("overlapping"));
        assert!(s.contains("2 rows left"));
    }

    #[test]
    fn select_only_one_matching_choice() {
        let pick = Some(("job.rs", 12, "a"));
        let mut out = Vec::new();
        plan(vec![fault(2, "b?", "choice")], pick).unwrap().render(&mut out).unwrap();
        assert!(String::from_utf8(out).unwrap().contains("a b? c"));
        assert!(plan(vec![fault(2, "b?", "choice"), fault(4, "c?", "choice")], pick).is_err());
        let mut next = fault(2, "b?", "choice");
        next.fixes[0].outcome = "then";
        next.fixes[0].first = "mismatch";
        assert!(plan(vec![next], pick).unwrap().write().err().unwrap().to_string().contains("mismatch"));
    }

    #[test]
    fn filters_a_project_answer_and_rejects_truncation() {
        let input = b"\x33\0\0\0\x05\0\0\0check\0\0\0\0\0\0\0\0\x01\0\0\0a\x01\0\0\0b\x07\0\0\0\x05\0\0\0E0507\x03\0\0\0bad\0\0\0\0";
        let mut buf = [0; 51];
        let rows = Project::new(&input[..], &mut buf)
            .check()
            .unwrap()
            .r#where(|row| row.code == "E0507")
            .run()
            .unwrap();
        assert_eq!(rows.len(), 1);
        assert_eq!(rows[0].line, 7);
        assert!(Project::new(&input[..10], &mut buf).check().is_err());
        assert!(Project::new(&input[..], &mut buf).test(None).is_err());
        assert!(decode(&mut &input[4..12], &[]).is_err());
    }
}
