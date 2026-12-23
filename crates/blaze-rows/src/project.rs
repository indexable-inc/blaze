//! One project answer. The caller owns both the input and the backing storage.
use super::{Error, Query, Render, Source, Write, io};
use crate::query::Checks;
use core::cell::Cell;
use core::str;

pub struct Row<'a> {
    pub crate_name: &'a str,
    pub file: &'a str,
    pub line: u32,
    pub code: &'a str,
    pub message: &'a str,
}

pub struct Answer<'a>(&'a [u8]);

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

fn decode<'a>(bytes: &mut &'a [u8]) -> Result<Row<'a>, Error> {
    Ok(Row {
        crate_name: field(bytes)?,
        file: field(bytes)?,
        line: word(bytes)?,
        code: field(bytes)?,
        message: field(bytes)?,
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
        Ok(Query::new(Answer(rest)))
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
            let row = decode(&mut bytes)?;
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
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn filters_a_project_answer_and_rejects_truncation() {
        let input = b"\x2b\0\0\0\x05\0\0\0check\0\0\0\0\x01\0\0\0a\x01\0\0\0b\x07\0\0\0\x05\0\0\0E0507\x03\0\0\0bad";
        let mut buf = [0; 43];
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
        assert!(decode(&mut &input[4..12]).is_err());
    }
}
