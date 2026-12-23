//! Rows filtered and sorted with closures whose code the library can read.
#![no_std]
#![feature(intrinsics)]
#![allow(internal_features)]

extern crate alloc;

pub mod code;
pub mod files;
pub mod query;

pub use query::{Error, Query, Source};

pub mod prelude {
    pub use crate::files::{File, Listing, Size, ls, ls_all, walk};
    pub use crate::{Query, Show};
}

use files::File;
use alloc::{string::{String, ToString}, vec::Vec};
use bstd::{cx::Cx, out::{Out, OutError}};
use core::fmt;

#[derive(Debug)]
pub enum ShowError {
    Files(Error),
    Output(OutError),
}

impl From<Error> for ShowError {
    fn from(error: Error) -> Self {
        Self::Files(error)
    }
}

impl From<OutError> for ShowError {
    fn from(error: OutError) -> Self {
        Self::Output(error)
    }
}

impl fmt::Display for ShowError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Files(error) => fmt::Display::fmt(error, f),
            Self::Output(error) => fmt::Display::fmt(error, f),
        }
    }
}

impl core::error::Error for ShowError {}

pub trait Show {
    fn show(self) -> Result<(), ShowError> using cx: &Cx, out: &Out;
}

trait Render {
    fn render(self) -> Result<(), ShowError> using cx: &Cx, out: &Out;
}

impl<T: Render> Show for T {
    fn show(self) -> Result<(), ShowError> using cx: &Cx, out: &Out {
        self.render()?;
        out.write_all(cx, b"\n")?;
        out.flush(cx)?;
        Ok(())
    }
}

trait Scalar: fmt::Display {}

impl Scalar for bool {}
impl Scalar for char {}
impl Scalar for &str {}
impl Scalar for String {}
impl Scalar for i8 {}
impl Scalar for i16 {}
impl Scalar for i32 {}
impl Scalar for i64 {}
impl Scalar for i128 {}
impl Scalar for isize {}
impl Scalar for u8 {}
impl Scalar for u16 {}
impl Scalar for u32 {}
impl Scalar for u64 {}
impl Scalar for u128 {}
impl Scalar for usize {}
impl Scalar for f32 {}
impl Scalar for f64 {}
impl Scalar for files::Size {}

impl<T: Scalar> Render for T {
    fn render(self) -> Result<(), ShowError> using cx: &Cx, out: &Out {
        out.write_all(cx, self.to_string().as_bytes()).map_err(ShowError::Output)
    }
}

impl Render for () {
    fn render(self) -> Result<(), ShowError> using cx: &Cx, out: &Out {
        out.write_all(cx, b"()").map_err(ShowError::Output)
    }
}

impl<T: Render> Render for Option<T> {
    fn render(self) -> Result<(), ShowError> using cx: &Cx, out: &Out {
        match self {
            None => out.write_all(cx, b"None").map_err(ShowError::Output),
            Some(value) => {
                out.write_all(cx, b"Some(")?;
                value.render()?;
                out.write_all(cx, b")").map_err(ShowError::Output)
            }
        }
    }
}

impl<T: Render> Render for Vec<T> {
    fn render(self) -> Result<(), ShowError> using cx: &Cx, out: &Out {
        out.write_all(cx, b"[")?;
        for (i, value) in self.into_iter().enumerate() {
            if i != 0 {
                out.write_all(cx, b", ")?;
            }
            value.render()?;
        }
        out.write_all(cx, b"]").map_err(ShowError::Output)
    }
}

impl<'a, S: Source<Row = File> + 'a> Render for Query<'a, S> {
    fn render(self) -> Result<(), ShowError> using cx: &Cx, out: &Out {
        let rows = self.run()?;
        let width = rows.iter().map(|row| row.size.to_string().len()).max().unwrap_or(0);
        for row in &rows {
            let size = row.size.to_string();
            out.write_all(cx, " ".repeat(width - size.len()).as_bytes())?;
            out.write_all(cx, size.as_bytes())?;
            out.write_all(cx, b"  ")?;
            out.write_all(cx, row.path.as_str().as_bytes())?;
            out.write_all(cx, b"\n")?;
        }
        rows.len().render()?;
        out.write_all(cx, b" rows").map_err(ShowError::Output)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use files::Listing;
    use bstd::{fs::write_atomic, io::Io, path::Path};
    use core::time::Duration;

    #[test]
    fn aligns_sizes_and_renders_nested_values() {
        let io = Io::sim(1);
        let cx = io.cx(Duration::MAX, 1 << 20).unwrap();
        let root = io.need_fs().unwrap().root();
        write_atomic(&cx, &root, &Path::new("a/child").unwrap(), b"").unwrap();
        write_atomic(&cx, &root, &Path::new("b").unwrap(), &[0; 12300]).unwrap();
        with cx = cx, out = io.need_out().unwrap() {
            root.ls_all().show().unwrap();
            Vec::from([Some("a"), None]).show().unwrap();
        }
        let bytes = io.script(|host| host.out.clone()).unwrap();
        assert_eq!(bytes, b"    0 B  a\n12.3 kB  b\n2 rows\n[Some(a), None]\n");
    }
}
