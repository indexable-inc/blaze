//! Rows filtered and sorted with closures whose code the library can read.
#![feature(intrinsics, lang_items)]
#![allow(internal_features)]

pub mod channel;
pub mod code;
mod explain;
pub mod files;
pub mod plan;
#[cfg(test)]
pub mod project;
pub mod query;
pub mod storage;
pub mod lines;
pub mod edit;

pub use query::{Error, Query, Source};

pub mod prelude {
    pub use crate::channel::{Channel, ChannelQuery, Codec, Disk, channel, channel_shape, channels, row_type};
    pub use crate::edit::edit;
    pub use crate::lines::Line;
    pub use crate::storage::{read, write};
    pub use crate::files::{File, Size, ls, walk};
    pub use crate::{Query, Show};
}

use files::File;
use std::io::{self, Write};

pub trait Show {
    fn show(self) -> Result<(), Error>;
}

trait Render {
    fn render(self, out: &mut dyn Write) -> Result<(), Error>;
}

impl<T: Render> Show for T {
    fn show(self) -> Result<(), Error> {
        let mut out = io::stdout().lock();
        self.render(&mut out)?;
        out.write_all(b"\n")?;
        out.flush()
    }
}

trait Scalar: std::fmt::Display {}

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
    fn render(self, out: &mut dyn Write) -> Result<(), Error> {
        out.write_all(self.to_string().as_bytes())
    }
}

impl Render for () {
    fn render(self, out: &mut dyn Write) -> Result<(), Error> {
        out.write_all(b"()")
    }
}

impl<T: Render> Render for Option<T> {
    fn render(self, out: &mut dyn Write) -> Result<(), Error> {
        match self {
            None => out.write_all(b"None"),
            Some(value) => {
                out.write_all(b"Some(")?;
                value.render(out)?;
                out.write_all(b")")
            }
        }
    }
}

impl<T: Render> Render for Vec<T> {
    fn render(self, out: &mut dyn Write) -> Result<(), Error> {
        out.write_all(b"[")?;
        for (i, value) in self.into_iter().enumerate() {
            if i != 0 {
                out.write_all(b", ")?;
            }
            value.render(out)?;
        }
        out.write_all(b"]")
    }
}

trait ListingRow {
    fn measure(&self) -> String;
    fn label(&self, out: &mut dyn Write) -> Result<(), Error>;
}

impl ListingRow for File {
    fn measure(&self) -> String {
        self.size.to_string()
    }
    fn label(&self, out: &mut dyn Write) -> Result<(), Error> {
        out.write_all(self.path.as_bytes())
    }
}

impl<S: Source, P: query::Checks<S>> Render for Query<S, P> where S::Row: ListingRow {
    fn render(self, out: &mut dyn Write) -> Result<(), Error> {
        let rows = self.run()?;
        let width = rows.iter().map(|row| row.measure().len()).max().unwrap_or(0);
        for row in &rows {
            let size = row.measure();
            out.write_all(" ".repeat(width - size.len()).as_bytes())?;
            out.write_all(size.as_bytes())?;
            out.write_all(b"  ")?;
            row.label(out)?;
            out.write_all(b"\n")?;
        }
        rows.len().render(out)?;
        out.write_all(b" rows")
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use files::{Disk, Entry, Files};
    use std::path::Path;

    struct Listing;

    impl Disk for Listing {
        type Handle = ();
        fn list(&self, _: &Path) -> Result<Vec<Entry>, Error> {
            Ok(Vec::from([
                Entry { name: "a".into(), is_dir: true, handle: () },
                Entry { name: "b".into(), is_dir: false, handle: () },
            ]))
        }

        fn stat(&self, _: &Entry) -> Result<u64, Error> {
            Ok(12300)
        }
    }

    #[test]
    fn aligns_sizes_and_renders_nested_values() {
        let mut out = Vec::new();
        Query::new(Files::new(Listing, "", false)).render(&mut out).unwrap();
        (out == b"    0 B  a\n12.3 kB  b\n2 rows").then_some(()).unwrap();
        out.clear();
        Vec::from([Some("a"), None]).render(&mut out).unwrap();
        (out == b"[Some(a), None]").then_some(()).unwrap();
    }
}

impl<T: Render> Render for Result<T, Error> {
    fn render(self, out: &mut dyn Write) -> Result<(), Error> {
        self?.render(out)
    }
}
