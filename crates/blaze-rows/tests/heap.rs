#![no_std]

extern crate alloc;

use alloc::{string::String, vec::Vec};
use blaze_rows::code::{Code, Id, Value};
use blaze_rows::{Error, Query, Source};
use bstd::{cx::Cx, io::Io};
use core::{cell::Cell, time::Duration};

struct Stream<'a>(&'a Cell<usize>);

struct Row<'a> {
    live: &'a Cell<usize>,
    key: usize,
}

impl Drop for Row<'_> {
    fn drop(&mut self) {
        self.live.set(self.live.get() - 1);
    }
}

impl<'a> Source for Stream<'a> {
    type Row = Row<'a>;

    fn accept(&mut self, _: &Code, _: Id, _: &dyn Fn(Id) -> Option<Value>) -> bool {
        false
    }

    fn explain(&self) -> String {
        String::from("stream")
    }

    fn rows(self, _: Cx) -> impl Iterator<Item = Result<Self::Row, Error>> {
        (0..100).rev().map(move |key| {
            // Only the heap can still own rows when it asks for the next one.
            (self.0.get() <= 3).then_some(()).expect("sort retained more than three rows");
            self.0.set(self.0.get() + 1);
            Ok(Row { live: self.0, key })
        })
    }
}

#[test]
fn sort_take_bounds_live_rows() {
    let live = Cell::new(0);
    let cx = Io::sim(1).cx(Duration::MAX, 65536).unwrap();
    let rows = with cx = cx {
        Query::new(Stream(&live)).sort(|row| row.key).take(3).run().unwrap()
    };
    let keys: Vec<usize> = rows.into_iter().map(|row| row.key).collect();
    (keys == [0, 1, 2] && live.get() == 0).then_some(()).unwrap();
}
