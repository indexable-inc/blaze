use blaze_rows::query::Checks;
use blaze_rows::{Error, Query, Source};
use std::cell::Cell;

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

    type Entry = ();
    type Size = ();
    fn size(_: &Self::Row) {}

    fn explain(&self) -> String {
        String::from("stream")
    }

    fn scan(
        self,
        tests: &impl Checks<Self>,
        _: &Cell<Option<()>>,
        mut emit: impl FnMut(Self::Row) -> bool,
    ) -> Result<(), Error> {
        for key in (0..100).rev() {
            // Only the heap can still own rows when it asks for the next one.
            (self.0.get() <= 3).then_some(()).expect("sort retained more than three rows");
            self.0.set(self.0.get() + 1);
            let row = Row { live: self.0, key };
            if tests.row(&row) && !emit(row) {
                break;
            }
        }
        Ok(())
    }
}

#[test]
fn sort_take_bounds_live_rows() {
    let live = Cell::new(0);
    let rows = Query::new(Stream(&live)).sort(|row| row.key).take(3).run().unwrap();
    let keys: Vec<usize> = rows.into_iter().map(|row| row.key).collect();
    (keys == [0, 1, 2] && live.get() == 0).then_some(()).unwrap();
}
