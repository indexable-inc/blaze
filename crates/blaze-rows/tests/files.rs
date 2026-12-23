use blaze_rows::files::{Disk, Entry, Files};
use blaze_rows::prelude::*;
use std::cell::Cell;
use std::io;
use std::path::Path;

#[track_caller]
fn check(ok: bool) {
    ok.then_some(()).expect("unexpected plan or rows");
}

#[derive(Default)]
struct Table {
    lists: Cell<usize>,
    stats: Cell<usize>,
    broken: bool,
}

impl Disk for &Table {
    fn list(&self, path: &Path) -> io::Result<Vec<Entry>> {
        self.lists.set(self.lists.get() + 1);
        let names: &[(&str, bool)] = if path == Path::new("src") {
            &[("d.rs", false), ("sub", true), ("c.rs", false), ("a", false), ("b.rs", false)]
        } else if path == Path::new("src/sub") {
            &[("e.rs", false)]
        } else {
            return Err(io::ErrorKind::NotFound.into());
        };
        Ok(names.iter().map(|&(name, is_dir)| Entry { name: name.into(), is_dir }).collect())
    }

    fn stat(&self, path: &Path) -> io::Result<u64> {
        self.stats.set(self.stats.get() + 1);
        if self.broken && path.ends_with("b.rs") {
            return Err(io::ErrorKind::PermissionDenied.into());
        }
        if path.ends_with("a") || path.ends_with("c.rs") {
            Ok(10)
        } else if path.ends_with("b.rs") || path.ends_with("d.rs") || path.ends_with("e.rs") {
            Ok(12300)
        } else {
            Err(io::ErrorKind::NotFound.into())
        }
    }
}

fn names(rows: Vec<File>) -> Vec<String> {
    rows.into_iter().map(|row| row.name).collect()
}

#[test]
fn plan_is_lazy_and_name_precedes_stat() {
    let disk = Table::default();
    let query = Query::new(Files::new(&disk, "src", false))
        .r#where(|f| f.size > 10000 && f.name.ends_with(".rs"))
        .sort(|f| -f.size)
        .take(5);
    check(query.explain() == "list src\nkeep name ends with \".rs\"\nstat\nkeep size > 10000\nsort\ntake 5");
    check(disk.lists.get() == 0 && disk.stats.get() == 0);
    check(names(query.run().unwrap()) == ["b.rs", "d.rs"]);
    check(disk.lists.get() == 1 && disk.stats.get() == 3);
    check(Size(12300).to_string() == "12.3 kB");
}

#[test]
fn captures_across_predicates() {
    let disk = Table::default();
    let name = String::from("b.rs");
    let minimum = 100u64;
    let query = Query::new(Files::new(&disk, "src", false))
        .r#where(|f| f.name == name)
        .r#where(|f| minimum < f.size);
    check(query.explain() == "list src\nkeep name == \"b.rs\"\nstat\nkeep size > 100");
    check(query.count().unwrap() == 1);
    check(disk.stats.get() == 1);
}

#[test]
fn effect_closes_prefix_within_and_across_predicates() {
    let disk = Table::default();
    let calls = Cell::new(0usize);
    let seen = || calls.set(calls.get() + 1);
    let query = Query::new(Files::new(&disk, "src", false))
        .r#where(|f| f.name.ends_with(".rs") && { seen(); true } && f.size > 100)
        .r#where(|f| f.name != "d.rs");
    check(query.explain().starts_with("list src\nkeep name ends with \".rs\"\nstat\ncheck "));
    check(names(query.run().unwrap()) == ["b.rs"]);
    check(calls.get() == 3 && disk.stats.get() == 3);

    calls.set(0);
    let query = Query::new(Files::new(&disk, "src", false))
        .r#where(|_| { seen(); true })
        .r#where(|f| f.size > 100);
    check(query.count().unwrap() == 2);
    check(calls.get() == 5);
}

#[test]
fn stable_heap_matches_full_sort_at_every_cut() {
    let disk = Table::default();
    let sorted = || Query::new(Files::new(&disk, "src", false)).sort(|f| -f.size);
    let full = names(sorted().run().unwrap());
    check(full == ["b.rs", "d.rs", "a", "c.rs", "sub"]);
    for n in 0..=6 {
        let top = names(sorted().take(n).run().unwrap());
        check(top == full[..n.min(full.len())]);
    }
}

#[test]
fn where_after_take_or_sort_stays_in_place() {
    let disk = Table::default();
    let query = Query::new(Files::new(&disk, "src", false))
        .take(1)
        .r#where(|f| f.size > 10000);
    check(query.explain() == "list src\nstat\ntake 1\ncheck (code 1 1 (call \"core::cmp::PartialOrd::gt\" (field (arg 0) \"size\" 2) (int 10000 u64)))");
    check(query.count().unwrap() == 0);
    check(disk.stats.get() == 1);

    let calls = Cell::new(0usize);
    let query = Query::new(Files::new(&disk, "src", false))
        .sort(|f| { calls.set(calls.get() + 1); f.size })
        .r#where(|f| f.is_dir);
    check(names(query.run().unwrap()) == ["sub"]);
    check(calls.get() >= 5);
}

#[test]
fn recursion_visits_filtered_directories() {
    let disk = Table::default();
    let query = Query::new(Files::new(&disk, "src", true))
        .r#where(|f| !f.is_dir && f.path.contains("e.rs"));
    check(names(query.run().unwrap()) == ["e.rs"]);
    check(disk.stats.get() == 1 && disk.lists.get() == 2);
    let query = Query::new(Files::new(&disk, "src", false)).r#where(|f| f.is_dir);
    check(query.explain() == "list src\nkeep is_dir\nstat");
    let rows = query.run().unwrap();
    check(rows.len() == 1 && rows[0].size == 0);
    check(disk.stats.get() == 1);
}

#[test]
fn io_errors_name_the_path_and_stop_the_scan() {
    let disk = Table { broken: true, ..Table::default() };
    let missing = Query::new(Files::new(&disk, "missing", false)).count().err().unwrap();
    check(missing.to_string().contains("missing"));
    let failed = Query::new(Files::new(&disk, "src", false)).count().err().unwrap();
    let path = Path::new("src").join("b.rs");
    check(failed.to_string().contains(path.to_str().unwrap()));
    check(disk.stats.get() == 2);
    let query = Query::new(Files::new(&disk, "src", false))
        .r#where(|f| f.name.starts_with("a"));
    check(query.count().unwrap() == 1 && disk.stats.get() == 3);
}

#[test]
fn expanded_example_plans_without_opening_src() {
    let query = ls("src").r#where(|row| row.size > 10000).sort(|row| -row.size);
    check(query.explain() == "list src\nstat\nkeep size > 10000\nsort");
}
