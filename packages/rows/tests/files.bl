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
    type Handle = ();
    fn list(&self, path: &Path) -> io::Result<Vec<Entry>> {
        self.lists.set(self.lists.get() + 1);
        let names: &[(&str, bool)] = if path == Path::new("src") {
            &[("d.rs", false), ("sub", true), ("c.rs", false), ("a", false), ("b.rs", false)]
        } else if path == Path::new("src/sub") {
            &[("e.rs", false)]
        } else {
            return Err(io::ErrorKind::NotFound.into());
        };
        Ok(names
            .iter()
            .map(|&(name, is_dir)| Entry { name: name.into(), is_dir, handle: () })
            .collect())
    }

    fn stat(&self, entry: &Entry) -> io::Result<u64> {
        let path = Path::new(&entry.name);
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
    let plan = query.explain();
    check(plan.starts_with("list src\nkeep name"));
    check(plan.contains("\nstat\nkeep size"));
    check(plan.ends_with("\nsort -size\ntake 5"));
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
        .r#where(|f| minimum < f.size)
        .r#where(|f| f.name == name);
    check(query.explain().starts_with("list src\nkeep name"));
    check(query.count().unwrap() == 1);
    check(disk.lists.get() == 1 && disk.stats.get() == 1);
}

#[test]
fn opaque_code_runs_once_in_place() {
    let disk = Table::default();
    let calls = Cell::new(0usize);
    let seen = || calls.set(calls.get() + 1);
    let query = Query::new(Files::new(&disk, "src", false))
        .r#where(|f| {
            f.name.ends_with(".rs")
                && {
                    seen();
                    true
                }
                && f.size > 100
        })
        .r#where(|f| f.name != "d.rs");
    check(query.explain().contains("\nstat\ncheck "));
    check(names(query.run().unwrap()) == ["b.rs"]);
    check(calls.get() == 3 && disk.stats.get() == 4 && disk.lists.get() == 1);

    calls.set(0);
    let query = Query::new(Files::new(&disk, "src", false))
        .r#where(|_| {
            seen();
            true
        })
        .r#where(|f| f.size > 100);
    check(query.count().unwrap() == 2);
    check(calls.get() == 5 && disk.stats.get() == 8 && disk.lists.get() == 2);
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
        check(disk.lists.get() == n + 1 && disk.stats.get() == 4 * (n + 1));
    }
}

#[test]
fn where_after_take_or_sort_stays_in_place() {
    let disk = Table::default();
    let query = Query::new(Files::new(&disk, "src", false)).take(1).r#where(|f| f.size > 10000);
    check(query.explain().contains("\ntake 1\ncheck "));
    check(query.count().unwrap() == 0);
    check(disk.lists.get() == 1 && disk.stats.get() == 1);

    let calls = Cell::new(0usize);
    let query = Query::new(Files::new(&disk, "src", false))
        .sort(|f| {
            calls.set(calls.get() + 1);
            f.size
        })
        .r#where(|f| f.is_dir);
    check(names(query.run().unwrap()) == ["sub"]);
    check(calls.get() == 5 && disk.lists.get() == 2 && disk.stats.get() == 5);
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
    check(disk.stats.get() == 1 && disk.lists.get() == 3);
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
    let query = Query::new(Files::new(&disk, "src", false)).r#where(|f| f.name.starts_with("a"));
    check(query.count().unwrap() == 1 && disk.stats.get() == 3);
}

#[test]
fn expanded_example_plans_without_opening_src() {
    let query = ls("src").r#where(|row| row.size > 10000).sort(|row| -row.size);
    check(query.explain().ends_with("\nsort -size"));
}

#[test]
fn take_stops_the_scan_even_after_a_redundant_sort() {
    let disk = Table { broken: true, ..Table::default() };
    let list = || Query::new(Files::new(&disk, "src", false));
    check(list().take(0).count().unwrap() == 0);
    check(disk.lists.get() == 0 && disk.stats.get() == 0);
    check(names(list().take(1).run().unwrap()) == ["a"]);
    check(disk.lists.get() == 1 && disk.stats.get() == 1);
    let ordered = list().sort(|f| f.name.clone()).take(1);
    check(!ordered.explain().contains("\nsort "));
    check(names(ordered.run().unwrap()) == ["a"]);
    check(disk.lists.get() == 2 && disk.stats.get() == 2);
}

#[test]
fn walk_has_no_global_name_order() {
    let disk = Table::default();
    let sorted = Query::new(Files::new(&disk, "src", true)).sort(|f| f.name.clone());
    check(names(sorted.run().unwrap()) == ["a", "b.rs", "c.rs", "d.rs", "e.rs", "sub"]);
    check(disk.lists.get() == 2 && disk.stats.get() == 5);
}

#[test]
fn division_stays_behind_its_guard() {
    let disk = Table::default();
    let list = || Query::new(Files::new(&disk, "src", false));
    let together = list().r#where(|f| f.size != 0 && 100u64 / f.size > 3);
    check(names(together.run().unwrap()) == ["a", "c.rs"]);
    check(disk.lists.get() == 1 && disk.stats.get() == 4);
    let separate = list().r#where(|f| f.size != 0).r#where(|f| 100u64 / f.size > 3);
    check(names(separate.run().unwrap()) == ["a", "c.rs"]);
    check(disk.lists.get() == 2 && disk.stats.get() == 8);
}

fn risky(name: &String) -> bool {
    10 / (name.len() - 1) > 0
}

#[test]
fn only_the_total_test_can_move_ahead() {
    let disk = Table::default();
    let list = || Query::new(Files::new(&disk, "src", false));
    // "a" would divide by zero if the name check ran first.
    let guarded = list().r#where(|f| f.size > 100).r#where(|f| risky(&f.name));
    check(names(guarded.run().unwrap()) == ["b.rs", "d.rs"]);
    check(disk.lists.get() == 1 && disk.stats.get() == 4);
    // A total directory check may suppress the division on the zero-sized directory.
    let moved = list().r#where(|f| 100u64 / f.size > 3 && !f.is_dir);
    check(names(moved.run().unwrap()) == ["a", "c.rs"]);
    check(disk.lists.get() == 2 && disk.stats.get() == 8);
}

fn is_new(path: &String) -> bool {
    path.len() == 5
}

#[test]
fn a_user_call_can_cross_a_size_test() {
    let disk = Table::default();
    let query =
        Query::new(Files::new(&disk, "src", false)).r#where(|f| f.size < 100 && is_new(&f.path));
    check(names(query.run().unwrap()) == ["a"]);
    check(disk.lists.get() == 1 && disk.stats.get() == 1);
}

// The indirect write has no declared row. It may do I/O even on this fake disk.
trait Audit {
    fn write(&self, path: &String);
}

impl Audit for Cell<usize> {
    fn write(&self, _: &String) {
        self.set(self.get() + 1);
    }
}

fn record(out: &dyn Audit, path: &String) -> bool {
    out.write(path);
    true
}

#[test]
fn io_neither_moves_nor_allows_other_tests_to_cross() {
    let disk = Table::default();
    let calls = Cell::new(0usize);
    let out: &dyn Audit = &calls;
    let list = || Query::new(Files::new(&disk, "src", false));
    let together = list().r#where(|f| f.size > 100 && record(out, &f.path) && f.is_dir);
    let plan = together.explain();
    check(plan.contains("record(") && plan.contains("after size") && plan.contains("io"));
    check(together.count().unwrap() == 0);
    check(calls.get() == 2 && disk.lists.get() == 1 && disk.stats.get() == 4);
    let separate =
        list().r#where(|f| f.size > 100).r#where(|f| record(out, &f.path)).r#where(|f| f.is_dir);
    check(separate.count().unwrap() == 0);
    check(calls.get() == 4 && disk.lists.get() == 2 && disk.stats.get() == 8);
}

struct Generated(u64);

impl Disk for Generated {
    type Handle = ();
    fn list(&self, _: &Path) -> io::Result<Vec<Entry>> {
        Ok((0..41)
            .rev()
            .map(|i| Entry { name: format!("{i:02}"), is_dir: i % 7 == 0, handle: () })
            .collect())
    }

    fn stat(&self, entry: &Entry) -> io::Result<u64> {
        let path = Path::new(&entry.name);
        let i: u64 = path.file_name().unwrap().to_str().unwrap().parse().unwrap();
        Ok((i * 13 + self.0 * 5) % 23)
    }
}

#[test]
fn generated_queries_match_a_plain_loop() {
    for seed in 0..360u64 {
        let lo = seed % 11;
        let hi = 12 + seed / 11 % 11;
        let allow_dirs = seed % 3 == 0;
        let suffix = (seed / 3 % 10).to_string();
        let limit = (seed % 13) as usize;
        let mut expected = Vec::new();
        for i in 0..41u64 {
            let name = format!("{i:02}");
            let dir = i % 7 == 0;
            let size = if dir { 0 } else { (i * 13 + seed * 5) % 23 };
            if size >= lo && (!dir || allow_dirs) && size < hi && !name.ends_with(suffix.as_str()) {
                expected.push((size, name));
            }
        }
        expected.sort_by(|a, b| b.0.cmp(&a.0));
        expected.truncate(limit);
        let rows = Query::new(Files::new(Generated(seed), "src", false))
            .r#where(|f| f.size >= lo && (!f.is_dir || allow_dirs))
            .r#where(|f| f.size < hi && !f.name.ends_with(suffix.as_str()))
            .sort(|f| -f.size)
            .take(limit)
            .run()
            .unwrap();
        let actual: Vec<_> = rows.into_iter().map(|r| (r.size.0, r.name)).collect();
        check(actual == expected);
    }
}
