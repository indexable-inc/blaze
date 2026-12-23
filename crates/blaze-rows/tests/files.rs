#![no_std]

extern crate alloc;

use alloc::{string::{String, ToString}, vec::Vec};
use blaze_meter::{Call, Cells, cells};
use blaze_rows::prelude::*;
use bstd::{cx::Cx, fs::{Dir, ReadOnly, write_atomic}, io::Io, path::Path};
use core::{cell::Cell, time::Duration};

#[track_caller]
fn check(ok: bool) {
    ok.then_some(()).expect("unexpected plan or rows");
}

fn fixture() -> (Io, Cx, Dir<ReadOnly>) {
    let io = Io::sim(1);
    let cx = io.cx(Duration::MAX, 1 << 20).unwrap();
    let root = io.need_fs().unwrap().root();
    for (name, size) in [
        ("src/d.rs", 12300),
        ("src/sub/e.rs", 12300),
        ("src/c.rs", 10),
        ("src/a", 10),
        ("src/b.rs", 12300),
    ] {
        write_atomic(&cx, &root, &Path::new(name).unwrap(), &[0; 12300][..size]).unwrap();
    }
    (io, cx, root.read_only())
}

// Simulated entries_confined stamps the path's components once per folder.
// A stat for even one child would raise the second count.
#[track_caller]
fn reads(before: &Cells, listings: u64, stamps: u64) {
    let delta = cells().since(before).unwrap();
    let count = |kind| delta.calls[Call::ALL.iter().position(|c| *c == kind).unwrap()];
    assert_eq!(count(Call::Attributes), listings);
    assert_eq!(count(Call::Stat), stamps);
}

fn names(rows: Vec<File>) -> Vec<String> {
    rows.into_iter().map(|row| row.name).collect()
}

#[test]
fn plan_is_lazy_and_sizes_arrive_with_names() {
    let (_, cx, dir) = fixture();
    let src = Path::new("src").unwrap();
    let before = cells();
    with cx = cx {
        let query = dir.ls(&src)
            .r#where(|f| f.size > 10000 && f.name.ends_with(".rs"))
            .sort(|f| -f.size)
            .take(5);
        check(query.explain() == "list src with sizes\nkeep name ends with \".rs\"\nkeep size > 10000\nsort\ntake 5");
        reads(&before, 0, 0);
        check(names(query.run().unwrap()) == ["b.rs", "d.rs"]);
        reads(&before, 1, 1);
        check(Size(12300).to_string() == "12.3 kB");
    }
}

#[test]
fn captures_across_predicates() {
    let (_, cx, dir) = fixture();
    let src = Path::new("src").unwrap();
    let before = cells();
    with cx = cx {
        let name = String::from("b.rs");
        let minimum = 100u64;
        let query = dir.ls(&src)
            .r#where(|f| f.name == name)
            .r#where(|f| minimum < f.size);
        check(query.explain() == "list src with sizes\nkeep name == \"b.rs\"\nkeep size > 100");
        check(query.count().unwrap() == 1);
        reads(&before, 1, 1);
    }
}

#[test]
fn effect_closes_prefix_within_and_across_predicates() {
    let (_, cx, dir) = fixture();
    let src = Path::new("src").unwrap();
    let before = cells();
    with cx = cx {
        let calls = Cell::new(0usize);
        let seen = || calls.set(calls.get() + 1);
        let query = dir.ls(&src)
            .r#where(|f| f.name.ends_with(".rs") && { seen(); true } && f.size > 100)
            .r#where(|f| f.name != "d.rs");
        check(query.explain().starts_with("list src with sizes\nkeep name ends with \".rs\"\ncheck "));
        check(names(query.run().unwrap()) == ["b.rs"]);
        check(calls.get() == 3);
        reads(&before, 1, 1);

        calls.set(0);
        let query = dir.ls(&src)
            .r#where(|_| { seen(); true })
            .r#where(|f| f.size > 100);
        check(query.count().unwrap() == 2);
        check(calls.get() == 5);
    }
}

#[test]
fn stable_heap_matches_full_sort_at_every_cut() {
    let (_, cx, dir) = fixture();
    let src = Path::new("src").unwrap();
    with cx = cx {
        let sorted = || dir.ls(&src).sort(|f| -f.size);
        let full = names(sorted().run().unwrap());
        check(full == ["b.rs", "d.rs", "a", "c.rs", "sub"]);
        for n in 0..=6 {
            let top = names(sorted().take(n).run().unwrap());
            check(top == full[..n.min(full.len())]);
        }
    }
}

#[test]
fn where_after_take_or_sort_stays_in_place() {
    let (_, cx, dir) = fixture();
    let src = Path::new("src").unwrap();
    let before = cells();
    with cx = cx {
        let query = dir.ls(&src)
            .take(1)
            .r#where(|f| f.size > 10000);
        check(query.explain() == "list src with sizes\ntake 1\ncheck (code 1 1 (call \"core::cmp::PartialOrd::gt\" (field (arg 0) \"size\" 2) (int 10000 u64)))");
        check(query.count().unwrap() == 0);
        reads(&before, 1, 1);

        let calls = Cell::new(0usize);
        let query = dir.ls(&src)
            .sort(|f| { calls.set(calls.get() + 1); f.size })
            .r#where(|f| f.is_dir);
        check(names(query.run().unwrap()) == ["sub"]);
        check(calls.get() >= 5);
    }
}

#[test]
fn recursion_visits_filtered_directories() {
    let (_, cx, dir) = fixture();
    let src = Path::new("src").unwrap();
    let before = cells();
    with cx = cx {
        let query = Listing::walk(&dir, &src)
            .r#where(|f| !f.is_dir && f.path.as_str().contains("e.rs"));
        check(query.explain() == "walk src with sizes\nkeep !is_dir\nkeep path contains \"e.rs\"");
        check(names(query.run().unwrap()) == ["e.rs"]);
        reads(&before, 2, 2);
        let query = dir.ls(&src).r#where(|f| f.is_dir);
        check(query.explain() == "list src with sizes\nkeep is_dir");
        let rows = query.run().unwrap();
        check(rows.len() == 1 && rows[0].size == 0);
        reads(&before, 3, 3);
    }
}

#[test]
fn io_errors_name_the_path_and_stop_the_scan() {
    let (io, cx, dir) = fixture();
    let src = Path::new("src").unwrap();
    let sub = dir.subdir(&Path::new("src/sub").unwrap());
    io.with_sim(|sim| sim.fail_lists(sub.name().name().unwrap().clone(), 1)).unwrap();
    let root = io.need_fs().unwrap().root();
    write_atomic(&cx, &root, &Path::new("src/z/later").unwrap(), b"").unwrap();
    with cx = cx {
        let missing = dir.ls(&Path::new("missing").unwrap()).count().unwrap_err();
        check(missing.to_string().contains("missing"));

        let before = cells();
        let query = Listing::walk(&dir, &src).r#where(|f| f.name.starts_with("a")).take(1);
        check(query.count().unwrap() == 1);
        reads(&before, 1, 1);

        let failed = Listing::walk(&dir, &src).count().unwrap_err();
        check(failed.to_string().contains("src/sub"));
        reads(&before, 3, 3);
        check(Listing::walk(&dir, &src).count().unwrap() == 8);
        reads(&before, 6, 6);
    }
}

#[test]
fn expanded_example_plans_without_opening_src() {
    let dir = Io::sim(1).need_fs().unwrap().root().read_only();
    let before = cells();
    let query = with dir = dir {
        ls(&Path::new("src").unwrap()).r#where(|row| row.size > 10000).sort(|row| -row.size)
    };
    check(query.explain() == "list src with sizes\nkeep size > 10000\nsort");
    reads(&before, 0, 0);
}

#[test]
fn flat_listing_keeps_the_granted_root() {
    let (_, cx, root) = fixture();
    let query = root.subdir(&Path::new("src/sub").unwrap()).flat().ls_all();
    let before = cells();
    let rows = with cx = cx { query.run().unwrap() };
    check(rows.len() == 1 && rows[0].path.as_str() == "e.rs");
    reads(&before, 1, 0);
}

#[test]
fn walk_never_follows_a_link_outside_the_grant() {
    let (io, cx, root) = fixture();
    let dir = root.subdir(&Path::new("src").unwrap());
    let link = dir.subdir(&Path::new("escape").unwrap());
    io.with_sim(|sim| sim.symlink(link.name().name().unwrap(), "..")).unwrap();
    with cx = cx, dir = dir {
        let rows = ls_all().r#where(|f| f.name == "escape").run().unwrap();
        check(rows.len() == 1 && !rows[0].is_dir);
        let failed = walk(&Path::new("escape/src").unwrap()).count().unwrap_err();
        check(failed.to_string().contains("src/escape"));
    }
}

#[test]
fn path_prefix_is_text_and_the_query_keeps_its_directory() {
    let (_, cx, dir) = fixture();
    let query = with dir = dir {
        ls(&Path::new("src").unwrap()).r#where(|f| f.path.as_str().starts_with("src/b"))
    };
    check(query.explain() == "list src with sizes\nkeep path starts with \"src/b\"");
    let rows = with cx = cx { query.run().unwrap() };
    check(names(rows) == ["b.rs"]);
}
