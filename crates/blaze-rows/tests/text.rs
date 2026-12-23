use blaze_rows::edit::Edit;
use blaze_rows::files::{Disk, Entry, Files};
use blaze_rows::prelude::*;
use blaze_rows::storage::Storage;
use std::cell::{Cell, RefCell};
use std::io::{ErrorKind, Result};
use std::path::Path;

#[derive(Default)]
struct Table {
    files: RefCell<Vec<(String, Vec<u8>)>>,
    reads: RefCell<Vec<String>>,
    renamed: RefCell<Vec<String>>,
    crash: Cell<bool>,
    fail_second: Cell<bool>,
}

impl Table {
    fn put(&self, name: &str, bytes: &[u8]) {
        let mut files = self.files.borrow_mut();
        files.retain(|(path, _)| path != name);
        files.push((name.into(), bytes.to_vec()));
    }

    fn bytes(&self, name: &str) -> Result<Vec<u8>> {
        for (path, bytes) in self.files.borrow().iter() {
            if path == name {
                return Ok(bytes.clone());
            }
        }
        Err(ErrorKind::NotFound.into())
    }

    fn walk(&self) -> Query<Files<&Self>> {
        Query::new(Files::new(self, "src", true))
    }
}

fn name(path: &Path) -> &str {
    path.strip_prefix("src").unwrap().to_str().unwrap()
}

impl Disk for &Table {
    type Handle = ();
    fn list(&self, path: &Path) -> Result<Vec<Entry>> {
        assert!(path == Path::new("src"));
        Ok(self
            .files
            .borrow()
            .iter()
            .map(|(name, _)| Entry { name: name.clone(), is_dir: false, handle: () })
            .collect())
    }
    fn stat(&self, entry: &Entry) -> Result<u64> {
        Ok(self.bytes(&entry.name)?.len() as u64)
    }
}

impl Storage for &Table {
    fn load(&self, path: &Path) -> Result<Vec<u8>> {
        self.reads.borrow_mut().push(name(path).into());
        self.bytes(name(path))
    }
    fn create(&self, path: &Path, bytes: &[u8]) -> Result<()> {
        if self.bytes(name(path)).is_ok() {
            return Err(ErrorKind::AlreadyExists.into());
        }
        self.put(name(path), bytes);
        Ok(())
    }
    fn rename(&self, from: &Path, to: &Path) -> Result<()> {
        assert!(from.parent() == to.parent() && from != to);
        let bytes = self.bytes(name(from))?;
        if self.renamed.borrow().len() == 1 && self.fail_second.replace(false) {
            return Err(ErrorKind::Interrupted.into());
        }
        if self.crash.get() {
            assert!(bytes == b"new" && self.bytes(name(to))? == b"old");
            return Err(ErrorKind::Interrupted.into());
        }
        self.renamed.borrow_mut().push(name(to).into());
        self.put(name(to), &bytes);
        self.remove(from)
    }
    fn remove(&self, path: &Path) -> Result<()> {
        self.files.borrow_mut().retain(|(p, _)| p != name(path));
        Ok(())
    }
}

#[test]
fn filter_before_open_and_stop_at_first_match() {
    let disk = Table::default();
    disk.put("a", b"TODO");
    disk.put("b.rs", b"one\r\nTODO two\r\nTODO three");
    disk.put("c.rs", b"TODO");
    let result = disk
        .walk()
        .r#where(|f| f.name.ends_with(".rs"))
        .lines()
        .r#where(|l| l.text.contains("TODO"))
        .take(1)
        .run()
        .unwrap();
    let rows = result.rows;
    assert!(disk.reads.borrow().as_slice() == ["b.rs"]);
    assert!(rows.len() == 1 && rows[0].path == "src/b.rs");
    assert!(rows[0].number == 2 && rows[0].text == "TODO two");
}

#[test]
fn skip_entire_invalid_file_and_report_it() {
    let disk = Table::default();
    disk.put("a", b"good\nbad\xff");
    disk.put("b", b"one\ntwo\n");
    let count = disk.walk().lines().count().unwrap();
    assert!(count.rows == 2 && count.skipped == 1);
}

#[test]
fn replace_requires_one_match_and_validates_the_whole_chain() {
    let disk = Table::default();
    disk.put("a", b"x\nb\nx");
    let error = Edit::new(&disk, "src/a").replace("x", "y").write().err().unwrap().to_string();
    assert!(error.contains("src/a") && error.contains("2 matches") && error.contains("lines 1, 3"));
    let error = Edit::new(&disk, "src/a")
        .replace("b", "y")
        .replace("b", "z")
        .write()
        .err()
        .unwrap()
        .to_string();
    assert!(error.contains("src/a") && error.contains("0 matches"));
    assert!(disk.renamed.borrow().is_empty());
    let plan = Edit::new(&disk, "src/a").replace("b", "y").replace("y", "z");
    assert!(disk.bytes("a").unwrap() == b"x\nb\nx");
    plan.write().unwrap();
    assert!(disk.bytes("a").unwrap() == b"x\nz\nx");
}

#[test]
fn failed_second_rename_restores_first_and_removes_staged_files() {
    let disk = Table::default();
    disk.put("a", b"old");
    disk.put("b", b"old");
    disk.fail_second.set(true);
    assert!(disk.walk().edit().replace_all("old", "new").write().is_err());
    assert!(disk.files.borrow().len() == 2);
    assert!(disk.bytes("a").unwrap() == b"old" && disk.bytes("b").unwrap() == b"old");
}

#[test]
fn crash_before_rename_keeps_original() {
    let disk = Table::default();
    disk.put("a", b"old");
    disk.crash.set(true);
    let error = Edit::new(&disk, "src/a").replace("old", "new").write().err().unwrap();
    assert!(error.kind() == ErrorKind::Interrupted);
    assert!(disk.bytes("a").unwrap() == b"old");
}

#[test]
fn stale_plan_preserves_concurrent_edit() {
    let disk = Table::default();
    disk.put("a", b"old");
    let plan = Edit::new(&disk, "src/a").replace("old", "new");
    disk.put("a", b"alt");
    let error = plan.write().err().unwrap().to_string();
    assert!(error.contains("src/a") && error.contains("changed"));
    assert!(disk.bytes("a").unwrap() == b"alt");
}

#[test]
fn replace_all_only_publishes_matching_selected_files() {
    let disk = Table::default();
    disk.put("a.rs", b"x x");
    disk.put("b.rs", b"nothing");
    disk.put("c.rs", b"x");
    disk.put("d", b"x");
    let plan = disk.walk().r#where(|f| f.name.ends_with(".rs")).edit().replace_all("x", "y");
    assert!(disk.renamed.borrow().is_empty());
    let summary = plan.write().unwrap();
    assert!(summary.files == 2 && summary.replacements == 3);
    assert!(disk.renamed.borrow().as_slice() == ["a.rs", "c.rs"]);
    assert!(disk.bytes("a.rs").unwrap() == b"y y" && disk.bytes("c.rs").unwrap() == b"y");
}

#[test]
fn overlapping_targets_are_ambiguous() {
    let disk = Table::default();
    disk.put("a", b"aaa");
    let error = Edit::new(&disk, "src/a").replace("aa", "b").write().err().unwrap();
    assert!(error.to_string().contains("2 matches at lines 1, 1"));
}

#[test]
fn stale_batch_fails_before_its_first_rename() {
    let disk = Table::default();
    disk.put("a", b"x");
    disk.put("b", b"x");
    let plan = disk.walk().edit().replace_all("x", "y");
    disk.put("b", b"z");
    assert!(plan.write().is_err());
    assert!(disk.renamed.borrow().is_empty());
}

#[test]
fn recursive_text_scans_skip_git_metadata() {
    let disk = Table::default();
    disk.put(".git", b"gitdir: elsewhere");
    disk.put("a", b"one");
    let count = disk.walk().lines().count().unwrap();
    assert!(count.rows == 1 && disk.reads.borrow().as_slice() == ["a"]);
}
