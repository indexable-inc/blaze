//! Lints every `.rs` file under a directory item by item, as a driver will: each file outlined,
//! the root linted with its items as holes, each item in the scope its parent's pass gave it.
//! Prints the files, items and findings per rule and kind, the fixes there are, the time on one
//! worker and on every worker beside one lex of the same bytes (the floor), and the time to lint
//! again after one item changes (only the units whose key changed).
//!
//! `run crates [dump]` (the example `run` of blaze-lint, built in release): the directory is
//! beneath the folder it starts in (`root`, granted read and write; `.` is that folder itself);
//! with a second argument, every finding is also written to that file beneath it.

#![forbid(unsafe_code)]
#![feature(allocator_api, macro_attr)]

use core::{fmt::{self, Write}, num::{NonZeroU32, NonZeroUsize}};

use blaze_hash::cap::{Map, Set};
use blaze_lint::{Findings, Rule, RuleSet, Scope, Span, TestBits, Unit, UnitPlan, Units, Variants, holes_in, lex_floor, lint_in};
use blaze_own::{Alloc, DropWith, LinearGuard, cap::{BTreeMap, String, Vec}, format_in, replace_linear};
use blaze_zir::{Edition, ItemKind, detect_blaze_extensions, lower_file};
use bstd::{
    Cx,
    args::Args,
    clock::{Clock, Instant},
    entry::Error,
    fs::{Content, Dir, Durable, EntryKind, ReadWrite},
    mem::Heap,
    out::Out,
    par::{self, Grain},
    path::Path,
    task::Class,
};

#[blaze::linear]
struct File {
    /// The file's path beneath the folder the program starts in: `parts` joined by `/`.
    path: String,
    parts: Vec<String>,
    text: String,
    units: Vec<UnitPlan>,
    holes: Vec<Span>,
    children: Vec<u32>,
    /// The closing brace of a leaf function selected for the edit benchmark.
    edit_at: Option<usize>,
    /// The out-of-line `mod name;` declarations: unit index and name.
    mods: Vec<(usize, String)>,
    bin_root: bool,
    build_script: bool,
    test: bool,
}

impl<'a> DropWith<Alloc<'a>> for File {
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { path, parts, text, units, holes, children, mods, .. } = self;
        path.drop_with(alloc);
        parts.drop_with_alloc_elems(alloc);
        text.drop_with(alloc);
        units.drop_with(alloc);
        holes.drop_with(alloc);
        children.drop_with(alloc);
        mods.drop_with_fn(alloc, |(_, name)| name.drop_with(alloc));
    }
}

/// A borrowed string and its allocator for one formatting call.
struct WriteText<'s, 'a>(&'s mut String, Alloc<'a>);

impl fmt::Write for WriteText<'_, '_> {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        with alloc = self.1 { self.0.push_str(text); }
        Ok(())
    }
}

const TEST_DIRS: [&str; 2] = ["tests", "benches"];
const TEST_FILES: [&str; 2] = ["tests.rs", "test.rs"];
const BIN_DIRS: [&str; 2] = ["bin", "examples"];
const ROOT_FILES: [&str; 4] = ["lib.rs", "main.rs", "mod.rs", "build.rs"];

/// `parts` joined by `/`.
fn joined(parts: &[String]) -> String using alloc: Alloc<'_> {
    let mut path = String::new();
    for (i, part) in parts.iter().enumerate() {
        if i > 0 {
            path.push_str("/");
        }
        path.push_str(part);
    }
    path
}

fn plan(cx: &Cx, parts: Vec<String>, text: String) -> Result<File, Error> using alloc: Alloc<'_> {
    let parts = LinearGuard::new(parts, move |parts| parts.drop_with_alloc_elems(alloc));
    let text = LinearGuard::new(text, move |text| text.drop_with(alloc));
    let path = LinearGuard::new(joined(&parts), move |path| path.drop_with(alloc));
    let zir = lower_file(text.as_bytes(), Edition::Edition2024, detect_blaze_extensions(&text))
        .map_err(|error| Error::new(format_in!(cx.frame(), "{}: {error:?}", path.as_str()).as_str()))?;
    let zir = LinearGuard::new(zir, move |zir| zir.drop_with(alloc));
    let view = zir.view();
    let planned = Units::plan_zir(view, alloc)
        .map_err(|error| Error::new(format_in!(cx.frame(), "{}: {error:?}", path.as_str()).as_str()))?;
    let units = Vec::from_slice(&planned.list);
    let holes = Vec::from_slice(&planned.holes);
    let children = Vec::from_slice(&planned.children);
    let mut leaves = view.item_kind.iter().enumerate().filter(|&(item, &kind)| {
        kind == ItemKind::Fn as u8
            && !view.item_body_range[item].is_empty()
            && units[item + 1].children.is_empty()
    });
    let middle = leaves.clone().count() / 2;
    let edit_at = leaves.nth(middle).and_then(|(item, _)| {
        let close = units[item + 1].end.checked_sub(1)? as usize;
        (text.as_bytes().get(close) == Some(&b'}')).then_some(close)
    });
    let mut mods = Vec::new();
    for (item, &kind) in view.item_kind.iter().enumerate() {
        if kind == ItemKind::Mod as u8 && view.item_body_range[item].is_empty() {
            let name = view.item_name_text(item).trim_start_matches("r#");
            mods.push((item + 1, String::from_str(name)));
        }
    }
    let name = parts.last().map_or("", String::as_str);
    let dirs = &parts[..parts.len().saturating_sub(1)];
    let test = dirs.iter().any(|d| TEST_DIRS.contains(&d.as_str())) || TEST_FILES.contains(&name);
    let build_script = name == "build.rs" && dirs.last().is_some_and(|d| d != "src");
    let bin_root = match parts.as_slice() {
        [.., up, _, name] if name == "main.rs" && BIN_DIRS.contains(&up.as_str()) => true,
        [.., dir, name] if name == "main.rs" && dir == "src" => true,
        [.., dir, _] => BIN_DIRS.contains(&dir.as_str()),
        _ => false,
    };
    Ok(File {
        path: LinearGuard::dismiss(path), parts: LinearGuard::dismiss(parts), text: LinearGuard::dismiss(text),
        units, holes, children, edit_at, mods, bin_root, build_script, test,
    })
}

impl File {
    fn scope(&self) -> Scope {
        Scope::file(if self.test { TestBits::CFG } else { TestBits::NONE }, self.bin_root, self.build_script)
    }

    fn children(&self, unit: UnitPlan) -> &[u32] {
        &self.children[unit.children.from as usize..unit.children.to as usize]
    }

    // The benchmark lints source slices. Comments, whitespace and child boundaries are
    // observable to its rules, so normalized item keys cannot stand for this input.
    fn lint_bytes_key(&self, unit: UnitPlan) -> [u8; 32] {
        let mut key = blaze_blake3::Hasher::new_derive_key("blaze lint run unit bytes 1");
        key.update(&unit.children.len().to_le_bytes());
        for hole in holes_in(unit, &self.holes) {
            key.update(&hole.start.to_le_bytes());
            key.update(&hole.end.to_le_bytes());
        }
        key.update(&self.text.as_bytes()[unit.base as usize..unit.end as usize]);
        key.finalize()
    }

    /// Lints every unit in order; `each` sees each unit's index, scope and the findings it
    /// pushed. Returns the units' scopes.
    fn lint_all<'a>(
        &self,
        rules: &RuleSet,
        out: &mut Findings<'a>,
        mut each: impl FnMut(usize, Scope, &Findings<'a>, blaze_lint::Run, blaze_lint::TestBits),
    ) -> Result<Vec<Scope>, Error> using alloc: Alloc<'a> {
        let mut scopes = LinearGuard::new(Vec::from_elem(self.scope(), self.units.len()), move |v| v.drop_with(alloc));
        // `variant-count`'s fact of the file, gathered once (one lex where the file has `enum`).
        let variants = match rules.runs(Rule::VariantCount) {
            true => Variants::gather(&self.text, alloc)
                .map_err(|error| Error::new(format_in!(alloc, "{}: {error:?}", self.path.as_str()).as_str()))?,
            false => Variants::new_in(alloc),
        };
        for (at, &unit) in self.units.iter().enumerate() {
            let input = Unit { text: &self.text[unit.base as usize..unit.end as usize], holes: holes_in(unit, &self.holes), scope: scopes[at] };
            let linted = match lint_in(rules, &input, &variants, unit.base, alloc, out) {
                Ok(linted) => linted,
                Err(error) => return Err(Error::new(format_in!(alloc, "{}: unit {at}: {error:?}", self.path.as_str()).as_str())),
            };
            for (&child, scope) in self.children(unit).iter().zip(linted.children.iter()) {
                scopes[child as usize] = *scope;
            }
            each(at, scopes[at], out, linted.findings, linted.test_at_end);
        }
        Ok(LinearGuard::dismiss(scopes))
    }
}

/// The two files `mod name;` in the file at `parts` may be, as paths joined by `/`.
fn module_files(parts: &[String], name: &str) -> (String, String) using alloc: Alloc<'_> {
    let (file, dirs) = parts.split_last().map_or(("", &[][..]), |(f, d)| (f.as_str(), d));
    let mut base = joined(dirs);
    if !(ROOT_FILES.contains(&file) || dirs.last().is_some_and(|d| d == "bin")) {
        if !base.is_empty() {
            base.push_str("/");
        }
        base.push_str(file.trim_end_matches(".rs"));
    }
    if !base.is_empty() {
        base.push_str("/");
    }
    base.push_str(name);
    let mut module = String::from_str(base.as_str());
    base.push_str(".rs");
    module.push_str("/mod.rs");
    (base, module)
}

/// Every `.rs` file beneath `start` (`None`: the folder `root` is itself), with its path's
/// parts; folders named `target` are left out. Sorted by parts.
fn walk(cx: &Cx, root: &Dir<ReadWrite>, start: Option<&Path>) -> Result<Vec<Vec<String>>, Error> using alloc: Alloc<'_> {
    let mut found = LinearGuard::new(Vec::new(), move |found: Vec<Vec<String>>| found.drop_with_fn(alloc, |parts| parts.drop_with_alloc_elems(alloc)));
    let mut first = Vec::new();
    if let Some(path) = start {
        for part in path.as_str().split('/') {
            first.push(String::from_str(part));
        }
    }
    let mut todo = LinearGuard::new(Vec::new(), move |todo: Vec<(Option<Path>, Vec<String>)>| {
        todo.drop_with_fn(alloc, |(_, parts)| parts.drop_with_alloc_elems(alloc));
    });
    todo.push((start.cloned(), first));
    // Bounded: each directory is listed once; links are not followed.
    while let Some((dir, parts)) = todo.pop() {
        let parts = LinearGuard::new(parts, move |parts| parts.drop_with_alloc_elems(alloc));
        let listed = match &dir {
            Some(path) => match root.entries(cx, path)? {
                Some(listed) => listed,
                None => continue,
            },
            None => root.own_entries(cx)?,
        };
        for i in 0..listed.len() {
            let name = listed.name(i);
            let next_dir = match listed.kind(i) {
                EntryKind::Dir if name != "target" => Some(listed.path(i)?),
                EntryKind::File if name.ends_with(".rs") => None,
                EntryKind::Dir | EntryKind::File | EntryKind::Link | EntryKind::Other
                | EntryKind::Gone | EntryKind::Unknown => continue,
            };
            let mut sub = Vec::with_capacity(parts.len() + 1);
            for part in parts.iter() {
                sub.push(String::from_str(part.as_str()));
            }
            sub.push(String::from_str(name));
            if next_dir.is_some() {
                todo.push((next_dir, sub));
            } else {
                found.push(sub);
            }
        }
    }
    // The caller pops from the end, reading paths in ascending order.
    let mut order = Vec::with_capacity(found.len());
    order.extend_from_iter(0..found.len());
    order.sort_unstable_by(|&a, &b| found[b].as_slice().cmp(found[a].as_slice()));
    let mut sorted = Vec::with_capacity(found.len());
    for &index in order.iter() {
        sorted.push(replace_linear(&mut found[index], Vec::new()));
    }
    order.free();
    Ok(sorted)
}

/// `bytes` as text, as the driver reads a file: a byte that is not UTF-8 is U+FFFD, and a
/// `\r\n` is `\n`.
fn text_of(bytes: &[u8]) -> String using alloc: Alloc<'_> {
    let mut text = String::new();
    for chunk in bytes.utf8_chunks() {
        for (i, line) in chunk.valid().split("\r\n").enumerate() {
            if i > 0 {
                text.push_str("\n");
            }
            text.push_str(line);
        }
        if !chunk.invalid().is_empty() {
            text.push_str("\u{FFFD}");
        }
    }
    text
}

/// Seconds from `from` to now on the monotonic clock.
fn seconds_since(clock: &Clock, from: Instant) -> Result<f64, Error> {
    let elapsed = clock.now().since(from).ok_or_else(|| Error::new("monotonic clock moved backwards"))?;
    Ok(elapsed.as_secs_f64())
}

/// Runs `work` over every file, one file a task, on one worker (`one`) or on every worker of
/// the scope; best of 3, and the sum of what `work` counted.
fn timed(cx: &Cx, clock: &Clock, files: &[File], one: bool, work: &(dyn Fn(&File) -> Result<usize, Error> + Sync)) -> Result<(f64, usize), Error> {
    let mut fastest = f64::MAX;
    let mut total = 0;
    // One file a chunk, each chunk's task with a small frame: `work` allocates on the heap.
    let grain = Grain::new(NonZeroUsize::MIN, 1 << 20);
    for _ in 0..3 {
        let start = clock.now();
        let counted = cx.scope_with(|scope| {
            if one {
                scope.narrow_workers(NonZeroU32::MIN, Class::Foreground);
            }
            let combine = |a: Result<usize, Error>, b: Result<usize, Error>| {
                a?.checked_add(b?).ok_or_else(|| Error::new("run: benchmark count overflow"))
            };
            par::reduce(cx, scope, files, grain, || Ok(0),
                |sum, chunk: &[File]| chunk.iter().map(work).fold(sum, combine), combine)
        })??;
        let counted = counted?;
        fastest = fastest.min(seconds_since(clock, start)?);
        total = counted;
    }
    Ok((fastest, total))
}

fn lint_file(file: &File, heap: Heap, rules: &RuleSet) -> Result<usize, Error> {
    let alloc = heap.alloc();
    let mut out = Findings::new_in(alloc);
    with alloc = alloc { file.lint_all(rules, &mut out, |_, _, _, _, _| {})?.free(); }
    Ok(out.list.len())
}

/// `seconds` as milliseconds, for a line of `out`.
struct Ms(f64);

impl core::fmt::Display for Ms {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{:.1} ms", self.0 * 1e3)
    }
}

#[bstd::main(root = dir("."))]
fn main(cx: &Cx, out: Out, args: Args, clock: Clock, heap: Heap, root: Dir<ReadWrite>) -> Result<(), Error> {
    let alloc = heap.alloc();
    with alloc = alloc { run(cx, out, args, clock, heap, root) }
}

fn mark_test_modules(files: &mut [File], none: &RuleSet) -> Result<(), Error> using alloc: Alloc<'_> {
    let mut index = LinearGuard::new(Map::with_capacity(files.len()), move |m: Map<&str, usize>| m.drop_with(alloc));
    let mut tests = LinearGuard::new(Vec::with_capacity(files.len()), move |v: Vec<bool>| v.drop_with(alloc));
    for (i, file) in files.iter().enumerate() {
        index.insert(file.path.as_str(), i);
        tests.push(file.test);
    }

    let mut marked = LinearGuard::new(Set::new(), move |s: Set<usize>| with alloc = alloc { s.free() });
    let mut test_mods = LinearGuard::new(Set::new(), move |s: Set<usize>| with alloc = alloc { s.free() });
    let mut found = Findings::new_in(alloc);
    // Every non-final round marks at least one previously unmarked file.
    for _round in 0..=files.len() {
        marked.clear();
        for (i, file) in files.iter().enumerate() {
            found.clear();
            test_mods.clear();
            file.lint_all(none, &mut found, |at, scope, _, _, at_end| {
                if tests[i] || scope.test != TestBits::NONE || at_end != TestBits::NONE {
                    test_mods.insert(at);
                }
            })?.free();
            for (at, name) in file.mods.iter() {
                if test_mods.contains(at) {
                    let (source, module) = module_files(&file.parts, name);
                    for candidate in [source.as_str(), module.as_str()] {
                        if let Some(&j) = index.get(candidate) {
                            if !tests[j] {
                                marked.insert(j);
                            }
                        }
                    }
                    source.free();
                    module.free();
                }
            }
        }
        if marked.is_empty() {
            break;
        }
        for &i in marked.iter() {
            tests[i] = true;
        }
    }
    drop(index);
    for (i, &test) in tests.iter().enumerate() {
        files[i].test = test;
    }
    Ok(())
}

fn run(cx: &Cx, out: Out, args: Args, clock: Clock, heap: Heap, root: Dir<ReadWrite>) -> Result<(), Error> using alloc: Alloc<'static> {
    let start = args.get(1).unwrap_or("crates");
    let start = if start == "." { None } else { Some(Path::new(start)?) };
    let mut held = cx.bytes();
    let mut files = LinearGuard::new(Vec::new(), move |files: Vec<File>| files.drop_with_alloc_elems(alloc));
    let mut paths = LinearGuard::new(walk(cx, &root, start.as_ref())?, move |paths| {
        paths.drop_with_fn(alloc, |parts| parts.drop_with_alloc_elems(alloc));
    });
    while let Some(parts) = paths.pop() {
        let parts = LinearGuard::new(parts, move |parts| parts.drop_with_alloc_elems(alloc));
        held.clear();
        let path = joined(&parts);
        let file_path = Path::new(&path);
        path.drop_with(alloc);
        root.read_all(cx, &file_path?, &mut held)?;
        files.push(plan(cx, LinearGuard::dismiss(parts), text_of(held.as_slice()))?);
    }

    // Which files are test code: a test path, or a module declared in test code (to a fixed
    // point, as the scripts' worklist does). No rule runs: only the test regions are read.
    let none = RuleSet::only(&[]);
    mark_test_modules(&mut files, &none)?;

    // The findings, counted per rule and kind; the per-line counts are what the scripts count.
    // With a second argument, every finding is also written there as `rule kind file line` (the
    // line 1-based, as the scripts give it), to compare with them line by line.
    let dump_to = args.get(2);
    let mut dump = LinearGuard::new(dump_to.map(|_| String::new()), move |dump| dump.drop_with(alloc));
    let mut per_kind = LinearGuard::new(BTreeMap::new(), move |kinds: BTreeMap<(u16, &str, &str), (usize, usize)>| kinds.drop_with(alloc));
    let mut seen_lines = LinearGuard::new(Set::new(), move |s: Set<((u16, &str, &str), usize)>| {
        with alloc = alloc { s.free() }
    });
    let (mut units, mut fixes, mut bytes) = (0usize, 0usize, 0usize);
    for file in files.iter() {
        seen_lines.clear();
        bytes += file.text.len();
        units += file.units.len();
        let mut found = Findings::new_in(alloc);
        file.lint_all(&RuleSet::ALL, &mut found, |at, _, found, run, _| {
            let base = file.units[at].base as usize;
            for finding in &found.list[run.from as usize..run.to as usize] {
                let prefix = &file.text.as_bytes()[..base + finding.range.start as usize];
                let line = blaze_memchr::memchr_iter(b'\n', prefix).count();
                let rule = finding.rule();
                let key = (rule.id(), rule.name(), finding.template.kind());
                let distinct = usize::from(seen_lines.insert((key, line)));
                if let Some(row) = per_kind.get_mut(&key) {
                    row.0 += 1;
                    row.1 += distinct;
                } else {
                    per_kind.insert(key, (1, distinct));
                }
                fixes += found.fixes_of(finding).len();
                if let Some(dump) = dump.as_mut() {
                    writeln!(WriteText(dump, alloc), "{} {} {} {}", rule.name(), finding.template.kind(), file.path.as_str(), line + 1)
                        .expect("writing to a string cannot fail");
                }
            }
        })?.free();
    }
    drop(seen_lines);
    if let (Some(dump), Some(to)) = (dump.as_ref(), dump_to) {
        root.publish(cx, &Path::new(to)?, Content::bytes(dump.as_bytes()), Durable::No)?;
    }
    out.line(cx, format_args!("files {}  items (units) {}  bytes {}", files.len(), units, bytes))?;
    out.line(cx, "findings per rule and kind (all, and distinct lines):")?;
    let mut per_rule = LinearGuard::new(Map::new(), move |counts: Map<&str, usize>| counts.drop_with(alloc));
    for ((_, rule, kind), (all, lines)) in per_kind.iter() {
        out.line(cx, format_args!("  {rule:<15} {kind:<18} {all:>6} {lines:>6}"))?;
        *per_rule.entry(*rule).or_insert(0) += all;
    }
    for rule in Rule::ALL {
        out.line(cx, format_args!("  {:<15} total {:>6}", rule.name(), per_rule.get(rule.name()).copied().unwrap_or(0)))?;
    }
    out.line(cx, format_args!("fixes available {fixes}"))?;

    let workers = cx.workers();
    let (lex_one, tokens) = timed(cx, &clock, &files, true, &|f: &File| Ok(lex_floor(&f.text)))?;
    let (lint_one, found) = timed(cx, &clock, &files, true, &|f: &File| lint_file(f, heap, &RuleSet::ALL))?;
    let (lex_all, _) = timed(cx, &clock, &files, false, &|f: &File| Ok(lex_floor(&f.text)))?;
    let (lint_all, _) = timed(cx, &clock, &files, false, &|f: &File| lint_file(f, heap, &RuleSet::ALL))?;
    // The pass with no rule: the lex of every unit's own runs, the block and test tracking, the
    // children's scopes. What the rules add is the rest.
    let (bare_one, _) = timed(cx, &clock, &files, true, &|f: &File| lint_file(f, heap, &none))?;
    if lex_one == 0.0 || lex_all == 0.0 {
        return Err(Error::new("run: lexer time below clock resolution, use a larger input"));
    }
    out.line(cx, format_args!("1 worker, no rule enabled: {}", Ms(bare_one)))?;
    out.line(cx, format_args!("tokens {tokens}  findings {found}"))?;
    out.line(cx, format_args!("1 worker:  lint {}  lex (floor) {}  ratio {:.2}", Ms(lint_one), Ms(lex_one), lint_one / lex_one))?;
    out.line(cx, format_args!("{workers} workers: lint {}  lex (floor) {}  ratio {:.2}", Ms(lint_all), Ms(lex_all), lint_all / lex_all))?;

    // One edit: a tracked comment added at the end of a leaf function in the largest file.
    // The file is outlined again and units are linted when their bytes, scope or enum facts change.
    // (Vendored generated bindings are left out: one item per line, not the code people edit.)
    let Some(largest) = files.iter().filter(|f| !f.parts.iter().any(|p| p == "vendor")).max_by_key(|f| f.text.len()) else {
        return Ok(());
    };
    let Some(at) = largest.edit_at else {
        return Ok(());
    };
    let mut kept = LinearGuard::new(Vec::with_capacity(largest.units.len()), move |kept| kept.drop_with(alloc));
    let mut found = Findings::new_in(alloc);
    let old_variants = Variants::gather(&largest.text, alloc)
        .map_err(|error| Error::new(format_in!(cx.frame(), "{}: {error:?}", largest.path.as_str()).as_str()))?;
    let scopes = largest.lint_all(&RuleSet::ALL, &mut found, |u, scope, _, findings, _| {
        let unit = largest.units[u];
        let reads = old_variants.unit_key(unit.base, unit.end - unit.base, holes_in(unit, &largest.holes));
        kept.push(((largest.lint_bytes_key(unit), scope.key(), reads), findings.len()));
    })?;
    let mut scopes = LinearGuard::new(scopes, move |scopes| scopes.drop_with(alloc));
    let mut edited = String::new();
    edited.push_str(&largest.text[..at]);
    edited.push_str("\n    // alloc: lint benchmark edit\n");
    edited.push_str(&largest.text[at..]);
    let start = clock.now();
    let mut parts = Vec::new();
    for part in largest.parts.iter() {
        parts.push(String::from_str(part.as_str()));
    }
    let after = LinearGuard::new(plan(cx, parts, edited)?, move |file| file.drop_with(alloc));
    let outlined = seconds_since(&clock, start)?;
    let mut found = Findings::new_in(alloc);
    // The edit adds no item, so unit `u` is the same entry before and after: a hit's children
    // start from the scopes the first run gave them, and a linted parent overwrites them.
    let mut relinted = 0;
    let mut reused_findings = 0;
    let start = clock.now();
    // The file's `variant-count` fact is gathered again: an edit's cost includes it.
    let variants = Variants::gather(&after.text, alloc)
        .map_err(|error| Error::new(format_in!(cx.frame(), "{}: {error:?}", largest.path.as_str()).as_str()))?;
    if after.units.len() != kept.len() {
        return Err(Error::new("run: the benchmark edit changed the number of lint units"));
    }
    for (u, &unit) in after.units.iter().enumerate() {
        let holes = holes_in(unit, &after.holes);
        let reads = variants.unit_key(unit.base, unit.end - unit.base, holes);
        let (key, count) = kept[u];
        if key == (after.lint_bytes_key(unit), scopes[u].key(), reads) {
            // A hit: its findings and its children's scopes are the record's.
            reused_findings += count;
            continue;
        }
        relinted += 1;
        let input = Unit { text: &after.text[unit.base as usize..unit.end as usize], holes, scope: scopes[u] };
        match lint_in(&RuleSet::ALL, &input, &variants, unit.base, alloc, &mut found) {
            Ok(linted) => {
                for (&child, scope) in after.children(unit).iter().zip(linted.children.iter()) {
                    scopes[child as usize] = *scope;
                }
            }
            Err(error) => return Err(Error::new(format_in!(cx.frame(), "{}: unit {u}: {error:?}", after.path.as_str()).as_str())),
        }
    }
    let relint = seconds_since(&clock, start)?;
    out.line(
        cx,
        format_args!(
            "one edit in {} ({} units): outline again {}, lint {} of {} units again in {:.1} us, findings now {}",
            largest.path.as_str(),
            largest.units.len(),
            Ms(outlined),
            relinted,
            after.units.len(),
            relint * 1e6,
            reused_findings + found.list.len()
        ),
    )?;
    Ok(())
}
