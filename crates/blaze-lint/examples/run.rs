//! Lints every `.rs` file under a directory item by item, as a driver will: each file outlined,
//! the root linted with its items as holes, each item in the scope its parent's pass gave it.
//! Prints the files, items and findings per rule and kind, the fixes there are, the time on one
//! worker and on every worker beside one lex of the same bytes (the floor), and the time to lint
//! again after one item changes (only the units whose key changed).
//!
//! `run crates [dump]` (the example `run` of blaze-lint, built in release): the directory is
//! beneath the folder it starts in (`root`, granted read and write; `.` is that folder itself);
//! with a second argument, every finding is also written to that file beneath it.

#![feature(allocator_api, macro_attr)]

use core::num::{NonZeroU32, NonZeroUsize};

use blaze_file_items::outline;
use blaze_hash::{HashMap, HashSet};
use blaze_lint::{Findings, Rule, RuleSet, Scope, Span, TestBits, Unit, Variants, lex_floor, lint_in};
use blaze_own::{AString, AVec, Alloc, BTreeMap, CollectIn, SharedAlloc, format_in, format_into, vec_in};
use blaze_surface::{Edition, ItemDetail, ItemIndex};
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

/// What the files are held in: the heap's handle that crosses threads, since every worker
/// reads them.
type Text = blaze_own::String<SharedAlloc<'static>>;
type List<T> = blaze_own::Vec<T, SharedAlloc<'static>>;

/// One unit of a file: its range, its children's ranges (item-relative), which units they are.
struct UnitPlan {
    base: u32,
    end: u32,
    holes: List<Span>,
    children: List<usize>,
}

struct File {
    /// The file's path beneath the folder the program starts in: `parts` joined by `/`.
    path: Text,
    parts: List<Text>,
    text: Text,
    units: List<UnitPlan>,
    /// The out-of-line `mod name;` declarations: unit index and name.
    mods: List<(usize, Text)>,
    bin_root: bool,
    build_script: bool,
    test: bool,
}

const TEST_DIRS: [&str; 2] = ["tests", "benches"];
const TEST_FILES: [&str; 2] = ["tests.rs", "test.rs"];
const BIN_DIRS: [&str; 2] = ["bin", "examples"];
const ROOT_FILES: [&str; 4] = ["lib.rs", "main.rs", "mod.rs", "build.rs"];

/// `parts` joined by `/`.
fn joined(parts: &[Text], shared: SharedAlloc<'static>) -> Text {
    let mut path = Text::new_in(shared);
    for (i, part) in parts.iter().enumerate() {
        if i > 0 {
            path.push_str("/");
        }
        path.push_str(part);
    }
    path
}

fn plan(parts: List<Text>, text: Text, heap: Heap) -> File {
    let alloc = heap.alloc();
    let shared = heap.shared();
    let lines = outline(&text, Edition::E2024, alloc);
    let items = lines.items();
    let mut units = List::with_capacity_in(items.len() + 1, shared);
    let mut mods = List::new_in(shared);
    // Unit 0 is the root; unit `i + 1` is entry `i`.
    for at in 0..=items.len() {
        let (base, end, parent) = match at {
            0 => (0, text.len() as u32, None),
            _ => {
                let item = &items[at - 1];
                if let ItemDetail::Mod { inline: false, .. } = item.detail
                    && let Some(name) = item.name
                {
                    let name = &text[(item.range.start + name.start) as usize..(item.range.start + name.end) as usize];
                    mods.push((at, Text::from_str_in(name.trim_start_matches("r#"), shared)));
                }
                (item.range.start, item.range.end, Some(ItemIndex(at as u32 - 1)))
            }
        };
        let mut holes = List::new_in(shared);
        let mut children = List::new_in(shared);
        for (index, child) in lines.children(parent) {
            holes.push(Span::new(child.range.start - base, child.range.end - base));
            children.push(index.at() + 1);
        }
        units.push(UnitPlan { base, end, holes, children });
    }
    let name = parts.last().map_or("", Text::as_str);
    let dirs = &parts[..parts.len().saturating_sub(1)];
    let test = dirs.iter().any(|d| TEST_DIRS.contains(&d.as_str())) || TEST_FILES.contains(&name);
    let build_script = name == "build.rs" && dirs.last().is_some_and(|d| d != "src");
    let bin_root = match parts.as_slice() {
        [.., up, _, name] if name == "main.rs" && BIN_DIRS.contains(&up.as_str()) => true,
        [.., dir, name] if name == "main.rs" && dir == "src" => true,
        [.., dir, _] => BIN_DIRS.contains(&dir.as_str()),
        _ => false,
    };
    let path = joined(&parts, shared);
    File { path, parts, text, units, mods, bin_root, build_script, test }
}

impl File {
    fn scope(&self) -> Scope {
        Scope::file(if self.test { TestBits::CFG } else { TestBits::NONE }, self.bin_root, self.build_script)
    }

    /// Lints every unit in order; `each` sees each unit's index, scope and the findings it
    /// pushed. Returns the units' scopes.
    fn lint_all<'a>(
        &self,
        rules: &RuleSet,
        out: &mut Findings<'a>,
        alloc: Alloc<'a>,
        mut each: impl FnMut(usize, Scope, &Findings<'a>, blaze_lint::Run, blaze_lint::TestBits),
    ) -> AVec<'a, Scope> {
        let mut scopes = vec_in![alloc; self.scope(); self.units.len()];
        // `variant-count`'s fact of the file, gathered once (one lex where the file has `enum`).
        let variants = match rules.runs(Rule::VariantCount) {
            true => Variants::gather(&self.text, alloc).unwrap_or_else(|error| panic!("{}: {error:?}", self.path)),
            false => Variants::new_in(alloc),
        };
        for (at, unit) in self.units.iter().enumerate() {
            let input = Unit { text: &self.text[unit.base as usize..unit.end as usize], holes: &unit.holes, scope: scopes[at] };
            let linted = match lint_in(rules, &input, &variants, unit.base, alloc, out) {
                Ok(linted) => linted,
                Err(error) => panic!("{}: unit {at}: {error:?}", self.path),
            };
            for (child, scope) in unit.children.iter().zip(linted.children.iter()) {
                scopes[*child] = *scope;
            }
            each(at, scopes[at], out, linted.findings, linted.test_at_end);
        }
        scopes
    }
}

/// The two files `mod name;` in the file at `parts` may be, as paths joined by `/`.
fn module_files(parts: &[Text], name: &str, shared: SharedAlloc<'static>) -> [Text; 2] {
    let (file, dirs) = parts.split_last().map_or(("", &[][..]), |(f, d)| (f.as_str(), d));
    let mut base = joined(dirs, shared);
    if !(ROOT_FILES.contains(&file) || dirs.last().is_some_and(|d| d == "bin")) {
        if !base.is_empty() {
            base.push_str("/");
        }
        base.push_str(file.trim_end_matches(".rs"));
    }
    let sep = if base.is_empty() { "" } else { "/" };
    [format_in!(shared, "{base}{sep}{name}.rs"), format_in!(shared, "{base}{sep}{name}/mod.rs")]
}

/// Every `.rs` file beneath `start` (`None`: the folder `root` is itself), with its path's
/// parts; folders named `target` are left out. Sorted by parts.
fn walk(cx: &Cx, root: &Dir<ReadWrite>, start: Option<&Path>, shared: SharedAlloc<'static>) -> Result<List<List<Text>>, Error> {
    let mut found = List::new_in(shared);
    let first: List<Text> = match start {
        Some(path) => path.as_str().split('/').map(|part| Text::from_str_in(part, shared)).collect_in(shared),
        None => List::new_in(shared),
    };
    let mut todo = List::new_in(shared);
    todo.push((start.cloned(), first));
    // Bounded: each directory is listed once; links are not followed.
    while let Some((dir, parts)) = todo.pop() {
        let listed = match &dir {
            Some(path) => match root.entries(cx, path)? {
                Some(listed) => listed,
                None => continue,
            },
            None => root.own_entries(cx)?,
        };
        for i in 0..listed.len() {
            let name = listed.name(i);
            let mut sub = List::with_capacity_in(parts.len() + 1, shared);
            for part in parts.iter() {
                sub.push(Text::from_str_in(part, shared));
            }
            sub.push(Text::from_str_in(name, shared));
            match listed.kind(i) {
                EntryKind::Dir if name != "target" => todo.push((Some(listed.path(i)?), sub)),
                EntryKind::File if name.ends_with(".rs") => found.push(sub),
                _ => {}
            }
        }
    }
    found.sort_unstable();
    Ok(found)
}

/// `bytes` as text, as the driver reads a file: a byte that is not UTF-8 is U+FFFD, and a
/// `\r\n` is `\n`.
fn text_of(bytes: &[u8], shared: SharedAlloc<'static>) -> Text {
    let mut text = Text::new_in(shared);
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
fn seconds_since(clock: &Clock, from: Instant) -> f64 {
    clock.now().since(from).expect("the monotonic clock does not go back").as_secs_f64()
}

/// Runs `work` over every file, one file a task, on one worker (`one`) or on every worker of
/// the scope; best of 3, and the sum of what `work` counted.
fn timed(cx: &Cx, clock: &Clock, files: &[File], one: bool, work: &(dyn Fn(&File) -> usize + Sync)) -> Result<(f64, usize), Error> {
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
            par::reduce(cx, scope, files, grain, || 0, |sum, chunk: &[File]| sum + chunk.iter().map(work).sum::<usize>(), |a, b| a + b)
        })??;
        fastest = fastest.min(seconds_since(clock, start));
        total = counted;
    }
    Ok((fastest, total))
}

fn lint_file(file: &File, heap: Heap) -> usize {
    let alloc = heap.alloc();
    let mut out = Findings::new_in(alloc);
    file.lint_all(&RuleSet::ALL, &mut out, alloc, |_, _, _, _, _| {});
    out.list.len()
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
    let shared = heap.shared();
    let start = args.get(1).unwrap_or("crates");
    let start = if start == "." { None } else { Some(Path::new(start)?) };
    let mut held = cx.bytes();
    let mut files: AVec<'static, File> = AVec::new_in(alloc);
    for parts in walk(cx, &root, start.as_ref(), shared)? {
        held.clear();
        let path = joined(&parts, shared);
        root.read_all(cx, &Path::new(&path)?, &mut held)?;
        files.push(plan(parts, text_of(held.as_slice(), shared), heap));
    }

    // Which files are test code: a test path, or a module declared in test code (to a fixed
    // point, as the scripts' worklist does). No rule runs: only the test regions are read.
    let index: HashMap<Text, usize, Alloc<'static>> =
        HashMap::from_iter_in(files.iter().enumerate().map(|(i, f)| (Text::from_str_in(&f.path, shared), i)), alloc);
    let none = RuleSet::only(&[]);
    for _round in 0..16 {
        let mut marked: HashSet<usize, Alloc<'static>> = HashSet::new_in(alloc);
        for file in &files {
            let mut found = Findings::new_in(alloc);
            let mut test_mods: HashSet<usize, Alloc<'static>> = HashSet::new_in(alloc);
            file.lint_all(&none, &mut found, alloc, |at, scope, _, _, at_end| {
                if file.test || scope.test != TestBits::NONE || at_end != TestBits::NONE {
                    test_mods.insert(at);
                }
            });
            for (at, name) in file.mods.iter() {
                if test_mods.contains(at) {
                    for candidate in module_files(&file.parts, name, shared) {
                        if let Some(&i) = index.get(&candidate)
                            && !files[i].test
                        {
                            marked.insert(i);
                        }
                    }
                }
            }
        }
        if marked.is_empty() {
            break;
        }
        for i in marked {
            files[i].test = true;
        }
    }

    // The findings, counted per rule and kind; the per-line counts are what the scripts count.
    // With a second argument, every finding is also written there as `rule kind file line` (the
    // line 1-based, as the scripts give it), to compare with them line by line.
    let dump_to = args.get(2);
    let mut dump = dump_to.map(|_| AString::new_in(alloc));
    let mut per_kind: BTreeMap<(u16, &'static str, &'static str), (usize, HashSet<(usize, usize), Alloc<'static>>), Alloc<'static>> =
        BTreeMap::new_in(alloc);
    let (mut units, mut fixes, mut bytes) = (0usize, 0usize, 0usize);
    for (number, file) in files.iter().enumerate() {
        bytes += file.text.len();
        units += file.units.len();
        let mut found = Findings::new_in(alloc);
        file.lint_all(&RuleSet::ALL, &mut found, alloc, |at, _, found, run, _| {
            let base = file.units[at].base as usize;
            for finding in &found.list[run.from as usize..run.to as usize] {
                let line = file.text[..base + finding.range.start as usize].matches('\n').count();
                let rule = finding.rule();
                let row = per_kind.entry((rule.id(), rule.name(), finding.template.kind())).or_insert_with(|| (0, HashSet::new_in(alloc)));
                row.0 += 1;
                row.1.insert((number, line));
                fixes += found.fixes_of(finding).len();
                if let Some(dump) = &mut dump {
                    format_into!(dump, "{} {} {} {}\n", rule.name(), finding.template.kind(), file.path, line + 1);
                }
            }
        });
    }
    if let (Some(dump), Some(to)) = (&dump, dump_to) {
        root.publish(cx, &Path::new(to)?, Content::bytes(dump.as_bytes()), Durable::No)?;
    }
    out.line(cx, format_args!("files {}  items (units) {}  bytes {}", files.len(), units, bytes))?;
    out.line(cx, "findings per rule and kind (all, and distinct lines):")?;
    let mut per_rule: BTreeMap<&str, usize, Alloc<'static>> = BTreeMap::new_in(alloc);
    for ((_, rule, kind), (all, lines)) in per_kind.iter() {
        out.line(cx, format_args!("  {rule:<15} {kind:<18} {all:>6} {:>6}", lines.len()))?;
        *per_rule.entry(rule).or_default() += all;
    }
    for rule in Rule::ALL {
        out.line(cx, format_args!("  {:<15} total {:>6}", rule.name(), per_rule.get(rule.name()).copied().unwrap_or(0)))?;
    }
    out.line(cx, format_args!("fixes available {fixes}"))?;

    let workers = cx.workers();
    let (lex_one, tokens) = timed(cx, &clock, &files, true, &|f: &File| lex_floor(&f.text))?;
    let (lint_one, found) = timed(cx, &clock, &files, true, &|f: &File| lint_file(f, heap))?;
    let (lex_all, _) = timed(cx, &clock, &files, false, &|f: &File| lex_floor(&f.text))?;
    let (lint_all, _) = timed(cx, &clock, &files, false, &|f: &File| lint_file(f, heap))?;
    // The pass with no rule: the lex of every unit's own runs, the block and test tracking, the
    // children's scopes. What the rules add is the rest.
    let (bare_one, _) = timed(cx, &clock, &files, true, &|f: &File| {
        let alloc = heap.alloc();
        let mut found = Findings::new_in(alloc);
        f.lint_all(&none, &mut found, alloc, |_, _, _, _, _| {});
        0
    })?;
    out.line(cx, format_args!("1 worker, no rule enabled: {}", Ms(bare_one)))?;
    out.line(cx, format_args!("tokens {tokens}  findings {found}"))?;
    out.line(cx, format_args!("1 worker:  lint {}  lex (floor) {}  ratio {:.2}", Ms(lint_one), Ms(lex_one), lint_one / lex_one))?;
    out.line(cx, format_args!("{workers} workers: lint {}  lex (floor) {}  ratio {:.2}", Ms(lint_all), Ms(lex_all), lint_all / lex_all))?;

    // One edit: a statement added at the end of a leaf item in the middle of the largest file.
    // The file is outlined again; a unit is linted again only when its key (its bytes' hash and
    // its scope's key) is not one the first run kept.
    // (Vendored generated bindings are left out: one item per line, not the code people edit.)
    let Some(largest) = files.iter().filter(|f| !f.parts.iter().any(|p| p == "vendor")).max_by_key(|f| f.text.len()) else {
        return Ok(());
    };
    let before = outline(&largest.text, Edition::E2024, alloc);
    let mut kept: HashSet<(_, blaze_lint::ScopeKey), Alloc<'static>> = HashSet::new_in(alloc);
    let mut found = Findings::new_in(alloc);
    let scopes = largest.lint_all(&RuleSet::ALL, &mut found, alloc, |_, _, _, _, _| {});
    for (at, item) in before.items().iter().enumerate() {
        kept.insert((item.hash, scopes[at + 1].key()));
    }
    let leaves: AVec<'static, usize> = (1..largest.units.len())
        .filter(|u| largest.units[*u].children.is_empty() && largest.text[..largest.units[*u].end as usize].ends_with('}'))
        .collect_in(alloc);
    let Some(&target) = leaves.get(leaves.len() / 2) else { return Ok(()) };
    let at = largest.units[target].end as usize - 1;
    let edited = format_in!(shared, "{}    let edit = x.clone();\n{}", &largest.text[..at], &largest.text[at..]);
    let start = clock.now();
    let parts: List<Text> = largest.parts.iter().map(|p| Text::from_str_in(p, shared)).collect_in(shared);
    let after = plan(parts, edited, heap);
    let outlined = seconds_since(&clock, start);
    let new_outline = outline(&after.text, Edition::E2024, alloc);
    let hashes: AVec<'static, _> = new_outline.items().iter().map(|item| item.hash).collect_in(alloc);
    let mut found = Findings::new_in(alloc);
    // The edit adds no item, so unit `u` is the same entry before and after: a hit's children
    // start from the scopes the first run gave them, and a linted parent overwrites them.
    let mut scopes = scopes;
    let mut relinted = 0;
    let start = clock.now();
    // The file's `variant-count` fact is gathered again: an edit's cost includes it.
    let variants = Variants::gather(&after.text, alloc).unwrap_or_else(|error| panic!("{error:?}"));
    for (u, unit) in after.units.iter().enumerate() {
        if u > 0 && kept.contains(&(hashes[u - 1], scopes[u].key())) {
            // A hit: its findings and its children's scopes are the record's.
            continue;
        }
        relinted += 1;
        let input = Unit { text: &after.text[unit.base as usize..unit.end as usize], holes: &unit.holes, scope: scopes[u] };
        match lint_in(&RuleSet::ALL, &input, &variants, unit.base, alloc, &mut found) {
            Ok(linted) => {
                for (child, scope) in unit.children.iter().zip(linted.children.iter()) {
                    scopes[*child] = *scope;
                }
            }
            Err(error) => panic!("{error:?}"),
        }
    }
    let relint = seconds_since(&clock, start);
    out.line(
        cx,
        format_args!(
            "one edit in {} ({} units): outline again {}, lint {} of {} units again in {:.1} us, findings now {}",
            largest.path,
            largest.units.len(),
            Ms(outlined),
            relinted,
            after.units.len(),
            relint * 1e6,
            found.list.len()
        ),
    )?;
    Ok(())
}
