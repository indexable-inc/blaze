//! RustSec advisories: the format of `github.com/rustsec/advisory-db`, read from a directory
//! a driver lists, never fetched here.
//!
//! An advisory is a markdown file `crates/<package>/<ID>.md` that opens with a TOML front
//! matter in a ```` ```toml ```` fence:
//!
//! ```text
//! ```toml
//! [advisory]
//! id = "RUSTSEC-2021-0001"        package = "foo"            date = "2021-01-01"
//! url, references, categories, keywords, aliases, related, cvss, license, source
//! informational = "unmaintained" | "unsound" | "notice"     withdrawn = "YYYY-MM-DD"
//! [affected]  functions = { "foo::bar" = ["< 1.2.3"] }   arch = [..]   os = [..]
//! [versions]  patched = [">= 1.2.3"]   unaffected = ["< 1.0.0"]
//! ```text
//! # Title
//! Description.
//! ```
//!
//! The files are bytes blaze did not write: each is bounded before it is decoded, and so is
//! the database; a key this does not know is refused by name, as is an id or a path that does
//! not say what the file is, so an advisory is never half read.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use alloc::{borrow::ToOwned, format, string::String, string::ToString};
use blaze_own::{Alloc, DropWith, LinearGuard, cap::Vec};
use alloc::alloc::Global;
use core::fmt;

use blaze_data::{Map, Value};
use blaze_semver::VersionReq;
use blaze_toml::Item;

use crate::date::Date;
use crate::report::texts;

/// The largest advisory file read: 256 KiB. Real ones are a few KiB; the largest some tens.
pub const MOST_ADVISORY_BYTES: usize = 256 << 10;

/// The most advisory files a database may hold: the RustSec database has some thousands;
/// 2^16 is an order past it, refused before any file is decoded.
pub const MOST_ADVISORIES: usize = 1 << 16;

/// The most bytes a database's advisories may hold together: 256 MiB.
pub const MOST_DATABASE_BYTES: usize = 256 << 20;

/// What an informational advisory says.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Informational {
    Unmaintained,
    Unsound,
    Notice,
}

impl Informational {
    pub fn name(self) -> &'static str {
        match self {
            Informational::Unmaintained => "unmaintained",
            Informational::Unsound => "unsound",
            Informational::Notice => "notice",
        }
    }
}

/// One advisory.
#[blaze::linear]
#[derive(PartialEq, Eq, Debug)]
pub struct Advisory {
    pub id: String,
    pub package: String,
    pub date: Date,
    pub title: String,
    pub description: String,
    pub url: Option<String>,
    pub references: Vec<String>,
    pub categories: Vec<String>,
    pub keywords: Vec<String>,
    pub aliases: Vec<String>,
    pub related: Vec<String>,
    pub cvss: Option<String>,
    pub license: Option<String>,
    pub source: Option<String>,
    pub informational: Option<Informational>,
    pub withdrawn: Option<Date>,
    /// Each function path with the ranges it is affected in, sorted by path.
    pub functions: Vec<(String, Vec<String>)>,
    pub arch: Vec<String>,
    pub os: Vec<String>,
    /// The ranges as written (rendered back as written), and parsed.
    pub patched: Vec<String>,
    pub unaffected: Vec<String>,
    pub patched_reqs: Vec<VersionReq<Global>>,
    pub unaffected_reqs: Vec<VersionReq<Global>>,
}

impl DropWith<Alloc<'_>> for Advisory {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.references.drop_with(alloc);
        self.categories.drop_with(alloc);
        self.keywords.drop_with(alloc);
        self.aliases.drop_with(alloc);
        self.related.drop_with(alloc);
        self.functions.drop_with_fn(alloc, |(_, ranges)| ranges.drop_with(alloc));
        self.arch.drop_with(alloc);
        self.os.drop_with(alloc);
        self.patched.drop_with(alloc);
        self.unaffected.drop_with(alloc);
        self.patched_reqs.drop_with(alloc);
        self.unaffected_reqs.drop_with(alloc);
    }
}

/// Why an advisory, or a database, was not read. `file` is the path within the database.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum AdvisoryRefused {
    Allocation(blaze_own::AllocFailure),
    TooBig { file: String, bytes: usize },
    TooMany { files: usize },
    DatabaseTooBig { bytes: usize },
    /// `file` breaks the format: `why` names the field or the part.
    Bad { file: String, why: String },
}

impl fmt::Display for AdvisoryRefused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            AdvisoryRefused::Allocation(cause) => write!(f, "cannot store advisory data: {cause}"),
            AdvisoryRefused::TooBig { file, bytes } => write!(
                f,
                "the advisory `{file}` is {bytes} bytes, more than the {MOST_ADVISORY_BYTES} an advisory may be"
            ),
            AdvisoryRefused::TooMany { files } => write!(
                f,
                "the advisory database has {files} advisories, more than the {MOST_ADVISORIES} it may"
            ),
            AdvisoryRefused::DatabaseTooBig { bytes } => write!(
                f,
                "the advisory database's advisories hold {bytes} bytes, more than the {MOST_DATABASE_BYTES} they may"
            ),
            AdvisoryRefused::Bad { file, why } => write!(f, "the advisory `{file}` {why}"),
        }
    }
}

const FENCE: &str = "```toml\n";
const FENCE_END: &str = "\n```\n";

/// Whether `id` is a RustSec id, `RUSTSEC-YYYY-NNNN`.
pub fn is_id(id: &str) -> bool {
    let Some((year, number)) = id.strip_prefix("RUSTSEC-").and_then(|rest| rest.split_once('-')) else {
        return false;
    };
    year.len() == 4 && number.len() == 4 && year.bytes().chain(number.bytes()).all(|b| b.is_ascii_digit())
}

/// Whether `name` could be a crate's name: what a directory of `crates/` must be.
fn is_package(name: &str) -> bool {
    !name.is_empty() && name.len() <= 64 && name.bytes().all(|it| it.is_ascii_alphanumeric() || it == b'-' || it == b'_')
}

/// The front matter starts on the file's second line, after the fence.
const FRONT_LINE: usize = 1;

/// ` (line L, column C)`: where `item` is in the advisory's file.
fn place(item: &Item<'_, '_, '_>) -> String {
    let (line, col) = item.line_col();
    format!(" (line {}, column {col})", line + FRONT_LINE)
}

struct Fields<'a, 'd, 't, 'id> {
    file: &'a str,
    table: Item<'d, 't, 'id>,
    part: &'a str,
}

impl<'a, 'd, 't, 'id> Fields<'a, 'd, 't, 'id> {
    fn bad(&self, why: String) -> AdvisoryRefused {
        AdvisoryRefused::Bad { file: self.file.to_owned(), why }
    }

    /// Every key of the table is one of `known`.
    fn only(&self, known: &[&str]) -> Result<(), AdvisoryRefused> {
        match self.table.children().find(|it| !known.contains(&it.key())) {
            Some(item) => Err(self.bad(format!(
                "has `{}.{}`, which is not a field of the format (`{}` are){}",
                self.part,
                item.key(),
                known.join("`, `"),
                place(&item)
            ))),
            None => Ok(()),
        }
    }

    fn text(&self, key: &str) -> Result<Option<String>, AdvisoryRefused> {
        match self.table.get(key) {
            None => Ok(None),
            Some(item) => match item.as_str() {
                Some(it) => Ok(Some(it.to_owned())),
                None => Err(self.bad(format!("has `{}.{key}`, which is not a string{}", self.part, place(&item)))),
            },
        }
    }

    fn need(&self, key: &str) -> Result<String, AdvisoryRefused> {
        self.text(key)?.ok_or_else(|| self.bad(format!("has no `{}.{key}`", self.part)))
    }

    fn date(&self, key: &str) -> Result<Option<Date>, AdvisoryRefused> {
        let Some(item) = self.table.get(key) else {
            return Ok(None);
        };
        if let Some(it) = item.as_str() {
            return Date::parse(it)
                .map(Some)
                .map_err(|why| self.bad(format!("has `{}.{key}`: {why}{}", self.part, place(&item))));
        }
        // TOML's own date, as `date = 2021-01-01` unquoted.
        match item.as_datetime() {
            Some(it) => {
                let text = it.to_string();
                Date::parse(&text)
                    .map(Some)
                    .map_err(|why| self.bad(format!("has `{}.{key}`: {why}{}", self.part, place(&item))))
            }
            None => Err(self.bad(format!("has `{}.{key}`, which is not a day{}", self.part, place(&item)))),
        }
    }

    fn list(&self, key: &str, out: &mut Vec<String>) -> Result<(), AdvisoryRefused> using alloc: Alloc<'_> {
        if let Some(items) = self.table.get(key) {
            self.read_list(items, out)?;
        }
        Ok(())
    }

    fn read_list(&self, items: Item<'d, 't, 'id>, out: &mut Vec<String>) -> Result<(), AdvisoryRefused> using alloc: Alloc<'_> {
        let key = items.key();
        if !items.is_array() {
            return Err(self.bad(format!("has `{}.{key}`, which is not a list of strings{}", self.part, place(&items))));
        }
        for item in items.children() {
            let text = item.as_str().ok_or_else(|| {
                self.bad(format!("has `{}.{key}` with an item that is not a string{}", self.part, place(&item)))
            })?;
            out.try_push(text.to_owned()).map_err(|e| AdvisoryRefused::Allocation(e.why))?;
        }
        Ok(())
    }
}

fn reqs(file: &str, part: &str, ranges: &[String], mut out: Option<&mut Vec<VersionReq<Global>>>)
    -> Result<(), AdvisoryRefused> using alloc: Alloc<'_> {
    for range in ranges {
        let req = VersionReq::parse_in(range, blaze_semver::Limits::CARGO, Global).map_err(|why| AdvisoryRefused::Bad {
            file: file.to_owned(),
            why: format!("has `{part}` range `{range}`, which is no semver requirement: {why}"),
        })?;
        if !crate::version::has_matches(&req) {
            return Err(AdvisoryRefused::Bad {
                file: file.to_owned(),
                why: format!("has `{part}` range `{range}`, which admits no version"),
            });
        }
        if let Some(ref mut parsed) = out {
            parsed.try_push(req).map_err(|e| AdvisoryRefused::Allocation(e.why))?;
        }
    }
    Ok(())
}

fn text_value(text: &str) -> Value<Global> {
    Value::Text(blaze_own::String::from_str_in(text, Global))
}

/// `key = value` into `table`, when there is a value.
fn put(table: &mut Map<Global>, key: &str, value: Option<Value<Global>>) {
    if let Some(value) = value {
        table.insert(blaze_own::String::from_str_in(key, Global), value);
    }
}

fn table_of<'d, 't, 'id>(
    doc: Item<'d, 't, 'id>,
    key: &str,
    file: &str,
) -> Result<Option<Item<'d, 't, 'id>>, AdvisoryRefused> {
    match doc.get(key) {
        None => Ok(None),
        Some(it) if it.is_table() => Ok(Some(it)),
        Some(it) => Err(AdvisoryRefused::Bad {
            file: file.to_owned(),
            why: format!("has `{key}`, which is not a table{}", place(&it)),
        }),
    }
}

impl Advisory {
    /// The advisory at `file` (its path within the database, `crates/<package>/<id>.md`).
    pub fn parse(file: &str, bytes: &[u8]) -> Result<Advisory, AdvisoryRefused> using alloc: Alloc<'_> {
        // Bound even the copy into an error before checking the exact name below.
        if file.len() > crate::tree::MOST_PATH_BYTES {
            return Err(AdvisoryRefused::Bad {
                file: format!("<{} byte path>", file.len()),
                why: "has an oversized path".to_owned(),
            });
        }
        let bad = |why: String| AdvisoryRefused::Bad { file: file.to_owned(), why };
        if bytes.len() > MOST_ADVISORY_BYTES {
            return Err(AdvisoryRefused::TooBig { file: file.to_owned(), bytes: bytes.len() });
        }
        let text = core::str::from_utf8(bytes).map_err(|err| bad(format!("is not UTF-8: {err}")))?;
        if text.contains('\0') {
            return Err(bad("contains a NUL byte".to_owned()));
        }
        let text = text.replace("\r\n", "\n");
        let rest = text.strip_prefix(FENCE).ok_or_else(|| bad("does not open with a ```toml fence".to_owned()))?;
        let no_end = || bad("has no end to its ```toml fence".to_owned());
        let (prefix, body) = rest.split_once(FENCE_END).ok_or_else(no_end)?;
        // Keep the fence's leading newline in the TOML for end-of-input diagnostics.
        let front = rest.get(..=prefix.len()).ok_or_else(no_end)?;
        let grant = alloc;
        let parsed = blaze_toml::Document::with_parsed(front, blaze_toml::Limits::CARGO, Global, |doc| with alloc = grant {
            let doc = doc.root();
            if let Some(item) = doc.children().find(|it| !["advisory", "affected", "versions"].contains(&it.key())) {
                return Err(bad(format!(
                    "has `[{}]`, which is not a table of the format (`advisory`, `affected`, `versions` are){}",
                    item.key(),
                    place(&item)
                )));
            }
            let head = table_of(doc, "advisory", file)?.ok_or_else(|| bad("has no `[advisory]`".to_owned()))?;
            let head = Fields { file, table: head, part: "advisory" };
            head.only(&[
                "id", "package", "date", "url", "references", "categories", "keywords", "aliases", "related", "cvss",
                "license", "source", "informational", "withdrawn",
            ])?;
            let id = head.need("id")?;
            let package = head.need("package")?;
            if !is_id(&id) {
                return Err(bad(format!("has the id `{id}`, which is no RUSTSEC-YYYY-NNNN")));
            }
            if !is_package(&package) {
                return Err(bad(format!("names the package `{package}`, which is no crate name")));
            }
            let want = format!("crates/{package}/{id}.md");
            if file != want {
                return Err(bad(format!("is advisory `{id}` of `{package}`, which belongs at `{want}`")));
            }
            let date = head.date("date")?.ok_or_else(|| bad("has no `advisory.date`".to_owned()))?;
            let withdrawn = head.date("withdrawn")?;
            if withdrawn.is_some_and(|day| day < date) {
                return Err(bad("has `advisory.withdrawn` before `advisory.date`".to_owned()));
            }
            let informational = match head.text("informational")?.as_deref() {
                None => None,
                Some("unmaintained") => Some(Informational::Unmaintained),
                Some("unsound") => Some(Informational::Unsound),
                Some("notice") => Some(Informational::Notice),
                Some(other) => {
                    return Err(bad(format!(
                        "has `advisory.informational` = `{other}`, which is not known (`unmaintained`, `unsound` and `notice` are)"
                    )));
                }
            };
            let mut guard = LinearGuard::new(Advisory {
                id, package, date, informational,
                title: String::new(),
                description: String::new(),
                url: None,
                references: Vec::new(),
                categories: Vec::new(),
                keywords: Vec::new(),
                aliases: Vec::new(),
                related: Vec::new(),
                cvss: None,
                license: None,
                source: None,
                withdrawn,
                functions: Vec::new(),
                arch: Vec::new(),
                os: Vec::new(),
                patched: Vec::new(),
                unaffected: Vec::new(),
                patched_reqs: Vec::new(),
                unaffected_reqs: Vec::new(),
            }, move |it: Advisory| it.drop_with(grant));
            let item = &mut *guard;
            if let Some(affected) = table_of(doc, "affected", file)? {
                let affected = Fields { file, table: affected, part: "affected" };
                affected.only(&["functions", "arch", "os"])?;
                affected.list("arch", &mut item.arch)?;
                affected.list("os", &mut item.os)?;
                if let Some(found) = table_of(affected.table, "functions", file)? {
                    let found = Fields { file, table: found, part: "affected.functions" };
                    for function in found.table.children() {
                        let path = function.key();
                        let mut ranges = crate::scratch(grant);
                        found.read_list(function, &mut ranges)?;
                        reqs(file, &format!("affected.functions.{path}"), &ranges, None)?;
                        item.functions.try_reserve(1).map_err(AdvisoryRefused::Allocation)?;
                        item.functions.push((path.to_owned(), LinearGuard::dismiss(ranges)));
                    }
                    // Sorted by path, whatever order the file names them in.
                    item.functions.sort_unstable_by(|a, b| a.0.cmp(&b.0));
                }
            }
            if let Some(versions) = table_of(doc, "versions", file)? {
                let versions = Fields { file, table: versions, part: "versions" };
                versions.only(&["patched", "unaffected"])?;
                versions.list("patched", &mut item.patched)?;
                versions.list("unaffected", &mut item.unaffected)?;
            } else if item.informational.is_none() {
                return Err(bad("has no `[versions]`, which an advisory that is not informational needs".to_owned()));
            }
            reqs(file, "versions.patched", &item.patched, Some(&mut item.patched_reqs))?;
            reqs(file, "versions.unaffected", &item.unaffected, Some(&mut item.unaffected_reqs))?;
            let body = body.trim_start_matches('\n');
            let (title, description) = match body.strip_prefix("# ") {
                Some(rest) => {
                    let (title, description) = rest.split_once('\n').unwrap_or((rest, ""));
                    (title.trim().to_owned(), description.trim().to_owned())
                }
                None => return Err(bad("has no `# Title` after its front matter".to_owned())),
            };
            if title.is_empty() {
                return Err(bad("has an empty advisory title".to_owned()));
            }
            item.title = title;
            item.description = description;
            item.url = head.text("url")?;
            head.list("references", &mut item.references)?;
            head.list("categories", &mut item.categories)?;
            head.list("keywords", &mut item.keywords)?;
            head.list("aliases", &mut item.aliases)?;
            head.list("related", &mut item.related)?;
            item.cvss = head.text("cvss")?;
            item.license = head.text("license")?;
            item.source = head.text("source")?;
            Ok(guard)
        })
        .map_err(|why| {
            let (line, col) = why.line_col(front);
            bad(format!("has front matter that is not TOML: line {}, column {col}: {}", line + FRONT_LINE, why.what))
        })??;
        Ok(LinearGuard::dismiss(parsed))
    }

    /// The advisory as a file of the format, with sorted keys: [`Advisory::parse`] of it is
    /// this advisory. A writer refusal produces a diagnostic without an advisory fence
    /// so that consumers cannot mistake partial front matter for a valid advisory.
    pub fn render(&self) -> String {
        // Every table's keys are put in sorted order: the writer keeps insertion order, and
        // a render is the same bytes for the same advisory.
        let text = |it: &Option<String>| it.as_deref().map(text_value);
        let list = |it: &[String]| (!it.is_empty()).then(|| texts(it));
        let mut head = Map::new_in(Global);
        put(&mut head, "aliases", list(&self.aliases));
        put(&mut head, "categories", list(&self.categories));
        put(&mut head, "cvss", text(&self.cvss));
        put(&mut head, "date", Some(text_value(&self.date.to_string())));
        put(&mut head, "id", Some(text_value(&self.id)));
        put(&mut head, "informational", self.informational.map(|it| text_value(it.name())));
        put(&mut head, "keywords", list(&self.keywords));
        put(&mut head, "license", text(&self.license));
        put(&mut head, "package", Some(text_value(&self.package)));
        put(&mut head, "references", list(&self.references));
        put(&mut head, "related", list(&self.related));
        put(&mut head, "source", text(&self.source));
        put(&mut head, "url", text(&self.url));
        put(&mut head, "withdrawn", self.withdrawn.map(|it| text_value(&it.to_string())));
        let mut doc = Map::new_in(Global);
        put(&mut doc, "advisory", Some(Value::Map(head)));
        let mut affected = Map::new_in(Global);
        put(&mut affected, "arch", list(&self.arch));
        if !self.functions.is_empty() {
            // `functions` is sorted by path.
            let mut functions = Map::new_in(Global);
            for (path, ranges) in self.functions.iter() {
                put(&mut functions, path, Some(texts(ranges)));
            }
            put(&mut affected, "functions", Some(Value::Map(functions)));
        }
        put(&mut affected, "os", list(&self.os));
        if !affected.is_empty() {
            put(&mut doc, "affected", Some(Value::Map(affected)));
        }
        if self.informational.is_none() || !self.patched.is_empty() || !self.unaffected.is_empty() {
            let mut versions = Map::new_in(Global);
            put(&mut versions, "patched", Some(texts(&self.patched)));
            put(&mut versions, "unaffected", list(&self.unaffected));
            put(&mut doc, "versions", Some(Value::Map(versions)));
        }
        // Every table under its own header, as the `toml` crate wrote them.
        let layout = blaze_toml::DocumentOptions { inline_from_depth: usize::MAX };
        let mut front = blaze_own::String::new_in(Global);
        if let Err(why) = blaze_toml::write_document(&doc, &mut front, layout) {
            return format!("Cannot render advisory {} as TOML: {why}", self.id);
        }
        let mut out = format!("{FENCE}{}", front.as_str());
        if !out.ends_with('\n') {
            out.push('\n');
        }
        out.push_str("```\n\n# ");
        out.push_str(&self.title);
        out.push('\n');
        if !self.description.is_empty() {
            out.push('\n');
            out.push_str(&self.description);
            out.push('\n');
        }
        out
    }
}

/// A database's advisories, read: by package, then id; withdrawn ones kept apart.
#[blaze::linear]
#[derive(PartialEq, Eq, Debug)]
pub struct Database {
    pub advisories: Vec<Advisory>,
    /// Ids of the advisories withdrawn, which match nothing.
    pub withdrawn: Vec<String>,
    /// The newest advisory's date: the database is at least as old as today less this.
    pub newest: Option<Date>,
}

impl DropWith<Alloc<'_>> for Database {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.advisories.drop_with_alloc_elems(alloc);
        self.withdrawn.drop_with(alloc);
    }
}

// The sparse index compares package names ignoring ASCII case. Keep '-' and '_'
// distinct, as the index does, and retain the spelling from the advisory for reports.
fn package_order(a: &str, b: &str) -> core::cmp::Ordering {
    a.bytes().map(|c| c.to_ascii_lowercase()).cmp(b.bytes().map(|c| c.to_ascii_lowercase()))
}

impl Database {
    /// The advisories of `files` (each a path within the database and its bytes). Files not
    /// under `crates/` (the `rust/` advisories of the toolchain, the README, the repository's
    /// own files) are not crates' advisories and are passed over; every `.md` under `crates/`
    /// must be one.
    pub fn parse(files: &[(&str, &[u8])]) -> Result<Database, AdvisoryRefused> using alloc: Alloc<'_> {
        if files.len() > crate::tree::MOST_FILES {
            return Err(AdvisoryRefused::Bad {
                file: "database".to_owned(),
                why: format!("exceeds the source tree limit of {} files", crate::tree::MOST_FILES),
            });
        }
        let matching = files.iter().filter(|(path, _)| path.starts_with("crates/") && path.ends_with(".md"));
        let count = matching.clone().count();
        if count > MOST_ADVISORIES {
            return Err(AdvisoryRefused::TooMany { files: count });
        }
        let mut ours = crate::scratch(alloc);
        ours.try_reserve_exact(count).map_err(AdvisoryRefused::Allocation)?;
        ours.try_extend_from_iter(matching).map_err(AdvisoryRefused::Allocation)?;
        let bytes = ours
            .iter()
            .try_fold(0usize, |acc, (_, it)| acc.checked_add(it.len()))
            .ok_or(AdvisoryRefused::DatabaseTooBig { bytes: usize::MAX })?;
        if bytes > MOST_DATABASE_BYTES {
            return Err(AdvisoryRefused::DatabaseTooBig { bytes });
        }
        // Bound path comparisons, then make even the first refusal independent of directory order.
        if let Some(len) = ours.iter().map(|(path, _)| path.len()).max().filter(|&n| n > crate::tree::MOST_PATH_BYTES) {
            return Err(AdvisoryRefused::Bad {
                file: format!("<{len} byte path>"),
                why: "has an oversized path".to_owned(),
            });
        }
        // A duplicate path is ambiguous even if both byte slices are identical.
        // Never compare or decode the file bodies to disambiguate directory entries.
        ours.sort_unstable_by(|a, b| a.0.cmp(b.0));
        if let Some((entry, _)) = ours.iter().zip(ours.iter().skip(1)).find(|(a, b)| a.0 == b.0) {
            return Err(AdvisoryRefused::Bad {
                file: entry.0.to_owned(),
                why: "appears more than once in the database".to_owned(),
            });
        }
        let rows = Vec::try_with_capacity(ours.len()).map_err(AdvisoryRefused::Allocation)?;
        let mut advisories = LinearGuard::new(rows, |v: Vec<Advisory>| {
            v.drop_with_alloc_elems(alloc);
        });
        let mut withdrawn_entries = crate::scratch(alloc);
        let mut newest = None;
        for &(path, bytes) in ours.iter().copied() {
            let mut advisory = LinearGuard::new(Advisory::parse(path, bytes)?, |it: Advisory| it.drop_with(alloc));
            newest = newest.max(Some(advisory.date));
            if advisory.withdrawn.is_some() {
                let id = core::mem::take(&mut advisory.id);
                let package = core::mem::take(&mut advisory.package);
                withdrawn_entries.try_push((id, package)).map_err(|e| AdvisoryRefused::Allocation(e.why))?;
            } else {
                advisories.push(LinearGuard::dismiss(advisory));
            }
        }
        drop(ours);
        advisories.sort_by(|a, b| package_order(&a.package, &b.package).then_with(|| a.id.cmp(&b.id)));
        let mut ids = crate::scratch(alloc);
        ids.try_reserve_exact(count).map_err(AdvisoryRefused::Allocation)?;
        ids.extend_from_iter(advisories.iter().map(|it| (it.id.as_str(), it.package.as_str())));
        ids.extend_from_iter(withdrawn_entries.iter().map(|(id, package)| (id.as_str(), package.as_str())));
        ids.sort_unstable();
        if let Some((a, b)) = ids.iter().zip(ids.iter().skip(1)).find(|(a, b)| a.0 == b.0) {
            return Err(AdvisoryRefused::Bad {
                file: format!("crates/{}/{}.md", b.1, b.0),
                why: format!("has the id `{}`, which the advisory of `{}` has too", b.0, a.1),
            });
        }
        drop(ids);
        let mut withdrawn = crate::scratch(alloc);
        withdrawn.try_reserve_exact(withdrawn_entries.len()).map_err(AdvisoryRefused::Allocation)?;
        while let Some((id, _)) = withdrawn_entries.pop() {
            withdrawn.push(id);
        }
        withdrawn.sort_unstable();
        Ok(Database {
            advisories: LinearGuard::dismiss(advisories),
            withdrawn: LinearGuard::dismiss(withdrawn),
            newest,
        })
    }

    /// The advisories of `package`.
    pub fn of(&self, package: &str) -> &[Advisory] {
        let start = self.advisories.partition_point(|it| package_order(&it.package, package).is_lt());
        let end = self.advisories.partition_point(|it| !package_order(&it.package, package).is_gt());
        self.advisories.get(start..end).unwrap_or_default()
    }
}

#[cfg(test)]
#[test]
fn advisory_index_uses_sparse_package_identity() {
    let first = b"```toml\n[advisory]\nid='RUSTSEC-2024-0001'\npackage='Foo-Bar'\ndate='2024-01-01'\n[versions]\n```\n# First";
    let second = b"```toml\n[advisory]\nid='RUSTSEC-2024-0002'\npackage='foo-bar'\ndate='2024-01-01'\n[versions]\n```\n# Second";
    let alloc = blaze_own::testing::heap().alloc();
    let db = with alloc = alloc { Database::parse(&[
        ("crates/foo-bar/RUSTSEC-2024-0002.md", second),
        ("crates/Foo-Bar/RUSTSEC-2024-0001.md", first),
    ]).unwrap() };
    let db = LinearGuard::new(db, |db: Database| db.drop_with(alloc));
    assert_eq!(db.of("FOO-BAR").len(), 2);
    assert_eq!(db.of("foo-bar")[0].package, "Foo-Bar");
    assert!(db.of("foo_bar").is_empty());
}
