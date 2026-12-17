//! Binary section and symbol accounting. Only the command driver touches files or the terminal.

mod demangle;
mod formats;

use core::cmp::{Ordering, Reverse};
use core::fmt::Write as _;

use blaze_own::cap::{String, Vec};
use blaze_own::fixed::FixedString;
use blaze_own::{Alloc, DropWith, Heap};
use blaze_report::frame::{self, Background, Caps, Choice, Colour, Form};
use blaze_report::palette::{Depth, Ground, Token};
use blaze_report::ui::{Theme, fmt_bytes};
use bstd::Cx;
use bstd::args::Args;
use bstd::cli::ParseOutcome;
use bstd::data::{Int, Map, Value};
use bstd::entry::Status;
use bstd::env::Env;
use bstd::fs::{Dir, EntryKind, Fs, Look, ReadWrite};
use bstd::mem::{Bytes, Frame, Tag};
use bstd::out::Out;
use bstd::path::Path;

use crate::CliError;
use blaze_tool_rt::checkout::file_location;
use blaze_tool_rt::guarded::{Guarded, Scratch, format_scratch, guard};

// Bound owned rows independently of file size. A small on-disk symbol can
// become two owned strings, a diff entry and a map in the rendered report.
const MAX_REPORT_ROWS: usize = 1 << 20;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Format {
    MachO,
    Elf,
    Pe32,
    Pe32Plus,
}

impl Format {
    fn label(self) -> &'static str {
        match self {
            Self::MachO => "Mach-O 64",
            Self::Elf => "ELF 64",
            Self::Pe32 => "PE32",
            Self::Pe32Plus => "PE32+",
        }
    }

    fn parse(label: &str) -> Option<Self> {
        [Self::MachO, Self::Elf, Self::Pe32, Self::Pe32Plus]
            .into_iter()
            .find(|format| format.label() == label)
    }
}

#[blaze::linear]
struct Row {
    name: String,
    section: String,
    bytes: u64,
}

impl<'a> DropWith<Alloc<'a>> for Row {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.name.drop_with(alloc);
        self.section.drop_with(alloc);
    }
}

impl Row {
    fn key(&self) -> (&str, &str) {
        (self.section.as_str(), self.name.as_str())
    }
}

#[blaze::linear]
struct SizeReport {
    total: u64,
    format: Format,
    sections: Vec<Row>,
    symbols: Vec<Row>,
}

impl<'a> DropWith<Alloc<'a>> for SizeReport {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.sections.drop_with_alloc_elems(alloc);
        self.symbols.drop_with_alloc_elems(alloc);
    }
}

impl SizeReport {
    fn new<'a>(total: u64, format: Format, alloc: Alloc<'a>) -> Guarded<'a, Self> {
        guard(Self { total, format, sections: Vec::new(), symbols: Vec::new() }, alloc)
    }

    fn sort(&mut self) {
        for rows in [&mut self.sections, &mut self.symbols] {
            bstd::sort::sort_unstable_by(rows.as_mut_slice(), |a, b| b.bytes.cmp(&a.bytes).then_with(|| a.key().cmp(&b.key())));
        }
    }
}

struct Delta<'r> {
    section: &'r str,
    name: &'r str,
    before: Option<u64>,
    after: Option<u64>,
}

impl Delta<'_> {
    fn bytes(&self) -> i128 {
        i128::from(self.after.unwrap_or(0)) - i128::from(self.before.unwrap_or(0))
    }

    fn status(&self) -> &'static str {
        match (self.before, self.after) {
            (None, Some(_)) => "added",
            (Some(_), None) => "removed",
            (None, None) => "unchanged",
            (Some(before), Some(after)) => match after.cmp(&before) {
                Ordering::Greater => "grew",
                Ordering::Less => "shrank",
                Ordering::Equal => "unchanged",
            },
        }
    }
}

struct SizeDiff<'r, 'a> {
    total: Delta<'static>,
    sections: Scratch<'a, Delta<'r>>,
    symbols: Scratch<'a, Delta<'r>>,
}

fn bytes_as_f64(bytes: u64) -> f64 {
    let [a, b, c, d, e, f, g, h] = bytes.to_le_bytes();
    let low = u32::from_le_bytes([a, b, c, d]);
    let high = u32::from_le_bytes([e, f, g, h]);
    f64::from(high) * 4_294_967_296.0 + f64::from(low)
}

impl SizeDiff<'_, '_> {
    fn percent(&self) -> Option<f64> {
        let before = self.total.before?;
        let after = self.total.after.unwrap_or(0);
        (before != 0).then(|| {
            let percent = bytes_as_f64(after.abs_diff(before)) * 100.0 / bytes_as_f64(before);
            if after < before { -percent } else { percent }
        })
    }
}

fn diff_rows<'r, 'a>(
    before: &'r [Row],
    after: &'r [Row],
    include_unchanged: bool,
) -> Option<Scratch<'a, Delta<'r>>> using alloc: Alloc<'a> {
    fn by_key<'r, 'a>(rows: &'r [Row]) -> Scratch<'a, ((&'r str, &'r str), u64)> using alloc: Alloc<'a> {
        let mut out = Scratch::with_capacity(rows.len());
        out.extend_from_iter(rows.iter().map(|row| (row.key(), row.bytes)));
        out.sort_unstable_by_key(|row| row.0);
        out
    }

    fn take_key(rows: &mut &[((&str, &str), u64)], key: (&str, &str)) -> Option<Option<u64>> {
        if rows.first().map(|row| row.0) != Some(key) {
            return Some(None);
        }
        let run = bstd::safety::key_runs(*rows, |row| row.0).next()?;
        let bytes = run.iter().try_fold(0u64, |sum, row| sum.checked_add(row.1))?;
        *rows = (*rows).get(run.len()..)?;
        Some(Some(bytes))
    }

    let before = by_key(before);
    let after = by_key(after);
    let (mut old, mut new) = (before.as_slice(), after.as_slice());
    let mut deltas = Scratch::new();
    while let Some((section, name)) = old.first().into_iter().chain(new.first()).map(|row| row.0).min() {
        let before = take_key(&mut old, (section, name))?;
        let after = take_key(&mut new, (section, name))?;
        if include_unchanged || before != after {
            deltas.push(Delta { section, name, before, after });
        }
    }
    deltas.sort_unstable_by_key(|row| (Reverse(row.bytes().unsigned_abs()), row.section, row.name));
    Some(deltas)
}

fn diff<'r, 'a>(before: &'r SizeReport, after: &'r SizeReport, alloc: Alloc<'a>) -> Option<SizeDiff<'r, 'a>> {
    with alloc = alloc {
        Some(SizeDiff {
            total: Delta { section: "", name: "Total", before: Some(before.total), after: Some(after.total) },
            sections: diff_rows(&before.sections, &after.sections, true)?,
            symbols: diff_rows(&before.symbols, &after.symbols, false)?,
        })
    }
}

fn object<'a, const N: usize>(fields: [(&str, Value<Alloc<'a>>); N], alloc: Alloc<'a>) -> Value<Alloc<'a>> {
    let mut map = Map::new_in(alloc);
    for (name, value) in fields {
        drop(map.insert(blaze_own::String::from_str_in(name, alloc), value));
    }
    Value::Map(map)
}

fn text<'a>(s: &str, alloc: Alloc<'a>) -> Value<Alloc<'a>> {
    Value::Text(blaze_own::String::from_str_in(s, alloc))
}

fn number<'a>(n: u64) -> Value<Alloc<'a>> {
    Value::Int(Int::from_u64(n))
}

fn encode_json<'a>(value: &Value<Alloc<'a>>, alloc: Alloc<'a>) -> Result<Guarded<'a, String>, CliError> {
    let text = with alloc = alloc {
        bstd::json::to_string_planted(value, bstd::json::WriteOptions::COMPACT, blaze_own::planted::NoPlant)
            .map_err(|err| CliError::context("blaze size: could not encode JSON", err))?
    };
    let mut json = guard(text, alloc);
    // Keep literal drawing characters out even when a user-controlled symbol contains them.
    // Escaping them leaves the JSON values unchanged on a baseline round trip.
    let drawing = |ch: char| matches!(ch, '\u{2500}'..='\u{257f}');
    let Some(start) = json.as_str().find(drawing) else {
        return Ok(json);
    };
    // Keep the serializer's unchanged prefix and escape only the affected suffix.
    let mut escaped = guard(String::new(), alloc);
    let tail = json.as_str().get(start..).ok_or(CliError::Text { what: "blaze size: invalid JSON character boundary" })?;
    let escape_error = |err| CliError::context("blaze size: could not escape JSON", err);
    with alloc = alloc {
        for ch in tail.chars() {
            if drawing(ch) {
                let mut code = FixedString::<6>::new();
                write!(code, "\\u{:04x}", u32::from(ch))
                    .map_err(|err| CliError::context("blaze size: could not format JSON escape", err))?;
                escaped.0.try_push_str(code.as_str()).map_err(escape_error)?;
            } else {
                escaped.0.try_push(ch).map_err(escape_error)?;
            }
        }
        json.0.truncate(start);
        json.0.try_push_str(escaped.as_str()).map_err(escape_error)?;
    }
    Ok(json)
}

fn report_rows_json<'a>(rows: &[Row], alloc: Alloc<'a>) -> Value<Alloc<'a>> {
    let mut list = blaze_own::Vec::with_capacity_in(rows.len().min(MAX_REPORT_ROWS), alloc);
    for row in rows {
        list.push(object([
            ("name", text(row.name.as_str(), alloc)),
            ("section", text(row.section.as_str(), alloc)),
            ("bytes", number(row.bytes)),
        ], alloc));
    }
    Value::List(list)
}

fn render_size_json<'a>(report: &SizeReport, alloc: Alloc<'a>) -> Result<Guarded<'a, String>, CliError> {
    encode_json(&object([
        ("total_bytes", number(report.total)),
        ("format", text(report.format.label(), alloc)),
        ("sections", report_rows_json(&report.sections, alloc)),
        ("top_symbols", report_rows_json(&report.symbols, alloc)),
    ], alloc), alloc)
}

fn parse_report_rows(value: &Value<Alloc<'_>>, symbols: bool, rows: &mut Vec<Row>) -> Option<()> using alloc: Alloc<'_> {
    let list = value.as_list()?;
    if list.len() > MAX_REPORT_ROWS {
        return None;
    }
    rows.reserve(list.len());
    for item in list {
        let row = item.as_map()?;
        if row.len() != 3 {
            return None;
        }
        let name = row.get("name")?.as_str()?;
        let section = row.get("section")?.as_str()?;
        if name.is_empty() || symbols == section.is_empty() {
            return None;
        }
        let bytes = row.get("bytes")?.as_u64()?;
        rows.push(Row { name: String::from_str(name), section: String::from_str(section), bytes });
    }
    Some(())
}

fn parse_baseline<'a>(bytes: &[u8], alloc: Alloc<'a>) -> Result<Guarded<'a, SizeReport>, CliError> {
    use bstd::json::Event;

    let invalid = |err| CliError::UsageText(blaze_tool_rt::cli_util::format_usage_text(
        &format_args!("blaze size: invalid baseline JSON: {err}"),
    ));
    let limits = bstd::json::Limits { most_depth: 3, ..bstd::json::Limits::SHIPPED };
    // Bound actual allocations before building the tree. An event count alone
    // allows eight scalar list entries per row, or millions of keys in one map.
    let mut reader = bstd::json::Reader::new_in(bytes, limits, alloc).map_err(invalid)?;
    let bad_shape = || CliError::Text { what: "blaze size: invalid baseline structure" };
    let mut depth = 0usize;
    let mut root_keys = 4usize;
    let mut row_keys = 0usize;
    let mut remaining = MAX_REPORT_ROWS;
    while let Some(item) = reader.next().map_err(invalid)? {
        match item.event {
            Event::StartMap if depth == 0 => depth = 1,
            Event::StartList if depth == 1 => depth = 2,
            Event::StartMap if depth == 2 => {
                remaining = remaining.checked_sub(1).ok_or(CliError::Text {
                    what: "blaze size: baseline exceeds the report limit",
                })?;
                row_keys = 3;
                depth = 3;
            }
            Event::EndMap | Event::EndList => depth = depth.checked_sub(1).ok_or_else(bad_shape)?,
            Event::Key(key) => {
                // Each ASCII byte of a known key can occupy six JSON bytes.
                if key.raw().len() > 6 * "top_symbols".len() {
                    return Err(bad_shape());
                }
                let left = if depth == 1 { &mut root_keys } else { &mut row_keys };
                *left = left.checked_sub(1).ok_or_else(bad_shape)?;
            }
            Event::Text(_) | Event::Int(_) if depth == 1 || depth == 3 => {}
            Event::StartMap | Event::StartList | Event::Text(_) | Event::Int(_)
            | Event::Null | Event::Float(_) | Event::Bool(_) => return Err(bad_shape()),
        }
    }
    let value = bstd::json::read_in(bytes, limits, alloc).map_err(invalid)?;
    baseline_report(&value, alloc).ok_or(CliError::Text { what: "blaze size: invalid baseline report" })
}

fn baseline_report<'a>(value: &Value<Alloc<'_>>, alloc: Alloc<'a>) -> Option<Guarded<'a, SizeReport>> {
    let root = value.as_map()?;
    if root.len() != 4 {
        return None;
    }
    let total = root.get("total_bytes")?.as_u64()?;
    if total == 0 {
        return None;
    }
    let format = Format::parse(root.get("format")?.as_str()?)?;
    let mut report = SizeReport::new(total, format, alloc);
    with alloc = alloc {
        parse_report_rows(root.get("sections")?, false, &mut report.0.sections)?;
        parse_report_rows(root.get("top_symbols")?, true, &mut report.0.symbols)?;
        let mut names = Scratch::with_capacity(report.0.sections.len());
        names.extend_from_iter(report.0.sections.iter().map(|row| row.name.as_str()));
        names.sort_unstable_by(|a, b| a.cmp(b));
        for symbol in report.0.symbols.iter() {
            if names.as_slice().binary_search(&symbol.section.as_str()).is_err() {
                return None;
            }
        }
    }
    Some(report)
}

fn delta_json<'a>(row: &Delta<'_>, alloc: Alloc<'a>) -> Value<Alloc<'a>> {
    let bytes = row.bytes();
    let signed = if let Ok(nonnegative) = u64::try_from(bytes) {
        number(nonnegative)
    } else if let Ok(negative) = i64::try_from(bytes) {
        Value::Int(Int::from_i64(negative))
    } else {
        // The data model's integers cover u64 and i64. Keep wider negative deltas exact.
        Value::Text(blaze_own::text::format(alloc, format_args!("{bytes}")))
    };
    object([
        ("name", text(row.name, alloc)),
        ("section", text(row.section, alloc)),
        ("before_bytes", row.before.map_or(Value::Null, number)),
        ("after_bytes", row.after.map_or(Value::Null, number)),
        ("delta_bytes", signed),
        ("status", text(row.status(), alloc)),
    ], alloc)
}

fn diff_rows_json<'a>(rows: &[Delta<'_>], alloc: Alloc<'a>) -> Value<Alloc<'a>> {
    let mut list = blaze_own::Vec::with_capacity_in(rows.len().min(2 * MAX_REPORT_ROWS), alloc);
    for row in rows {
        list.push(delta_json(row, alloc));
    }
    Value::List(list)
}

fn render_diff_json<'a>(diff: &SizeDiff<'_, '_>, alloc: Alloc<'a>) -> Result<Guarded<'a, String>, CliError> {
    encode_json(&object([
        ("total", delta_json(&diff.total, alloc)),
        ("delta_percent", diff.percent().map_or(Value::Null, Value::Float)),
        ("sections", diff_rows_json(&diff.sections, alloc)),
        ("symbols", diff_rows_json(&diff.symbols, alloc)),
    ], alloc), alloc)
}

const HUMAN_SYMBOL_LIMIT: usize = 25;

fn write_name(out: &mut impl core::fmt::Write, section: &str, name: &str) -> core::fmt::Result {
    if !section.is_empty() {
        write!(out, "{}  ", section.escape_debug())?;
    }
    writeln!(out, "{}", name.escape_debug())
}

fn render_size_human<'a>(report: &SizeReport, caps: Caps, alloc: Alloc<'a>) -> Result<Guarded<'a, String>, core::fmt::Error> {
    let mut out = guard(String::new(), alloc);
    let heading = format_scratch(alloc, format_args!("{}  {}", report.format.label(), fmt_bytes(report.total)));
    if caps.form == Form::Frames {
        with alloc = alloc { frame::message(&mut out.0, blaze_report::Severity::Note, heading.as_str(), &[], caps); }
    } else {
        writeln!(out, "{}", heading.as_str())?;
    }
    for (title, rows, limit) in [
        ("Sections", report.sections.as_slice(), usize::MAX),
        ("Top symbols", report.symbols.as_slice(), HUMAN_SYMBOL_LIMIT),
    ] {
        writeln!(out, "\n{title}\n{:>12} {:>8}  Name", "Size", "% of file")?;
        for row in rows.iter().take(limit) {
            let percent = bytes_as_f64(row.bytes) * 100.0 / bytes_as_f64(report.total);
            write!(out, "{:>12} {:>7.2}%  ", fmt_bytes(row.bytes), percent)?;
            write_name(&mut out, row.section.as_str(), row.name.as_str())?;
        }
        if rows.len() > limit {
            writeln!(out, "  {} more symbols", rows.len() - limit)?;
        }
    }
    Ok(out)
}

fn delta_column(row: &Delta<'_>, theme: &Theme, out: &mut Guarded<'_, String>) {
    let delta = row.bytes();
    let token = match delta.cmp(&0) {
        Ordering::Less => Token::Success,
        Ordering::Equal => Token::Dim,
        Ordering::Greater => Token::Failure,
    };
    let alloc = out.1;
    let field = format_scratch(alloc, format_args!("{delta:>+22}"));
    with alloc = alloc { out.0.push_str(&theme.paint(token, field.as_str())); }
}

fn render_diff_human<'a>(diff: &SizeDiff<'_, '_>, caps: Caps, alloc: Alloc<'a>) -> Result<Guarded<'a, String>, core::fmt::Error> {
    let theme = Theme {
        depth: match caps.colour {
            Colour::None => Depth::None,
            Colour::Ansi16 => Depth::Ansi16,
            Colour::Ansi256 => Depth::Ansi256,
            Colour::True => Depth::True,
        },
        ground: if caps.background == Background::Light { Ground::Light } else { Ground::Dark },
        width: usize::from(caps.width),
    };
    let mut out = format_scratch(alloc, format_args!("Total delta (B) "));
    delta_column(&diff.total, &theme, &mut out);
    if let Some(percent) = diff.percent() {
        write!(out, "  ({percent:+.2}%)")?;
    }
    with alloc = alloc { out.0.push('\n'); }
    for (title, rows) in [("Sections", diff.sections.as_slice()), ("Changed symbols", diff.symbols.as_slice())] {
        writeln!(out, "\n{title}\n{:>22}  {:<9}  Name", "Delta (B)", "Status")?;
        for row in rows {
            delta_column(row, &theme, &mut out);
            write!(out, "  {:<9}  ", row.status())?;
            write_name(&mut out, row.section, row.name)?;
        }
    }
    Ok(out)
}

// A sparse file's metadata alone must not authorize an address-space-sized frame.
const MAX_BINARY_BYTES: usize = 1 << 30;

fn read_input<T>(
    cx: &Cx,
    dir: &Dir<ReadWrite>,
    path: &Path,
    limit: usize,
    decode: impl FnOnce(&[u8]) -> Result<T, CliError>,
) -> Result<(T, Look), CliError> {
    let before = dir.look(cx, path)?;
    if before.look.kind != EntryKind::File {
        return Err(CliError::Usage("blaze size: expected a regular input file"));
    }
    let oversized = || CliError::Text { what: "blaze size: input exceeds this machine's address space" };
    let size = usize::try_from(before.look.len)
        .map_err(|err| CliError::context("blaze size: input length exceeds address space", err))?;
    if size > limit {
        let what = if limit == MAX_BINARY_BYTES {
            "blaze size: binary exceeds the 1 GiB input limit"
        } else {
            "blaze size: baseline exceeds the JSON input limit"
        };
        return Err(CliError::Text { what });
    }
    let reserve = size.checked_add(64 << 10).filter(|&n| isize::try_from(n).is_ok()).ok_or_else(oversized)?;
    // This command reads arbitrary binaries, which can exceed the normal request frame.
    // The input bytes die as soon as the parser has copied the names it needs.
    let input = Frame::with_reserve(reserve, Tag::Other)
        .map_err(|err| CliError::context("blaze size: could not reserve input memory", err))?;
    let mut bytes = Bytes::new_in(&input, "blaze size input");
    if dir.read_range_confined(cx, path, 0, size + 1, &mut bytes)? != size
        || bytes.len() != size || dir.look(cx, path)? != before
    {
        return Err(CliError::Text { what: "blaze size: input changed while reading" });
    }
    Ok((decode(bytes.as_slice())?, before.look))
}

pub(crate) fn run(cx: &Cx, args: &Args, fs: &Fs, env: Option<&Env>, out: &Out, heap: &Heap) -> Result<Status, CliError> {
    let alloc = heap.alloc();
    let parsed = match crate::entry::parse(args, alloc)? {
        ParseOutcome::Matched(parsed) => parsed,
        ParseOutcome::Help { .. } => return crate::entry::print_help(cx, Some("size"), out),
        ParseOutcome::Version { name, version } => {
            out.line(cx, format_args!("{name} {version}"))?;
            return Ok(Status::OK);
        }
    };
    let &[bin] = parsed.positionals() else {
        return Err(CliError::Usage("blaze size requires exactly one binary path"));
    };
    let (bin_dir, bin_path) = file_location(cx, fs, bin, alloc)?;
    let (mut report, input) = read_input(cx, &bin_dir, &bin_path, MAX_BINARY_BYTES, |bytes| match formats::analyze(bytes, alloc) {
        Some(report) => Ok(report),
        None => Err(CliError::Text { what: "blaze size: malformed or unsupported binary (expected Mach-O 64, ELF 64, or PE)" }),
    })?;
    report.0.sort();

    let baseline = if let Some(path) = parsed.opt("diff") {
        let (dir, path) = file_location(cx, fs, path, alloc)?;
        let (report, _) = read_input(cx, &dir, &path, bstd::json::Limits::SHIPPED.most_bytes, |bytes| {
            parse_baseline(bytes, alloc)
        })?;
        Some(report)
    } else {
        None
    };

    let rendered = {
        let change = if let Some(baseline) = &baseline {
            Some(diff(&baseline.0, &report.0, alloc).ok_or_else(|| CliError::Text {
                what: "blaze size: aggregate size overflows the byte count",
            })?)
        } else {
            None
        };
        if parsed.flag("json") {
            match &change {
                Some(change) => render_diff_json(change, alloc)?,
                None => render_size_json(&report.0, alloc)?,
            }
        } else {
            let caps = crate::entry::report_caps(env, out, Choice::Auto)?;
            match &change {
                Some(change) => render_diff_human(change, caps, alloc),
                None => render_size_human(&report.0, caps, alloc),
            }.map_err(|err| CliError::context("blaze size: could not format report", err))?
        }
    };
    if let Some(path) = parsed.opt("save-baseline") {
        let (dir, path) = file_location(cx, fs, path, alloc)?;
        let baseline_json;
        let json = if baseline.is_none() && parsed.flag("json") {
            rendered.as_str()
        } else {
            baseline_json = render_size_json(&report.0, alloc)?;
            baseline_json.as_str()
        };
        if json.len() > bstd::json::Limits::SHIPPED.most_bytes {
            return Err(CliError::Text { what: "blaze size: report exceeds the baseline JSON input limit" });
        }
        if bin_dir.look(cx, &bin_path)?.look != input {
            return Err(CliError::Text { what: "blaze size: input changed before saving baseline" });
        }
        let output = dir.look(cx, &path)?.look;
        match output.kind {
            EntryKind::Gone => {}
            EntryKind::File => {
                if (input.dev, input.ino) == (output.dev, output.ino) {
                    return Err(CliError::Usage("blaze size: baseline output would overwrite the input binary"));
                }
            }
            EntryKind::Link | EntryKind::Dir | EntryKind::Other | EntryKind::Unknown => {
                return Err(CliError::Usage("blaze size: expected a regular baseline output file"));
            }
        }
        blaze_tool_rt::env_files::replace_synced(cx, &dir, &path, json.as_bytes())?;
    }
    out.write_all(cx, rendered.as_bytes())?;
    if !rendered.as_str().ends_with('\n') {
        out.write_all(cx, b"\n")?;
    }
    Ok(Status::OK)
}

#[cfg(test)]
mod tests {
    use super::{
        Alloc, Args, CliError, Delta, Format, Frame, Guarded, Path, Row, SizeDiff, SizeReport,
        Status, String, Tag, Value, delta_json, diff, file_location, guard, parse_baseline,
        render_diff_json, render_size_json, run,
    };
    use blaze_own::Erased;
    use bstd::args::ArgList;
    use bstd::fs::{Content, Durable};
    use bstd::io::{Io, Limits, SimWorld};

    fn fixture<'a>(total: u64, symbols: &[(&str, u64)], alloc: Alloc<'a>) -> Guarded<'a, SizeReport> {
        let mut report = SizeReport::new(total, Format::Elf, alloc);
        with alloc = alloc {
            report.0.sections.push(Row {
                name: String::from_str(".text"),
                section: String::new(),
                bytes: total / 2,
            });
            for &(name, bytes) in symbols {
                report.0.symbols.push(Row { name: String::from_str(name), section: String::from_str(".text"), bytes });
            }
        }
        report.0.sort();
        report
    }

    fn delta_oracle(diff: &SizeDiff<'_, '_>) -> bool {
        let expected = [
            ("gone", -19, "removed"),
            ("growing", 16, "grew"),
            ("fresh", 11, "added"),
            ("shrinking", -7, "shrank"),
        ];
        diff.total.bytes() == 100
            && diff.percent() == Some(50.0)
            && matches!(diff.sections.as_slice(), [row] if row.name == ".text" && row.bytes() == 50)
            && diff.symbols.len() == expected.len()
            && diff.symbols.iter().zip(expected).all(|(row, expected)| (row.name, row.bytes(), row.status()) == expected)
    }

    fn diff_fixtures<'a>(alloc: Alloc<'a>) -> (Guarded<'a, SizeReport>, Guarded<'a, SizeReport>) {
        (
            fixture(200, &[("gone", 19), ("growing", 4), ("shrinking", 10), ("same", 1)], alloc),
            fixture(300, &[("growing", 20), ("shrinking", 3), ("fresh", 11), ("same", 1)], alloc),
        )
    }

    #[test]
    fn saved_baseline_round_trips_into_a_complete_diff() {
        let Ok(frame) = Frame::with_reserve(1 << 20, Tag::Other) else { panic!("frame") };
        let erased = Erased::new(&frame);
        let alloc = erased.handle();
        let (before, after) = diff_fixtures(alloc);
        let Ok(baseline) = render_size_json(&before.0, alloc) else { panic!("saved JSON") };
        let Ok(reopened) = parse_baseline(baseline.as_bytes(), alloc) else { panic!("baseline") };
        let Ok(round_trip) = render_size_json(&reopened.0, alloc) else { panic!("JSON") };
        assert_eq!(round_trip.as_str(), baseline.as_str());
        let Some(change) = diff(&reopened.0, &after.0, alloc) else { panic!("diff") };
        assert!(delta_oracle(&change));
        let Some((_, truncated)) = baseline.as_bytes().split_last() else { panic!("JSON bytes") };
        assert!(parse_baseline(truncated, alloc).is_err());
        assert!(parse_baseline(br#"{"total_bytes":1,"total_bytes":1,"format":"ELF 64","sections":[],"top_symbols":[]}"#, alloc).is_err());
        assert!(parse_baseline(br#"{"total_bytes":1,"format":"ELF 64","sections":[],"top_symbols":[],"extra":false}"#, alloc).is_err());
        let orphan = br#"{"total_bytes":1,"format":"ELF 64","sections":[],"top_symbols":[{"name":"x","section":".text","bytes":1}]}"#;
        assert!(parse_baseline(orphan, alloc).is_err());
    }

    #[test]
    fn baseline_rejects_scalars_in_row_lists_and_wide_maps_before_tree_allocation() {
        let Ok(frame) = Frame::with_reserve(1 << 20, Tag::Other) else { panic!("frame") };
        let erased = Erased::new(&frame);
        for input in [r#"{"sections":[1]}"#, r#"{"sections":[{"a":1,"b":2,"c":3,"d":4}]}"#] {
            assert!(matches!(
                parse_baseline(input.as_bytes(), erased.handle()),
                Err(CliError::Text { what: "blaze size: invalid baseline structure" })
            ));
        }
    }

    #[test]
    fn duplicate_symbols_aggregate_before_diff_and_fail_on_overflow() {
        let Ok(frame) = Frame::with_reserve(1 << 20, Tag::Other) else { panic!("frame") };
        let erased = Erased::new(&frame);
        let alloc = erased.handle();
        let before = fixture(100, &[("x", 4), ("x", 7)], alloc);
        let after = fixture(100, &[("x", 11)], alloc);
        assert!(diff(&before.0, &after.0, alloc).is_some_and(|change| change.symbols.is_empty()));
        let overflow = fixture(100, &[("x", u64::MAX), ("x", 1)], alloc);
        assert!(diff(&overflow.0, &after.0, alloc).is_none());
    }

    #[test]
    fn file_locations_bound_prefix_walks_and_reject_device_names_on_windows() {
        let io = Io::simulated(SimWorld::new(2, Limits::USUAL));
        let Ok(cx) = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME) else { panic!("context") };
        let Ok(fs) = io.need_fs() else { panic!("files") };
        let alloc = blaze_own::testing::heap().alloc();
        let locate = |path: &str| file_location(&cx, &fs, path, alloc);
        let long = [b'a'; bstd::vfs::MAX_PATH_LEN + 1];
        let Ok(long_path) = core::str::from_utf8(&long) else { panic!("ASCII") };
        assert!(matches!(locate(long_path), Err(CliError::Usage(_))));
        let mut deep = guard(String::new(), alloc);
        with alloc = alloc {
            for _ in 0..128 {
                deep.0.push_str("a/");
            }
            deep.0.push('b');
        }
        assert!(matches!(locate(deep.as_str()), Err(CliError::Usage(_))));
        let Some(shorter) = deep.as_str().strip_prefix("a/") else { panic!("first directory") };
        assert!(locate(shorter).is_ok());
        let drive_leaf = if cfg!(windows) { "C:/dir/D:other" } else { "/dir/D:other" };
        assert!(matches!(locate(drive_leaf), Err(CliError::Path(_))));
        if cfg!(windows) {
            for path in ["//server/share/file", "/folder/file", "dir/NUL.exe", "C:/dir/.. /file", "file:stream"] {
                assert!(locate(path).is_err(), "{path}");
            }
        }
    }

    #[test]
    fn command_saves_a_baseline_and_reads_it_back_for_json_diff() {
        let io = Io::simulated(SimWorld::new(1, Limits::USUAL));
        let Ok(cx) = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME) else { panic!("context") };
        let Ok(fs) = io.need_fs() else { panic!("files") };
        let Ok(out) = io.need_out() else { panic!("stdout") };
        let heap = blaze_own::testing::heap();
        let alloc = heap.shared();
        let args = |words: &[&str]| Args::from_list(ArgList::from_slices_in(words, alloc));

        let mut elf = [0; 128];
        elf[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
        elf[20] = 1;
        elf[52] = 64;
        let Ok(bin) = Path::new("program") else { panic!("path") };
        let dir = fs.root();
        let extra = args(&["blaze", "size", "program", "--", "extra"]);
        let result = run(&cx, &extra, &fs, None, &out, heap);
        assert!(matches!(&result, Err(CliError::Usage(_))), "unexpected extra-argument result {result:?}");
        assert!(dir.publish(&cx, &bin, Content::bytes(&elf[..64]), Durable::No).is_ok(), "initial binary");
        let Some(link) = dir.name().child("link.json") else { panic!("link name") };
        assert!(io.with_sim(|sim| sim.symlink(&link, "missing")).is_some(), "simulation");
        for path in ["link.json", "program"] {
            let rejected = args(&["blaze", "size", "program", "--save-baseline", path, "--json"]);
            assert!(matches!(run(&cx, &rejected, &fs, None, &out, heap), Err(CliError::Usage(_))));
        }
        let save = args(&["blaze", "size", "program", "--save-baseline", "baseline.json", "--json"]);
        assert!(matches!(run(&cx, &save, &fs, None, &out, heap), Ok(Status::OK)), "save baseline");
        assert!(io.script(|host| host.out.clear()).is_some(), "stdout");

        assert!(dir.publish(&cx, &bin, Content::bytes(&elf), Durable::No).is_ok(), "updated binary");
        let compare = args(&["blaze", "size", "program", "--diff", "baseline.json", "--json"]);
        assert!(matches!(run(&cx, &compare, &fs, None, &out, heap), Ok(Status::OK)), "diff baseline");
        let Some(output) = io.script(|host| host.out.clone()) else { panic!("stdout") };
        let erased = Erased::new(cx.frame());
        let Ok(value) = bstd::json::read_in(&output, bstd::json::Limits::SHIPPED, erased.handle()) else {
            panic!("diff JSON");
        };
        let Some(root) = value.as_map() else { panic!("diff object") };
        let Some(total) = root.get("total").and_then(Value::as_map) else { panic!("total object") };
        assert_eq!(total.get("delta_bytes").and_then(Value::as_i64), Some(64));
        assert_eq!(root.get("delta_percent").and_then(Value::as_f64), Some(100.0));
    }

    #[test]
    fn json_preserves_names_without_terminal_chrome() {
        let Ok(frame) = Frame::with_reserve(1 << 20, Tag::Other) else { panic!("frame") };
        let erased = Erased::new(&frame);
        let alloc = erased.handle();
        let report = fixture(100, &[("name\u{1b}╭│", 2)], alloc);
        let Ok(size) = render_size_json(&report.0, alloc) else { panic!("size JSON") };
        let Ok(parsed) = parse_baseline(size.as_bytes(), alloc) else { panic!("baseline") };
        assert!(matches!(parsed.0.symbols.as_slice(), [row] if row.name.as_str() == "name\u{1b}╭│"));
        let before = fixture(100, &[], alloc);
        let Some(change) = diff(&before.0, &report.0, alloc) else { panic!("diff") };
        let Ok(diff) = render_diff_json(&change, alloc) else { panic!("diff JSON") };
        for out in [size.as_str(), diff.as_str()] {
            assert!(!out.contains('\x1b') && !out.contains('╭') && !out.contains('│'));
            assert!(bstd::json::read_in(out.as_bytes(), bstd::json::Limits::SHIPPED, alloc).is_ok());
        }
        let removed = Delta { section: ".text", name: "large", before: Some(u64::MAX), after: None };
        let json = delta_json(&removed, alloc);
        let Some(row) = json.as_map() else { panic!("delta object") };
        assert_eq!(row.get("delta_bytes").and_then(Value::as_str), Some("-18446744073709551615"));
    }

    #[test]
    fn the_oracle_catches_inverted_size_diff_sign() {
        let Ok(frame) = Frame::with_reserve(1 << 20, Tag::Other) else { panic!("frame") };
        let erased = Erased::new(&frame);
        let alloc = erased.handle();
        let (before, after) = diff_fixtures(alloc);
        let Some(mut changed) = diff(&before.0, &after.0, alloc) else { panic!("diff") };
        assert!(delta_oracle(&changed));
        for row in changed.symbols.iter_mut() {
            core::mem::swap(&mut row.before, &mut row.after);
        }
        assert!(!delta_oracle(&changed));
    }
}
