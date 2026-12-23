//! Pure `#![no_std]`, zero-unsafe, sans-IO structural schema & data-profile inference
//! for [`Value`] (`schema` / `describe` builtins).
//!
//! Produces a pipeable [`Value::Record`] tagged with `__blaze_schema = true` containing:
//! - `kind`: root value type (`record`, `table`, `list`, `output`, `int`, …)
//! - `summary`: compact root summary (`record · 2 fields`, `table · 182 rows × 5 cols`, …)
//! - `rows`: primary row/item count (`int`)
//! - `fields`: a [`Value::Table`] with one row per profiled field/column (`path`, `name`,
//!   `depth`, `type`, `pattern`, `present`, `total`, `unique`, `sample`, `hist`).
//!
//! `blaze-shell` detects `__blaze_schema = true` and renders it as an interactive native
//! GPU schema & data-profile card with type/pattern chips, presence fill bars, 8-bin
//! numeric histograms, and clickable `.path` queries.

use core::fmt::Write as _;

use blaze_own::cap::{BTreeMap, BTreeSet, String, Vec};
use blaze_own::{Alloc, DropWith, Rc, Share};

use crate::{Scoped, Writer};

use crate::persist::PVec;
use crate::value::{Record, Table, Value};

/// Marker key present on records returned by [`infer_schema_value`].
pub const SCHEMA_MARKER_KEY: &str = "__blaze_schema";

/// Hidden O(1) CoW reference to the inspected subject value so running `open Cargo.lock | schema`
/// (or `schema $lock`) binds `$_` to the underlying data rather than the schema meta-card.
pub const SCHEMA_SUBJECT_KEY: &str = "__blaze_schema_subject";

/// Exclusive depth bound for a schema card, including the root at depth zero.
pub const MAX_DEPTH: usize = 4;
/// Maximum number of field rows in a schema card.
pub const MAX_FIELDS: usize = 128;
const MAX_SAMPLE_ROWS: usize = 4096;
const MAX_DISTINCT_TRACK: usize = 256;
// Paths are executable queries. Omit oversized keys instead of truncating
// them into a different, possibly valid key.
const MAX_KEY_BYTES: usize = 1024;
const MAX_PATTERN_BYTES: usize = 4096;
const MAX_RECORD_KEYS: usize = 48;

fn profile_count(n: usize) -> i64 {
    i64::try_from(n).unwrap_or(i64::MAX)
}

#[blaze::linear]
struct FieldRow {
    path: String,
    name: String,
    depth: i64,
    ty: String,
    pattern: String,
    present: i64,
    total: i64,
    unique: i64,
    sample: String,
    hist: String,
}

impl<'a> DropWith<Alloc<'a>> for FieldRow {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { path, name, ty, pattern, sample, hist, .. } = self;
        path.drop_with(alloc);
        name.drop_with(alloc);
        ty.drop_with(alloc);
        pattern.drop_with(alloc);
        sample.drop_with(alloc);
        hist.drop_with(alloc);
    }
}

/// Infer a recursive structural schema and statistical data profile for `value`.
pub fn infer_schema_value<'a>(value: &Value<'a>, alloc: Alloc<'a>) -> Value<'a> {
    with alloc = alloc { infer_schema(value) }
}

fn infer_schema<'a>(value: &Value<'a>) -> Value<'a> using alloc: Alloc<'a> {
    let mut rows: Vec<FieldRow> = Vec::new();
    let kind_str = value.type_name();
    let mut summary = String::new();
    let root_count: i64;

    match value {
        Value::Record(rec) => {
            root_count = profile_count(rec.len());
            let _ = write!(
                Writer(&mut summary, alloc),
                "record · {} {}",
                rec.len(),
                if rec.len() == 1 { "field" } else { "fields" }
            );
            profile_record_fields(rec, "", 0, &mut rows);
        }
        Value::Table(tbl) => {
            root_count = profile_count(tbl.nrows());
            let _ = write!(
                Writer(&mut summary, alloc),
                "table · {} {} × {} {}",
                tbl.nrows(),
                if tbl.nrows() == 1 { "row" } else { "rows" },
                tbl.ncols(),
                if tbl.ncols() == 1 { "col" } else { "cols" }
            );
            profile_table_columns(tbl, "", 0, &mut rows);
        }
        Value::List(items) => {
            root_count = profile_count(items.len());
            let _ = write!(
                Writer(&mut summary, alloc),
                "list · {} {}",
                items.len(),
                if items.len() == 1 { "item" } else { "items" }
            );
            profile_list_root(items, "", 0, &mut rows);
        }
        Value::Output(out) => {
            root_count = 5;
            let _ = write!(
                Writer(&mut summary, alloc),
                "output · exit {} · {} B stdout",
                out.exit_code,
                out.stdout_len()
            );
            profile_output_fields(out, "", 0, &mut rows);
        }
        Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
        | Value::String(_) | Value::Path { .. } | Value::Size(_) | Value::Duration(_)
        | Value::Date(_) | Value::Range(_) | Value::Binary(_) | Value::Closure(_)
        | Value::CellPath(_) | Value::Error(_) => {
            let scalar = value;
            root_count = 1;
            let mut val_preview = String::new();
            format_compact_value(scalar, 64, &mut val_preview);
            let _ = write!(Writer(&mut summary, alloc), "{} · {}", kind_str, val_preview.as_str());
            let mut pat = String::new();
            if let Value::String(s) = scalar {
                if let Some(fmt) = detect_string_format(s.as_ref()) {
                    pat.push_str(fmt);
                }
            }
            rows.push(FieldRow {
                path: String::from_str("."),
                name: String::from_str("."),
                depth: 0,
                ty: String::from_str(kind_str),
                pattern: pat,
                present: i64::from(!matches!(scalar, Value::Nothing)),
                total: 1,
                unique: i64::from(!matches!(scalar, Value::Nothing)),
                sample: val_preview,
                hist: String::new(),
            });
        }
    }

    let mut cols = PVec::new(alloc);
    for name in [
        "path", "name", "depth", "type", "pattern", "present", "total", "unique", "sample", "hist",
    ] {
        cols.push(Rc::from_str_in(name, alloc));
    }
    let mut table = Table::new(cols, alloc);
    // A nested output can append several fields in the last available slot.
    for r in rows.iter().take(MAX_FIELDS) {
        let vals = [
            Value::string(r.path.as_str(), alloc),
            Value::string(r.name.as_str(), alloc),
            Value::Int(r.depth),
            Value::string(r.ty.as_str(), alloc),
            Value::string(r.pattern.as_str(), alloc),
            Value::Int(r.present),
            Value::Int(r.total),
            Value::Int(r.unique),
            Value::string(r.sample.as_str(), alloc),
            Value::string(r.hist.as_str(), alloc),
        ];
        table.push_row_values(&vals);
    }

    rows.drop_with_alloc_elems(alloc);

    let mut out = Record::new(alloc);
    out.insert(Rc::from_str_in(SCHEMA_MARKER_KEY, alloc), Value::Bool(true));
    out.insert(Rc::from_str_in(SCHEMA_SUBJECT_KEY, alloc), value.share());
    out.insert(Rc::from_str_in("kind", alloc), Value::string(kind_str, alloc));
    out.insert(Rc::from_str_in("summary", alloc), Value::string(summary.as_str(), alloc));
    summary.free();
    out.insert(Rc::from_str_in("rows", alloc), Value::Int(root_count));
    out.insert(Rc::from_str_in("fields", alloc), Value::Table(table));
    Value::Record(out)
}

fn push_child_path(parent: &str, key: &str) -> String using alloc: Alloc<'_> {
    let mut p = String::new();
    p.push_str(parent);
    p.push('.');
    p.push_str(key);
    p
}

fn profile_record_fields<'a>(
    rec: &Record<'a>,
    parent_path: &str,
    depth: usize,
    rows: &mut Vec<FieldRow>,
) using alloc: Alloc<'a> {
    if depth >= MAX_DEPTH {
        return;
    }
    for (k, v) in rec.iter().take(MAX_FIELDS).filter(|(k, _)| k.len() <= MAX_KEY_BYTES) {
        if rows.len() >= MAX_FIELDS {
            break;
        }
        let path = push_child_path(parent_path, k);
        match v {
            Value::Record(sub) => {
                let mut ty = String::new();
                let _ = write!(Writer(&mut ty, alloc), "record{{{}}}", sub.len());
                let mut sample = String::new();
                for (i, (sk, _)) in sub.iter().take(4).enumerate() {
                    if i > 0 {
                        sample.push_str(", ");
                    }
                    sample.push_str(truncate_prefix_display(sk, 52));
                }
                if sub.len() > 4 {
                    let _ = write!(Writer(&mut sample, alloc), ", +{}", sub.len() - 4);
                }
                rows.push(FieldRow {
                    path: String::from_str(path.as_str()),
                    name: String::from_str(k),
                    depth: profile_count(depth),
                    ty,
                    pattern: String::new(),
                    present: 1,
                    total: 1,
                    unique: 1,
                    sample,
                    hist: String::new(),
                });
                profile_record_fields(sub, path.as_str(), depth + 1, rows);
                path.free();
            }
            Value::Table(tbl) => {
                let mut ty = String::new();
                let _ = write!(Writer(&mut ty, alloc), "table[{}]", tbl.nrows());
                let mut sample = String::new();
                let _ = write!(Writer(&mut sample, alloc), "{} rows × {} cols", tbl.nrows(), tbl.ncols());
                rows.push(FieldRow {
                    path: String::from_str(path.as_str()),
                    name: String::from_str(k),
                    depth: profile_count(depth),
                    ty,
                    pattern: String::new(),
                    present: 1,
                    total: 1,
                    unique: profile_count(tbl.nrows()),
                    sample,
                    hist: String::new(),
                });
                profile_table_columns(tbl, path.as_str(), depth + 1, rows);
                path.free();
            }
            Value::List(items) => {
                let is_record_list = !items.is_empty()
                    && items
                        .iter()
                        .take(32)
                        .all(|it| matches!(it, Value::Record(_) | Value::Nothing))
                    && items.iter().take(32).any(|it| matches!(it, Value::Record(_)));
                if is_record_list {
                    let mut ty = String::new();
                    let _ = write!(Writer(&mut ty, alloc), "list<record>[{}]", items.len());
                    let mut sample = String::new();
                    let _ = write!(Writer(&mut sample, alloc), "{} records", items.len());
                    rows.push(FieldRow {
                        path: String::from_str(path.as_str()),
                        name: String::from_str(k),
                        depth: profile_count(depth),
                        ty,
                        pattern: String::new(),
                        present: 1,
                        total: 1,
                        unique: profile_count(items.len()),
                        sample,
                        hist: String::new(),
                    });
                    profile_list_of_records(items, path.as_str(), depth + 1, rows);
                    path.free();
                } else {
                    let mut ty = String::new();
                    let elem_ty = infer_list_elem_type(items);
                    let _ = write!(Writer(&mut ty, alloc), "list<{elem_ty}>[{}]", items.len());
                    let mut sample = String::new();
                    format_compact_value(v, 52, &mut sample);
                    rows.push(FieldRow {
                        path,
                        name: String::from_str(k),
                        depth: profile_count(depth),
                        ty,
                        pattern: String::new(),
                        present: 1,
                        total: 1,
                        unique: 1,
                        sample,
                        hist: String::new(),
                    });
                }
            }
            Value::Output(out) => {
                let mut sample = String::new();
                let _ = write!(Writer(&mut sample, alloc), "exit {} · {} B stdout", out.exit_code, out.stdout_len());
                rows.push(FieldRow {
                    path: String::from_str(path.as_str()),
                    name: String::from_str(k),
                    depth: profile_count(depth),
                    ty: String::from_str("output"),
                    pattern: String::new(),
                    present: 1,
                    total: 1,
                    unique: 1,
                    sample,
                    hist: String::new(),
                });
                profile_output_fields(out, path.as_str(), depth + 1, rows);
                path.free();
            }
            Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::String(_) | Value::Path { .. } | Value::Size(_) | Value::Duration(_)
            | Value::Date(_) | Value::Range(_) | Value::Binary(_) | Value::Closure(_)
            | Value::CellPath(_) | Value::Error(_) => {
                let scalar = v;
                let mut sample = String::new();
                let mut pat = String::new();
                if matches!(scalar, Value::Nothing) {
                    sample.push_str("null");
                } else {
                    sample.push_str("= ");
                    format_compact_value(scalar, 52, &mut sample);
                    if let Value::String(s) = scalar {
                        if let Some(fmt) = detect_string_format(s.as_ref()) {
                            pat.push_str(fmt);
                        }
                    } else {
                        pat.push_str("const");
                    }
                }
                rows.push(FieldRow {
                    path,
                    name: String::from_str(k),
                    depth: profile_count(depth),
                    ty: String::from_str(scalar.type_name()),
                    pattern: pat,
                    present: i64::from(!matches!(scalar, Value::Nothing)),
                    total: 1,
                    unique: i64::from(!matches!(scalar, Value::Nothing)),
                    sample,
                    hist: String::new(),
                });
            }
        }
    }
}

fn profile_table_columns<'a>(
    tbl: &Table<'a>,
    parent_path: &str,
    depth: usize,
    rows: &mut Vec<FieldRow>,
) using alloc: Alloc<'a> {
    if depth >= MAX_DEPTH {
        return;
    }
    let total = tbl.nrows();
    let scan_n = total.min(MAX_SAMPLE_ROWS);
    for (name, col) in tbl.columns.iter().zip(tbl.cols.iter())
        .take(MAX_FIELDS)
        .filter(|(name, _)| name.len() <= MAX_KEY_BYTES)
    {
        if rows.len() >= MAX_FIELDS {
            break;
        }
        let col_name = name.as_ref();
        let path = push_child_path(parent_path, col_name);
        let mut samples: Vec<Value<'a>> = Vec::with_capacity(scan_n.min(256));
        for ri in 0..scan_n {
            if let Some(v) = col.get(ri) {
                samples.push(v.share());
            }
        }
        let row = profile_value_series(
            path.as_str(),
            col_name,
            depth,
            samples.as_slice(),
            total,
        );
        rows.push(row);

        // If the column contains nested records, also profile one level deeper!
        if depth + 1 < MAX_DEPTH && rows.len() < MAX_FIELDS {
            let mut rec_list = PVec::new(alloc);
            let mut any_rec = false;
            for v in samples.iter().take(256) {
                if matches!(v, Value::Record(_)) {
                    any_rec = true;
                    rec_list.push(v.share());
                }
            }
            if any_rec {
                profile_list_of_records(&rec_list, path.as_str(), depth + 1, rows);
            }
        }
        samples.free();
        path.free();
    }
}

fn profile_list_root<'a>(
    items: &PVec<'a, Value<'a>>,
    parent_path: &str,
    depth: usize,
    rows: &mut Vec<FieldRow>,
) using alloc: Alloc<'a> {
    let is_record_list = !items.is_empty()
        && items
            .iter()
            .take(64)
            .all(|it| matches!(it, Value::Record(_) | Value::Nothing))
        && items.iter().take(64).any(|it| matches!(it, Value::Record(_)));
    if is_record_list {
        profile_list_of_records(items, parent_path, depth, rows);
        return;
    }
    let total = items.len();
    let scan_n = total.min(MAX_SAMPLE_ROWS);
    let mut samples: Vec<Value<'a>> = Vec::with_capacity(scan_n.min(256));
    for i in 0..scan_n {
        if let Some(v) = items.get(i) {
            samples.push(v.share());
        }
    }
    rows.push(profile_value_series(".*", "items", depth, samples.as_slice(), total));
    samples.free();
}

fn profile_list_of_records<'a>(
    items: &PVec<'a, Value<'a>>,
    parent_path: &str,
    depth: usize,
    rows: &mut Vec<FieldRow>,
) using alloc: Alloc<'a> {
    if depth >= MAX_DEPTH || rows.len() >= MAX_FIELDS {
        return;
    }
    let total = items.len();
    let scan_n = total.min(MAX_SAMPLE_ROWS);
    let mut keys = Vec::new();
    let mut seen = BTreeSet::new();
    'records: for i in 0..scan_n {
        if let Some(Value::Record(r)) = items.get(i) {
            for (k, _) in r.iter().take(MAX_RECORD_KEYS).filter(|(k, _)| k.len() <= MAX_KEY_BYTES) {
                if seen.insert(k) {
                    keys.push(k);
                    if keys.len() >= MAX_RECORD_KEYS {
                        break 'records;
                    }
                }
            }
        }
    }
    seen.free();
    for &k in keys.iter() {
        if rows.len() >= MAX_FIELDS {
            break;
        }
        let path = push_child_path(parent_path, k);
        let mut samples: Vec<Value<'a>> = Vec::with_capacity(scan_n.min(256));
        for i in 0..scan_n {
            let v = if let Some(Value::Record(r)) = items.get(i) {
                r.get(k).map(Share::share).unwrap_or(Value::Nothing)
            } else {
                Value::Nothing
            };
            samples.push(v);
        }
        rows.push(profile_value_series(
            path.as_str(),
            k,
            depth,
            samples.as_slice(),
            total,
        ));
        samples.free();
        path.free();
    }
    keys.free();
}

fn profile_output_fields<'a>(
    out: &crate::value::CommandOutput<'a>,
    parent_path: &str,
    depth: usize,
    rows: &mut Vec<FieldRow>,
) using alloc: Alloc<'a> {
    if depth >= MAX_DEPTH || rows.len() >= MAX_FIELDS {
        return;
    }
    let mut exit_s = String::new();
    let _ = write!(Writer(&mut exit_s, alloc), "= {}", out.exit_code);
    rows.push(FieldRow {
        path: push_child_path(parent_path, "exit_code"),
        name: String::from_str("exit_code"),
        depth: profile_count(depth),
        ty: String::from_str("int"),
        pattern: String::from_str("const"),
        present: 1,
        total: 1,
        unique: 1,
        sample: exit_s,
        hist: String::new(),
    });
    if rows.len() >= MAX_FIELDS {
        return;
    }
    let mut dur_s = String::new();
    let _ = Value::Duration(out.duration).format_cell(&mut Writer(&mut dur_s, alloc));
    rows.push(FieldRow {
        path: push_child_path(parent_path, "duration"),
        name: String::from_str("duration"),
        depth: profile_count(depth),
        ty: String::from_str("duration"),
        pattern: String::new(),
        present: 1,
        total: 1,
        unique: 1,
        sample: dur_s,
        hist: String::new(),
    });
    if rows.len() >= MAX_FIELDS {
        return;
    }
    let mut out_s = String::new();
    let _ = write!(Writer(&mut out_s, alloc), "{} bytes", out.stdout_len());
    rows.push(FieldRow {
        path: push_child_path(parent_path, "stdout"),
        name: String::from_str("stdout"),
        depth: profile_count(depth),
        ty: String::from_str("string"),
        pattern: String::new(),
        present: i64::from(out.stdout_len() > 0),
        total: 1,
        unique: 1,
        sample: out_s,
        hist: String::new(),
    });
    if rows.len() >= MAX_FIELDS {
        return;
    }
    let mut err_s = String::new();
    let _ = write!(Writer(&mut err_s, alloc), "{} bytes", out.stderr_len());
    rows.push(FieldRow {
        path: push_child_path(parent_path, "stderr"),
        name: String::from_str("stderr"),
        depth: profile_count(depth),
        ty: String::from_str("string"),
        pattern: String::new(),
        present: i64::from(out.stderr_len() > 0),
        total: 1,
        unique: 1,
        sample: err_s,
        hist: String::new(),
    });
}

fn profile_value_series<'a>(
    path: &str,
    name: &str,
    depth: usize,
    samples: &[Value<'a>],
    total: usize,
) -> FieldRow using alloc: Alloc<'_> {
    let mut present = 0usize;
    let mut primary_ty: Option<&'static str> = None;
    let mut mixed_types = false;
    let mut list_elem_ty: Option<&'static str> = None;
    let mut list_min_len = usize::MAX;
    let mut list_max_len = 0usize;
    let mut list_sum_len = 0u128;
    let mut list_count = 0usize;

    // Numeric tracking (int, float, size, duration)
    let mut nums: Vec<f64> = Vec::new();
    let mut num_min = f64::INFINITY;
    let mut num_max = f64::NEG_INFINITY;
    let mut num_sum = 0.0f64;
    // Keep integer endpoints exact beyond 2^53. At most MAX_SAMPLE_ROWS
    // signed 64-bit values contribute to the sum.
    let mut int_min = i64::MAX;
    let mut int_max = i64::MIN;
    let mut int_sum = 0i128;

    // Distinct value frequency tracking (bounded cleanly)
    let mut counts: BTreeMap<Scoped<'_, String>, u32> = BTreeMap::new();
    let mut distinct_overflow = false;

    // String format counters & common prefix
    let mut str_count = 0usize;
    let mut fmt_semver = 0usize;
    let mut fmt_url = 0usize;
    let mut fmt_hex = 0usize;
    let mut hex_len = 0usize;
    let mut hex_uniform = true;
    let mut fmt_uuid = 0usize;
    let mut fmt_date = 0usize;
    let mut fmt_email = 0usize;
    let mut fmt_path = 0usize;
    let mut common_prefix: Option<&str> = None;
    let mut first_list_sample = None;

    for v in samples {
        if matches!(v, Value::Nothing) {
            continue;
        }
        present += 1;
        let tn = v.type_name();
        match primary_ty {
            None => primary_ty = Some(tn),
            Some(prev) if prev == tn => {}
            Some("int") if tn == "float" => primary_ty = Some("float"),
            Some("float") if tn == "int" => {}
            Some(_) => mixed_types = true,
        }

        match v {
            Value::Int(n) | Value::Size(crate::value::Bytes(n))
            | Value::Duration(crate::value::Nanos(n)) => {
                int_min = int_min.min(*n);
                int_max = int_max.max(*n);
                int_sum += i128::from(*n);
                let f = crate::int_float(*n);
                nums.push(f);
                num_min = num_min.min(f);
                num_max = num_max.max(f);
                num_sum += f;
            }
            Value::Float(f) if f.is_finite() => {
                nums.push(*f);
                num_min = num_min.min(*f);
                num_max = num_max.max(*f);
                num_sum += *f;
            }
            Value::String(s) => {
                let st = s.as_ref();
                str_count += 1;
                if st.len() > MAX_PATTERN_BYTES {
                    common_prefix = Some("");
                } else if is_semver(st) {
                    fmt_semver += 1;
                } else if is_uuid(st) {
                    fmt_uuid += 1;
                } else if is_url_like(st) {
                    fmt_url += 1;
                } else if is_hex_hash(st) {
                    fmt_hex += 1;
                    if hex_len == 0 {
                        hex_len = st.len();
                    } else if hex_len != st.len() {
                        hex_uniform = false;
                    }
                } else if is_iso_date(st) {
                    fmt_date += 1;
                } else if is_email(st) {
                    fmt_email += 1;
                } else if is_path_like(st) {
                    fmt_path += 1;
                }
                if !st.is_empty() {
                    common_prefix = Some(match common_prefix {
                        None => st,
                        Some(cp) => cp.get(..common_char_prefix_len(cp, st)).unwrap_or(""),
                    });
                }
            }
            Value::List(items) => {
                list_count += 1;
                let len = items.len();
                list_min_len = list_min_len.min(len);
                list_max_len = list_max_len.max(len);
                list_sum_len += crate::wide_len(len);
                let lf = crate::len_float(len);
                nums.push(lf);
                num_min = num_min.min(lf);
                num_max = num_max.max(lf);
                num_sum += lf;
                if list_elem_ty.is_none() && !items.is_empty() {
                    list_elem_ty = Some(infer_list_elem_type(items));
                }
                if first_list_sample.is_none() && !items.is_empty() {
                    first_list_sample = Some(v);
                }
            }
            Value::Nothing | Value::Bool(_) | Value::Float(_) | Value::Path { .. }
            | Value::Date(_) | Value::Range(_) | Value::Binary(_) | Value::Output(_)
            | Value::Record(_) | Value::Table(_) | Value::Closure(_) | Value::CellPath(_)
            | Value::Error(_) => {}
        }

        // Track distinct formatted values (for non-list / non-record values)
        if !matches!(v, Value::List(_) | Value::Record(_) | Value::Table(_)) {
            let mut key = Scoped::new(String::new(), alloc);
            format_compact_value(v, 48, key.inner_mut());
            if let Some(count) = counts.get_mut(&key) {
                *count = count.saturating_add(1);
            } else if counts.len() < MAX_DISTINCT_TRACK {
                let _previous_count = counts.insert(key, 1);
            } else {
                distinct_overflow = true;
            }
        }
    }

    // Scale `present` proportionally if `total > samples.len()`.
    let scaled_present = if samples.len() == total || samples.is_empty() {
        present
    } else {
        // The quotient is at most total, but the product can exceed usize.
        let product = crate::wide_len(present) * crate::wide_len(total);
        usize::try_from(product / crate::wide_len(samples.len())).unwrap_or(total)
    };
    let nullable = present < samples.len();

    // Build readable type label (`string?`, `list<string>?`, `int`, `mixed`)
    let mut ty = String::new();
    if present == 0 {
        ty.push_str("null");
    } else if mixed_types {
        ty.push_str("mixed");
    } else if primary_ty == Some("list") {
        let et = list_elem_ty.unwrap_or("any");
        let _ = write!(Writer(&mut ty, alloc), "list<{et}>");
    } else {
        ty.push_str(primary_ty.unwrap_or("any"));
    }
    if nullable && present > 0 {
        ty.push('?');
    }

    // Sort distinct entries descending by frequency for top-value reporting.
    let mut distinct = Vec::with_capacity(counts.len().min(MAX_DISTINCT_TRACK));
    while let Some(entry) = counts.pop_first() {
        distinct.push(entry);
    }
    counts.free();
    distinct.as_mut_slice().sort_unstable_by(|a, b| {
        b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0))
    });

    // Infer semantic pattern label
    let mut pattern = String::new();
    let unique_count = if distinct_overflow {
        present
    } else {
        distinct.len()
    };
    let threshold = (str_count * 7 + 9) / 10; // >= 70%
    if present > 0 && !distinct_overflow && distinct.len() == 1 && present >= 2 {
        if str_count > 0 && fmt_url >= threshold {
            pattern.push_str("const url");
        } else if str_count > 0 && fmt_semver >= threshold {
            pattern.push_str("x.y.z");
        } else {
            pattern.push_str("const");
        }
    } else if str_count > 0 && fmt_semver >= threshold {
        pattern.push_str("x.y.z");
    } else if str_count > 0 && fmt_uuid >= threshold {
        pattern.push_str("uuid");
    } else if str_count > 0 && fmt_hex >= threshold {
        if hex_uniform && hex_len > 0 {
            let _ = write!(Writer(&mut pattern, alloc), "hex-{hex_len}");
        } else {
            pattern.push_str("hex");
        }
    } else if str_count > 0 && fmt_url >= threshold {
        if let Some(cp) = common_prefix.filter(|cp| cp.len() >= 10) {
            let short = truncate_prefix_display(cp, 22);
            let _ = write!(Writer(&mut pattern, alloc), "{short}...");
        } else {
            pattern.push_str("url");
        }
    } else if str_count > 0 && fmt_date >= threshold {
        pattern.push_str("iso-date");
    } else if str_count > 0 && fmt_email >= threshold {
        pattern.push_str("email");
    } else if str_count > 0 && fmt_path >= threshold {
        pattern.push_str("path");
    } else if let Some(cp) = common_prefix.filter(|cp| str_count >= 3 && cp.len() >= 4) {
        let short = truncate_prefix_display(cp, 20);
        let _ = write!(Writer(&mut pattern, alloc), "{short}...");
    } else if primary_ty == Some("list") && list_count > 0 {
        let _ = write!(Writer(&mut pattern, alloc), "{list_min_len}..{list_max_len}");
    } else if present >= 3
        && !distinct_overflow
        && !distinct.is_empty()
        && distinct.len() <= 6
        && !matches!(primary_ty, Some("bool"))
    {
        pattern.push_str("enum");
    } else if primary_ty == Some("bool") && present > 0 {
        pattern.push_str("bool");
    } else if !distinct_overflow && distinct.len() == present && present >= 4 {
        pattern.push_str("unique");
    }

    // Build 8-bin histogram string for numeric/size/duration OR categorical top-K bars.
    let mut hist = String::new();
    if !nums.is_empty() && num_max > num_min {
        let mut bins = [0u32; 8];
        // Opposite finite extremes can overflow the subtraction.
        let scale = if (num_max - num_min).is_finite() { 1.0 } else { 0.5 };
        let low = num_min * scale;
        let span = num_max * scale - low;
        let edges = [0.125, 0.25, 0.375, 0.5, 0.625, 0.75, 0.875];
        for &v in nums.iter() {
            let norm = (v * scale - low) / span;
            let idx = edges.partition_point(|edge| *edge <= norm);
            if let Some(bin) = bins.get_mut(idx) {
                *bin = bin.saturating_add(1);
            }
        }
        hist.push_str("num:");
        for (i, &b) in bins.iter().enumerate() {
            if i > 0 {
                hist.push(',');
            }
            let _ = write!(Writer(&mut hist, alloc), "{b}");
        }
    } else if !distinct.is_empty() && present > 0 {
        // Encode up to 5 top-value shares (`cat:c0,c1,c2,...`) for proportional stacked bar!
        hist.push_str("cat:");
        let take_n = distinct.len().min(5);
        for (i, (_, c)) in distinct.iter().take(take_n).enumerate() {
            if i > 0 {
                hist.push(',');
            }
            let _ = write!(Writer(&mut hist, alloc), "{c}");
        }
        let top_sum: u32 = distinct.iter().take(take_n).map(|(_, c)| *c).sum();
        let rest = u32::try_from(present).unwrap_or(u32::MAX).saturating_sub(top_sum);
        if rest > 0 {
            let _ = write!(Writer(&mut hist, alloc), ",{rest}");
        }
    }

    // Build crisp, scannable sample / summary string.
    let mut sample = String::new();
    if present == 0 {
        sample.push_str("all null");
    } else if !mixed_types && !nums.is_empty()
        && matches!(primary_ty, Some("int" | "float" | "size" | "duration"))
    {
        let count = crate::len_float(nums.len());
        let mean = if primary_ty == Some("int") {
            crate::wide_float(int_sum) / count
        } else if num_sum.is_finite() {
            num_sum / count
        } else {
            let scale = num_min.abs().max(num_max.abs());
            let normalized = nums.iter().map(|n| *n / scale).sum::<f64>();
            (normalized / count).clamp(-1.0, 1.0) * scale
        };
        match primary_ty {
            Some("size") => {
                let _ = Value::Size(crate::value::Bytes(int_min)).format_cell(&mut Writer(&mut sample, alloc));
                if int_max > int_min {
                    sample.push_str(" .. ");
                    let _ = Value::Size(crate::value::Bytes(int_max)).format_cell(&mut Writer(&mut sample, alloc));
                    sample.push_str(" · avg ");
                    let len = i128::try_from(nums.len()).unwrap_or(i128::MAX);
                    let avg = i64::try_from(int_sum / len).unwrap_or(int_max);
                    let _ = Value::Size(crate::value::Bytes(avg)).format_cell(&mut Writer(&mut sample, alloc));
                }
            }
            Some("duration") => {
                let _ = Value::Duration(crate::value::Nanos(int_min)).format_cell(&mut Writer(&mut sample, alloc));
                if int_max > int_min {
                    sample.push_str(" .. ");
                    let _ = Value::Duration(crate::value::Nanos(int_max)).format_cell(&mut Writer(&mut sample, alloc));
                }
            }
            Some("int") => {
                if int_min == int_max {
                    let _ = write!(Writer(&mut sample, alloc), "= {int_min}");
                } else {
                    let _ = write!(Writer(&mut sample, alloc), "{int_min} .. {int_max} · avg {mean:.1}");
                }
            }
            Some(_) | None => {
                if (num_max - num_min).abs() < 1e-9 {
                    let _ = write!(Writer(&mut sample, alloc), "= {:.2}", num_min);
                } else {
                    let _ = write!(Writer(&mut sample, alloc), "{:.2} .. {:.2} · avg {:.2}", num_min, num_max, mean);
                }
            }
        }
    } else if primary_ty == Some("list") && list_count > 0 {
        let avg = crate::unsigned_float(list_sum_len) / crate::len_float(list_count);
        let _ = write!(Writer(&mut sample, alloc), "{list_min_len}..{list_max_len} items · avg {avg:.1}");
        if let Some(ex) = first_list_sample {
            sample.push_str(" · ");
            let mut preview = String::new();
            format_compact_value(ex, 44, &mut preview);
            sample.push_str(preview.as_str());
            preview.free();
        }
    } else if !distinct.is_empty() {
        if !distinct_overflow && distinct.len() == 1 {
            if let Some((value, _)) = distinct.first() {
                sample.push_str("= ");
                sample.push_str(value.as_str());
            }
        } else if !distinct_overflow && distinct.len() <= 4 {
            for (i, (val, cnt)) in distinct.iter().enumerate() {
                if i > 0 {
                    sample.push_str(", ");
                }
                sample.push_str(val.as_str());
                if *cnt > 1 {
                    let _ = write!(Writer(&mut sample, alloc), " ({cnt})");
                }
            }
        } else {
            // Show distinct count + top/representative examples
            if distinct_overflow {
                let _ = write!(Writer(&mut sample, alloc), "{present}+ unique · ");
            } else {
                let _ = write!(Writer(&mut sample, alloc), "{} unique · ", distinct.len());
            }
            for (i, (val, cnt)) in distinct.iter().take(3).enumerate() {
                if i > 0 {
                    sample.push_str(", ");
                }
                sample.push_str(val.as_str());
                if *cnt > 1 && distinct.len() < present {
                    let _ = write!(Writer(&mut sample, alloc), " ({cnt})");
                }
            }
        }
    }

    nums.free();
    distinct.free();
    FieldRow {
        path: String::from_str(path),
        name: String::from_str(name),
        depth: profile_count(depth),
        ty,
        pattern,
        present: profile_count(scaled_present),
        total: profile_count(total),
        unique: profile_count(unique_count),
        sample,
        hist,
    }
}

fn infer_list_elem_type<'a>(items: &PVec<'a, Value<'a>>) -> &'static str {
    let mut ty: Option<&'static str> = None;
    for v in items.iter().take(32) {
        if matches!(v, Value::Nothing) {
            continue;
        }
        let tn = v.type_name();
        match ty {
            None => ty = Some(tn),
            Some(prev) if prev == tn => {}
            Some(_) => return "any",
        }
    }
    ty.unwrap_or("any")
}

// Stop the formatter at the first character beyond the preview, even when a
// single write contains a multi-megabyte string or a path has many segments.
struct Preview<'s, 'a> {
    writer: Writer<'s, 'a>,
    remaining: usize,
}

impl core::fmt::Write for Preview<'_, '_> {
    fn write_str(&mut self, text: &str) -> core::fmt::Result {
        let prefix = truncate_prefix_display(text, self.remaining);
        self.writer.write_str(prefix)?;
        self.remaining -= prefix.chars().count();
        if prefix.len() < text.len() {
            return Err(core::fmt::Error);
        }
        Ok(())
    }
}

fn preview_cell(v: &Value<'_>, max_chars: usize, out: &mut String) using alloc: Alloc<'_> {
    // Output formatting can concatenate the whole stream before writing.
    if let Value::Output(output) = v {
        if output.chunks.len() > 256 || output.stdout_len() > 256 {
            let _ = write!(Writer(out, alloc), "<output exit {}>", output.exit_code);
            return;
        }
    }
    let mut preview = Preview {
        writer: Writer(out, alloc),
        remaining: max_chars.saturating_add(1),
    };
    if v.format_cell(&mut preview).is_err() && preview.remaining > 0 {
        out.push('…');
    }
}

fn format_compact_value<'a>(v: &Value<'a>, max_chars: usize, out: &mut String) using alloc: Alloc<'_> {
    match v {
        Value::List(items) => {
            out.push('[');
            for (i, it) in items.iter().take(3).enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                preview_cell(it, max_chars, out);
                if out.len() >= max_chars {
                    break;
                }
            }
            if items.len() > 3 {
                let _ = write!(Writer(out, alloc), ", +{}", items.len() - 3);
            }
            out.push(']');
        }
        Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::String(_) | Value::Path { .. } | Value::Size(_) | Value::Duration(_)
            | Value::Date(_) | Value::Range(_) | Value::Binary(_) | Value::Output(_)
            | Value::Record(_) | Value::Table(_) | Value::Closure(_) | Value::CellPath(_)
            | Value::Error(_) => {
            preview_cell(v, max_chars, out);
        }
    }
    if out.chars().count() > max_chars {
        let cut = out
            .char_indices()
            .nth(max_chars.saturating_sub(1))
            .map(|(i, _)| i)
            .unwrap_or(out.len());
        out.truncate(cut);
        out.push('…');
    }
}

fn detect_string_format(s: &str) -> Option<&'static str> {
    if s.len() > MAX_PATTERN_BYTES {
        None
    } else if is_semver(s) {
        Some("x.y.z")
    } else if is_uuid(s) {
        Some("uuid")
    } else if is_url_like(s) {
        Some("url")
    } else if is_hex_hash(s) {
        Some("hex")
    } else if is_iso_date(s) {
        Some("iso-date")
    } else if is_email(s) {
        Some("email")
    } else if is_path_like(s) {
        Some("path")
    } else {
        None
    }
}

fn is_semver(s: &str) -> bool {
    let s = s.strip_prefix('v').unwrap_or(s);
    let core = s.split(['-', '+']).next().unwrap_or(s);
    let mut parts = core.split('.');
    let (Some(a), Some(b), Some(c), None) = (parts.next(), parts.next(), parts.next(), parts.next())
    else {
        return false;
    };
    !a.is_empty()
        && !b.is_empty()
        && !c.is_empty()
        && a.bytes().all(|x| x.is_ascii_digit())
        && b.bytes().all(|x| x.is_ascii_digit())
        && c.bytes().all(|x| x.is_ascii_digit())
}

fn is_url_like(s: &str) -> bool {
    s.starts_with("https://")
        || s.starts_with("http://")
        || s.starts_with("registry+https://")
        || s.starts_with("git+https://")
        || s.starts_with("ssh://")
        || s.starts_with("file://")
}

fn is_hex_hash(s: &str) -> bool {
    s.len() >= 8
        && s.bytes().all(|b| b.is_ascii_hexdigit())
        && s.bytes().any(|b| b.is_ascii_alphabetic())
        && s.bytes().any(|b| b.is_ascii_digit())
}

fn is_uuid(s: &str) -> bool {
    let b = s.as_bytes();
    b.len() == 36
        && b.iter().enumerate().all(|(i, &c)| {
            if matches!(i, 8 | 13 | 18 | 23) { c == b'-' } else { c.is_ascii_hexdigit() }
        })
}

fn is_iso_date(s: &str) -> bool {
    let b = s.as_bytes();
    b.len() >= 10
        && b.iter().take(10).enumerate().all(|(i, &c)| {
            if matches!(i, 4 | 7) { c == b'-' } else { c.is_ascii_digit() }
        })
}

fn is_email(s: &str) -> bool {
    let Some((user, dom)) = s.split_once('@') else {
        return false;
    };
    !user.is_empty()
        && !user.contains(' ')
        && dom.contains('.')
        && !dom.starts_with('.')
        && !dom.ends_with('.')
        && !dom.contains(' ')
}

fn is_path_like(s: &str) -> bool {
    s.starts_with('/') || s.starts_with("./") || s.starts_with("../") || s.starts_with("~/")
}

fn common_char_prefix_len(a: &str, b: &str) -> usize {
    let mut last = 0usize;
    for ((ia, ca), (_, cb)) in a.char_indices().zip(b.char_indices()) {
        if ca != cb {
            break;
        }
        last = ia + ca.len_utf8();
    }
    last
}

fn truncate_prefix_display(s: &str, max_chars: usize) -> &str {
    s.char_indices()
        .nth(max_chars)
        .and_then(|(i, _)| s.get(..i))
        .unwrap_or(s)
}
