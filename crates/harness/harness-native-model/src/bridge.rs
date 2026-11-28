//! Where a daemon answer's records reach the inbox's heap. Two forms arrive: [`Msg::Rows`], blaze-data values the link
//! decoded, copied into the inbox's heap; and the old `serde_json` variants ([`Msg::List`], [`Msg::Runs`],
//! [`Msg::RunsPage`], [`Msg::RunsFound`]), read into a blaze-data [`Record`] once, on arrival: the one place `serde_json`
//! is still read. When harness-native's link sends only [`Msg::Rows`], the `serde_json` half of this module and the
//! crate's `serde_json` row go.
use blaze_data::{Int, Map, Value};
use blaze_own::{Alloc, SharedAlloc, String, Vec};

use crate::{Answer, Mail, Msg, Record};

/// `msg` as the inbox applies it: its record lists read into `alloc`.
pub(crate) fn mail_of(msg: Msg, alloc: Alloc<'static>) -> Mail {
    match msg {
        Msg::List(list) => Mail::List(records(&list, alloc)),
        Msg::Runs(runs) => Mail::Runs(records(&runs, alloc)),
        Msg::RunsPage { runs, full } => Mail::RunsPage { runs: records(&runs, alloc), full },
        Msg::RunsFound(runs) => Mail::RunsFound(records(&runs, alloc)),
        Msg::Rows { answer, rows } => {
            let rows = copied(rows.as_slice(), alloc);
            match answer {
                Answer::List => Mail::List(rows),
                Answer::Runs => Mail::Runs(rows),
                Answer::RunsPage { full } => Mail::RunsPage { runs: rows, full },
                Answer::RunsFound => Mail::RunsFound(rows),
            }
        }
        other => Mail::Plain(other),
    }
}

/// The link's records, copied into the inbox's heap.
fn copied(list: &[Value<SharedAlloc<'static>>], alloc: Alloc<'static>) -> Vec<Record, Alloc<'static>> {
    let mut out = Vec::with_capacity_in(list.len(), alloc);
    for v in list {
        out.push(v.copy_in(alloc));
    }
    out
}

fn records(list: &[serde_json::Value], alloc: Alloc<'static>) -> Vec<Record, Alloc<'static>> {
    let mut out = Vec::with_capacity_in(list.len(), alloc);
    for v in list {
        out.push(record_of(v, alloc));
    }
    out
}

/// One `serde_json` value as the blaze-data value of the same JSON: an integer stays exact (`u64` or `i64`), any other
/// number is an `f64`, as both readers read the text.
pub(crate) fn record_of(v: &serde_json::Value, alloc: Alloc<'static>) -> Record {
    match v {
        serde_json::Value::Null => Value::Null,
        serde_json::Value::Bool(b) => Value::Bool(*b),
        serde_json::Value::Number(n) => match (n.as_u64(), n.as_i64()) {
            (Some(u), _) => Value::Int(Int::from_u64(u)),
            (None, Some(i)) => Value::Int(Int::from_i64(i)),
            (None, None) => Value::Float(n.as_f64().unwrap_or(f64::NAN)),
        },
        serde_json::Value::String(s) => Value::Text(String::from_str_in(s, alloc)),
        serde_json::Value::Array(items) => Value::List(records(items, alloc)),
        serde_json::Value::Object(fields) => {
            let mut map = Map::with_capacity_in(fields.len(), alloc);
            for (k, x) in fields {
                map.insert(String::from_str_in(k, alloc), record_of(x, alloc));
            }
            Value::Map(map)
        }
    }
}
