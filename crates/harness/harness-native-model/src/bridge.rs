//! The one place `serde_json` is still read: the daemon link (harness-native's `link.rs`, another lane's) still builds
//! [`Msg`]'s record lists as `serde_json::Value`s, so each is read into a blaze-data [`Record`] once, on arrival, and
//! everything after reads records. When the link decodes its answers with `blaze_json::read_in` and sends records, this
//! module and the crate's `serde_json` row go.
use blaze_data::{Int, Map, Value};
use blaze_own::{Alloc, String, Vec};

use crate::{Mail, Msg, Record};

/// `msg` as the inbox applies it: its record lists read into `alloc`.
pub(crate) fn mail_of(msg: Msg, alloc: Alloc<'static>) -> Mail {
    match msg {
        Msg::List(list) => Mail::List(records(&list, alloc)),
        Msg::Runs(runs) => Mail::Runs(records(&runs, alloc)),
        Msg::RunsPage { runs, full } => Mail::RunsPage { runs: records(&runs, alloc), full },
        Msg::RunsFound(runs) => Mail::RunsFound(records(&runs, alloc)),
        other => Mail::Plain(other),
    }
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
