//! Where a daemon answer's records reach the inbox's heap: [`Msg::Rows`], blaze-data values the link decoded, copied
//! into the inbox's heap on arrival.
use blaze_data::Value;
use blaze_own::{Alloc, SharedAlloc, Vec};

use crate::{Answer, Mail, Msg, Record};

/// `msg` as the inbox applies it: its record lists copied into `alloc`.
pub(crate) fn mail_of(msg: Msg, alloc: Alloc<'static>) -> Mail {
    match msg {
        Msg::Rows { answer, rows } => {
            let rows = copied(rows.as_slice(), alloc);
            match answer {
                Answer::List => Mail::List(rows),
                Answer::Runs => Mail::Runs(rows),
                Answer::RunsPage { full } => Mail::RunsPage { runs: rows, full },
                Answer::RunsFound => Mail::RunsFound(rows),
            }
        }
        plain @ (Msg::Link(_) | Msg::Refused(_) | Msg::RunsPageFailed { .. } | Msg::Data { .. }
        | Msg::Exit { .. } | Msg::Detached { .. } | Msg::RunData { .. }) => Mail::Plain(plain),
    }
}

/// The link's records, copied into the inbox's heap.
fn copied(list: &[Value<SharedAlloc<'static>>], alloc: Alloc<'static>) -> Vec<Record, Alloc<'static>> {
    let mut out = Vec::with_capacity_in(list.len().min(4096), alloc);
    for v in list {
        out.push(v.copy_in(alloc));
    }
    out
}
