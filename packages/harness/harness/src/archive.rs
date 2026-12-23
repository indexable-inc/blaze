//! Compaction: a finished top-level object (a run with its stages, or a PTY session) is written to
//! archive/objects/<root>.parquet (zstd) as line rows (object, stream, line_no, ts_ms, text), then its
//! streams are marked compacted in the index. Raw files are kept. A line's ts_ms is when the write holding its first
//! byte happened, from the stage's chunk index (runs.rs, sN.idx); null where there is none (sessions, older runs).
//!
//! Lines follow one rule shared with the REPL's live reader (src/sql.ts): split on '\n' (dropped),
//! a trailing piece without '\n' is a line when non-empty, bytes decoded as lossy UTF-8.
use crate::db;
use crate::proto::{H, Str};
use crate::err::{Context, Error, Result};
use blaze_parquet::{Column, Type, Writer};
use std::io::{BufRead, Read, Write};

const SCHEMA: &[(&str, Type)] = &[
    ("object", Type::Utf8), ("stream", Type::Utf8), ("line_no", Type::Integer),
    ("ts_ms", Type::OptionalInteger), ("text", Type::Utf8),
];

const GROUP_ROWS: usize = 128 * 1024;

struct Rows {
    text_bytes: usize,
    object: blaze_own::Vec<Str, H>,
    stream: blaze_own::Vec<Str, H>,
    line_no: blaze_own::Vec<i64, H>,
    ts_ms: blaze_own::Vec<Option<i64>, H>,
    text: blaze_own::Vec<Str, H>,
}

impl Rows {
    fn new(a: H) -> Self {
        Self {
            text_bytes: 0, object: blaze_own::Vec::new_in(a), stream: blaze_own::Vec::new_in(a), text: blaze_own::Vec::new_in(a),
            line_no: blaze_own::Vec::new_in(a), ts_ms: blaze_own::Vec::new_in(a),
        }
    }
}

fn flush(w: &mut Writer<'_, H>, file: &mut std::fs::File, rows: &mut Rows) -> Result<()> {
    if rows.line_no.is_empty() {
        return Ok(());
    }
    let bytes = w.group(&[
        Column::Utf8(rows.object.as_slice()),
        Column::Utf8(rows.stream.as_slice()),
        Column::Integer(rows.line_no.as_slice()),
        Column::OptionalInteger(rows.ts_ms.as_slice()),
        Column::Utf8(rows.text.as_slice()),
    ])?;
    file.write_all(bytes.as_slice())?;
    *rows = Rows::new(*rows.line_no.allocator());
    Ok(())
}

/// Write `root`'s streams to its parquet file and mark them compacted. Idempotent.
pub fn compact(root: &str, a: H) -> Result<()> {
    let streams = db::tree_streams(root).with_context(|| format!("list streams for {root}"))?;
    if streams.is_empty() {
        return Ok(());
    }
    let out = db::archive_path(root);
    std::fs::create_dir_all(out.parent().context("archive path has no parent")?)?;
    let tmp = out.with_extension("tmp");
    let mut file = std::fs::File::create(&tmp)?;
    let mut w = Writer::new_in("line", SCHEMA, a)?;
    let mut rows = Rows::new(a);
    for (object, stream, path) in &streams {
        let f = std::fs::File::open(path).with_context(|| format!("open stream {}", path.display()))?;
        let mut r = std::io::BufReader::with_capacity(1 << 20, f);
        let mut buf = vec![];
        let mut n = 0i64;
        let times = crate::runs::chunk_times(path).unwrap_or_default();
        let (mut at, mut ti) = (0u64, 0usize);
        loop {
            buf.clear();
            let limit = harness_proto::frame::MAX_FRAME;
            let got = (&mut r).take(u64::try_from(limit)? + 1).read_until(b'\n', &mut buf).with_context(|| format!("read {}", path.display()))?;
            if got > limit {
                return Err(Error::msg(format!("{} at byte {at}: stream line exceeds {limit} bytes", path.display())));
            }
            if got == 0 {
                break;
            }
            // The last chunk starting at or before this line's first byte.
            while times.get(ti + 1).is_some_and(|t| t.0 <= at) {
                ti += 1;
            }
            let ts = times.get(ti).filter(|t| t.0 <= at).map(|t| i64::try_from(t.1)).transpose()
                .with_context(|| format!("{} at byte {at}: invalid chunk timestamp", path.display()))?;
            at = at.checked_add(u64::try_from(got)?).context("archive stream offset overflow")?;
            if buf.last() == Some(&b'\n') {
                buf.pop();
            }
            n = n.checked_add(1).context("archive line number overflow")?;
            rows.object.try_push(Str::try_from_str_in(object.as_str(), a)?).map_err(|e| e.why)?;
            rows.stream.try_push(Str::try_from_str_in(stream.as_str(), a)?).map_err(|e| e.why)?;
            rows.line_no.try_push(n).map_err(|e| e.why)?;
            rows.ts_ms.try_push(ts).map_err(|e| e.why)?;
            let text = String::from_utf8_lossy(&buf);
            rows.text_bytes += text.len();
            rows.text.try_push(Str::try_from_str_in(&text, a)?).map_err(|e| e.why)?;
            if rows.line_no.len() >= GROUP_ROWS || rows.text_bytes >= limit {
                flush(&mut w, &mut file, &mut rows)?;
            }
        }
    }
    flush(&mut w, &mut file, &mut rows)?;
    file.write_all(w.finish()?.as_slice())?;
    drop(file);
    // The rename makes the file visible to readers; until the index says compacted they skip it.
    std::fs::rename(&tmp, &out)?;
    db::set_compacted(root, &out, crate::runs::now_ms()).with_context(|| format!("index archive for {root}"))
}

/// Compact in the background, logging failures.
pub fn compact_bg(root: String, a: H) {
    std::thread::spawn(move || {
        if let Err(e) = compact(&root, a) {
            eprintln!("compact {root}: {e:#}");
        }
    });
}

/// Startup: compact every finished object that isn't yet.
pub fn compact_pending(a: H) {
    for root in db::uncompacted_roots() {
        if let Err(e) = compact(&root, a) {
            eprintln!("compact {root}: {e:#}");
        }
    }
}
