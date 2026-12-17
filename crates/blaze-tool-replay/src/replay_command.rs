//! `blaze replay`: verify and inspect deterministic `BZRL01` time-travel replay traces and
//! signed `BZRSIG01` crash bundles.
//!
//! Thin host driver over `blaze-replay`'s `#![no_std]` `#![blaze::sans_io]` verifier and
//! `blaze-tab` formatters: all filesystem reads and stdout writes flow exclusively through `bstd`.

use blaze_own::Heap;
use blaze_replay::{
    EventSeq, HEADER_LEN, LogHeader, MAX_EVENT_BODY_LEN, ReplayReader, format_events_tab,
    format_log_summary_tab,
};
use bstd::Cx;
use bstd::args::Args;
use bstd::cli::ParseOutcome;
use bstd::entry::Status;
use bstd::fs::{Dir, Fs, ReadWrite};
use bstd::mem::{Bytes, Frame, Tag};
use bstd::out::Out;
use bstd::path::Path;

use crate::CliError;
use blaze_tool_rt::checkout::file_location;
use blaze_tool_rt::cli_util::format_usage_text;

const DEFAULT_INSPECT_LIMIT: usize = 64;
const INSPECT_BYTES: usize = 16 << 10;
// The verifier needs one contiguous snapshot. A valid header alone does not
// justify allocating an arbitrary (possibly sparse) file's entire length.
const MAX_TRACE_BYTES: usize = 256 << 20;

fn read_trace<T>(
    cx: &Cx,
    dir: &Dir<ReadWrite>,
    path: &Path,
    decode: impl FnOnce(&[u8]) -> Result<T, CliError>,
) -> Result<T, CliError> {
    // A contiguous byte slice and the driver's extra EOF probe must fit in isize.
    let before = dir.look(cx, path)?;
    if before.look.kind != bstd::fs::EntryKind::File {
        return Err(CliError::Usage("blaze replay: expected a regular trace file"));
    }
    let size = usize::try_from(before.look.len).map_err(|err| CliError::UsageText(format_usage_text(
        &format_args!("blaze replay: trace length {} does not fit usize: {err}", before.look.len),
    )))?;
    if size > MAX_TRACE_BYTES {
        return Err(CliError::Text { what: "blaze replay: trace exceeds the 256 MiB input limit" });
    }
    let reserve = size.checked_add(64 << 10)
        .filter(|&n| isize::try_from(n).is_ok())
        .ok_or(CliError::Text { what: "blaze replay: trace exceeds this machine's address space" })?;
    // Reject large unrelated or sparse files before allocating their entire length.
    // verify_all still validates the actual bytes read, including the header.
    if size > MAX_EVENT_BODY_LEN {
        let mut header = Bytes::new_in(cx.frame(), "blaze replay header");
        if dir.read_range_confined(cx, path, 0, HEADER_LEN, &mut header)? != HEADER_LEN
            || header.len() != HEADER_LEN
        {
            return Err(CliError::Text { what: "blaze replay: short read of trace header" });
        }
        LogHeader::decode(header.as_slice())
            .map_err(|err| CliError::UsageText(format_usage_text(&err)))?;
    }
    let input = Frame::with_reserve(reserve, Tag::Other)
        .map_err(|err| CliError::UsageText(format_usage_text(
            &format_args!("blaze replay: could not reserve {reserve} bytes for trace buffer: {err}"),
        )))?;
    let mut bytes = Bytes::new_in(&input, "blaze replay input");
    let probe = size.checked_add(1)
        .ok_or(CliError::Text { what: "blaze replay: trace EOF probe overflow" })?;
    if dir.read_range_confined(cx, path, 0, probe, &mut bytes)? != size
        || bytes.len() != size || dir.look(cx, path)? != before
    {
        return Err(CliError::Text { what: "blaze replay: trace changed while reading" });
    }
    decode(bytes.as_slice())
}

fn parse_number<T: core::str::FromStr<Err = core::num::ParseIntError>>(
    raw: &str,
    usage: &'static str,
) -> Result<T, CliError> {
    raw.trim().parse::<T>()
        .map_err(|err| CliError::UsageText(format_usage_text(&format_args!("{usage}: {err}"))))
}

pub(crate) fn run(cx: &Cx, args: &Args, fs: &Fs, out: &Out, heap: &Heap) -> Result<Status, CliError> {
    let alloc = heap.alloc();
    let parsed = match crate::entry::parse(args, alloc)? {
        ParseOutcome::Matched(parsed) => parsed,
        ParseOutcome::Help { .. } => return crate::entry::print_help(cx, Some("replay"), out),
        ParseOutcome::Version { name, version } => {
            out.line(cx, format_args!("{name} {version}"))?;
            return Ok(Status::OK);
        }
    };
    let &[trace_arg] = parsed.positionals() else {
        return Err(CliError::Usage("blaze replay requires exactly one trace path"));
    };

    let inspect = parsed.flag("inspect");
    if !inspect && ["from", "to", "limit"].iter().any(|name| parsed.opt(name).is_some()) {
        return Err(CliError::Usage("blaze replay: --from, --to and --limit require --inspect"));
    }
    let from_seq = match parsed.opt("from") {
        Some(raw) => EventSeq(parse_number(raw, "blaze replay: `--from` expects an unsigned EventSeq integer")?),
        None => EventSeq::ZERO,
    };
    let to_seq = match parsed.opt("to") {
        Some(raw) => Some(EventSeq(parse_number(raw, "blaze replay: `--to` expects an unsigned EventSeq integer")?)),
        None => None,
    };
    if to_seq.is_some_and(|end| end < from_seq) {
        return Err(CliError::Usage("blaze replay: `--to` must be at least `--from`"));
    }
    let limit = match parsed.opt("limit") {
        Some(raw) => parse_number(raw, "blaze replay: `--limit` expects an unsigned integer")?,
        None => DEFAULT_INSPECT_LIMIT,
    };
    // Even one byte per event cannot fit more rows than the entire output buffer.
    if limit > INSPECT_BYTES {
        return Err(CliError::Usage("blaze replay: `--limit` cannot exceed 16384 rows"));
    }
    let expected_pubkey = match parsed.opt("pubkey") {
        Some(raw) => {
            let trimmed = raw.trim();
            let key = blaze_hex::decode_array::<32>(trimmed.as_bytes())
                .map_err(|err| CliError::UsageText(format_usage_text(
                    &format_args!("blaze replay: `--pubkey` expects a 64-character hex Ed25519 key: {err}"),
                )))?;
            Some(key)
        }
        None => None,
    };

    let (dir, path) = file_location(cx, fs, trace_arg, alloc)?;
    read_trace(cx, &dir, &path, |bytes| {
        let verified = ReplayReader::verify_all(bytes)
            .map_err(|err| CliError::UsageText(format_usage_text(&err)))?;
        if let Some(pubkey) = &expected_pubkey {
            verified
                .verify_with_key(pubkey)
                .map_err(|err| CliError::UsageText(format_usage_text(&err)))?;
        }
        let write_tab = |text: &str| -> Result<Status, CliError> {
            out.write_all(cx, text.as_bytes())?;
            if !text.ends_with('\n') {
                out.write_all(cx, b"\n")?;
            }
            Ok(Status::OK)
        };
        if inspect {
            let tab = format_events_tab::<INSPECT_BYTES>(&verified, from_seq, to_seq, limit)
                .map_err(|err| CliError::UsageText(format_usage_text(&err)))?;
            if tab.is_truncated() {
                return Err(CliError::Text {
                    what: "blaze replay: inspect output exceeded 16 KiB buffer; pass a narrower `--from`/`--to`/`--limit`",
                });
            }
            write_tab(tab.as_str())
        } else {
            let tab = format_log_summary_tab::<4096>(&verified);
            if tab.is_truncated() {
                return Err(CliError::Text {
                    what: "blaze replay: summary output exceeded 4 KiB buffer",
                });
            }
            write_tab(tab.as_str())
        }
    })
}

#[cfg(test)]
mod tests {
    use super::{Args, CliError, HEADER_LEN, Path, Status, run};
    use blaze_own::Erased;
    use blaze_replay::{BoundaryEvent, FixedLogBuf, ReplayRecorder};
    use bstd::args::ArgList;
    use bstd::fs::{Content, Durable};
    use bstd::io::{Io, Limits, SimWorld};
    use bstd::vfs::MAX_PATH_LEN;

    #[test]
    fn command_verifies_and_inspects_bzrl01_trace() -> Result<(), CliError> {
        let io = Io::simulated(SimWorld::new(73, Limits::USUAL));
        let Ok(cx) = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME) else {
            panic!("create test context");
        };
        let fs = io.need_fs()?;
        let out = io.need_out()?;
        let heap = blaze_own::testing::heap();
        let alloc = heap.shared();
        let mk_args = |words: &[&str]| Args::from_list(ArgList::from_slices_in(words, alloc));

        let Ok(mut rec) = ReplayRecorder::new(FixedLogBuf::<2048>::new(), 73, [0x42; 32]) else {
            panic!("create trace recorder");
        };
        assert!(rec.record(&BoundaryEvent::ClockTick { mono_ns: 1_000 }).is_ok(), "ev0");
        assert!(rec.record(&BoundaryEvent::PanicMarker { site_hash: [0x99; 32], msg: "bug73" }).is_ok(), "ev1");
        assert!(rec.seal().is_ok(), "seal");
        let buf = rec.into_sink();

        let trace_path = Path::new("crash.bzrl")?;
        fs.root()
            .publish(&cx, &trace_path, Content::bytes(buf.as_slice()), Durable::No)?;

        let summary_args = mk_args(&["blaze", "replay", "crash.bzrl"]);
        assert_eq!(run(&cx, &summary_args, &fs, &out, heap)?, Status::OK);
        let Some(summary_bytes) = io.script(|host| host.out.clone()) else {
            panic!("read simulated stdout");
        };
        let Ok(summary_str) = core::str::from_utf8(&summary_bytes) else {
            panic!("utf8");
        };
        assert!(summary_str.contains("BZRL01"));
        assert!(summary_str.contains("events: 2"));
        let erased = Erased::new(cx.frame());
        assert!(
            bstd::tab::read(summary_str.as_bytes(), bstd::tab::Limits::SHIPPED, erased.handle()).is_ok(),
            "summary parses as blaze-tab"
        );

        assert!(io.script(|host| host.out.clear()).is_some(), "clear stdout");
        let inspect_args = mk_args(&["blaze", "replay", "crash.bzrl", "--inspect", "--from", "1"]);
        assert_eq!(run(&cx, &inspect_args, &fs, &out, heap)?, Status::OK);
        let Some(inspect_bytes) = io.script(|host| host.out.clone()) else {
            panic!("read simulated stdout");
        };
        let Ok(inspect_str) = core::str::from_utf8(&inspect_bytes) else {
            panic!("utf8");
        };
        assert!(inspect_str.contains("PanicMarker"));
        assert!(inspect_str.contains("bug73"));
        assert!(
            bstd::tab::read(inspect_str.as_bytes(), bstd::tab::Limits::SHIPPED, erased.handle()).is_ok(),
            "inspect table parses as blaze-tab"
        );
        Ok(())
    }

    #[test]
    fn invalid_ranges_and_incomplete_traces_produce_no_output() -> Result<(), CliError> {
        let io = Io::simulated(SimWorld::new(74, Limits::USUAL));
        let Ok(cx) = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME) else {
            panic!("create test context");
        };
        let fs = io.need_fs()?;
        let out = io.need_out()?;
        let heap = blaze_own::testing::heap();
        let invoke = |words: &[&str]| {
            let args = Args::from_list(ArgList::from_slices_in(words, heap.shared()));
            run(&cx, &args, &fs, &out, heap)
        };
        let path = Path::new("trace")?;
        let absolute = if cfg!(windows) { "C:/nested/../trace" } else { "/nested/../trace" };
        for raw in ["../trace", "nested/../trace", absolute, "nested/C:/trace"] {
            assert!(matches!(invoke(&["blaze", "replay", raw]), Err(CliError::Path(_))));
        }
        if cfg!(windows) {
            assert!(matches!(invoke(&["blaze", "replay", "//server/share/trace"]), Err(CliError::Usage(_))));
            for raw in ["dir/NUL.bzrl", "dir/.. /trace", "trace:stream", "C:/dir/trace."] {
                assert!(matches!(invoke(&["blaze", "replay", raw]), Err(CliError::Path(_))));
            }
        }
        let long = [b'a'; MAX_PATH_LEN + 1];
        let Ok(raw) = core::str::from_utf8(&long) else {
            panic!("ASCII path");
        };
        assert!(matches!(invoke(&["blaze", "replay", raw]), Err(CliError::Usage(_))));
        let mut deep = [b'a'; 2 * 128 + 1];
        for separator in deep.iter_mut().skip(1).step_by(2) {
            *separator = b'/';
        }
        let Ok(raw) = core::str::from_utf8(&deep) else {
            panic!("ASCII path");
        };
        assert!(matches!(invoke(&["blaze", "replay", raw]), Err(CliError::Usage(_))));
        let Ok(mut rec) = ReplayRecorder::new(FixedLogBuf::<512>::new(), 74, [0; 32]) else {
            panic!("create trace recorder");
        };
        assert!(rec.record(&BoundaryEvent::ClockTick { mono_ns: 1 }).is_ok(), "tick");
        assert!(rec.seal().is_ok(), "seal");
        let buf = rec.into_sink();
        let bytes = buf.as_slice();
        fs.root().publish(&cx, &path, Content::bytes(bytes), Durable::No)?;
        for option in ["--from", "--to", "--limit"] {
            assert!(matches!(
                invoke(&["blaze", "replay", "trace", option, "1"]),
                Err(CliError::Usage(_))
            ));
        }
        assert!(matches!(
            invoke(&["blaze", "replay", "trace", "--inspect", "--from", "2", "--to", "1"]),
            Err(CliError::Usage(_))
        ));
        assert!(matches!(
            invoke(&["blaze", "replay", "trace", "--inspect", "--limit", "16385"]),
            Err(CliError::Usage(_))
        ));
        let Some(header) = bytes.get(..HEADER_LEN - 1) else { panic!("partial header") };
        let Some(record) = bytes.get(..HEADER_LEN + 1) else { panic!("partial record") };
        let Some((_, unsealed)) = bytes.split_last() else { panic!("sealed trace") };
        for prefix in [header, record, unsealed] {
            fs.root().publish(&cx, &path, Content::bytes(prefix), Durable::No)?;
            assert!(matches!(invoke(&["blaze", "replay", "trace"]), Err(CliError::UsageText(_))));
        }
        assert_eq!(io.script(|host| host.out.is_empty()), Some(true));
        Ok(())
    }
}
