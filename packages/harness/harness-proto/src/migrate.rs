//! The one-time move of a chat log from the NDJSON of before schema 1 to frames ([`crate::log`]), as a sans-IO core:
//! [`plan`] looks at what is on disk and returns the [`Step`]s, and the daemon performs them in order at start, before
//! it listens (packages/harness/harness/src/chat/mod.rs `migrate_logs`):
//!
//! 1. [`Step::WriteTmp`]: the converted log ([`convert`]) to `objects/<id>/chat.migrating`;
//! 2. [`Step::SyncTmp`]: fsync it, so the name never points at data the disk does not have;
//! 3. [`Step::Rename`]: rename it over `chat`, the one commit point;
//! 4. [`Step::SyncDir`]: fsync the directory, so the rename is durable;
//! 5. [`Step::Mark`]: record in the index that the chat's log is this schema's.
//!
//! A crash anywhere leaves `chat` the old log or the new one, whole, never neither: until the rename the old file is
//! untouched, and the new one is synced before it takes the name. Recovery is [`plan`] again: it decides by what the
//! file is, not by the mark (a crash between the rename and the mark leaves a converted log unmarked, and converting it
//! again would read frames as NDJSON); the mark only lets a later start skip reading logs already converted, and it is
//! written last, so a marked log is always converted. The proof is the test below: every crash point, every outcome a
//! crash can leave (the rename durable or not, each file's unsynced bytes kept whole, torn or lost), a crash during
//! recovery too, against the oracle that the log afterwards holds every event of the old one exactly once, in order;
//! and planted bugs it must catch.
#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_own::String;
use crate::OwnedVec;
use blaze_text::{PutDisplay, Writes, text_in};

use crate::event::{Body, Event};
use crate::log::{self, MAGIC, LogError};

/// The converted log's name while it is written, beside `chat`.
pub const TMP: &str = "chat.migrating";

/// One effect of a migration, in the order [`plan`] lists them.
#[derive(Clone, PartialEq, Eq)]
pub enum Step<A: Allocator> {
    /// Create (or truncate) [`TMP`] and write these bytes.
    WriteTmp(crate::frame::Bytes<A>),
    /// fsync [`TMP`].
    SyncTmp,
    /// Rename [`TMP`] over `chat`.
    Rename,
    /// fsync the chat's directory.
    SyncDir,
    /// Mark the chat's log converted in the index.
    Mark,
}

/// A safeguard removed, for the test's planted-bug controls.
#[doc(hidden)]
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Plant {
    None,
    /// No fsync of the new log before the rename.
    NoSync,
    /// The mark before the rename.
    MarkFirst,
    /// Recovery trusts a missing mark: an unmarked log is converted whatever it holds.
    TrustMark,
}

/// The steps for a chat whose index mark is `marked` and whose `chat` file holds `chat` (None: there is none), in
/// `alloc` (the converted log, and the events read on the way, which are dropped before it returns).
///
/// # Errors
/// An unrecognized log, a rejected frame, or insufficient storage for the conversion or plan.
pub fn plan<A: Allocator + Copy>(marked: bool, chat: Option<&[u8]>, alloc: A) -> Result<OwnedVec<Step<A>, A>, LogError> {
    plan_planted(marked, chat, Plant::None, alloc)
}

#[doc(hidden)]
pub fn plan_planted<A: Allocator + Copy>(
    marked: bool,
    chat: Option<&[u8]>,
    plant: Plant,
    alloc: A,
) -> Result<OwnedVec<Step<A>, A>, LogError> {
    let mut steps = OwnedVec::new_in(alloc);
    if marked {
        return Ok(steps);
    }
    let Some(bytes) = chat else {
        steps.try_push(Step::Mark).map_err(|refused| LogError::Allocation(refused.why))?;
        return Ok(steps);
    };
    let ndjson = match log::read(bytes, alloc) {
        Ok(_) => plant == Plant::TrustMark && !bytes.is_empty(),
        Err(LogError::Ndjson) => true,
        Err(e) => return Err(e),
    };
    if !ndjson {
        steps.try_push(Step::Mark).map_err(|refused| LogError::Allocation(refused.why))?;
        return Ok(steps);
    }
    let write = Step::WriteTmp(convert(bytes, alloc)?);
    steps.try_reserve(5).map_err(LogError::Allocation)?;
    match plant {
        Plant::NoSync => steps.extend([write, Step::Rename, Step::SyncDir, Step::Mark]),
        Plant::MarkFirst => steps.extend([write, Step::SyncTmp, Step::Mark, Step::Rename, Step::SyncDir]),
        Plant::None | Plant::TrustMark => steps.extend([write, Step::SyncTmp, Step::Rename, Step::SyncDir, Step::Mark]),
    }
    Ok(steps)
}

/// An NDJSON log as frames, in `alloc`: each line that is an event (as [`Event::from_json`] reads it) its frame, in
/// order; a line that is not (the torn last line a crash mid-append left, or a line naming no event this schema has)
/// an `error` event in its place naming it, stamped with the time of the event before it.
///
/// # Errors
/// A rejected event frame or insufficient storage for the converted log.
pub fn convert<A: Allocator + Copy>(ndjson: &[u8], alloc: A) -> Result<crate::frame::Bytes<A>, LogError> {
    let mut out = OwnedVec::new_in(alloc);
    out.try_extend_from_slice(MAGIC).map_err(LogError::Allocation)?;
    let mut ts = 0;
    for (i, line) in ndjson.split(|&b| b == b'\n').enumerate() {
        if line.iter().all(u8::is_ascii_whitespace) {
            continue;
        }
        let report = |cause| Event { ts, body: Body::Error { text: dropped(i.saturating_add(1), line.len(), cause, alloc) } };
        let ev = match blaze_json::read_in(line, blaze_json::Limits::SHIPPED, alloc) {
            Ok(value) => Event::from_json(&value, alloc).unwrap_or_else(|| report(None)),
            Err(error) => report(Some(error)),
        };
        ts = ev.ts;
        let frame = ev.frame(alloc).map_err(LogError::Frame)?;
        out.try_extend_from_slice(frame.as_slice()).map_err(LogError::Allocation)?;
    }
    Ok(out)
}

/// What [`convert`] writes in place of line `n` of `len` bytes that was not an event, in `alloc`.
#[must_use]
fn dropped<A: Allocator>(n: usize, len: usize, cause: Option<blaze_json::Error>, alloc: A) -> String<A> {
    text_in(alloc, |out| {
        out.str("line ")
            .int(n)
            .str(" of this chat's NDJSON log (")
            .int(len)
            .str(" bytes) was dropped when the log moved to harness schema ")
            .int(crate::SCHEMA)
            .str(": ");
        match cause {
            Some(error) => out.put_display(&error),
            None => out.str("unrecognized event"),
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_own::BTreeMap;
    use blaze_own::testing::TestHeap;

    const H: TestHeap = TestHeap;

    /// A file: what it holds now, and what of that the disk has (an fsync makes them equal).
    #[derive(Clone)]
    struct File {
        data: OwnedVec<u8, TestHeap>,
        synced: OwnedVec<u8, TestHeap>,
    }

    /// The chat's directory on a disk that can lose power: its names now and as last synced, the files they name,
    /// and the index's mark (SQLite: durable when written).
    #[derive(Clone)]
    struct Disk {
        files: OwnedVec<File, TestHeap>,
        names: BTreeMap<&'static str, usize, TestHeap>,
        synced_names: BTreeMap<&'static str, usize, TestHeap>,
        marked: bool,
    }

    impl Disk {
        fn new(chat: &[u8]) -> Self {
            let mut names = BTreeMap::new_in(H);
            names.insert("chat", 0);
            let mut files = OwnedVec::new_in(H);
            files.push(File { data: OwnedVec::from_slice_in(chat, H), synced: OwnedVec::from_slice_in(chat, H) });
            Self { files, synced_names: names.clone(), names, marked: false }
        }

        fn chat(&self) -> Option<&[u8]> {
            self.names.get("chat").and_then(|&i| self.files.get(i)).map(|f| f.data.as_slice())
        }

        fn step(&mut self, s: &Step<TestHeap>) -> Result<(), Why> {
            match s {
                Step::WriteTmp(b) => {
                    self.files.push(File { data: OwnedVec::from_slice_in(b.as_slice(), H), synced: OwnedVec::new_in(H) });
                    self.names.insert(TMP, self.files.len() - 1);
                }
                Step::SyncTmp => {
                    let i = self.names.get(TMP).ok_or_else(|| why("sync without a tmp"))?;
                    let f = self.files.get_mut(*i).ok_or_else(|| why("missing tmp file"))?;
                    f.synced = f.data.clone();
                }
                Step::Rename => {
                    let i = self.names.remove(TMP).ok_or_else(|| why("rename without a tmp"))?;
                    self.names.insert("chat", i);
                }
                Step::SyncDir => self.synced_names = self.names.clone(),
                Step::Mark => self.marked = true,
            }
            Ok(())
        }

        /// Every state a power loss now can leave: the directory as synced or as it is (a rename may reach the disk
        /// before its fsync, and before the data it names), and each named file's unsynced bytes lost, torn or kept.
        fn crashes(&self) -> Result<OwnedVec<Disk, TestHeap>, Why> {
            let mut out = OwnedVec::new_in(H);
            for names in [&self.synced_names, &self.names] {
                // Synced files already have their only possible contents in the clone.
                let mut choices = OwnedVec::new_in(H);
                for &i in names.values() {
                    let f = self.files.get(i).ok_or_else(|| why("directory points outside disk"))?;
                    if f.data != f.synced {
                        let (torn, _) = f.data.as_slice().split_at(f.data.len() / 2);
                        choices.push((i, [f.synced.as_slice(), torn, f.data.as_slice()], 0usize));
                    }
                }
                loop {
                    let mut d = self.clone();
                    for &(i, outcomes, pick) in choices.iter() {
                        let bytes = outcomes.get(pick).ok_or_else(|| why("invalid crash choice"))?;
                        let kept = OwnedVec::from_slice_in(*bytes, H);
                        let file = d.files.get_mut(i).ok_or_else(|| why("missing cloned file"))?;
                        *file = File { data: kept.clone(), synced: kept };
                    }
                    d.names = names.clone();
                    d.synced_names = names.clone();
                    out.push(d);
                    let advanced = choices.iter_mut().any(|(_, outcomes, pick)| {
                        if *pick + 1 < outcomes.len() {
                            *pick += 1;
                            true
                        } else {
                            *pick = 0;
                            false
                        }
                    });
                    if !advanced {
                        break;
                    }
                }
            }
            Ok(out)
        }
    }

    /// Two turns' events, a REPL cell's detail with steps, and a torn last line.
    fn old_log() -> OwnedVec<u8, TestHeap> {
        let lines: [&str; 11] = [
            r#"{"ev":"session","agent":"claude","model":"opus","session_id":"9f2c","ts":1}"#,
            r#"{"ev":"user","text":"count the files","ts":2}"#,
            r#"{"ev":"busy","busy":true,"ts":3}"#,
            r#"{"ev":"block_start","block":"m:0","kind":"thinking","ts":4}"#,
            r#"{"ev":"block","block":"m:0","kind":"thinking","text":"list them","ts":5}"#,
            r#"{"ev":"tool_call","block":"t1","name":"ts","input":{"code":"await glob('src/*')"},"ts":6}"#,
            r#"{"ev":"tool_detail","block":"t1","cell":"r.t1","status":"done","ms":4,"effects":[{"kind":"search","done":"Found 3","status":"ok"}],"value":{"t":"scalar","type":"number","v":3},"ts":7}"#,
            r#"{"ev":"tool_result","block":"t1","text":"3","error":false,"ts":8}"#,
            r#"{"ev":"turn_end","ok":true,"stop":"end_turn","duration_ms":900,"cost_usd":0.02,"text":"3 files.","ts":9}"#,
            r#"{"ev":"busy","busy":false,"ts":10}"#,
            r#"{"ev":"block","block":"m2:0","kind":"te"#,
        ];
        let mut out = OwnedVec::new_in(H);
        for (i, line) in lines.iter().enumerate() {
            if i > 0 {
                out.push(b'\n');
            }
            out.extend_from_slice(line.as_bytes());
        }
        out
    }

    /// The oracle: what the old log's events are, each once and in order, and its one torn line reported.
    fn expected() -> Result<OwnedVec<Event<TestHeap>, TestHeap>, Why> {
        let log = old_log();
        let mut evs = OwnedVec::new_in(H);
        let mut lines = log.as_slice().split(|&b| b == b'\n');
        let last = lines.next_back().ok_or_else(|| why("missing torn line"))?;
        for line in lines {
            let value = blaze_json::read_in(line, blaze_json::Limits::SHIPPED, H).map_err(|e| text_in(H, |o| o.put_display(&e)))?;
            evs.push(Event::from_json(&value, H).ok_or_else(|| why("not an event"))?);
        }
        assert_eq!(evs.len(), 10);
        let error = blaze_json::read_in(last, blaze_json::Limits::SHIPPED, H).err().ok_or_else(|| why("expected invalid JSON"))?;
        evs.push(Event { ts: 10, body: Body::Error { text: dropped(11, last.len(), Some(error), H) } });
        Ok(evs)
    }

    /// Why the oracle fails, in words.
    type Why = String<TestHeap>;

    fn why(text: &str) -> Why {
        String::from_str_in(text, H)
    }

    /// The invariant at a crash: `chat` is the old log, whole, or a whole new one holding every event once.
    fn intact(d: &Disk, old: &[u8], want: &[Event<TestHeap>]) -> Result<(), Why> {
        match d.chat() {
            None => Err(why("no chat log at all")),
            Some(b) if b == old => Ok(()),
            Some(b) => holds(b, want),
        }
    }

    fn holds(b: &[u8], want: &[Event<TestHeap>]) -> Result<(), Why> {
        let log = log::read(b, H).map_err(|e| text_in(H, |o| o.str("not a log: ").show(&e)))?;
        if let Some((at, len)) = log.torn {
            return Err(text_in(H, |o| o.str("a torn frame at ").int(at).str(", ").int(len).str(" bytes")));
        }
        let count = log.records.len();
        let mut equal = count == want.len();
        for (i, r) in log.records.iter().enumerate() {
            let event = r.event.as_ref().map_err(|e| text_in(H, |o| o.show(e)))?;
            equal &= want.get(i) == Some(event);
        }
        if !equal {
            return Err(text_in(H, |o| o.int(count).str(" events, want ").int(want.len())));
        }
        Ok(())
    }

    /// Run `plan` on `d` to the end, crashing after `crash` of its steps when asked: the states a crash leaves, or the
    /// finished disk.
    fn run(d: &Disk, plant: Plant, crash: Option<usize>) -> Result<OwnedVec<Disk, TestHeap>, Why> {
        let steps = plan_planted(d.marked, d.chat(), plant, H).map_err(|e| text_in(H, |o| o.show(&e)))?;
        let mut d = d.clone();
        for (i, s) in steps.iter().enumerate() {
            if crash == Some(i) {
                return d.crashes();
            }
            d.step(s)?;
        }
        if crash == Some(steps.len()) {
            return d.crashes();
        }
        let mut done = OwnedVec::new_in(H);
        done.push(d);
        Ok(done)
    }

    /// Every crash point of a migration, every state each leaves, then recovery (crashing again at each of its points,
    /// then recovering for good): the first violation of the oracle, if any.
    fn search(plant: Plant, want: &[Event<TestHeap>]) -> Option<Why> {
        let old = old_log();
        let start = Disk::new(old.as_slice());
        let at = |crash: usize, crash2: Option<usize>, e: &str| {
            text_in(H, |o| {
                o.str("crash after ").int(crash).str(" steps");
                if let Some(c2) = crash2 {
                    o.str(", then ").int(c2).str(" of recovery");
                }
                o.str(": ").str(e)
            })
        };
        for crash in 0..=5 {
            let first = match run(&start, plant, Some(crash)) {
                Ok(states) => states,
                Err(e) => return Some(at(crash, None, &e)),
            };
            for c1 in first.iter() {
                if let Err(e) = intact(c1, old.as_slice(), want) {
                    return Some(at(crash, None, &e));
                }
                for crash2 in 0..=5 {
                    let second = match run(c1, plant, Some(crash2)) {
                        Ok(states) => states,
                        Err(e) => return Some(at(crash, Some(crash2), &e)),
                    };
                    for c2 in second.iter() {
                        if let Err(e) = intact(c2, old.as_slice(), want) {
                            return Some(at(crash, Some(crash2), &e));
                        }
                        let done = match run(c2, plant, None) {
                            Ok(v) => match v.into_iter().next() {
                                Some(disk) => disk,
                                None => return Some(at(crash, Some(crash2), "missing completed disk")),
                            },
                            Err(e) => return Some(at(crash, Some(crash2), &e)),
                        };
                        let whole = match done.chat() {
                            None => Err(why("no chat log")),
                            Some(b) => holds(b, want),
                        };
                        if let Err(e) = whole {
                            return Some(at(crash, Some(crash2), &e));
                        }
                        if !done.marked {
                            return Some(at(crash, Some(crash2), "recovered but not marked"));
                        }
                    }
                }
            }
        }
        None
    }

    fn only_mark(steps: &[Step<TestHeap>]) -> bool {
        matches!(steps, [Step::Mark])
    }

    /// The migration's invariant holds at every crash point and after every recovery: the log is the old one or the new
    /// one, whole; and once recovered it holds every event of the old log exactly once, in order, and is marked.
    #[test]
    fn a_crash_anywhere_loses_and_doubles_nothing() -> Result<(), Why> {
        if let Some(e) = search(Plant::None, expected()?.as_slice()) {
            return Err(e);
        }
        // A log converted before (a crash between the rename and the mark) is marked, not converted again.
        let describe = |error: LogError| text_in(H, |o| o.show(&error));
        let converted = convert(old_log().as_slice(), H).map_err(describe)?;
        let mut d = Disk::new(converted.as_slice());
        assert!(only_mark(plan(false, d.chat(), H).map_err(describe)?.as_slice()));
        d.step(&Step::Mark)?;
        assert!(plan(d.marked, d.chat(), H).map_err(describe)?.is_empty());
        assert!(only_mark(plan(false, None, H).map_err(describe)?.as_slice()));
        assert!(plan(false, Some(b"\x00garbage"), H).is_err());
        Ok(())
    }

    /// The controls: with each safeguard removed, the search finds a crash that breaks the invariant.
    #[test]
    fn each_planted_bug_is_caught() -> Result<(), Why> {
        let want = expected()?;
        for (plant, name) in [(Plant::NoSync, "NoSync"), (Plant::MarkFirst, "MarkFirst"), (Plant::TrustMark, "TrustMark")] {
            assert!(search(plant, want.as_slice()).is_some(), "{name} went uncaught");
        }
        Ok(())
    }

    #[test]
    fn deep_and_non_utf8_ndjson_lines_become_error_events() -> Result<(), Why> {
        let describe = |error: LogError| text_in(H, |o| o.show(&error));
        let mut ndjson = OwnedVec::new_in(H);
        ndjson.extend_from_slice(br#"{"ev":"busy","busy":true,"ts":42}"#);
        ndjson.push(b'\n');
        // Invalid UTF-8 line.
        ndjson.extend_from_slice(b"{\xff}\n");
        // Overly nested JSON past Limits::SHIPPED.most_depth (128).
        for _ in 0..130 {
            ndjson.push(b'[');
        }
        for _ in 0..130 {
            ndjson.push(b']');
        }
        ndjson.push(b'\n');

        let converted = convert(ndjson.as_slice(), H).map_err(describe)?;
        let parsed = log::read(converted.as_slice(), H).map_err(describe)?;
        assert_eq!(parsed.torn, None);
        assert_eq!(parsed.records.len(), 3);
        assert!(matches!(parsed.records.get(1).and_then(|r| r.event.as_ref().ok()), Some(Event { ts: 42, body: Body::Error { .. } })));
        assert!(matches!(parsed.records.get(2).and_then(|r| r.event.as_ref().ok()), Some(Event { ts: 42, body: Body::Error { .. } })));
        Ok(())
    }
}
