//! Spawn answers are records (READINESS.md 1a, S4; rule 77: a spawn is never run twice for one
//! key). [`Recorded`] wraps an executor: it looks the answer up by the request's key in the
//! build scripts' records (`spawn/<64 hex of the key>`, the answer's own encoding, layout word
//! `bzspawn1`, sealed as every record of the store is), returns it decoded when present, and
//! else asks the executor it wraps and keeps the encoded answer, written once. A record of the
//! key already holding other bytes is refused naming the key (rule 21): two answers under one
//! key mean the key misses an input, and the fix is the key.

use blaze_own::{Alloc, cap};
use crate::guarded::{Scratch, guard};
use blaze_spawn::{Executor, Files, Seen, SpawnAnswer, SpawnRefused, SpawnRequest, Status};

use crate::record::{DirStore, MAX_RECORD, SEAL_LEN};
use blaze_hex::Hex;

/// Size of bzspawn1 including the seal. The store bound also proves every
/// length and count fits the encoder's u32 fields before encoding or hashing.
pub(crate) fn answer_fits(answer: &SpawnAnswer) -> bool {
    let status = match answer.status {
        Status::Code(_) => 5,
        Status::Signal(_) => 2,
    };
    // Layout, status, two stream lengths and two list counts.
    let mut size = (SEAL_LEN + 8 + status + 16)
        .saturating_add(answer.stdout.len())
        .saturating_add(answer.stderr.len());
    for file in answer.written.iter() {
        size = size.saturating_add(5).saturating_add(file.path.as_str().len());
        if let Some(bytes) = &file.bytes {
            size = size.saturating_add(4).saturating_add(bytes.len());
        }
    }
    for row in answer.seen.iter() {
        size = size.saturating_add(5).saturating_add(row.path().len());
        match row {
            Seen::Read { digest, .. } | Seen::List { digest, .. } => size = size.saturating_add(digest.0.len()),
            Seen::Miss { .. } => {}
        }
    }
    crate::wire_len(size) <= MAX_RECORD
}

/// `inner` with its answers kept in `records` by request key.
pub struct Recorded<'s, E> {
    pub inner: E,
    pub records: &'s DirStore,
}

impl<E: Executor> Executor for Recorded<'_, E> {
    fn name(&self) -> &'static str {
        self.inner.name()
    }

    fn answer(&self, request: &SpawnRequest, files: &dyn Files) -> Result<SpawnAnswer, SpawnRefused> using alloc: Alloc<'_> {
        let key = request.key(alloc);
        let program = request.program.name.as_str();
        let refused = |what: String| with alloc = alloc {
            SpawnRefused::Refused {
                program: cap::String::from_str(program),
                what: cap::String::from_str(&what),
            }
        };
        let lookup = || with alloc = alloc {
            let bytes = self.records.get_spawn(&key)
                .map_err(|error| refused(format!("the spawn record {}: {error}", Hex(&key.0))))?;
            match bytes {
                None => Ok(None),
                Some(bytes) => SpawnAnswer::decode(&bytes)
                    .map(|answer| Some(guard(answer, alloc)))
                    .map_err(|why| refused(format!("the spawn record {} is not an answer: {why:?}", Hex(&key.0)))),
            }
        };
        if let Some(answer) = lookup()? {
            return Ok(answer.dismiss().0);
        }
        // The winner may have published while we waited. Keep the lock through
        // publication and retain ownership of either result until unlock succeeds.
        let (result, unlocked) = self.records.with_spawn_lock(&key, || with alloc = alloc {
            if let Some(answer) = lookup()? {
                return Ok(answer);
            }
            let answer = guard(self.inner.answer(request, files)?, alloc);
            if !answer_fits(&answer.0) {
                return Err(refused(format!("spawn answer {} exceeds record limit", Hex(&key.0))));
            }
            let mut encoded = Scratch::new();
            answer.0.encode(&mut encoded);
            self.records.put_spawn(&key, encoded.as_slice())
                .map_err(|error| refused(format!("the spawn record {}: {error}", Hex(&key.0))))?;
            Ok(answer)
        }).map_err(|error| refused(format!("locking spawn {}: {error}", Hex(&key.0))))?;
        match (result, unlocked) {
            (Ok(answer), Ok(())) => Ok(answer.dismiss().0),
            (Err(error), Ok(())) => Err(error),
            (Ok(_answer), Err(unlock)) => Err(refused(format!("unlocking spawn {}: {unlock}", Hex(&key.0)))),
            (Err(error), Err(unlock)) => {
                let error = guard(error, alloc);
                Err(refused(format!("{}; unlocking spawn {} also failed: {unlock}", error.0, Hex(&key.0))))
            }
        }
    }
}
