//! Spawn answers are records (READINESS.md 1a, S4; rule 77: a spawn is never run twice for one
//! key). [`Recorded`] wraps an executor: it looks the answer up by the request's key in the
//! build scripts' records (`spawn/<64 hex of the key>`, the answer's own encoding, layout word
//! `bzspawn1`, sealed as every record of the store is), returns it decoded when present, and
//! else asks the executor it wraps and keeps the encoded answer, written once. A record of the
//! key already holding other bytes is refused naming the key (rule 21): two answers under one
//! key mean the key misses an input, and the fix is the key.

use blaze_own::{Alloc, cap};
use crate::guarded::{Scratch, guard};
use blaze_spawn::{Executor, Files, SpawnAnswer, SpawnRefused, SpawnRequest};

use crate::record::DirStore;
use blaze_hex::Hex;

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
        match self.records.get_spawn(&key) {
            Ok(Some(bytes)) => {
                return SpawnAnswer::decode(&bytes)
                    .map_err(|why| refused(format!("the spawn record {} is not an answer: {why:?}", Hex(&key.0))));
            }
            Ok(None) => {}
            Err(error) => return Err(refused(format!("the spawn record {}: {error}", Hex(&key.0)))),
        }
        let answer = guard(self.inner.answer(request, files)?, alloc);
        let mut encoded = Scratch::new();
        answer.0.encode(&mut encoded);
        self.records
            .put_spawn(&key, encoded.as_slice())
            .map_err(|error| refused(format!("the spawn record {}: {error}", Hex(&key.0))))?;
        Ok(answer.dismiss().0)
    }
}
