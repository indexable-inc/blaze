//! Many independent inputs' digests: the checked entry ([`many_checked`], a count mismatch a
//! typed error) and the streaming form ([`Many`], a fixed-capacity batcher a caller pushes
//! inputs into as it makes them).
//!
//! Both run the crate's one side-by-side path, [`crate::many`] (what [`crate::hash_many`],
//! [`crate::keyed_hash_many`] and [`crate::derive_key_many`] run): an input of at most a chunk
//! occupies one lane, compressed a block a step, each lane with its own chunk state (the BLAKE3
//! paper, section 2.4 "Chunk state" and 2.5 "Root node": counter 0, `CHUNK_START` on its first
//! block, `CHUNK_END | ROOT` on its last, the last block's length and zero padding); a lane
//! takes the next input the step after its last block, so inputs of different block counts
//! never wait for each other and nothing is sorted or grouped by length first. An input longer
//! than a chunk is hashed one shot where it comes (the hasher's tree path), unchanged here.
//!
//! [`crate::lanes::compress_each`] uses scalar compression on AArch64. On x86-64
//! the engine selects AVX-512F, AVX2 or baseline SSE2.
//!
//! No allocation: a batch's scratch is fixed-size arrays on the stack; no recursion.

use core::fmt;

use crate::{DERIVE_KEY_MATERIAL, Engine, IV, KEYED_HASH, KeyWords, OUT_LEN, many, many_on, scrub, words_of};

/// The BLAKE3 mode a batch hashes in, its key with it. Debug output omits the
/// key. The variant is public. Callers own any copies of the key.
#[derive(Clone, Copy, Eq)]
pub enum Mode {
    /// [`crate::hash`]: the plain mode.
    Hash,
    /// [`crate::keyed_hash`] under this key.
    Keyed([u8; OUT_LEN]),
    /// [`crate::derive_key_with`] under this context key ([`crate::context_key`] of the
    /// context string, derived once by the caller).
    DeriveKey([u8; OUT_LEN]),
}

impl PartialEq for Mode {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Mode::Hash, Mode::Hash) => true,
            (Mode::Keyed(a), Mode::Keyed(b)) | (Mode::DeriveKey(a), Mode::DeriveKey(b)) => {
                let mut diff = 0u8;
                for (&left, &right) in a.iter().zip(b) {
                    diff |= core::hint::black_box(left ^ right);
                }
                core::hint::black_box(diff) == 0
            }
            (Mode::Hash, Mode::Keyed(_) | Mode::DeriveKey(_))
            | (Mode::Keyed(_), Mode::Hash | Mode::DeriveKey(_))
            | (Mode::DeriveKey(_), Mode::Hash | Mode::Keyed(_)) => false,
        }
    }
}

impl fmt::Debug for Mode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Mode::Hash => "Hash",
            Mode::Keyed(_) => "Keyed([redacted])",
            Mode::DeriveKey(_) => "DeriveKey([redacted])",
        })
    }
}

impl Mode {
    /// The key words and the mode's flag a compression of this mode starts from (the BLAKE3
    /// paper, section 2.3 "Modes": the IV for the plain mode, the key's words otherwise).
    pub(super) fn key_and_flags(&mut self) -> (KeyWords, u32) {
        let (bytes, flags) = match self {
            Mode::Hash => return (KeyWords(IV), 0),
            Mode::Keyed(key) => (key, KEYED_HASH),
            Mode::DeriveKey(key) => (key, DERIVE_KEY_MATERIAL),
        };
        let key = KeyWords(words_of(bytes));
        scrub(bytes, 0);
        (key, flags)
    }
}

/// [`many_checked`] was given a number of digest slots other than its number of inputs.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CountMismatch {
    /// The inputs given.
    pub inputs: usize,
    /// The digest slots given.
    pub digests: usize,
}

impl fmt::Display for CountMismatch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "blaze_blake3::many_checked: {} inputs but {} digest slots (one digest for each input)",
            self.inputs, self.digests
        )
    }
}

impl core::error::Error for CountMismatch {}

/// The digest of each of `inputs` in `mode`, into the same place of `out`, in the caller's
/// order: exactly the bytes the one-at-a-time entry of `mode` gives each input, at any lengths
/// (empty, a block, a chunk, many chunks, all different in one call). Refuses, writing nothing,
/// when `out` is not one slot an input.
pub fn many_checked(mut mode: Mode, inputs: &[&[u8]], out: &mut [[u8; OUT_LEN]]) -> Result<(), CountMismatch> {
    let (key, flags) = mode.key_and_flags();
    if inputs.len() != out.len() {
        return Err(CountMismatch { inputs: inputs.len(), digests: out.len() });
    }
    many(&key.0, flags, inputs, out);
    Ok(())
}

/// [`many_checked`] by `engine`: its degree's lanes (one at a time at [`crate::Degree::One`])
/// on its instructions, the same digests.
pub fn many_checked_on(
    engine: Engine,
    mut mode: Mode,
    inputs: &[&[u8]],
    out: &mut [[u8; OUT_LEN]],
) -> Result<(), CountMismatch> {
    let (key, flags) = mode.key_and_flags();
    if inputs.len() != out.len() {
        return Err(CountMismatch { inputs: inputs.len(), digests: out.len() });
    }
    many_on(engine, &key.0, flags, inputs, out);
    Ok(())
}

/// The inputs a [`Many`] holds by default before it hashes them: the outline's batch
/// (ZIR's FileItems digest batch), enough that the lanes idle at a call's end are few
/// beside its steps.
pub const MANY_DEFAULT: usize = 64;

/// A batcher of up to `N` inputs and the slots their digests go to: [`Many::push`] an input as
/// it is made; the batch is hashed side by side when it is full, on [`Many::finish`], and on
/// drop, so every pushed slot holds its input's digest once the batcher is gone, whatever the
/// flush points. The inputs and slots are borrowed for `'a`, so both outlive the batch and a
/// slot cannot be read before its digest is written (the borrow checker says so, not a
/// comment).
pub struct Many<'a, const N: usize = MANY_DEFAULT> {
    key: KeyWords,
    flags: u32,
    /// The pushed inputs not yet hashed: `inputs[..len]`.
    inputs: [&'a [u8]; N],
    /// Their digests' slots: `slots[..len]` are all `Some`.
    slots: [Option<&'a mut [u8; OUT_LEN]>; N],
    len: usize,
}

impl<'a, const N: usize> Many<'a, N> {
    /// An empty batcher hashing in `mode`.
    pub fn new(mut mode: Mode) -> Many<'a, N> {
        const { assert!(N > 0, "a batch holds at least one input") };
        let (key, flags) = mode.key_and_flags();
        Many { key, flags, inputs: [&[]; N], slots: [const { None }; N], len: 0 }
    }

    /// Adds `input`, its digest to go to `slot`; hashes the batch if this fills it.
    pub fn push(&mut self, input: &'a [u8], slot: &'a mut [u8; OUT_LEN]) {
        // Both arrays have N entries and flush resets len on the Nth push.
        if let Some((source, dest)) = self.inputs.get_mut(self.len).zip(self.slots.get_mut(self.len)) {
            *source = input;
            *dest = Some(slot);
            self.len += 1;
            if self.len == N {
                self.flush();
            }
        }
    }

    /// The inputs pushed and not yet hashed.
    pub fn pending(&self) -> usize {
        self.len
    }

    /// Hashes what is left and ends the batcher.
    pub fn finish(mut self) {
        self.flush();
    }

    /// Hashes `inputs[..len]` side by side and writes each digest to its slot.
    fn flush(&mut self) {
        let len = self.len;
        if len == 0 {
            return;
        }
        let mut digests = [[0u8; OUT_LEN]; N];
        if let Some((inputs, batch)) = self.inputs.get_mut(..len).zip(digests.get_mut(..len)) {
            many(&self.key.0, self.flags, inputs, batch);
            for (slot, digest) in self.slots.iter_mut().zip(batch.iter()) {
                if let Some(dest) = slot.take() {
                    *dest = *digest;
                }
            }
            if self.flags != 0 {
                scrub(batch, [0; OUT_LEN]);
            }
            inputs.fill(&[]);
            self.len = 0;
        }
    }
}

impl<const N: usize> Drop for Many<'_, N> {
    /// A batcher dropped without [`Many::finish`] still writes every pushed slot: no digest is
    /// quietly left unwritten.
    fn drop(&mut self) {
        self.flush();
    }
}
