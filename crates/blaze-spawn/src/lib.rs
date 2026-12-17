//! The spawn seam as records (READINESS.md section 1a, pieces S1, S2 and the type of S5).
//!
//! A build step's spawned command is a [`SpawnRequest`]: the step's key (which seeds the guest's
//! clock and randomness), the guest's personality and declared machine, the identity of its
//! userland, the program and the further tools it may start as pinned bytes, its arguments, its
//! WHOLE environment sorted, its guest working folder, its stdin, its read grant by content, its
//! writable folders and the files already in them. Nothing in it names the host: no host path, no
//! time, no process id. Its key is the BLAKE3 of one canonical encoding, so two builders of one
//! step ask the same question in the same bytes (rules 21, 25).
//!
//! The sandbox's reply is a [`SpawnAnswer`]: status, stdout, stderr, the files written or removed
//! sorted by path, and the read list (`Read`, `Miss`, `List`) sorted and once. Both records have
//! one encoding each, and decoding refuses anything not canonical: a record is canonical or it is
//! refused, never repaired.
//!
//! The strategy that answers is an [`Executor`] value chosen once per command by its setting
//! (rule 78); [`Off`] is the one used when no sandbox runs on this machine, and it refuses every
//! spawn by name ([`SpawnRefused::NoSandbox`]): a spawned command never runs natively (rule 3).

#![no_std]
#![forbid(unsafe_code)]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![deny(blaze::std_use)]

pub mod answer;
/// The digests a request and an answer hold: one home for the proc-macro route and the sandbox.
pub mod digest;
pub mod executor;
pub mod guarded;
/// Kernel-less AArch64 EL1 exception vector table and boot trampoline.
pub mod el1_stub;
/// Pure `#![no_std]` `#![blaze::sans_io]` AArch64 ELF64 loader and initial Linux stack builder.
pub mod elf64;
/// Linux AArch64 (`asm-generic/unistd.h`) ABI syscall table, errno, and struct layouts.
pub mod linux_abi;
/// Kernel-less EL0 Linux AArch64 syscall state machine (`LinuxSentry`), COW snapshots, and `SimGuest`.
pub mod linux_sentry;
/// V8-ready COW/lazy virtual memory, COW overlay VFS, descriptors, and zero-trust virtual sockets.
pub mod linux_vm;
pub mod request;
/// Unified deterministic hypervisor Sentry core (`hvbox` macOS + KVM Linux + WHPX Windows) and pooled RPCs.
pub mod sentry;
/// Thin Windows Hypervisor Platform (`WHPX`) driver for [`LinuxSentry`] over `blaze-sys::windows::whpx`.
#[cfg(target_os = "windows")]
pub mod hv_windows_whpx;

#[cfg(test)]
mod linux_sentry_tests;
#[cfg(test)]
mod sentry_tests;
#[cfg(test)]
mod tests;

pub use answer::{AnswerError, Seen, SpawnAnswer, Status, Written};
pub use digest::{TreeError, file_digest, tree_digest};
pub use executor::{Executor, Files, NoSandbox, Off, SpawnRefused};
pub use linux_sentry::{
    LinuxSentry, LinuxSentryError, LinuxSentryOpts, SentryEffect, SentrySnapshot, SimGuest,
    TrapInput,
};
pub use linux_vm::{Aarch64Regs, NetOp, NetPolicy, NetReply, SocketId};
pub use request::{
    Input, MACHINE_V1, Machine, Personality, RequestError, SpawnRequest, Tool, fixed_env,
};

use core::fmt;

use blaze_ids::{ContentId, Hasher};
use blaze_own::cap::Vec;
use blaze_own::{Alloc, AllocFailure};

use guarded::GuardedVec;

/// Why a canonical record could not be decoded.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Malformed {
    /// The caller's allocator could not hold the decoded record.
    Allocation(AllocFailure),
    /// The first eight bytes are not the record's layout word (they are given, little-endian).
    Layout(u64),
    /// The bytes end inside a field that starts at this offset.
    EndsAt(usize),
    /// A string field is not UTF-8.
    NotUtf8 { field: &'static str },
    /// A list that must be strictly sorted (and so once each) is not.
    Unsorted { field: &'static str },
    /// This many bytes follow the record's last field.
    Trailing(usize),
    /// A field holds a value no canonical record holds: a tag outside its enum, a path that is
    /// not absolute or holds `..` or a NUL, an environment without the fixed entries. Added by the
    /// writer beside the planner's five variants: a form not handled is refused by name (rule 3).
    NotCanonical { field: &'static str },
}

impl fmt::Display for Malformed {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Malformed::Allocation(why) => write!(f, "allocating a decoded spawn record: {why}"),
            Malformed::Layout(word) => {
                write!(f, "a spawn record starts with layout word {word:#018x}, not one blaze-spawn writes")
            }
            Malformed::EndsAt(at) => write!(f, "a spawn record ends inside its field at byte {at}"),
            Malformed::NotUtf8 { field } => write!(f, "a spawn record's `{field}` is not UTF-8"),
            Malformed::Unsorted { field } => {
                write!(f, "a spawn record's `{field}` is not sorted once by its key: a record is canonical or refused")
            }
            Malformed::Trailing(n) => write!(f, "a spawn record has {n} bytes after its last field"),
            Malformed::NotCanonical { field } => {
                write!(f, "a spawn record's `{field}` holds a value no canonical record holds")
            }
        }
    }
}

impl core::error::Error for Malformed {}

/// Hash records directly, without allocating a second copy of the payload.
pub(crate) trait RecordBytes {
    fn append_bytes(&mut self, bytes: &[u8]);
}

impl RecordBytes for Hasher {
    fn append_bytes(&mut self, bytes: &[u8]) {
        self.update(bytes);
    }
}

/// Each transaction owns only the suffix appended to its caller's buffer.
pub(crate) struct RecordAppend<'o, 'a> {
    out: &'o mut GuardedVec<'a, u8>,
    failure: Option<AllocFailure>,
}

impl RecordBytes for RecordAppend<'_, '_> {
    fn append_bytes(&mut self, bytes: &[u8]) {
        if self.failure.is_some() {
            return;
        }
        if let Err(why) = self.out.try_extend_from_slice(bytes) {
            self.failure = Some(why);
        }
    }
}

pub(crate) fn append_record(
    out: &mut GuardedVec<'_, u8>,
    write: impl FnOnce(&mut RecordAppend<'_, '_>),
) -> Result<(), AllocFailure> {
    let start = out.len();
    let mut sink = RecordAppend { out, failure: None };
    write(&mut sink);
    if let Some(why) = sink.failure {
        sink.out.truncate(start);
        return Err(why);
    }
    Ok(())
}

// The proc-macro record cache supplies its own output buffer.
impl RecordBytes for (&mut Vec<u8>, Alloc<'_>) {
    fn append_bytes(&mut self, bytes: &[u8]) {
        with alloc = self.1 { self.0.extend_from_slice(bytes) }
    }
}

/// The writer half of the one encoding: numbers little-endian, a string or byte list as a `u32`
/// length then its bytes, a list as a `u32` count then its items, a content id as its 32 bytes.
pub(crate) struct Put<'o, O: RecordBytes> {
    target: RecordTarget<'o, O>,
}

enum RecordTarget<'o, O> {
    Preflight(Option<&'static str>),
    Canonical(&'o mut O),
    Oversized(&'o mut Hasher),
}

impl<O: RecordBytes> Put<'_, O> {
    /// All callers replay immutable fields. Check widths before emitting a header.
    /// Callers can mutate fields after construction. An oversized record gets an
    /// invalid layout and a fingerprint so truncation can neither make it decode
    /// nor make it alias another request.
    pub(crate) fn record(out: &mut O, write: impl Fn(&mut Put<'_, O>)) {
        let mut check = Put { target: RecordTarget::Preflight(None) };
        write(&mut check);
        if let RecordTarget::Preflight(Some(field)) = check.target {
            let mut hash = Hasher::new("blaze oversized spawn record 1");
            write(&mut Put { target: RecordTarget::Oversized(&mut hash) });
            out.append_bytes(b"bzspbad1");
            out.append_bytes(&hash.finish().0);
            out.append_bytes(field.as_bytes());
        } else {
            write(&mut Put { target: RecordTarget::Canonical(out) });
        }
    }

    fn append(&mut self, bytes: &[u8]) {
        match &mut self.target {
            RecordTarget::Preflight(_) => {}
            RecordTarget::Canonical(out) => out.append_bytes(bytes),
            RecordTarget::Oversized(hash) => hash.append_bytes(bytes),
        }
    }

    pub(crate) fn u8(&mut self, value: u8) {
        self.append(&[value]);
    }

    pub(crate) fn u16(&mut self, value: u16) {
        self.append(&value.to_le_bytes());
    }

    pub(crate) fn u32(&mut self, value: u32) {
        self.append(&value.to_le_bytes());
    }

    pub(crate) fn i32(&mut self, value: i32) {
        self.append(&value.to_le_bytes());
    }

    pub(crate) fn u64(&mut self, value: u64) {
        self.append(&value.to_le_bytes());
    }

    pub(crate) fn id(&mut self, id: &ContentId) {
        self.append(&id.0);
    }

    pub(crate) fn raw32(&mut self, bytes: &[u8; 32]) {
        self.append(bytes);
    }

    /// Oversized records use wide lengths only in their rejection fingerprint.
    pub(crate) fn count(&mut self, len: usize, field: &'static str) {
        if let RecordTarget::Oversized(hash) = &mut self.target {
            hash.append_bytes(&len.to_le_bytes());
            return;
        }
        match u32::try_from(len) {
            Ok(n) => self.u32(n),
            Err(_) => self.target = RecordTarget::Preflight(Some(field)),
        }
    }

    pub(crate) fn bytes(&mut self, bytes: &[u8], field: &'static str) {
        self.count(bytes.len(), field);
        self.append(bytes);
    }

    pub(crate) fn str(&mut self, text: &str, field: &'static str) {
        self.bytes(text.as_bytes(), field);
    }
}

/// The reader half: every read names the offset it started at when the bytes run out.
pub(crate) struct Take<'b> {
    pub(crate) bytes: &'b [u8],
    pub(crate) at: usize,
}

impl<'b> Take<'b> {
    pub(crate) fn new(bytes: &'b [u8]) -> Take<'b> {
        Take { bytes, at: 0 }
    }

    pub(crate) fn slice(&mut self, len: usize) -> Result<&'b [u8], Malformed> {
        let start = self.at;
        let Some(end) = start.checked_add(len) else {
            return Err(Malformed::EndsAt(start));
        };
        let Some(slice) = self.bytes.get(start..end) else {
            return Err(Malformed::EndsAt(start));
        };
        self.at = end;
        Ok(slice)
    }

    pub(crate) fn array<const N: usize>(&mut self) -> Result<[u8; N], Malformed> {
        let start = self.at;
        let slice = self.slice(N)?;
        let Ok(array) = <[u8; N]>::try_from(slice) else {
            return Err(Malformed::EndsAt(start));
        };
        Ok(array)
    }

    pub(crate) fn u8(&mut self) -> Result<u8, Malformed> {
        let [byte] = self.array::<1>()?;
        Ok(byte)
    }

    pub(crate) fn u16(&mut self) -> Result<u16, Malformed> {
        Ok(u16::from_le_bytes(self.array()?))
    }

    pub(crate) fn u32(&mut self) -> Result<u32, Malformed> {
        Ok(u32::from_le_bytes(self.array()?))
    }

    pub(crate) fn i32(&mut self) -> Result<i32, Malformed> {
        Ok(i32::from_le_bytes(self.array()?))
    }

    pub(crate) fn u64(&mut self) -> Result<u64, Malformed> {
        Ok(u64::from_le_bytes(self.array()?))
    }

    pub(crate) fn id(&mut self) -> Result<ContentId, Malformed> {
        Ok(ContentId(self.array()?))
    }

    /// Every list item includes at least a four-byte length. Reject impossible
    /// counts before copying even the first item.
    pub(crate) fn count(&mut self) -> Result<u32, Malformed> {
        let start = self.at;
        let count = self.u32()?;
        let remaining = self.bytes.len().checked_sub(self.at).ok_or(Malformed::EndsAt(start))?;
        let Ok(items) = usize::try_from(count) else { return Err(Malformed::EndsAt(start)) };
        if items > remaining / 4 {
            return Err(Malformed::EndsAt(start));
        }
        Ok(count)
    }

    /// Decode directly into the externally owned record field. Never reserve an
    /// untrusted count or copy the items through a second list.
    fn record_list<T>(
        &mut self,
        items: &mut Vec<T>,
        mut item: impl FnMut(&mut Self) -> Result<T, Malformed>,
    ) -> Result<(), Malformed> using alloc: Alloc<'_> {
        for _ in 0..self.count()? {
            // Acquire a slot before the decoder hands us an owned linear value.
            // The callback cannot touch this vector, so push cannot grow it.
            items.try_reserve(1).map_err(Malformed::Allocation)?;
            items.push(item(self)?);
        }
        Ok(())
    }

    pub(crate) fn bytes(&mut self) -> Result<&'b [u8], Malformed> {
        let len = self.u32()?;
        let Ok(len) = usize::try_from(len) else { return Err(Malformed::EndsAt(self.at)) };
        self.slice(len)
    }

    pub(crate) fn str(&mut self, field: &'static str) -> Result<&'b str, Malformed> {
        let bytes = self.bytes()?;
        let Ok(text) = core::str::from_utf8(bytes) else { return Err(Malformed::NotUtf8 { field }) };
        Ok(text)
    }

    /// The end: anything after the last field is refused.
    pub(crate) fn end(&self) -> Result<(), Malformed> {
        let left = self.bytes.len().checked_sub(self.at).ok_or(Malformed::EndsAt(self.at))?;
        if left != 0 {
            return Err(Malformed::Trailing(left));
        }
        Ok(())
    }
}

/// A guest path as every record holds it: absolute, no `..` component, no NUL.
pub(crate) fn guest_path_ok(path: &str) -> bool {
    path.starts_with('/') && !path.contains('\0') && !path.split('/').any(|part| part == "..")
}

#[cfg(test)]
#[test]
fn list_count_must_fit_the_remaining_record() {
    assert_eq!(Take::new(&[1, 0, 0, 0, 0, 0, 0, 0]).count(), Ok(1));
    assert_eq!(Take::new(&[1, 0, 0, 0, 0, 0, 0]).count(), Err(Malformed::EndsAt(0)));
    assert_eq!(Take::new(&u32::MAX.to_le_bytes()).count(), Err(Malformed::EndsAt(0)));
}

#[cfg(all(test, target_pointer_width = "64"))]
#[test]
fn oversized_counts_cannot_alias_or_decode_as_canonical_records() {
    let alloc = blaze_own::testing::heap().alloc();
    let mut first = GuardedVec::new_in(alloc);
    let mut second = GuardedVec::new_in(alloc);
    append_record(&mut first, |sink| Put::record(sink, |put| put.count(usize::MAX, "args"))).unwrap();
    append_record(&mut second, |sink| Put::record(sink, |put| put.count(usize::MAX - 1, "args"))).unwrap();
    assert!(first.as_slice().starts_with(b"bzspbad1"));
    assert_ne!(first, second);
}

#[cfg(test)]
#[test]
fn refused_append_restores_prefix_and_stops_growing() {
    let owner = blaze_own::Erased::new(blaze_own::testing::FailAt::never(blaze_own::testing::heap().alloc()));
    let mut out = GuardedVec::new_in(owner.handle());
    out.try_reserve(16).unwrap();
    out.try_extend_from_slice(b"prefix").unwrap();
    let before = owner.inner().seen();
    owner.inner().fail_at(before);
    let result = append_record(&mut out, |sink| {
        sink.append_bytes(b"header");
        sink.append_bytes(&[1; 1024]);
        sink.append_bytes(&[2; 2048]);
    });
    assert!(result.is_err());
    assert_eq!(out.as_slice(), b"prefix");
    assert_eq!(owner.inner().seen(), before + 1);
}
