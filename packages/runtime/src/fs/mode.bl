//! A file's permission bits set ([`Dir::set_mode`], std's `fs::set_permissions`) and one
//! path looked at itself ([`Dir::look`], std's `fs::symlink_metadata`), each by name and each
//! one effect of the driver's.
//!
//! - **The bits are a type.** [`FileMode`] holds the permission, set-id and sticky bits
//!   (`0o7777`) and nothing else: a file-type bit, or any bit above, is a [`ModeError`] when it
//!   is made, never passed to `chmod` to be masked or refused there.
//! - **Through a link.** On Unix `Effect::Mode` is `chmod`, which follows a symbolic link at
//!   the path to the file it points to (std's `set_permissions` does too).
//! - **Durability by name.** [`Dir::set_mode_synced`] waits for the file to reach the device
//!   (`Effect::SyncExisting` of its name: the inode's change goes with its bytes);
//!   [`Dir::set_mode_unsynced`] asks nothing of it, and [`Unsynced::Started`] begins the
//!   file's write-back, which a file system may or may not take the inode's change with
//!   (Linux's `sync_file_range` writes bytes only): it promises nothing a crash keeps.

use blaze_core::{Done, Effect};
use blaze_text::{Put, Show, Writes as _};

use super::{Dir, Durable, FsError, FsOp, Look, ReadWrite, Rights, Unsynced, barrier_wait, call, flush_wait, started, unexpected};
use crate::{cx::Cx, path::Path};

/// Permission bits (`0o777`), with the set-user-id, set-group-id and sticky bits (`0o7000`):
/// what a `chmod` sets, and nothing else.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct FileMode(u32);

/// [`FileMode::new`] was given bits above `0o7777`: a file's type, or no bit of a mode.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ModeError {
    /// The bits given.
    pub given: u32,
}

impl Show for ModeError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("blaze_runtime::fs FileMode::new: the bits 0o");
        put_octal(out, self.given);
        out.str(" go above 0o7777 (a file's type, or no bit of a mode)");
    }
}

/// `value` in octal, no prefix.
fn put_octal<P: Put + ?Sized>(out: &mut P, value: u32) {
    let mut digits = [0u8; 11];
    let mut at = digits.len();
    let mut rest = value;
    loop {
        at -= 1;
        digits[at] = b'0' + blaze_int::Cast::<u32, u8>::truncate(rest & 7);
        rest >>= 3;
        if rest == 0 {
            break;
        }
    }
    for &digit in &digits[at..] {
        out.byte(digit);
    }
}

impl FileMode {
    /// Read and write for the owner, read for the rest: what runtime makes a file with.
    pub const FILE: FileMode = FileMode(0o644);
    /// Read, write and run for the owner, read and run for the rest: an executable's.
    pub const EXECUTABLE: FileMode = FileMode(0o755);

    /// `bits` as a mode, or [`ModeError`] naming them when any is above `0o7777`. Free.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn new(bits: u32) -> Result<FileMode, ModeError> {
        if bits & !0o7777 != 0 {
            return Err(ModeError { given: bits });
        }
        Ok(FileMode(bits))
    }

    /// The bits, `0o7777` at most.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn bits(self) -> u32 {
        self.0
    }
}

/// What [`Dir::look`] saw at one path: its [`Look`], and its raw mode bits (type and
/// permission, as `lstat`'s `st_mode`; `0` when nothing is there).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LookAt {
    pub look: Look,
    pub mode: u32,
}

impl<P: Rights> Dir<P> {
    /// What `path` beneath this directory is, a symbolic link looked at itself and never
    /// followed (std's `fs::symlink_metadata`): one [`Dir::looks`], one effect
    /// (`Effect::Stamp`). Nothing there is [`EntryKind::Gone`](super::EntryKind::Gone), not an
    /// error; a driver's refusal is its [`FsError`]. A read: any rights may ask it.
    pub fn look(&self, cx: &Cx, path: &Path) -> Result<LookAt, FsError> {
        let looks = self.looks(cx, [path])?;
        match looks.get(0) {
            Some(look) => Ok(LookAt { look, mode: looks.mode(0) }),
            None => Err(FsError::new(
                FsOp::Stat,
                &self.beneath(path),
                super::FsKind::Answered(super::Answered::Other("missing stamp for one path".into())),
            )),
        }
    }
}

impl Dir<ReadWrite> {
    /// `path`'s permission bits set to `mode`, as durably as `durable` says
    /// ([`Dir::set_mode_unsynced`], ordering barrier, or [`Dir::set_mode_synced`], chosen at
    /// run time).
    pub fn set_mode(&self, cx: &Cx, path: &Path, mode: FileMode, durable: Durable) -> Result<(), FsError> {
        match durable {
            Durable::No => self.set_mode_unsynced(cx, path, mode, Unsynced::No),
            Durable::Started => self.set_mode_unsynced(cx, path, mode, Unsynced::Started),
            Durable::Barrier => {
                self.set_mode_unsynced(cx, path, mode, Unsynced::No)?;
                barrier_wait(&self.io, cx, FsOp::SetMode, &self.beneath(path))
            }
            Durable::Yes => self.set_mode_synced(cx, path, mode),
        }
    }

    /// `path`'s permission bits set to `mode` (`Effect::Mode`, one `chmod`; through a link at
    /// `path`), with nothing waited for: a crash may undo it. Nothing at `path` is the
    /// driver's refusal, naming it ([`FsKind::Driver`](super::FsKind::Driver)).
    pub fn set_mode_unsynced(&self, cx: &Cx, path: &Path, mode: FileMode, unsynced: Unsynced) -> Result<(), FsError> {
        let name = self.beneath(path);
        // clone: the effect's name, a refcount.
        let file = name.clone();
        match call(&self.io, cx, FsOp::SetMode, &name, |tag| Effect::Mode { file, mode: mode.bits(), tag })? {
            Done::Moded => {
                started(&self.io, &name, unsynced);
                Ok(())
            }
            done => Err(unexpected(FsOp::SetMode, &name, done)),
        }
    }

    /// `path`'s permission bits set to `mode`, then the file synced (`Effect::SyncExisting` of its
    /// name), waited for: a crash keeps the change. Refused as [`Dir::set_mode_unsynced`] is,
    /// and a sync's failure is its own error, after the bits were set.
    pub fn set_mode_synced(&self, cx: &Cx, path: &Path, mode: FileMode) -> Result<(), FsError> {
        self.set_mode_unsynced(cx, path, mode, Unsynced::No)?;
        flush_wait(&self.io, cx, FsOp::SetMode, &self.beneath(path))
    }
}

/// Known answers on the simulation: the bits set are the bits the disk holds, a mode with a
/// type bit is refused as it is made, a file not there is refused naming it, and a look at a
/// path with nothing there is gone, not an error.
#[cfg(test)]
mod tests {
    use core::time::Duration;

    use super::{FileMode, ModeError};
    use crate::{
        fs::{Content, Durable, EntryKind, FsOp, test_path as path},
        io::Io,
        mem::TASK_FRAME,
    };

    #[test]
    fn the_bits_set_are_the_bits_held() {
        let io = Io::sim(31);
        let Ok(cx) = io.cx(Duration::from_secs(600), TASK_FRAME) else { panic!("a test's root frame") };
        let Ok(fs) = io.need_fs() else { panic!("Io::sim offers fs") };
        let dir = fs.root();
        let at = path("run.sh");
        if dir.publish_synced(&cx, &at, Content::bytes(b"#!/bin/sh\n")).is_err() {
            panic!("the simulated disk takes a publish");
        }
        assert!(dir.set_mode_synced(&cx, &at, FileMode::EXECUTABLE).is_ok());
        assert_eq!(io.with_sim(|sim| sim.mode(at.name())), Some(Some(0o755)));
        assert!(dir.set_mode(&cx, &at, FileMode::FILE, Durable::No).is_ok());
        assert_eq!(io.with_sim(|sim| sim.mode(at.name())), Some(Some(0o644)));
        let missing = dir.set_mode_unsynced(&cx, &path("none"), FileMode::FILE, crate::fs::Unsynced::No);
        assert!(matches!(missing, Err(ref error) if error.op == FsOp::SetMode), "a file not there is refused by name");
    }

    #[test]
    fn a_type_bit_is_no_mode() {
        assert_eq!(FileMode::new(0o4755).map(FileMode::bits), Ok(0o4755));
        assert_eq!(FileMode::new(0o100644), Err(ModeError { given: 0o100644 }));
        let shown = std::format!("{}", blaze_text::Shown(ModeError { given: 0o100644 }));
        assert!(shown.contains("0o100644"), "the refusal names the bits: {shown}");
    }

    #[test]
    fn a_look_at_nothing_is_gone() {
        let io = Io::sim(32);
        let Ok(cx) = io.cx(Duration::from_secs(600), TASK_FRAME) else { panic!("a test's root frame") };
        let Ok(fs) = io.need_fs() else { panic!("Io::sim offers fs") };
        let dir = fs.root();
        let Ok(seen) = dir.look(&cx, &path("nothing")) else { panic!("a look is not refused for nothing there") };
        assert_eq!(seen.look.kind, EntryKind::Gone);
        if dir.publish_synced(&cx, &path("a"), Content::bytes(b"abc")).is_err() {
            panic!("the simulated disk takes a publish");
        }
        let Ok(seen) = dir.look(&cx, &path("a")) else { panic!("a look at a file") };
        assert_eq!((seen.look.kind, seen.look.len), (EntryKind::File, 3));
    }
}
