//! The requests in flight, as columns (docs/plan/design/bottom.md section 13): a slab of 32-byte [`Hot`]
//! records, what a completion reads (the kind, the tag, the progress, whose request it is),
//! and beside it by the same slot the buffer the request lends the kernel and the [`Cold`]
//! fields only its submission and its end read. A request is named by its slab handle, whose
//! bits are its completions' `user_data` (`super::data`): the generation in the high half, so a
//! completion of a request that ended never names the request now in its slot.
//!
//! Bytes per request: the hot record and the slab's 8 of generation and free list (40), the
//! buffer's `Vec` header (24), the cold record (88): 152, against the 170-odd bytes of the enum
//! it replaced, which every completion moved out of its slot and back. A completion reads the
//! 40 and, for a read or a send it ends, the 24: one cache line, two where a record straddles
//! one. A lookup is a bounds check, one compare of the generation and a load.
//!
//! The names requests on paths hand the kernel (and the `statx` and descriptor it reads or
//! writes beside them) are in [`Paths`], two arenas used in turn.

use std::{ffi::CStr, mem, os::fd::OwnedFd};

use blaze_mem::{Handle, MemError, Slab, Tag as MemTag};

use blaze_own::{AllocFailure, LenIdx as _, cap};

use crate::{FileName, Tag, region_alloc::RegionAlloc};

/// What a request is, the `u8` tag its [`Hot::kind`] dispatches on.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub(super) enum Kind {
    /// Into its buffer from [`Cold::at`], [`Hot::done`] of it read; [`Hot::of`] its kept file.
    /// With [`WHOLE`] the whole file, its buffer sized once the file is open. The kernel reads
    /// into the buffer's spare capacity, after its length, which counts what is read.
    Read,
    /// A read of a file no request keeps, from [`Cold::at`] into its buffer's spare capacity:
    /// the file named first opened through the ring to a descriptor of its own
    /// ([`Cold::fds`] 0), with [`WHOLE`] sized by its `fstat`, read, and closed as it ends. So
    /// a read sees the file at its name now, as [`crate::threads::Threads`] does, never one a
    /// descriptor kept from before a rename over it still names.
    Load,
    /// Its buffer at the end of its kept file ([`Hot::of`]).
    Append,
    /// [`crate::Effect::ReadInto`]: from [`Cold::at`] of its kept positional file ([`Hot::of`])
    /// into memory of the asker's, whose address and length are in [`Cold::names`] (the low
    /// half of the address in the first, the high in the second, the length in the third: it
    /// has no names), [`Hot::done`] of it read. With [`DIRECT`] its file bypasses the page
    /// cache, with [`IDLE`] it is read at idle priority.
    ReadInto,
    /// [`crate::Effect::WriteFrom`]: memory of the asker's, as a [`Kind::ReadInto`] names it,
    /// written at [`Cold::at`] of its kept positional file ([`Hot::of`]).
    WriteFrom,
    /// Its buffer at [`Cold::at`] of the file named first, opened into a slot of its own
    /// ([`Cold::slots`] 0) by the first link of its chain. Through the page cache, always:
    /// it waits for no device.
    WriteAt,
    /// Its kept file ([`Hot::of`]) synced.
    Sync,
    /// A whole file as one linked chain: its directory (named third) opened into slot 1 and
    /// the temporary (named first) made into slot 0, written, synced, renamed over the path
    /// (named second) and the directory synced. A short write asks the chain again from the
    /// write; one that fails after the temporary was made unlinks it.
    Write,
    /// The first name renamed over the second, linked after the opens of the directories of
    /// each (named third and fourth) and before their syncs.
    Rename,
    /// A kept file ([`Hot::of`]) opened through the ring, then its descriptor put in its slot
    /// of the table ([`Cold::slots`] 0), and the requests waiting for it asked.
    Open,
    /// Empties slot [`Hot::of`] of the table; its own completion is nobody's.
    Close,
    /// The file or empty directory named first unlinked.
    Remove,
    /// The first name linked as the second.
    Link,
    /// The second name made sharing the first's blocks: both opened through the ring
    /// ([`Cold::fds`]), then `FICLONE`.
    Clone,
    /// The file named first opened through the ring and mapped.
    Map,
    /// The `statx` of the name first, into the arena after its names.
    Stat,
    /// A read of a watch's events; [`Hot::of`] its watching.
    Watch,
    /// Stops the request whose `user_data` is [`Hot::of`]; its own completion is nobody's.
    Cancel,
    /// A poll of a spawn's pidfd; [`Hot::of`] the spawn, which keeps the pidfd open.
    Exit,
    /// A poll for `POLLPRI` of a PSI trigger armed on a memory pressure file ([`Cold::fds`]
    /// 0), asked again after each event until it is stopped; its buffer is the file's path, for
    /// the error that names it.
    Pressure,
    /// One of a spawn's output pipes ([`Cold::fds`] 0), read into its buffer until it ends;
    /// [`STDERR`] for the second.
    Output,
    /// A spawn's input, its buffer, written to its pipe ([`Cold::fds`] 0), closed when it ends.
    Input,
    /// A listen's multishot accept; [`Hot::of`] its listener.
    Accept,
    /// [`Hot::of`] its connecting, whose address the kernel reads until it completes.
    Connect,
    /// A connection's multishot receive into the ring of provided buffers; [`Hot::of`] the
    /// connection's bits.
    Recv,
    /// Its buffer sent on the connection [`Hot::of`]; with [`ZERO_COPY`], from the asker's
    /// pages, kept until the kernel's notification of each send says it read them.
    Send,
    Shutdown,
    /// A read of the eventfd work off the ring wakes it with, into the driver's one count.
    Wake,
}

/// Given to the kernel before the ring failed: kept where it is, never freed or asked again.
pub(super) const ABANDONED: u8 = 1 << 0;
/// A listen, or a watch of memory pressure, being stopped.
pub(super) const STOPPING: u8 = 1 << 1;
/// A read into or a write from memory of the asker's ([`Kind::ReadInto`], [`Kind::WriteFrom`])
/// that bypasses the page cache, and the open of its file ([`POSITIONAL`]): asked for by its
/// effect ([`crate::Cache::Bypassed`]), never chosen by the driver.
pub(super) const DIRECT: u8 = 1 << 2;
/// A [`Kind::Sync`] of the file's data alone ([`crate::Effect::Barrier`]: `IORING_FSYNC_DATASYNC`,
/// `fdatasync`), told as [`crate::Done::Ordered`] (the bit [`DIRECT`] is).
pub(super) const DATA: u8 = 1 << 2;
/// The output pipe read is the spawn's standard error.
pub(super) const STDERR: u8 = 1 << 3;
/// Its names are in the second of [`Paths`]' arenas.
pub(super) const SECOND: u8 = 1 << 4;
/// A send from the asker's pages (`IORING_OP_SEND_ZC`).
pub(super) const ZERO_COPY: u8 = 1 << 5;
/// A zero-copy send whose last result is in, ended once its notifications are.
pub(super) const FINISHED: u8 = 1 << 6;
/// A read of the whole file (a [`Kind::Read`]'s or a [`Kind::Load`]'s; the bit an output's
/// [`STDERR`] is).
pub(super) const WHOLE: u8 = 1 << 3;
/// A request on a path that makes the directories it is in where they are missing (the bit a
/// send's [`ZERO_COPY`] is).
pub(super) const MAKE: u8 = 1 << 5;
/// A request on a path whose missing directories were made once: a second `ENOENT` fails it.
pub(super) const MADE: u8 = 1 << 7;
/// A [`Kind::Write`] or a [`Kind::Rename`] that waits for no sync
/// ([`crate::Effect::WriteUnsynced`], [`crate::Effect::RenameUnsynced`]): each sync of its chain
/// is a no-op in its place, so the chain's links and results are as a synced one's (the bit
/// [`WHOLE`] is).
pub(super) const UNSYNCED: u8 = 1 << 3;
/// A [`Kind::Stat`] of a symbolic link itself, not followed ([`crate::Effect::Lstat`]; the bit
/// [`WHOLE`] is).
pub(super) const NO_FOLLOW: u8 = 1 << 3;
/// A [`Kind::Clone`] whose source is no regular file, failing with
/// [`crate::CLONE_OF_NO_FILE`] once its target is unlinked (the bit [`WHOLE`] is).
pub(super) const NOT_REGULAR: u8 = 1 << 3;

/// A [`Kind::Accept`] of a Unix listen: each connection accepted into a descriptor of the
/// process's table, not straight into a slot, as `SO_PEERCRED` is read through a descriptor;
/// its peer's uid checked (`crate::net::Listener::admit`, the decision every driver's accept
/// takes) before it is put in the driver's half of the table and handed to anyone, and one of
/// another user, or of a uid that cannot be read, closed unread (uring/flight.rs `admitted`;
/// the bit [`WHOLE`] is).
pub(super) const UNIX_PEER: u8 = 1 << 3;

/// A [`Kind::Open`] of a kept file for reads into and writes from memory at offsets
/// ([`Kind::ReadInto`], [`Kind::WriteFrom`]): opened without `O_APPEND`, which on Linux puts a
/// positional write at the end, and with [`DIRECT`] `O_DIRECT` (the bit [`WHOLE`] is).
pub(super) const POSITIONAL: u8 = 1 << 3;
/// A [`Kind::Open`] of a kept file for a sync or a barrier alone, of a name no request kept,
/// or ([`POSITIONAL`]) for reads into memory alone: `O_RDONLY`, as a file sealed read-only
/// refuses an open for writing (`Kept::read_only`; the bit [`FINISHED`] is).
pub(super) const READ_ONLY: u8 = 1 << 6;
/// A [`Kind::ReadInto`] at `IOPRIO_CLASS_IDLE` (the bit [`WHOLE`] is).
pub(super) const IDLE: u8 = 1 << 3;
/// A [`Kind::ReadInto`] that is one part of an [`crate::Effect::ReadMany`]: its tag is the
/// batch's, its part's index is in its cold record's `names[3]`, and its end is told to the
/// batch, not as a completion of its own (the bit [`SECOND`] is; a read has no path names).
pub(super) const PART: u8 = 1 << 4;
/// A [`Kind::Map`] of a range of the file, its offset in the cold record's `at` and its length
/// in `names[3]` (low half) and `names[4]` (high half) (the bit [`FINISHED`] and [`READ_ONLY`]
/// are, a send's and an open's).
pub(super) const RANGE: u8 = 1 << 6;

/// In [`Cold::slots`]: none.
pub(super) const NO_SLOT: u32 = u32::MAX;

/// The buffer of a request that lends the kernel none.
// alloc: none, an empty `Vec` holds no memory.
pub(super) const NO_BYTES: Vec<u8> = Vec::new();

/// What a completion reads of its request.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub(super) struct Hot {
    pub tag: Tag,
    /// Bytes read, written or sent so far.
    pub done: u64,
    /// Whose request it is: the bits of its kept file's, watching's, spawn's, listener's or
    /// connecting's handle, or its connection's [`crate::Conn`]; a cancel's target `user_data`.
    pub of: u64,
    pub kind: Kind,
    /// [`ABANDONED`], [`STOPPING`], [`DIRECT`], [`STDERR`], [`SECOND`], [`ZERO_COPY`],
    /// [`FINISHED`], [`WHOLE`], [`MAKE`], [`MADE`], [`NO_FOLLOW`] (a [`Kind::Stat`]'s) and
    /// [`NOT_REGULAR`] (a [`Kind::Clone`]'s). The last two share [`WHOLE`]'s (and [`STDERR`]'s)
    /// bit, read only for those kinds; [`READ_ONLY`] (a [`Kind::Open`]'s) shares
    /// [`FINISHED`]'s.
    pub flags: u8,
    /// The links asked of the kernel whose last completion is not in yet, a bit each.
    pub links: u8,
    /// The step of a path request, or the writability wait after an interrupted connect.
    pub phase: u8,
    /// Notifications of zero-copy sends the kernel still owes it: one per send asked, so a
    /// send cut short many times owes many at once.
    pub notifs: u16,
}

const _: () = assert!(size_of::<Hot>() == 32);

impl Hot {
    pub(super) const fn new(tag: Tag, kind: Kind, of: u64) -> Hot {
        Hot { tag, done: 0, of, kind, flags: 0, links: 0, phase: 0, notifs: 0 }
    }
}

/// What only a request's submission and its end read. The kernel reads and writes none of it:
/// what it is handed by address is in the request's arena of [`Paths`].
pub(super) struct Cold {
    /// The offset of a read or a write at one, the length a truncate cuts to; for a request
    /// making directories, how far into its path they are made; for a whole file's write
    /// unlinking its temporary, why it failed.
    pub at: u64,
    /// The descriptors it owns, closed when it ends: a spawn's pipe, a clone's two files, a
    /// map's file, a kept file's until it is put in the table.
    pub fds: [Option<OwnedFd>; 2],
    /// The slots of the table its opens put files in, each emptied through the ring as it ends.
    pub slots: [u32; 2],
    /// Which of [`Cold::slots`] an open filled.
    pub opened: [bool; 2],
    /// Where each of its NUL-terminated names starts in its arena of [`Paths`]; the fifth is a
    /// directory being made, or the bytes the kernel writes or reads beside the names (a
    /// `statx`, a descriptor to put in the table).
    pub names: [u32; 5],
    /// The results of its chain's links, by link. A zero-copy send keeps in the first why it
    /// failed (an errno; 0 for none) until its notifications are in.
    pub results: [i32; LINKS],
    /// The name a whole file's write makes another file, forgotten as it ends.
    pub file: Option<FileName>,
}

/// The most links a request's chain has: a whole file's write's two opens, write, sync,
/// rename and sync of its directory.
pub(super) const LINKS: usize = 6;

const _: () = assert!(size_of::<Cold>() == 88);

impl Cold {
    pub(super) const EMPTY: Cold = Cold {
        at: 0,
        fds: [None, None],
        slots: [NO_SLOT; 2],
        opened: [false; 2],
        names: [0; 5],
        results: [0; LINKS],
        file: None,
    };
}

pub(super) type Id = Handle<Hot>;

/// The requests in flight or waiting, in columns by slot. The columns are in reserved memory
/// that never moves, so a buffer's header and a cold record stay where the kernel was told
/// they are until the request ends.
pub(super) struct Ops {
    hot: Slab<Hot>,
    bufs: cap::Vec<Vec<u8>>,
    buf_alloc: RegionAlloc,
    cold: cap::Vec<Cold>,
    cold_alloc: RegionAlloc,
}

impl Drop for Ops {
    fn drop(&mut self) {
        self.buf_alloc.release(&mut self.bufs);
        self.cold_alloc.release(&mut self.cold);
    }
}

impl Ops {
    pub(super) fn new(max: u32) -> Result<Ops, MemError> {
        Ok(Ops {
            hot: Slab::new(max, MemTag::Io)?,
            buf_alloc: RegionAlloc::for_array::<Vec<u8>>(max.to_usize(), MemTag::Io)?,
            cold_alloc: RegionAlloc::for_array::<Cold>(max.to_usize(), MemTag::Io)?,
            bufs: cap::Vec::new(),
            cold: cap::Vec::new(),
        })
    }

    pub(super) fn insert(&mut self, hot: Hot, buf: Vec<u8>, cold: Cold) -> Id {
        let id = self.hot.insert(hot);
        let at = id.index().to_usize();
        // A slab grows by one slot at a time, so a new slot is the columns' next.
        if let (Some(bytes), Some(record)) = (self.bufs.get_mut(at), self.cold.get_mut(at)) {
            *bytes = buf;
            *record = cold;
        } else {
            self.buf_alloc.push_or_fail(&mut self.bufs, buf);
            self.cold_alloc.push_or_fail(&mut self.cold, cold);
        }
        id
    }

    #[inline]
    pub(super) fn get(&self, id: Id) -> Option<&Hot> {
        self.hot.get(id)
    }

    #[inline]
    pub(super) fn get_mut(&mut self, id: Id) -> Option<&mut Hot> {
        self.hot.get_mut(id)
    }

    pub(super) fn contains(&self, id: Id) -> bool {
        self.hot.contains(id)
    }

    /// How many operations are in flight: what the tests compare with their model.
    #[cfg(test)]
    pub(super) fn len(&self) -> usize {
        self.hot.len()
    }

    pub(super) fn is_empty(&self) -> bool {
        self.hot.is_empty()
    }

    /// The buffer of `id`, which is in flight.
    #[inline]
    pub(super) fn buf(&self, id: Id) -> Option<&Vec<u8>> {
        self.hot.get(id)?;
        self.bufs.get(id.index().to_usize())
    }

    #[inline]
    pub(super) fn buf_mut(&mut self, id: Id) -> Option<&mut Vec<u8>> {
        self.hot.get(id)?;
        self.bufs.get_mut(id.index().to_usize())
    }

    #[inline]
    pub(super) fn cold(&self, id: Id) -> Option<&Cold> {
        self.hot.get(id)?;
        self.cold.get(id.index().to_usize())
    }

    #[inline]
    pub(super) fn cold_mut(&mut self, id: Id) -> Option<&mut Cold> {
        self.hot.get(id)?;
        self.cold.get_mut(id.index().to_usize())
    }

    /// `id` taken out with its buffer and cold record; every handle to it is stale from now on.
    pub(super) fn remove(&mut self, id: Id) -> Option<(Hot, Vec<u8>, Cold)> {
        let at = id.index().to_usize();
        let (buf, cold) = (self.bufs.get_mut(at)?, self.cold.get_mut(at)?);
        let hot = self.hot.remove(id)?;
        Some((hot, mem::take(buf), mem::replace(cold, Cold::EMPTY)))
    }

    pub(super) fn iter(&self) -> impl Iterator<Item = (Id, &Hot)> {
        self.hot.iter()
    }

    pub(super) fn iter_mut(&mut self) -> impl Iterator<Item = (Id, &mut Hot)> {
        self.hot.iter_mut()
    }
}

/// The names in flight, NUL-terminated, in two arenas of reserved memory used in turn: names
/// go into the current one; once it holds [`TURN`] bytes and no request holds a name of the
/// other, the other is emptied and becomes current. An arena no request holds a name of is
/// emptied as it is next used, so a driver whose writes come and go reuses its first pages.
/// An arena never moves as it grows, so a name stays where the kernel was told it is.
pub(super) struct Paths {
    arenas: [cap::Vec<u8>; 2],
    allocs: [RegionAlloc; 2],
    /// Requests holding names of each.
    live: [u32; 2],
    current: u8,
}

/// The most bytes of names an arena holds: a write's two names are at most `2 * PATH_MAX`,
/// so this is 8192 writes' at the longest and some 300 000 at a typical 200 bytes.
const NAMES: usize = 64 << 20;
/// An arena's size past which the next names go into the other, once it is free.
const TURN: usize = 1 << 20;

impl Drop for Paths {
    fn drop(&mut self) {
        for (alloc, bytes) in self.allocs.iter().zip(&mut self.arenas) {
            alloc.release(bytes);
        }
    }
}

/// A request may append bytes and roll back its own tail. Existing bytes can
/// contain a statx result still being written by the kernel.
pub(super) struct PathsArena<'a> {
    bytes: &'a mut cap::Vec<u8>,
    alloc: &'a RegionAlloc,
    start: usize,
}

impl PathsArena<'_> {
    pub(super) fn len(&self) -> usize {
        self.bytes.len()
    }

    pub(super) fn extend(&mut self, bytes: &[u8]) -> Result<(), AllocFailure> {
        self.alloc.extend(self.bytes, bytes)
    }

    pub(super) fn rollback(&mut self) {
        self.bytes.truncate(self.start);
    }
}

impl Paths {
    pub(super) fn new() -> Result<Paths, MemError> {
        Ok(Paths {
            allocs: [
                RegionAlloc::for_array::<u8>(NAMES, MemTag::Io)?,
                RegionAlloc::for_array::<u8>(NAMES, MemTag::Io)?,
            ],
            arenas: [cap::Vec::new(), cap::Vec::new()],
            live: [0; 2],
            current: 0,
        })
    }

    /// The arena the next names go into.
    pub(super) fn begin(&mut self) -> u8 {
        let [a, b] = &mut self.arenas;
        let [first, second] = self.live;
        let (now, other, held, other_held) =
            if self.current == 0 { (a, b, first, second) } else { (b, a, second, first) };
        if held == 0 {
            now.clear();
        } else if now.len() >= TURN && other_held == 0 {
            other.clear();
            self.current ^= 1;
        }
        self.current
    }

    /// The arena names are pushed into. Never read as a slice: the kernel writes into bytes of
    /// it (a request's `statx`) while other requests' names are read.
    pub(super) fn arena(&mut self, arena: u8) -> PathsArena<'_> {
        let [a, b] = &mut self.arenas;
        let [first, second] = &self.allocs;
        let (bytes, alloc) = if arena == 0 { (a, first) } else { (b, second) };
        PathsArena { start: bytes.len(), bytes, alloc }
    }

    /// The address of byte `at` of `arena`, which is below its length.
    pub(super) fn at(&self, arena: u8, at: u32) -> Option<*mut u8> {
        let bytes = self.arenas.get(usize::from(arena))?;
        let at = at.to_usize();
        if at >= bytes.len() {
            return None;
        }
        // SAFETY: the byte is in the initialized prefix. Growth commits in place,
        // and no reference to other requests' bytes is formed.
        Some(unsafe { bytes.as_ptr().cast_mut().add(at) })
    }

    /// The NUL-terminated name at `at` of `arena`, which a request put there.
    ///
    /// # Safety
    ///
    /// `at` starts a name pushed NUL-terminated (`push_c` and the like) into `arena` by a
    /// request that still holds it, never a `statx` room: the scan runs to the first NUL, so
    /// from anywhere else it could run into bytes the kernel is writing, or past the arena.
    pub(super) unsafe fn name(&self, arena: u8, at: u32) -> Option<&CStr> {
        // SAFETY: as the caller says, `at` starts a NUL-terminated name the arena keeps until
        // its request ends (it is cleared only once none holds it); the kernel only reads
        // names, so nothing writes the bytes scanned while this borrows them.
        Some(unsafe { CStr::from_ptr(self.at(arena, at)?.cast()) })
    }

    /// A request holds names of `arena` until [`Paths::release`].
    pub(super) fn hold(&mut self, arena: u8) {
        let [a, b] = &mut self.live;
        let live = if arena == 0 { a } else { b };
        *live = live.saturating_add(1);
    }

    pub(super) fn release(&mut self, arena: u8) {
        let [a, b] = &mut self.live;
        let live = if arena == 0 { a } else { b };
        *live = live.saturating_sub(1);
    }

    /// Requests holding names, in each arena.
    #[cfg(test)]
    pub(super) fn held(&self) -> [u32; 2] {
        self.live
    }
}

/// Which of [`Paths`]' arenas a request's [`Hot::flags`] name.
pub(super) fn arena_of(hot: &Hot) -> u8 {
    u8::from(hot.flags & SECOND != 0)
}

#[cfg(test)]
mod tests {
    use blaze_hash::{FixedState, Map, MapOpts};
    use std::alloc::Global;

    use super::{Cold, Hot, Id, Kind, Ops, Paths, TURN, Tag};
    use crate::{ok, some};

    /// The columns hold what was put in a slot, with the hot record, and a removed slot's
    /// buffer and cold record go with it, over random starts and ends of many seeds.
    #[test]
    fn columns_move_with_their_slot() {
        for seed in 0..32 {
            let mut rng = crate::sim::Rng::new(seed);
            let mut ops = ok(Ops::new(1 << 12));
            let mut model: Map<u64, (Id, u64, Vec<u8>, u64), FixedState, Global> =
                Map::new(MapOpts { hasher: FixedState, alloc: Global, capacity: None });
            for next in 0..2_000u64 {
                if model.is_empty() || (model.len() < 128 && rng.below(3) != 0) {
                    let bytes = next.to_le_bytes().to_vec();
                    let cold = Cold { at: next * 3, ..Cold::EMPTY };
                    let id =
                        ops.insert(Hot::new(Tag(next), Kind::Read, next * 5), bytes.clone(), cold);
                    model.insert(next, (id, next * 5, bytes, next * 3));
                } else {
                    let index = ok(usize::try_from(rng.below(crate::wide_len(model.len()))));
                    let key = *some(model.keys().nth(index));
                    let (id, of, bytes, at) = some(model.remove(&key));
                    let (hot, buf, cold) = some(ops.remove(id));
                    assert_eq!((hot.tag, hot.of, buf, cold.at), (Tag(key), of, bytes, at));
                    assert!(ops.get(id).is_none() && ops.remove(id).is_none());
                }
                assert_eq!(ops.len(), model.len());
            }
            for (key, (id, of, bytes, at)) in &model {
                let hot = some(ops.get(*id));
                assert_eq!(
                    (hot.tag, hot.of, ops.buf(*id), ops.cold(*id).map(|cold| cold.at)),
                    (Tag(*key), *of, Some(bytes), Some(*at))
                );
            }
        }
    }

    /// An arena is emptied once no request holds its names, and new names go to the other
    /// once the current one is past its turn and the other is free.
    #[test]
    fn names_take_turns() {
        let mut names = ok(Paths::new());
        let first = names.begin();
        ok(names.arena(first).extend(b"a\0"));
        names.hold(first);
        let start = some(names.at(first, 0));
        assert!(names.at(first, 2).is_none());
        assert_eq!(names.begin(), first);
        ok(names.arena(first).extend(&[1; TURN]));
        assert_eq!(names.at(first, 0), Some(start), "growth moved a live name");
        let second = names.begin();
        assert_ne!(first, second, "past its turn, with the other free");
        assert_eq!(names.arena(second).len(), 0);
        ok(names.arena(second).extend(b"a\0"));
        names.hold(second);
        assert_eq!(names.begin(), second, "the first is still held");
        names.release(first);
        names.release(second);
        assert_eq!(names.held(), [0, 0]);
        let again = names.begin();
        assert_eq!(names.arena(again).len(), 0, "nothing held: emptied as it is next used");
    }
}
