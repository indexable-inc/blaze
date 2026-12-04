// A whole file mapped read-only: its bytes read in place, nothing copied to the heap.

use blaze_core::{Done, Effect, Extent, FileName, MapAdvice, Mapping};

use super::{Dir, FsError, FsOp, Rights, call, driver_error, unexpected};
use crate::{cx::Cx, path::Path};

/// A file mapped read-only into memory (`Dir::open_map_read`, `Dir::map_read_advised`), carrying
/// its [`FileName`] so [`MapRead::advise`] (`madvise` on Unix) reports errors as typed
/// [`FsError`]s without exposing `std::io::Error`.
#[derive(Clone, Debug)] // clone: refcount over Mapping + FileName
pub struct MapRead {
    mapping: Mapping,
    name: FileName,
}

impl blaze_own::Share for MapRead {}

impl PartialEq for MapRead {
    fn eq(&self, other: &MapRead) -> bool {
        self.bytes() == other.bytes()
    }
}

impl Eq for MapRead {}

impl AsRef<[u8]> for MapRead {
    fn as_ref(&self) -> &[u8] {
        self.bytes()
    }
}

impl MapRead {
    /// Wraps an already-mapped [`Mapping`] with the file name it was mapped from.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn new(name: FileName, mapping: Mapping) -> MapRead {
        MapRead { mapping, name }
    }

    /// The mapped file's name under the driver's root.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn name(&self) -> &FileName {
        &self.name
    }

    /// The bytes of the mapped extent.
    pub fn bytes(&self) -> &[u8] {
        self.mapping.bytes()
    }

    /// The byte length of the mapped extent.
    pub fn len(&self) -> usize {
        self.mapping.bytes().len()
    }

    /// Whether the mapped extent is empty.
    pub fn is_empty(&self) -> bool {
        self.mapping.bytes().is_empty()
    }

    /// Bytes mapped before the first byte of [`MapRead::bytes`] to satisfy page granularity.
    pub fn slack(&self) -> usize {
        self.mapping.slack()
    }

    /// Whether `other` shares the same underlying mapping allocation.
    pub fn same(&self, other: &MapRead) -> bool {
        self.mapping.same(&other.mapping)
    }

    /// The underlying [`Mapping`].
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn mapping(&self) -> &Mapping {
        &self.mapping
    }

    /// Consumes this wrapper and returns the underlying [`Mapping`].
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn into_mapping(self) -> Mapping {
        self.mapping
    }

    /// Advises the kernel about how this mapping will be accessed (`madvise` on Unix:
    /// [`MapAdvice::Normal`], [`MapAdvice::Sequential`], [`MapAdvice::Random`],
    /// [`MapAdvice::WillNeed`], or [`MapAdvice::PageOut`]). On in-memory / simulated mappings,
    /// succeeds immediately.
    pub fn advise(&self, advice: MapAdvice) -> Result<(), FsError> {
        self.mapping
            .advise(advice)
            .map_err(|err| driver_error(FsOp::Advise, &self.name, &err))
    }
}

impl<P: Rights> Dir<P> {
    /// The whole file at `path` mapped read-only and shared ([`Effect::Map`] with
    /// [`Extent::Whole`]): its bytes as the file holds them, read in place for as long as any
    /// clone of the [`Mapping`] lives, never copied into a frame or the heap. For a large plain
    /// array read whole and kept (a toolchain pack, a record): a small file is read with
    /// [`Dir::read_sized`] into the task's frame instead. A missing file, or one the driver
    /// cannot map, is the driver's error, named with the file. A read: any rights may ask it.
    ///
    /// The caller's contract is [`Effect::Map`]'s: while the mapping lives, the file's bytes
    /// below its length when mapped are never written again and it is never cut (a shelf's or a
    /// store's file is only ever replaced by renaming another over it).
    pub fn map_read(&self, cx: &Cx, path: &Path) -> Result<Mapping, FsError> {
        let file = self.beneath(path);
        // A missing file is `NotFound`, as `open_read` says it, on every driver: the
        // simulation would map a missing file as empty.
        self.found(cx, &file)?;
        // clone: the effect's name, a refcount.
        let named = file.clone();
        match call(&self.io, cx, FsOp::Read, &file, |tag| Effect::Map { file: named, extent: Extent::Whole, tag })? {
            Done::Mapped(mapping) => Ok(mapping),
            done => Err(unexpected(FsOp::Read, &file, done)),
        }
    }

    /// Maps the whole file at `path` read-only into a [`MapRead`] so callers can apply kernel
    /// access-pattern hints via [`MapRead::advise`].
    pub fn open_map_read(&self, cx: &Cx, path: &Path) -> Result<MapRead, FsError> {
        let name = self.beneath(path);
        let mapping = self.map_read(cx, path)?;
        Ok(MapRead::new(name, mapping))
    }

    /// Maps the whole file at `path` read-only into a [`MapRead`] and immediately applies
    /// `advice` via [`MapRead::advise`] (`madvise` on Unix).
    pub fn map_read_advised(&self, cx: &Cx, path: &Path, advice: MapAdvice) -> Result<MapRead, FsError> {
        let mapped = self.open_map_read(cx, path)?;
        mapped.advise(advice)?;
        Ok(mapped)
    }
}

#[cfg(test)]
mod tests {
    use alloc::format;
    use alloc::vec::Vec;

    use crate::fs::{Content, Durable, MapAdvice};
    use crate::io::{Io, Limits, SimWorld};
    use crate::mem::TASK_FRAME;
    use crate::path::Path;
    use crate::test::BUDGET;

    /// A file mapped is its bytes, and mapping it takes nothing of the task's frame (the bytes
    /// are the mapping's, not a copy); a missing file is an error naming it, never empty bytes.
    /// Expected: `test fs::map_read::tests::a_mapped_file_is_its_bytes_and_takes_no_frame ... ok`.
    #[test]
    fn a_mapped_file_is_its_bytes_and_takes_no_frame() {
        let io = Io::simulated(SimWorld::new(1, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
        let fs = io.need_fs().expect("files");
        // alloc: the test's file, once.
        let data: Vec<u8> = (0..300_000u32).map(|i| (i % 251) as u8).collect();
        let path = Path::new("shelf/pack").expect("a path");
        fs.root().publish(&cx, &path, Content::bytes(&data), Durable::No).expect("write");
        let before = cx.frame().used();
        let mapped = fs.root().map_read(&cx, &path).expect("the file mapped");
        assert_eq!(mapped.bytes(), &data[..], "the mapping is the file's bytes");
        assert_eq!(cx.frame().used(), before, "mapping a file took bytes of the task's frame");
        let missing = Path::new("shelf/none").expect("a path");
        let error = fs.root().map_read(&cx, &missing).expect_err("a missing file is not mapped");
        assert!(format!("{error}").contains("none"), "the error names the file: {error}");
    }

    #[test]
    fn map_read_advise_accepts_every_hint() {
        let io = Io::simulated(SimWorld::new(2, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
        let fs = io.need_fs().expect("files");
        let path = Path::new("shelf/advised").expect("a path");
        let data: Vec<u8> = (0..16_384u32).map(|i| (i % 251) as u8).collect();
        fs.root().publish(&cx, &path, Content::bytes(&data), Durable::No).expect("write");
        let mapped = fs.root().map_read_advised(&cx, &path, MapAdvice::Sequential).expect("mapped with advice");
        assert_eq!(mapped.bytes(), &data[..]);
        for advice in [MapAdvice::Normal, MapAdvice::Sequential, MapAdvice::Random, MapAdvice::WillNeed, MapAdvice::PageOut] {
            mapped.advise(advice).expect("advise succeeds");
        }
        let cloned = mapped.clone();
        assert!(mapped.same(&cloned));
        assert_eq!(mapped.as_ref(), &data[..]);
    }
}
