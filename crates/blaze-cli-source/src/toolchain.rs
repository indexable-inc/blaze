//! The toolchain's shelf as this binary reads it (docs/plan/design/toolchain.md, section 2):
//! `<home>/.blaze/toolchain/`, one file per record named by its 64-hex digest. The home and
//! the start folder are driver facts `main` passes in; neither enters a key or a record. The
//! shelf is reached read-only: under the start folder through its `Dir`, else through the one
//! [`Ancestor`] that holds it (the nearest folder above the start that is above the shelf too),
//! confined to the shelf's folder by the one prefix every read is made under and by names that
//! are only ever 64 hex digits (`blaze_toolchain::shelf`). What is opened, and when, is
//! blaze-toolchain's: the manifest by `PINNED`, a pack only when a task needs a toolchain
//! crate's text.

mod cut;
mod ensure;

use blaze_core::Mapping;
use blaze_proc_macro::clang_shelf::ShelfMode;
use blaze_tool_rt::home::HomeRoot;
use blaze_toolchain::ToolchainId;
use blaze_toolchain::shelf::Shelf;
use bstd::clock::Clock;
use bstd::cx::Cx;
use bstd::fs::{Dir, Fs, ReadOnly};
use bstd::mem::{Bytes, Frame};
use bstd::path::Path;

/// Driver facts and capabilities needed to install and open the requested shelf.
pub trait ToolchainEnsureEnv {
    /// The driver's reason for an unavailable executable directory.
    type ExeDirError: core::fmt::Display;

    fn shelf_mode(&self) -> ShelfMode;
    fn start(&self) -> Option<&str>;
    fn checkout(&self) -> &str;
    fn exe_dir(&self) -> Result<&str, Self::ExeDirError>;
    fn toolchain(&self) -> ToolchainId;
    fn target_triple(&self) -> &str;
    fn cargo_home(&self) -> Option<&str>;
    fn cert_file(&self) -> Option<&str>;
    fn cert_dir(&self) -> Option<&str>;
    fn heap(&self) -> &'static blaze_own::Heap;
    fn clock(&self) -> &Clock;
    fn fs(&self) -> &Fs;
}

/// The shelf's folder beneath the home (blaze-toolchain's, which its errors name).
pub const SHELF: &str = blaze_toolchain::shelf::HOME_SHELF;

/// Why the shelf's folder could not be reached: the folder, as a person would look for it,
/// and what was said.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ShelfError {
    pub place: String,
    pub said: String,
}

impl core::fmt::Display for ShelfError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "the toolchain's shelf {}: {}", self.place, self.said)
    }
}

impl core::error::Error for ShelfError {}

/// The size from which a shelf file is mapped read-only and read in place, not read into the
/// frame: a pack (tens of KB to tens of MB) is mapped; a smaller file (a small pack) is one
/// read into `frame`, below the cost of a mapping (a page-rounded region and a kernel map
/// entry per file).
const MAP_FROM: u64 = 64 * 1024;

/// The shelf, opened once per command that needs it; a file of [`MAP_FROM`] bytes or more is
/// mapped, a smaller one read into `frame`.
pub struct HomeShelf<'c, 'f> {
    dir: Dir<ReadOnly>,
    cx: &'c Cx,
    frame: &'f Frame,
}

/// A file read from the shelf: its mapping, or, under [`MAP_FROM`] bytes, its bytes in the
/// shelf's frame. Every reader borrows it (`AsRef`); none copies it whole.
pub struct Held<'f>(Kept<'f>);

enum Kept<'f> {
    Mapped(Mapping),
    Read(Bytes<'f>),
}

impl Held<'_> {
    /// Whether the file is held as its mapping.
    #[cfg(test)]
    fn mapped(&self) -> bool {
        matches!(self.0, Kept::Mapped(_))
    }
}

impl core::fmt::Debug for Held<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match &self.0 {
            Kept::Mapped(m) => write!(f, "{} bytes mapped from the shelf", m.bytes().len()),
            Kept::Read(b) => write!(f, "{} bytes from the shelf", b.len()),
        }
    }
}

impl AsRef<[u8]> for Held<'_> {
    fn as_ref(&self) -> &[u8] {
        match &self.0 {
            Kept::Mapped(m) => m.bytes(),
            Kept::Read(b) => b.as_slice(),
        }
    }
}

impl<'c, 'f> HomeShelf<'c, 'f> {
    /// The shelf under `home_root` (`$BLAZE_HOME/toolchain` or `$HOME/.blaze/toolchain`), through
    /// the effect layer's home capability (`Fs::home`): the one way a command reaches a folder
    /// outside its root.
    pub fn open_root(
        cx: &'c Cx,
        fs: &Fs,
        home_root: HomeRoot<'_>,
        frame: &'f Frame,
    ) -> Result<HomeShelf<'c, 'f>, ShelfError> {
        let place = home_root
            .format_subpath(blaze_paths::home::names::TOOLCHAIN, frame)
            .as_str()
            .to_owned();
        let dir = home_root
            .open_subpath(cx, fs, blaze_paths::home::names::TOOLCHAIN, frame)
            .map_err(|e| ShelfError { place, said: format!("{e}") })?
            .read_only();
        Ok(HomeShelf { dir, cx, frame })
    }

    /// The shelf under `home` (absolute, as the driver gave it), through the effect layer's
    /// home capability (`Fs::home`): the one way a command reaches a folder outside its root.
    pub fn open(cx: &'c Cx, fs: &Fs, home: &str, frame: &'f Frame) -> Result<HomeShelf<'c, 'f>, ShelfError> {
        Self::open_root(cx, fs, HomeRoot::UserHome(home), frame)
    }

    /// Opens the shelf under `home_root` (`$BLAZE_HOME/toolchain` or `$HOME/.blaze/toolchain`),
    /// first installing and verifying the selected toolchain on non-simulated hosts.
    pub fn open_ensured<E: ToolchainEnsureEnv>(
        cx: &'c Cx,
        env: &E,
        home_root: HomeRoot<'_>,
        frame: &'f Frame,
    ) -> Result<HomeShelf<'c, 'f>, ShelfError> {
        if !cx.is_simulated() {
            let place = home_root
                .format_subpath(blaze_paths::home::names::TOOLCHAIN, frame)
                .as_str()
                .to_owned();
            let erased = blaze_own::Erased::new(frame);
            let outcome = match ensure::ensure_toolchain_with_env(cx, env, home_root, erased.handle()) {
                Ok(outcome) => outcome,
                Err(e) => return Err(ShelfError { place, said: format!("{e}") }),
            };
            if outcome.manifest_path().as_os_str().is_empty() {
                return Err(ShelfError {
                    place,
                    said: format!("verified toolchain manifest path was empty ({outcome})"),
                });
            }
        }
        HomeShelf::open_root(cx, env.fs(), home_root, frame)
    }

    fn path(&self, name: &str) -> Result<Path, String> {
        Path::new(name).map_err(|e| format!("{e}"))
    }
}

impl<'c, 'f> Shelf for HomeShelf<'c, 'f> {
    type Error = String;
    type Bytes = Held<'f>;

    fn at(&self) -> blaze_toolchain::shelf::ShelfAt {
        blaze_toolchain::shelf::ShelfAt::Home
    }

    fn size(&mut self, name: &str) -> Result<Option<u64>, String> {
        let path = self.path(name)?;
        let meta = self.dir.stat(self.cx, &path).map_err(|e| format!("{e}"))?;
        Ok(meta.filter(|m| !m.dir).map(|m| m.len))
    }

    fn read(&mut self, name: &str, size: u64) -> Result<Held<'f>, String> {
        let path = self.path(name)?;
        if size >= MAP_FROM {
            // The shelf's files are written once and only replaced by a rename (the toolchain's
            // install), never written in place or cut: `Dir::map_read`'s contract holds.
            let mapping = self.dir.map_read(self.cx, &path).map_err(|e| format!("{e}"))?;
            return Ok(Held(Kept::Mapped(mapping)));
        }
        let mut bytes = Bytes::new_in(self.frame, "the toolchain's shelf");
        bytes.try_reserve(usize::try_from(size).map_err(|_| "a file past this machine's address space".to_string())?).map_err(|e| format!("{e}"))?;
        self.dir.read_all(self.cx, &path, &mut bytes).map_err(|e| format!("{e}"))?;
        Ok(Held(Kept::Read(bytes)))
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::{DropWith, LinearGuard};
    use blaze_toolchain::shelf::{self, Why};
    use blaze_toolchain::{ToolchainId, ToolchainView, record};
    use bstd::fs::{Content, Durable};
    use bstd::io::{Io, Limits, SimWorld};
    use bstd::mem::TASK_FRAME;
    use bstd::test::BUDGET;

    use super::{Frame, HomeRoot, HomeShelf, MAP_FROM, Path, SHELF, Shelf};
    use crate::test_support::{must_err, must_ok};

    /// A shelf beneath the start folder opens the manifest named by its id, and one it lacks is
    /// named by its digest and folder.
    #[test]
    fn the_shelf_beneath_the_start_opens_its_manifest_and_names_what_it_lacks() {
        let io = Io::simulated(SimWorld::new(1, Limits::USUAL));
        let cx = must_ok(io.cx(BUDGET, TASK_FRAME), "a root context");
        let frame = cx.frame();
        let fs = must_ok(io.need_fs(), "files");
        // In the test's root frame, from its context: no allocator is reached for.
        let erased = blaze_own::Erased::new(frame);
        let alloc = erased.handle();
        let manifest = must_ok(record::write(&[], &[], alloc), "a record");
        let manifest = LinearGuard::new(manifest, move |v| v.drop_with(alloc));
        let manifest = manifest.as_slice();
        let id = ToolchainView::id_of_bytes(manifest);
        // The simulation keeps the home beneath its one root (`Fs::home`).
        let path = must_ok(Path::new(&format!("u/me/{SHELF}/{id}")), "a path");
        must_ok(fs.root().publish(&cx, &path, Content::bytes(manifest), Durable::No), "write");
        let mut home = must_ok(HomeShelf::open(&cx, &fs, "/u/me", frame), "the shelf");
        let opened = must_ok(shelf::open_manifest(&mut home, id), "the manifest");
        assert_eq!(opened.as_ref(), manifest);
        let other = ToolchainId([3; 32]);
        let error = must_err(shelf::open_manifest(&mut home, other), "not there");
        assert_eq!((error.why, error.shelf), (Why::Absent, shelf::ShelfAt::Home));
    }

    /// A pack-sized shelf file is held as its mapping and takes nothing of the frame (no read
    /// of the whole file into memory); a small one is read into the frame. Without the change
    /// (every file read into the frame) the first `assert!` fails: "a file of 262144 bytes is
    /// held as its mapping".
    /// Expected: `test toolchain::tests::a_pack_sized_shelf_file_is_mapped_not_copied ... ok`.
    #[test]
    fn a_pack_sized_shelf_file_is_mapped_not_copied() {
        let io = Io::simulated(SimWorld::new(1, Limits::USUAL));
        let cx = must_ok(io.cx(BUDGET, TASK_FRAME), "a root context");
        let frame = cx.frame();
        let fs = must_ok(io.need_fs(), "files");
        let large: std::vec::Vec<u8> = (0..MAP_FROM * 4).map(|i| must_ok(u8::try_from(i % 251), "byte pattern")).collect();
        let small = [7u8; 100];
        let (big_name, small_name) = ("a".repeat(64), "b".repeat(64));
        for (name, bytes) in [(&big_name, &large[..]), (&small_name, &small[..])] {
            let path = must_ok(Path::new(&format!("u/me/{SHELF}/{name}")), "a path");
            must_ok(fs.root().publish(&cx, &path, Content::bytes(bytes), Durable::No), "write");
        }
        let mut home = must_ok(HomeShelf::open(&cx, &fs, "/u/me", frame), "the shelf");
        let before = frame.used();
        let held = must_ok(home.read(&big_name, bstd::int::Cast::<usize, u64>::widen(large.len())), "the large file");
        assert!(held.mapped(), "a file of {} bytes is held as its mapping", large.len());
        assert_eq!(held.as_ref(), &large[..], "the mapping is the file's bytes");
        assert_eq!(frame.used(), before, "the large file was copied into the frame");
        let held = must_ok(home.read(&small_name, bstd::int::Cast::<usize, u64>::widen(small.len())), "the small file");
        assert!(!held.mapped(), "a file of 100 bytes is read into the frame");
        assert_eq!(held.as_ref(), &small[..]);
    }

    #[test]
    fn format_shelf_place_handles_posix_and_blaze_home_roots() {
        let frame = must_ok(Frame::with_reserve(1 << 20, bstd::mem::Tag::Other), "frame");
        let posix = HomeRoot::UserHome("/u/me/");
        assert_eq!(
            posix.format_subpath(blaze_paths::home::names::TOOLCHAIN, &frame).as_str(),
            "/u/me/.blaze/toolchain"
        );
        let blaze_home = HomeRoot::BlazeHome("/var/cache/blaze/");
        assert_eq!(
            blaze_home.format_subpath(blaze_paths::home::names::TOOLCHAIN, &frame).as_str(),
            "/var/cache/blaze/toolchain"
        );
    }
}
