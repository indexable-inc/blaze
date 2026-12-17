//! Opening a toolchain from its shelf (toolchain.md, section 2): the per-user folder where
//! every record is one file named by its 64-hex digest. The driver implements [`Shelf`] (a
//! read-only folder: the cli's is bstd's `Fs::ancestor`); this module decides what is read and
//! checks it. A size is held to its limit before a byte is read, a digest is checked once, and
//! anything absent or other is a [`ToolchainError`] naming the digest and the folder. Never a
//! fallback to another version, a path or rustup (rules 3, 8).

use core::fmt;

use blaze_pack::{Blake3, PackRefused, PackView};
use blaze_own::TextHead;

use crate::record::{CrateRow, RecordRefused, Role, ToolchainView};
use crate::{Hex, ToolchainId};

/// The most bytes a toolchain manifest may be (rule 18).
pub const MOST_MANIFEST: u64 = 4 << 20;
/// The most bytes one crate's pack may be: core's, with stdarch's `core_arch` it reaches, is
/// the largest, about 30 MiB.
pub const MOST_PACK: u64 = 256 << 20;

/// A read-only folder of records named by their hex digests. `name` is always 64 lower-case
/// hex digits: an implementation reads nothing else (a name of another form is a bug here).
pub trait Shelf {
    /// What the driver said, when a read failed for another reason than absence.
    type Error: fmt::Display;
    /// The bytes of a file, in what the driver reads into (a frame's, a mapping).
    type Bytes: AsRef<[u8]>;
    /// Which shelf it is, for errors only (never in a key): the error names the shelf and the
    /// file's digest, not a path it would have to own.
    fn at(&self) -> ShelfAt;
    /// The size of the file `name`, or `None` when there is none.
    fn size(&mut self, name: &str) -> Result<Option<u64>, Self::Error>;
    /// The whole file `name`, whose size was just asked: at most `size` bytes are read.
    fn read(&mut self, name: &str, size: u64) -> Result<Self::Bytes, Self::Error>;
}

/// The per-user shelf's folder beneath the home (toolchain.md, section 2).
pub const HOME_SHELF: &str = ".blaze/toolchain";

/// Which shelf a file was looked for on ([`Shelf::at`]): with the file's digest, the whole
/// place, since the shelf is flat (one file per record, named by its digest).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ShelfAt {
    /// The per-user shelf: [`HOME_SHELF`] beneath the home.
    Home,
    /// A shelf a tool or a test laid out in a folder of its own: the tool names its folder.
    Elsewhere,
}

impl fmt::Display for ShelfAt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ShelfAt::Home => write!(f, "the home's shelf `~/{HOME_SHELF}`"),
            ShelfAt::Elsewhere => f.write_str("a shelf its tool laid out (not the home's)"),
        }
    }
}

/// A toolchain crate's name in an error: its first 22 bytes (24 in all); the crate is named
/// exactly by its row and the pack's digest.
pub type NameHead = TextHead<22>;

/// The driver's words for a failed read, by their first 64 bytes (66 in all): the drivers say
/// it in words (bstd's `FsKind::Driver`, a `std::io::Error`), so no typed form of it exists.
pub type SaidHead = TextHead<64>;

/// What is being opened: the manifest, or one crate's pack, by its row of the manifest.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum What {
    Manifest,
    Pack { index: u32, role: Role, name: NameHead },
}

impl What {
    /// The pack of `krate`.
    pub fn pack(krate: &CrateRow<'_>) -> What {
        What::Pack { index: krate.index, role: krate.role, name: NameHead::of(krate.name) }
    }
}

impl fmt::Display for What {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            What::Manifest => f.write_str("the toolchain manifest"),
            What::Pack { index, role, name } => write!(f, "the sources of `{name}` (the manifest's crate {index}, role {role:?})"),
        }
    }
}

/// Which read of the driver failed ([`Why::Read`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ReadStep {
    /// [`Shelf::size`].
    Size,
    /// [`Shelf::read`].
    Read,
}

/// Why a toolchain or a crate of it could not be opened: each names the toolchain, the digest
/// and the shelf looked on (rule 19). Small, and it owns nothing: the place is the shelf and the
/// digest, a crate its row, the driver's words their head (it held a 1 KiB path inline until
/// 2026-11-28, and every `Result<_, CliError>` reserved it).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ToolchainError {
    pub toolchain: ToolchainId,
    pub what: What,
    pub digest: [u8; 32],
    pub shelf: ShelfAt,
    pub why: Why,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Why {
    /// No file of that digest.
    Absent,
    /// A size other than the manifest states, or past the limit.
    Size { found: u64, expected: u64 },
    /// The bytes' BLAKE3 is not the digest they are named by.
    Digest { found: [u8; 32] },
    /// The manifest's form.
    Record(RecordRefused),
    /// The pack's form.
    Pack(PackRefused),
    /// The driver could not read it: which read, and the head of what it said.
    Read { step: ReadStep, said: SaidHead },
}

impl fmt::Display for ToolchainError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let file = Hex::of(&self.digest);
        write!(f, "toolchain {}: {} (file {file} on {}): ", self.toolchain, self.what, self.shelf)?;
        match &self.why {
            Why::Absent => write!(f, "not there; this blaze needs its own toolchain installed, run `blaze-toolchain` from its tree or reinstall"),
            Why::Size { found, expected } => write!(f, "{found} bytes, not the {expected} its manifest states"),
            Why::Digest { found } => write!(f, "its BLAKE3 is {}, not its name", Hex::of(found)),
            Why::Record(why) => write!(f, "{why}"),
            Why::Pack(why) => write!(f, "{}", blaze_text::Shown(why)),
            Why::Read { step: ReadStep::Size, said } => write!(f, "its size could not be read: {said}"),
            Why::Read { step: ReadStep::Read, said } => write!(f, "it could not be read: {said}"),
        }
    }
}

impl core::error::Error for ToolchainError {}

// THE ERROR IS SMALL: it rides in blaze-cli's `CliError` (main.rs's size assert), blaze-world's
// `WorldError` and blaze-ladder's `CratesError`. By hand: toolchain 32 + digest 32 + what 32
// (`Pack`: name 24, index 4, role 1) + shelf 1 + why 224 (`Pack`'s blaze-fetch `PackRefused`,
// 216 with its tag, whose `Submodule` holds two 97-byte `Cut`s; `Record` 72, `Read` 67) = 321,
// 328 at alignment 8. The floor is `PackRefused`: below this bound it must shrink first.
const _: () = assert!(core::mem::size_of::<ToolchainError>() <= 336);

/// Reads `name` whole when its size is `expected`, or at most `most` when no size is stated.
fn read_sized<S: Shelf>(shelf: &mut S, digest: &[u8; 32], expected: Option<u64>, most: u64) -> Result<S::Bytes, Why> {
    let name = Hex::of(digest);
    let size = shelf.size(name.as_str()).map_err(|said| Why::Read { step: ReadStep::Size, said: SaidHead::shown(&said) })?.ok_or(Why::Absent)?;
    if let Some(expected) = expected.filter(|&expected| size != expected) {
        return Err(Why::Size { found: size, expected });
    }
    if size > most {
        return Err(Why::Size { found: size, expected: most });
    }
    let bytes = shelf.read(name.as_str(), size).map_err(|said| Why::Read { step: ReadStep::Read, said: SaidHead::shown(&said) })?;
    let read = u64::try_from(bytes.as_ref().len()).map_err(|why| Why::Read { step: ReadStep::Read, said: SaidHead::shown(&why) })?;
    if read != size {
        return Err(Why::Size { found: read, expected: size });
    }
    Ok(bytes)
}

/// The manifest of toolchain `id` from `shelf`: open it with [`ToolchainView::open`] (done here
/// once too, so the bytes returned are a checked record).
pub fn open_manifest<S: Shelf>(shelf: &mut S, id: ToolchainId) -> Result<S::Bytes, ToolchainError> {
    let error = |shelf: &S, why| ToolchainError { toolchain: id, what: What::Manifest, digest: id.0, shelf: shelf.at(), why };
    let bytes = read_sized(shelf, &id.0, None, MOST_MANIFEST).map_err(|why| error(shelf, why))?;
    ToolchainView::open(bytes.as_ref(), id).map_err(|why| error(shelf, Why::Record(why)))?;
    Ok(bytes)
}

/// The pack of `krate` from `shelf`, its length checked against the manifest's before it is
/// read, then its BLAKE3 (`PackView::open`) and its name against its footer: read it after with
/// `PackView::open_verified`.
pub fn open_pack<S: Shelf>(shelf: &mut S, id: ToolchainId, krate: &CrateRow<'_>) -> Result<S::Bytes, ToolchainError> {
    let error = |shelf: &S, why| ToolchainError {
        toolchain: id,
        what: What::pack(krate),
        digest: krate.pack,
        shelf: shelf.at(),
        why,
    };
    let bytes = read_sized(shelf, &krate.pack, Some(krate.pack_len), MOST_PACK).map_err(|why| error(shelf, why))?;
    let held = bytes.as_ref();
    let pack = PackView::open(held).map_err(|why| error(shelf, Why::Pack(why)))?;
    if crate::record::source_pack_kind(krate.pack_kind) != Some(pack.kind()) {
        return Err(error(shelf, Why::Pack(PackRefused::NotTheSource)));
    }
    let footer: [u8; 32] = held
        .len()
        .checked_sub(32)
        .and_then(|start| held.get(start..))
        .ok_or_else(|| error(shelf, Why::Pack(PackRefused::Form { why: "missing pack footer" })))?
        .try_into()
        .map_err(|_| error(shelf, Why::Pack(PackRefused::Form { why: "wrong pack footer length" })))?;
    if footer != krate.pack {
        return Err(error(shelf, Why::Digest { found: footer }));
    }
    Ok(bytes)
}

/// The BLAKE3 a pack is named by: its footer, which `PackView::open` checks is its bytes'.
pub fn pack_digest(pack: &[u8]) -> Option<[u8; 32]> {
    let (body, footer) = pack.split_at(pack.len().checked_sub(32)?);
    let digest = Blake3::of(body).0;
    (digest.as_slice() == footer).then_some(digest)
}
