//! The library-features record (rule 77): what blaze-scope's `lib_features` walk lists for one
//! side of a world, kept so that no command lexes the toolchain's crates again once a record
//! holds the answer (script_setting.rs `feature_table`: a hit reads the record, a miss walks,
//! writes and answers).
//!
//! THE KEY ([`features_key`]) is computed from the world before the walk and covers every input
//! the walk reads (rule 21):
//! - the tool: the caller's identity of blaze's build, so the walk's own code (rule 52);
//! - the triple, which the rows are keyed for (`probe_ask::feature_rows`);
//! - every shelf tree by its index and its pack's BLAKE3 (the footer
//!   `blaze_toolchain::shelf::open_pack` checked against the toolchain's manifest, so the
//!   toolchain's id names each), and every corrected file in such a tree by its path and its
//!   text's id. The walk reads through [`ShelfTexts`], which answers only these trees: a read
//!   the key does not cover is never made (a path into another tree is the walk's
//!   `ScanError::Missing`, naming it);
//! - each phase ([`phases`]: core's closure, then std's) and in it each crate the walk visits,
//!   in its order: the crate's root path (which names its tree), its cfg atoms and its features.
//!   Whether a crate is read (staged) is read from its root's text, which its tree's digest
//!   covers. A crate of a closure that is not in a shelf tree is
//!   [`FeatureKeyError::NotOnShelf`]: its text has no digest here, so no key could cover it.
//!
//! THE FORM (integers little-endian; one listing makes one byte string, rule 25):
//! - the header, [`HEADER`] bytes: `BZLF`, the version ([`VERSION`]), the record's own key (a
//!   record read under another key is refused), the count of phases;
//! - one row per phase, [`PHASE_ROW`] bytes: its needs (0 core, 1 std), the count of declared
//!   names, the count of mentioned names;
//! - the names, phase by phase, declared then mentioned: each a u32 length and its UTF-8 bytes.
//!
//! Each list is sorted and holds each name once, and no mentioned name is declared
//! (`LibFeatures::listed`'s promise); a record that breaks any of it, ends early, has bytes
//! after its last name or is of another version is [`FeatureRecordError`], naming the record
//! and the byte: never a quiet walk again (rule 3).

use core::{cell::Cell, fmt};

use blaze_build_script::guarded::GuardedVec;
use blaze_build_script::probe_ask::Needs;
use blaze_id::ContentId;
use blaze_own::{Alloc, BTreeMap, btree::Entry, cap::Vec};
use blaze_scope::resolve::{Found, SourceTexts, Unread};

use crate::script_setting::toolchain_of;
use crate::{Crate, PackOrigin, Side, Texts, World};

const MAGIC: [u8; 4] = *b"BZLF";
/// 1: the first form.
pub const VERSION: u32 = 1;
/// Magic, version, key, phase count.
pub const HEADER: usize = 4 + 4 + 32 + 4;
/// Needs, declared count, mentioned count.
pub const PHASE_ROW: usize = 12;
/// A listing has at most a phase per [`Needs`].
const MOST_PHASES: u32 = 2;

// Older walks could publish an incomplete listing after an unreadable module probe.
const KEY_DOMAIN: &str = "blaze-world library features key 3";
const CORRECTED_DOMAIN: &str = "blaze-world library features corrected text 1";

/// Where the records are kept: the store as the caller holds it (sans-IO; blaze-cli's command
/// store, a test's [`FeatureMemory`]).
pub trait FeatureRecords {
    type Error: fmt::Display + fmt::Debug;
    /// The record at `key`, read in place; `None` when the store holds none.
    fn get(&mut self, key: ContentId) -> Result<Option<&[u8]>, Self::Error>;
    /// `bytes` at `key`. Equal bytes already held are left as they are; other bytes are the
    /// store's refusal (rule 21).
    fn put(&mut self, key: ContentId, bytes: &[u8]) -> Result<(), Self::Error>;
}

/// Records held in the caller's allocator for as long as the value lives.
pub struct FeatureMemory<'a> {
    held: BTreeMap<[u8; 32], Vec<u8>, Alloc<'a>>,
}

// The map's own drop glue frees the nodes. Advance before freeing each
// buffer so an unwind resumes at the next entry while the nodes are live.
struct FeatureDrain<'m, 'a> {
    remaining: blaze_own::btree::ValuesMut<'m, [u8; 32], Vec<u8>>,
    alloc: Alloc<'a>,
}

impl FeatureDrain<'_, '_> {
    fn finish(&mut self) {
        for bytes in &mut self.remaining {
            with alloc = self.alloc { bytes.clear_and_free(); }
        }
    }
}

impl Drop for FeatureDrain<'_, '_> {
    fn drop(&mut self) {
        self.finish();
    }
}

impl Drop for FeatureMemory<'_> {
    fn drop(&mut self) {
        let alloc = *self.held.allocator();
        let mut drain = FeatureDrain { remaining: self.held.values_mut(), alloc };
        drain.finish();
    }
}

impl<'a> FeatureMemory<'a> {
    pub fn new(alloc: Alloc<'a>) -> FeatureMemory<'a> {
        FeatureMemory { held: BTreeMap::new_in(alloc) }
    }

    /// How many records it holds.
    pub fn len(&self) -> usize {
        self.held.len()
    }
}

/// [`FeatureMemory`] was given other bytes for a key it holds.
#[derive(Debug)]
pub struct FeatureMemoryError {
    pub key: ContentId,
}

impl fmt::Display for FeatureMemoryError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "the record {:x} is held with other bytes (rule 21: the key misses an input)", self.key)
    }
}

impl core::error::Error for FeatureMemoryError {}

impl FeatureRecords for FeatureMemory<'_> {
    type Error = FeatureMemoryError;

    fn get(&mut self, key: ContentId) -> Result<Option<&[u8]>, FeatureMemoryError> {
        Ok(self.held.get(&key.0).map(|bytes| bytes.as_slice()))
    }

    fn put(&mut self, key: ContentId, bytes: &[u8]) -> Result<(), FeatureMemoryError> {
        let alloc = *self.held.allocator();
        match self.held.entry(key.0) {
            Entry::Vacant(slot) => {
                // Tree growth can unwind. Commit the bytes only once the slot exists.
                let mut incoming = crate::Scoped::new(with alloc = alloc { Vec::from_slice(bytes) }, alloc);
                blaze_own::swap_linear(slot.insert(Vec::new()), &mut *incoming);
                Ok(())
            }
            Entry::Occupied(slot) if slot.get().as_slice() == bytes => Ok(()),
            Entry::Occupied(_) => Err(FeatureMemoryError { key }),
        }
    }
}

/// One phase of the walk: the crate a probe of no items loads (`needs`) and the crates its
/// closure adds, by index in the world, in the order the walk visits them. A crate an earlier
/// phase visited is not visited again (std's closure holds core's).
#[derive(Debug)]
pub struct Phase<'a> {
    pub needs: Needs,
    pub crates: GuardedVec<'a, usize>,
}

impl Phase<'_> {
    pub(crate) fn krate<'r, 'w>(&self, world: &'r World<'w>, at: usize) -> Result<&'r Crate<'w>, FeatureKeyError<'w>> {
        world.crates.get(at).ok_or(FeatureKeyError::NotOnShelf {
            krate: self.needs.krate(),
            root: "<crate index outside world>",
        })
    }
}

/// The walk's phases for `side`: for core, then std, when the side has it, every toolchain
/// crate its dependencies reach (the crates rustc's `lib_features` reads). The one home of the
/// visit order: the key ([`features_key`]) and the walk (script_setting.rs) both take it.
pub fn phases<'a>(world: &World<'_>, side: Side, alloc: Alloc<'a>) -> GuardedVec<'a, Phase<'a>> {
    let mut out = GuardedVec::new_in(alloc);
    let mut seen = crate::Scoped::new(Vec::new(), alloc);
    let mut stack = crate::Scoped::new(Vec::new(), alloc);
    with alloc = alloc { seen.resize(world.crates.len(), false); }
    for needs in [Needs::Core, Needs::Std] {
        let Some(root) = world.crates.iter().position(|krate| toolchain_of(krate, side) && krate.input.name == needs.krate()) else { continue };
        let mut crates = GuardedVec::new_in(alloc);
        stack.clear();
        with alloc = alloc { stack.push(root); }
        while let Some(at) = stack.pop() {
            let (Some(mark), Some(krate)) = (seen.get_mut(at), world.crates.get(at)) else {
                // Preserve the broken edge for features_key to refuse before scanning.
                crates.push(at);
                break;
            };
            if core::mem::replace(mark, true) {
                continue;
            }
            crates.push(at);
            with alloc = alloc { stack.extend_from_iter(krate.input.deps.iter().map(|(_, dep)| *dep)); }
        }
        out.push(Phase { needs, crates });
    }
    out
}

/// What one phase lists: both lists sorted, each name once, no mentioned name declared.
#[derive(Debug)]
pub struct PhaseListing<'n, 'a> {
    pub needs: Needs,
    pub declared: GuardedVec<'a, &'n str>,
    pub mentioned: GuardedVec<'a, &'n str>,
}

/// The world's texts as the walk may read them: the shelf's trees alone (the trees the key
/// covers, [`features_key`]); a path into any other tree reads as no file.
pub struct ShelfTexts<'r, 'w> {
    texts: &'r Texts<'w>,
    // LibFeatures probes candidate paths through the Option-only read API.
    // Retain the first refusal even if a later candidate succeeds.
    unread: Cell<Option<Unread<'w>>>,
}

impl<'r, 'w> ShelfTexts<'r, 'w> {
    pub fn new(texts: &'r Texts<'w>) -> ShelfTexts<'r, 'w> {
        ShelfTexts { texts, unread: Cell::new(None) }
    }

    pub(crate) fn check_reads(&self) -> Result<(), Unread<'w>> {
        match self.unread.get() {
            Some(error) => Err(error),
            None => Ok(()),
        }
    }
}

impl<'w> SourceTexts<'w> for ShelfTexts<'_, 'w> {
    fn read(&self, krate: usize, path: &str) -> Option<&'w str> {
        match self.source(krate, path) {
            Found::Known(text) => Some(text),
            Found::Absent => None,
            Found::Unknown(error) => {
                if self.unread.get().is_none() {
                    self.unread.set(Some(error));
                }
                None
            }
        }
    }

    fn source(&self, krate: usize, path: &str) -> Found<&'w str, Unread<'w>> {
        if shelf_tree(self.texts, path).is_none() {
            return Found::Absent;
        }
        self.texts.source(krate, path)
    }

    fn dir_modules(&self, krate: usize, root: &str) -> Result<Option<&'w [&'w str]>, Unread<'w>> {
        if shelf_tree(self.texts, root).is_none() {
            return Ok(None);
        }
        self.texts.dir_modules(krate, root)
    }
}

/// The tree `path` (`/<tree>/...`) is in, when that tree is a shelf pack's.
fn shelf_tree(texts: &Texts<'_>, path: &str) -> Option<usize> {
    let (tree, _) = crate::tree_path(path)?;
    match texts.origins().get(tree.checked_sub(1)?)? {
        PackOrigin::Shelf { .. } => Some(tree),
        PackOrigin::Source { .. } => None,
    }
}

/// No key covers the walk of this side: a crate of a closure whose root is in no shelf tree.
#[derive(Debug)]
pub enum FeatureKeyError<'w> {
    NotOnShelf { krate: &'w str, root: &'w str },
}

impl fmt::Display for FeatureKeyError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            FeatureKeyError::NotOnShelf { krate, root } => {
                write!(f, "library features: the toolchain crate `{krate}` has its root {root} in no shelf tree, so no key covers its text (rule 21)")
            }
        }
    }
}

impl core::error::Error for FeatureKeyError<'_> {}

/// The key of the listing of `phases` (made by [`phases`] from `world`) for `triple` by `tool`:
/// see the module's words for what it covers. Made from the world alone: no file is read.
pub fn features_key<'w>(world: &World<'w>, phases: &[Phase<'_>], triple: &str, tool: ContentId, alloc: Alloc<'_>) -> Result<ContentId, FeatureKeyError<'w>> {
    let mut bytes = crate::Scoped::new(Vec::new(), alloc);
    with alloc = alloc { write_features_key(world, phases, triple, tool, &mut bytes) }
}

fn write_features_key<'w>(
    world: &World<'w>, phases: &[Phase<'_>], triple: &str, tool: ContentId, bytes: &mut Vec<u8>,
) -> Result<ContentId, FeatureKeyError<'w>> using alloc: Alloc<'_> {
    bytes.extend_from_slice(&tool.0);
    part(bytes, triple.as_bytes());
    // A presence byte per row and a zero terminator delimit each variable table.
    // A literal separator alone could also be a tree index followed by digest bytes.
    for (at, origin) in world.texts.origins().iter().enumerate() {
        if let PackOrigin::Shelf { digest } = origin {
            bytes.push(1);
            bytes.extend_from_slice(&crate::len_bytes(at + 1));
            bytes.extend_from_slice(digest);
        }
    }
    bytes.push(0);
    for (tree, path, text) in world.texts.corrected() {
        let origin = crate::index(*tree).checked_sub(1).and_then(|at| world.texts.origins().get(at));
        if !matches!(origin, Some(PackOrigin::Shelf { .. })) {
            continue;
        }
        bytes.push(1);
        bytes.extend_from_slice(&tree.to_le_bytes());
        part(bytes, path.as_bytes());
        bytes.extend_from_slice(&ContentId::of(CORRECTED_DOMAIN, text.as_bytes()).0);
    }
    bytes.push(0);
    bytes.extend_from_slice(&crate::len_bytes(phases.len()));
    for phase in phases {
        part(bytes, phase.needs.krate().as_bytes());
        bytes.extend_from_slice(&crate::len_bytes(phase.crates.len()));
        for &at in phase.crates.iter() {
            let krate = phase.krate(world, at)?;
            let input = &krate.input;
            if shelf_tree(&world.texts, input.root).is_none() {
                return Err(FeatureKeyError::NotOnShelf { krate: input.name, root: input.root });
            }
            part(bytes, input.root.as_bytes());
            bytes.extend_from_slice(&crate::len_bytes(input.cfg.len()));
            for (name, value) in input.cfg {
                part(bytes, name.as_bytes());
                match value {
                    None => bytes.push(0),
                    Some(value) => {
                        bytes.push(1);
                        part(bytes, value.as_bytes());
                    }
                }
            }
            bytes.extend_from_slice(&crate::len_bytes(input.features.len()));
            for feature in input.features {
                part(bytes, feature.as_bytes());
            }
        }
    }
    Ok(ContentId::of(KEY_DOMAIN, bytes))
}

/// A length-prefixed part, so `("ab", "c")` and `("a", "bc")` are two keys.
fn part(bytes: &mut Vec<u8>, part: &[u8]) using alloc: Alloc<'_> {
    bytes.extend_from_slice(&crate::len_bytes(part.len()));
    bytes.extend_from_slice(part);
}

/// Why a library-features record is not read (or not written): the record's key, the byte,
/// what is wrong.
#[derive(Debug)]
pub struct FeatureRecordError {
    pub key: ContentId,
    pub why: FeatureRecordWhy,
}

#[derive(Debug, PartialEq, Eq)]
pub enum FeatureRecordWhy {
    /// It ends before byte `at` of what it states.
    Short { at: usize },
    /// It does not start `BZLF`.
    Magic,
    /// Another form: an old home's, reported and made again by whoever removes it (rule 26).
    Version { found: u32 },
    /// It states another key: the store's bytes under `key` are not this key's record.
    Key { found: ContentId },
    /// The phase count exceeds the format limit or differs from the world being read.
    Phases { count: u32 },
    /// An unknown phase, a duplicate or out-of-order phase, or a mismatch with the world.
    Needs { at: usize, found: u32 },
    /// A name that is not UTF-8.
    Utf8 { at: usize, cause: core::str::Utf8Error },
    /// A phase's list is not sorted with each name once, or a mentioned name is declared.
    Order { needs: Needs },
    /// Bytes after the last name.
    Trailing { at: usize },
    /// A count or a name too long for its u32 (when it is written).
    TooLarge,
}

impl fmt::Display for FeatureRecordError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "the library-features record {:x}: ", self.key)?;
        match &self.why {
            FeatureRecordWhy::Short { at } => write!(f, "it ends before byte {at}"),
            FeatureRecordWhy::Magic => write!(f, "it is not a library-features record (no `BZLF`)"),
            FeatureRecordWhy::Version { found } => write!(f, "form {found}, this blaze reads form {VERSION}: an old home's record (rule 26)"),
            FeatureRecordWhy::Key { found } => write!(f, "it states the key {found:x}"),
            FeatureRecordWhy::Phases { count } => write!(f, "unexpected phase count {count} for this world (at most {MOST_PHASES})"),
            FeatureRecordWhy::Needs { at, found } => write!(f, "byte {at}: unexpected phase {found} for this world (core then std when present, each once)"),
            FeatureRecordWhy::Utf8 { at, cause } => write!(f, "name at byte {at}: {cause}"),
            FeatureRecordWhy::Order { needs } => write!(f, "the {} phase's names are not sorted, once each, mentioned apart from declared", needs.krate()),
            FeatureRecordWhy::Trailing { at } => write!(f, "bytes after the last name, from byte {at}"),
            FeatureRecordWhy::TooLarge => write!(f, "a count or a name past a u32"),
        }
    }
}

impl core::error::Error for FeatureRecordError {}

pub(crate) fn needs_code(needs: Needs) -> u32 {
    match needs {
        Needs::Core => 0,
        Needs::Std => 1,
    }
}

fn u32_of(n: usize, key: ContentId) -> Result<u32, FeatureRecordError> {
    u32::try_from(n).map_err(|_| FeatureRecordError { key, why: FeatureRecordWhy::TooLarge })
}

impl PhaseListing<'_, '_> {
    fn validate(&self) -> Result<(), FeatureRecordWhy> {
        let once = |names: &[&str]| names.iter().zip(names.iter().skip(1)).all(|(a, b)| a < b);
        if !once(&self.declared) || !once(&self.mentioned) || self.mentioned.iter().any(|name| self.declared.binary_search(name).is_ok()) {
            return Err(FeatureRecordWhy::Order { needs: self.needs });
        }
        Ok(())
    }
}

/// The record of `listed` under `key`, in `alloc`.
pub fn encode<'a>(key: ContentId, listed: &[PhaseListing<'_, '_>], alloc: Alloc<'a>) -> Result<GuardedVec<'a, u8>, FeatureRecordError> {
    let count = u32_of(listed.len(), key)?;
    if count > MOST_PHASES {
        return Err(FeatureRecordError { key, why: FeatureRecordWhy::Phases { count } });
    }
    let mut size = HEADER + PHASE_ROW * listed.len();
    let mut next = 0;
    for (index, phase) in listed.iter().enumerate() {
        let code = needs_code(phase.needs);
        if code < next {
            return Err(FeatureRecordError { key, why: FeatureRecordWhy::Needs { at: HEADER + index * PHASE_ROW, found: code } });
        }
        next = code + 1;
        phase.validate().map_err(|why| FeatureRecordError { key, why })?;
        for names in [&phase.declared, &phase.mentioned] {
            u32_of(names.len(), key)?;
            for name in names.iter() {
                u32_of(name.len(), key)?;
                size = size.checked_add(4).and_then(|n| n.checked_add(name.len())).filter(|&n| isize::try_from(n).is_ok())
                    .ok_or(FeatureRecordError { key, why: FeatureRecordWhy::TooLarge })?;
            }
        }
    }
    let mut out: GuardedVec<'a, u8> = GuardedVec::with_capacity_in(size, alloc);
    out.extend_from_slice(&MAGIC);
    out.extend_from_slice(&VERSION.to_le_bytes());
    out.extend_from_slice(&key.0);
    out.extend_from_slice(&count.to_le_bytes());
    for phase in listed {
        out.extend_from_slice(&needs_code(phase.needs).to_le_bytes());
        out.extend_from_slice(&u32_of(phase.declared.len(), key)?.to_le_bytes());
        out.extend_from_slice(&u32_of(phase.mentioned.len(), key)?.to_le_bytes());
    }
    for phase in listed {
        for name in phase.declared.iter().chain(phase.mentioned.iter()) {
            out.extend_from_slice(&u32_of(name.len(), key)?.to_le_bytes());
            out.extend_from_slice(name.as_bytes());
        }
    }
    Ok(out)
}

/// Reads a record's bytes from the front, each step checked against its end.
struct Cursor<'b> {
    bytes: &'b [u8],
    at: usize,
}

impl<'b> Cursor<'b> {
    fn take(&mut self, n: usize) -> Result<&'b [u8], FeatureRecordWhy> {
        let end = self.at.checked_add(n).ok_or(FeatureRecordWhy::Short { at: usize::MAX })?;
        let taken = self.bytes.get(self.at..end).ok_or(FeatureRecordWhy::Short { at: end })?;
        self.at = end;
        Ok(taken)
    }

    fn u32(&mut self) -> Result<u32, FeatureRecordWhy> {
        let word = self.take(4)?.try_into().map_err(|_| FeatureRecordWhy::Short { at: self.at })?;
        Ok(u32::from_le_bytes(word))
    }

    fn name(&mut self) -> Result<&'b str, FeatureRecordWhy> {
        let len = crate::index(self.u32()?);
        let at = self.at;
        core::str::from_utf8(self.take(len)?).map_err(|cause| FeatureRecordWhy::Utf8 { at, cause })
    }

    /// `count` names: refused before anything is held when the bytes left cannot hold them.
    fn names<'a>(&mut self, count: u32) -> Result<GuardedVec<'a, &'b str>, FeatureRecordWhy> using alloc: Alloc<'a> {
        let count = crate::index(count);
        let minimum = count.checked_mul(4).ok_or(FeatureRecordWhy::TooLarge)?;
        if minimum > self.bytes.len().saturating_sub(self.at) {
            return Err(FeatureRecordWhy::Short { at: self.at.saturating_add(minimum) });
        }
        core::alloc::Layout::array::<&str>(count).map_err(|_| FeatureRecordWhy::TooLarge)?;
        let mut out = GuardedVec::with_capacity(count);
        for _ in 0..count {
            out.push(self.name()?);
        }
        Ok(out)
    }
}

/// The listing the record `bytes` holds, read in place (each name borrows `bytes`), checked to
/// be the record of `key` in this form.
pub fn decode<'b, 'a>(key: ContentId, bytes: &'b [u8], alloc: Alloc<'a>) -> Result<GuardedVec<'a, PhaseListing<'b, 'a>>, FeatureRecordError> {
    (with alloc = alloc { decoded(key, bytes) }).map_err(|why| FeatureRecordError { key, why })
}

fn decoded<'b, 'a>(key: ContentId, bytes: &'b [u8]) -> Result<GuardedVec<'a, PhaseListing<'b, 'a>>, FeatureRecordWhy> using alloc: Alloc<'a> {
    let mut cursor = Cursor { bytes, at: 0 };
    if cursor.take(4)? != MAGIC {
        return Err(FeatureRecordWhy::Magic);
    }
    let version = cursor.u32()?;
    if version != VERSION {
        return Err(FeatureRecordWhy::Version { found: version });
    }
    let found: [u8; 32] = cursor.take(32)?.try_into().map_err(|_| FeatureRecordWhy::Short { at: cursor.at })?;
    if found != key.0 {
        return Err(FeatureRecordWhy::Key { found: ContentId(found) });
    }
    let count = cursor.u32()?;
    if count > MOST_PHASES {
        return Err(FeatureRecordWhy::Phases { count });
    }
    let mut rows = [(Needs::Core, 0, 0); 2];
    let rows = rows.get_mut(..crate::index(count)).ok_or(FeatureRecordWhy::Phases { count })?;
    let mut next = 0;
    for row in rows.iter_mut() {
        let at = cursor.at;
        let code = cursor.u32()?;
        let needs = match code {
            0 => Needs::Core,
            1 => Needs::Std,
            found => return Err(FeatureRecordWhy::Needs { at, found }),
        };
        if code < next {
            return Err(FeatureRecordWhy::Needs { at, found: code });
        }
        next = code + 1;
        *row = (needs, cursor.u32()?, cursor.u32()?);
    }
    let mut out = GuardedVec::with_capacity(rows.len());
    for (needs, declared, mentioned) in rows.iter().copied() {
        let declared = cursor.names(declared)?;
        let mentioned = cursor.names(mentioned)?;
        let listing = PhaseListing { needs, declared, mentioned };
        listing.validate()?;
        out.push(listing);
    }
    if cursor.at != bytes.len() {
        return Err(FeatureRecordWhy::Trailing { at: cursor.at });
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::{Cursor, FeatureMemory, FeatureRecordWhy, FeatureRecords, HEADER, PHASE_ROW, PhaseListing, decode, encode};
    use crate::{must_err, must_ok};
    use blaze_build_script::guarded::GuardedVec;
    use blaze_build_script::probe_ask::Needs;
    use blaze_id::ContentId;

    #[test]
    fn malformed_name_keeps_its_record_offset_and_utf8_cause() {
        let mut cursor = Cursor { bytes: &[2, 0, 0, 0, b'a', 0xff], at: 0 };
        assert!(matches!(cursor.name(), Err(FeatureRecordWhy::Utf8 { at: 4, cause })
            if cause.valid_up_to() == 1 && cause.error_len() == Some(1)));
    }

    #[test]
    fn feature_memory_keeps_first_bytes_across_splits_and_conflicts() {
        let mut records = FeatureMemory::new(blaze_own::testing::heap().alloc());
        let key = |i: u8| {
            let mut id = [0; 32];
            id[31] = i;
            ContentId(id)
        };
        for i in (0..128u8).rev() {
            must_ok(records.put(key(i), &[i]));
        }
        let missing = must_ok(records.get(key(128)));
        assert_eq!(missing, None);
        for i in 0..128u8 {
            must_ok(records.put(key(i), &[i]));
            let conflict = must_err(records.put(key(i), &[]));
            assert_eq!(conflict.key, key(i));
            let bytes = must_ok(records.get(key(i)));
            assert_eq!(bytes, Some(&[i][..]));
        }
        assert_eq!(records.len(), 128);
    }

    #[test]
    fn writer_rejects_unreadable_phase_and_name_tables() {
        let alloc = blaze_own::testing::heap().alloc();
        let key = ContentId([1; 32]);
        let phase = |needs, declared: &[&'static str], mentioned: &[&'static str]| PhaseListing {
            needs,
            declared: GuardedVec::from_slice_in(declared, alloc),
            mentioned: GuardedVec::from_slice_in(mentioned, alloc),
        };
        for bad in [
            phase(Needs::Core, &["b", "a"], &[]),
            phase(Needs::Core, &[], &["a", "a"]),
            phase(Needs::Core, &["a"], &["a"]),
        ] {
            let Err(err) = encode(key, &[bad], alloc) else { panic!("invalid names") };
            assert_eq!(err.why, FeatureRecordWhy::Order { needs: Needs::Core });
        }
        for first in [Needs::Core, Needs::Std] {
            let bad = [phase(first, &[], &[]), phase(Needs::Core, &[], &[])];
            let Err(err) = encode(key, &bad, alloc) else { panic!("phase order") };
            assert_eq!(err.why, FeatureRecordWhy::Needs { at: HEADER + PHASE_ROW, found: 0 });
        }
        let too_many = [phase(Needs::Core, &[], &[]), phase(Needs::Std, &[], &[]), phase(Needs::Std, &[], &[])];
        let Err(err) = encode(key, &too_many, alloc) else { panic!("count") };
        assert_eq!(err.why, FeatureRecordWhy::Phases { count: 3 });
        let good = [phase(Needs::Core, &["a", "c"], &["b"]), phase(Needs::Std, &[], &[])];
        let bytes = match encode(key, &good, alloc) {
            Ok(bytes) => bytes,
            Err(err) => panic!("ordered phases: {err:?}"),
        };
        let phases = match decode(key, &bytes, alloc) {
            Ok(phases) => phases,
            Err(err) => panic!("readable: {err:?}"),
        };
        assert_eq!(phases.len(), 2);
    }
}
