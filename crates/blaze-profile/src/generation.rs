//! Post-Nix atomic profile generations and deterministic per-directory pinning.
//!
//! Zero symlink forests, zero in-place binary overwrites — identical semantics across Linux,
//! macOS, and Windows:
//!
//! - [`GenerationLog`] maintains an immutable append-only history of [`Generation`]s
//!   (`gen 1 -> gen 2 -> ...`), each mapping sorted command names (`"blaze"`, `"rg"`, `"ix"`) to
//!   immutable [`AppHash`]es.
//! - [`GenerationLog::promote`] creates `gen N+1` and flips the single atomic `active_gen`
//!   pointer.
//! - [`GenerationLog::rollback`] flips `active_gen` back to the active generation's parent in
//!   O(1).
//! - [`GenerationLog::pin_directory`] records deterministic per-directory overrides, and
//!   [`GenerationLog::resolve_command`] walks canonicalized ancestor directories from deepest to
//!   shallowest before falling back to `active_gen` — rejecting any path traversal (`..`, `.`,
//!   NUL, relative paths, or empty segments).

#![blaze::sans_io]

use core::alloc::Allocator;
use core::cmp::Ordering;
use core::hash::{Hash, Hasher as CoreHasher};

use blaze_hash::{BuildKeyHasher, UnmanagedMap};
use blaze_ids::extent::{ExtentGraphManifest, ExtentKind, ExtentRef};
use blaze_own::{
    Alloc, Brand, BrandedAlloc, DropWith, Erased, LinearGuard,
    cap::{BitCol, CompactVec, String}, replace_linear, swap_linear,
};

use crate::dedup::{AppHash, GenerationHash, ProfileError, validate_identifier};

/// Maximum UTF-8 byte length of a canonical directory path.
pub const MAX_PATH_LEN: usize = 4096;

/// Monotonic 1-based generation identifier (`1, 2, ...`). `0` is reserved for `None` on wire.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Default)]
#[repr(transparent)]
pub struct GenerationId(u64);

impl Hash for GenerationId {
    #[inline]
    fn hash<H: CoreHasher>(&self, state: &mut H) {
        state.write(&self.0.to_le_bytes());
    }
}

impl GenerationId {
    /// Constructs a [`GenerationId`] from a non-zero raw `u64`.
    #[inline]
    #[must_use]
    pub const fn new(raw: u64) -> Option<Self> {
        if raw == 0 { None } else { Some(Self(raw)) }
    }

    /// Raw 1-based numeric generation id.
    #[inline]
    #[must_use]
    pub const fn raw(self) -> u64 {
        self.0
    }
}

/// One immutable command-name -> [`AppHash`] binding inside a [`Generation`].
#[blaze::linear]
pub struct CommandBinding<'id> {
    _brand: Brand<'id>,
    command_name: String,
    pub app_hash: AppHash,
}

impl<'id> CommandBinding<'id> {
    #[inline]
    #[must_use]
    pub fn command_name(&self) -> &str {
        self.command_name.as_str()
    }

    #[inline]
    #[must_use]
    pub const fn app_hash(&self) -> AppHash {
        self.app_hash
    }

    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.drop_with(Erased::new(alloc.alloc()).handle());
    }
}

impl DropWith<Alloc<'_>> for CommandBinding<'_> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.command_name.drop_with(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for CommandBinding<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}

// Command identifiers contain no NUL, so implicit zero extension gives even a
// proper prefix a unique path. Bits increase strictly, bounding every traversal.
const KEY_BITS: usize = crate::dedup::MAX_NAME_LEN * 8;

fn side(name: &str, bit: usize) -> usize {
    let byte = name.as_bytes().get(bit / 8).copied().unwrap_or(0);
    usize::from((byte >> (7 - bit % 8)) & 1)
}

fn split_bit(a: &str, b: &str) -> Result<usize, ProfileError> {
    let a = a.as_bytes();
    let b = b.as_bytes();
    for i in 0..a.len().max(b.len()) {
        let xor = a.get(i).copied().unwrap_or(0) ^ b.get(i).copied().unwrap_or(0);
        if xor != 0 {
            let prefix = usize::try_from(xor.leading_zeros()).map_err(ProfileError::NameBitOverflow)?;
            return Ok(i * 8 + prefix);
        }
    }
    Ok(KEY_BITS)
}

// Each node commits only to its own ordered metadata. Updating one
// binding never requires hashing an entire generation.
fn generation_hash(contract: &[u8], fields: &[&[u8]]) -> GenerationHash {
    let mut graph = ExtentGraphManifest::new(contract);
    for field in fields {
        graph.push(ExtentRef::new(ExtentKind::Metadata, 1, field), true);
    }
    GenerationHash(graph.root())
}

/// Digest of the empty command set. History and pin state belong to the wire envelope.
#[must_use]
pub fn empty_generation_hash() -> GenerationHash {
    generation_hash(b"BZEX01.radix.empty", &[])
}

#[derive(Clone, Copy)]
struct Node {
    hash: GenerationHash,
    first: usize,
    len: usize,
    branch: Option<Branch>,
}

#[derive(Clone, Copy)]
struct Branch {
    bit: usize,
    children: [usize; 2],
}

#[derive(Clone, Copy)]
struct Snapshot {
    id: GenerationId,
    parent: Option<GenerationId>,
    pinned: bool,
    root: Option<usize>,
}

/// Immutable borrowed generation. Node indices never escape their owning log.
#[derive(Clone, Copy)]
pub struct Generation<'a, 'id> {
    pub id: GenerationId,
    pub parent: Option<GenerationId>,
    pub pinned: bool,
    pub root_hash: GenerationHash,
    pub bindings: Bindings<'a, 'id>,
}

impl Generation<'_, '_> {
    #[must_use]
    pub fn lookup(&self, command_name: &str) -> Option<AppHash> {
        self.bindings.lookup(command_name)
    }
}

/// A logical, sorted view of the leaves under a single root.
#[derive(Clone, Copy)]
pub struct Bindings<'a, 'id> {
    nodes: &'a [Node],
    leaves: &'a [CommandBinding<'id>],
    root: Option<usize>,
}

impl<'a, 'id> Bindings<'a, 'id> {
    #[must_use]
    pub fn len(self) -> usize {
        self.root.and_then(|i| self.nodes.get(i)).map_or(0, |node| node.len)
    }

    #[must_use]
    pub fn is_empty(self) -> bool {
        self.root.is_none()
    }

    fn hash(self) -> GenerationHash {
        self.root.and_then(|i| self.nodes.get(i)).map_or_else(empty_generation_hash, |node| node.hash)
    }

    fn first(self, index: usize) -> Option<&'a CommandBinding<'id>> {
        self.leaves.get(self.nodes.get(index)?.first)
    }

    fn candidate(self, name: &str) -> Option<&'a CommandBinding<'id>> {
        let mut i = self.root?;
        while let Some(branch) = self.nodes.get(i)?.branch {
            i = *branch.children.get(side(name, branch.bit))?;
        }
        self.first(i)
    }

    fn lookup(self, name: &str) -> Option<AppHash> {
        let leaf = self.candidate(name)?;
        (leaf.command_name() == name).then_some(leaf.app_hash)
    }

    /// Iterate the logical slice in lexical order without materializing it.
    pub fn as_slice(self) -> impl Iterator<Item = &'a CommandBinding<'id>> {
        let mut stack = Frontier::new(self.root);
        core::iter::from_fn(move || {
            while let Some(i) = stack.pop() {
                if let Some(branch) = self.nodes.get(i)?.branch {
                    stack.descend(branch)?;
                } else {
                    return self.first(i);
                }
            }
            None
        })
    }

    // Merge the two ordered frontiers. Expand only the subtree with the
    // smaller minimum key, or the shallower of two equal-prefix subtrees.
    // Equal indices skip the entire shared subtree in constant time.
    fn changes(self, base: Option<usize>) -> impl Iterator<Item = (&'a str, Option<AppHash>)> {
        let mut old = Frontier::new(base);
        let mut new = Frontier::new(self.root);
        core::iter::from_fn(move || loop {
            let order = match (old.top(), new.top()) {
                (None, None) => return None,
                (Some(_), None) => Ordering::Less,
                (None, Some(_)) => Ordering::Greater,
                (Some(a), Some(b)) if a == b => {
                    old.pop()?;
                    new.pop()?;
                    continue;
                }
                (Some(a), Some(b)) => {
                    let left = self.nodes.get(a)?.branch.map_or(KEY_BITS, |x| x.bit);
                    let right = self.nodes.get(b)?.branch.map_or(KEY_BITS, |x| x.bit);
                    self.first(a)?.command_name().cmp(self.first(b)?.command_name())
                        .then_with(|| left.cmp(&right))
                }
            };
            let mut previous = None;
            if order != Ordering::Greater {
                let i = old.pop()?;
                if let Some(branch) = self.nodes.get(i)?.branch {
                    old.descend(branch)?;
                } else {
                    let leaf = self.first(i)?;
                    if order == Ordering::Less {
                        return Some((leaf.command_name(), None));
                    }
                    previous = Some(leaf.app_hash);
                }
            }
            if order != Ordering::Less {
                let i = new.pop()?;
                if let Some(branch) = self.nodes.get(i)?.branch {
                    new.descend(branch)?;
                } else {
                    let leaf = self.first(i)?;
                    if previous != Some(leaf.app_hash) {
                        return Some((leaf.command_name(), Some(leaf.app_hash)));
                    }
                }
            }
        })
    }
}

// The right siblings pending during a left-to-right traversal.
struct Frontier {
    stack: [usize; KEY_BITS + 1],
    len: usize,
}

impl Frontier {
    fn new(root: Option<usize>) -> Self {
        Self { stack: [root.unwrap_or(0); KEY_BITS + 1], len: usize::from(root.is_some()) }
    }

    fn top(&self) -> Option<usize> {
        self.stack.get(self.len.checked_sub(1)?).copied()
    }

    fn pop(&mut self) -> Option<usize> {
        let item = self.top()?;
        self.len -= 1;
        Some(item)
    }

    fn descend(&mut self, branch: Branch) -> Option<()> {
        let [left, right] = branch.children;
        let [next, top, ..] = self.stack.get_mut(self.len..)? else { return None };
        *next = right;
        *top = left;
        self.len += 2;
        Some(())
    }

    // Reuse one traversal stack across roots. The caller's mark table
    // determines which subtrees have already been exhausted.
    fn visit_leaves(
        &mut self,
        root: Option<usize>,
        nodes: &[Node],
        mut first_visit: impl FnMut(usize) -> Result<bool, ProfileError>,
        mut visit: impl FnMut(usize) -> Result<(), ProfileError>,
    ) -> Result<(), ProfileError> {
        if self.len != 0 { return Err(ProfileError::WireUnsortedBindings); }
        if let Some(i) = root {
            *self.stack.first_mut().ok_or(ProfileError::WireUnsortedBindings)? = i;
            self.len = 1;
        }
        while let Some(i) = self.pop() {
            if first_visit(i)? {
                let node = nodes.get(i).ok_or(ProfileError::WireUnsortedBindings)?;
                if let Some(branch) = node.branch {
                    self.descend(branch).ok_or(ProfileError::WireUnsortedBindings)?;
                } else {
                    visit(node.first)?;
                }
            }
        }
        Ok(())
    }
}

/// Per-directory override pinning `(canonical_dir, command_name) -> AppHash`.
#[blaze::linear]
pub struct DirectoryPin<'id> {
    _brand: Brand<'id>,
    dir: String,
    command_name: String,
    pub app_hash: AppHash,
}

impl<'id> DirectoryPin<'id> {
    #[inline]
    #[must_use]
    pub fn dir(&self) -> &str {
        self.dir.as_str()
    }

    #[inline]
    #[must_use]
    pub fn command_name(&self) -> &str {
        self.command_name.as_str()
    }

    #[inline]
    #[must_use]
    pub const fn app_hash(&self) -> AppHash {
        self.app_hash
    }

    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.drop_with(Erased::new(alloc.alloc()).handle());
    }
}

impl DropWith<Alloc<'_>> for DirectoryPin<'_> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.command_name.drop_with(alloc);
        self.dir.drop_with(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for DirectoryPin<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}

/// Provenance of a command resolution performed by [`GenerationLog::resolve_command`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResolutionSource {
    /// Matched a per-directory pin at `ancestor_depth` levels above `cwd` (`0` = exact `cwd`).
    DirectoryPin { ancestor_depth: u32 },
    /// Fell back to the active profile generation.
    ActiveGeneration(GenerationId),
}

/// Result of resolving a command name from a working directory.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ResolvedCommand {
    pub app_hash: AppHash,
    pub source: ResolutionSource,
}

/// Validates and canonicalizes an absolute cross-platform lexical directory path (POSIX `/...`
/// or Windows `X:/...` / `X:\...`), strictly rejecting any path traversal (`..`, `.`), NUL bytes,
/// control characters, relative paths, duplicate separators (`//`), backslashes inside POSIX
/// paths, or Win32 trailing-dot/space alias components (`repo.`, `repo `).
///
/// Note: directory pins are deterministic lexical keys (no ambient filesystem `realpath` or
/// case-folding syscalls in this `#![blaze::sans_io]` core).
pub fn canonicalize_dir_path(raw: &str) -> Result<String, ProfileError> using alloc: Alloc<'_> {
    if raw.is_empty() || raw.len() > MAX_PATH_LEN {
        return Err(ProfileError::InvalidPath);
    }
    let bytes = raw.as_bytes();
    for &b in bytes {
        if b == b'\0' || b < 0x20 || b == 0x7f {
            return Err(ProfileError::InvalidPath);
        }
    }

    let (prefix_len, drive) = if raw.starts_with('/') {
        // Reject literal backslashes inside POSIX paths to avoid cross-platform separator aliasing.
        if bytes.contains(&b'\\') {
            return Err(ProfileError::InvalidPath);
        }
        (1usize, None)
    } else if let [letter, b':', b'/' | b'\\', ..] = bytes {
        if !letter.is_ascii_alphabetic() {
            return Err(ProfileError::InvalidPath);
        }
        (3usize, Some(letter.to_ascii_uppercase()))
    } else {
        if raw == ".." || raw.starts_with("../") || raw.starts_with("..\\") {
            return Err(ProfileError::PathTraversal);
        }
        return Err(ProfileError::InvalidPath);
    };

    let mut out = LinearGuard::new(
        String::try_with_capacity(raw.len())?,
        |s| s.drop_with(alloc),
    );

    let is_windows_drive = drive.is_some();
    if let Some(upper) = drive {
        out.try_push(char::from(upper))?;
        out.try_push(':')?;
        out.try_push('/')?;
    } else {
        out.try_push('/')?;
    }

    let rest = raw.get(prefix_len..).ok_or(ProfileError::InvalidPath)?;
    if rest.is_empty() {
        return Ok(LinearGuard::dismiss(out));
    }

    let trimmed = if is_windows_drive {
        if let Some(stripped) = rest.strip_suffix('/') {
            stripped
        } else if let Some(stripped) = rest.strip_suffix('\\') {
            stripped
        } else {
            rest
        }
    } else if let Some(stripped) = rest.strip_suffix('/') {
        stripped
    } else {
        rest
    };

    if trimmed.is_empty() {
        return Err(ProfileError::InvalidPath);
    }

    let mut first = true;
    for segment in trimmed.split(|c| c == '/' || (is_windows_drive && c == '\\')) {
        if segment.is_empty() {
            return Err(ProfileError::InvalidPath);
        }
        if segment == ".." || segment == "." {
            return Err(ProfileError::PathTraversal);
        }
        if is_windows_drive && (segment.ends_with('.') || segment.ends_with(' ')) {
            return Err(ProfileError::InvalidPath);
        }
        if !first {
            out.try_push('/')?;
        }
        first = false;
        out.try_push_str(segment)?;
    }

    Ok(LinearGuard::dismiss(out))
}

/// Validates an already-canonicalized path slice (zero-allocation fast path).
fn validate_canonical_path(canonical: &str) -> Result<(), ProfileError> {
    if canonical.is_empty() || canonical.len() > MAX_PATH_LEN {
        return Err(ProfileError::InvalidPath);
    }
    let bytes = canonical.as_bytes();
    for &b in bytes {
        if b == b'\0' || b < 0x20 || b == 0x7f || b == b'\\' {
            return Err(ProfileError::InvalidPath);
        }
    }
    let (prefix_len, is_windows_drive) = if canonical.starts_with('/') {
        (1usize, false)
    } else if matches!(bytes, [b'A'..=b'Z', b':', b'/', ..]) {
        (3usize, true)
    } else {
        if canonical == ".." || canonical.starts_with("../") {
            return Err(ProfileError::PathTraversal);
        }
        return Err(ProfileError::InvalidPath);
    };

    let rest = canonical.get(prefix_len..).ok_or(ProfileError::InvalidPath)?;
    if rest.is_empty() {
        return Ok(());
    }
    if rest.ends_with('/') {
        return Err(ProfileError::InvalidPath);
    }
    for segment in rest.split('/') {
        if segment.is_empty() {
            return Err(ProfileError::InvalidPath);
        }
        if segment == ".." || segment == "." {
            return Err(ProfileError::PathTraversal);
        }
        if is_windows_drive && (segment.ends_with('.') || segment.ends_with(' ')) {
            return Err(ProfileError::InvalidPath);
        }
    }
    Ok(())
}

/// Returns the parent directory slice of a canonical path (`"/a/b"` -> `Some("/a")`,
/// `"/a"` -> `Some("/")`, `"/"` -> `None`, `"C:/a"` -> `Some("C:/")`, `"C:/"` -> `None`).
fn parent_canonical_dir(canonical: &str) -> Option<&str> {
    let bytes = canonical.as_bytes();
    let root_len = if bytes.first() == Some(&b'/') {
        1usize
    } else if matches!(bytes, [b'A'..=b'Z', b':', b'/', ..]) {
        3usize
    } else {
        return None;
    };
    if canonical.len() <= root_len {
        return None;
    }
    let sep_pos = canonical.rfind('/')?;
    canonical.get(..root_len.max(sep_pos))
}

/// Immutable append-only generation log with O(1) atomic generation pointer flips and
/// deterministic per-directory pinning.
#[blaze::linear]
pub struct GenerationLog<'id> {
    generations: CompactVec<Snapshot>,
    nodes: CompactVec<Node>,
    leaves: CompactVec<CommandBinding<'id>>,
    gen_index: UnmanagedMap<'id, GenerationId, usize, BuildKeyHasher>,
    active_gen: Option<GenerationId>,
    next_gen_id: u64,
    dir_pins: CompactVec<DirectoryPin<'id>>,
}

impl<'id> GenerationLog<'id> {
    /// Creates an empty generation log with zero allocations.
    #[inline]
    #[must_use]
    pub const fn new() -> Self {
        Self {
            generations: CompactVec::new(),
            nodes: CompactVec::new(),
            leaves: CompactVec::new(),
            gen_index: UnmanagedMap::with_hasher(BuildKeyHasher::new()),
            active_gen: None,
            next_gen_id: 1,
            dir_pins: CompactVec::new(),
        }
    }

    /// Current atomic `active_gen` pointer.
    #[inline]
    #[must_use]
    pub const fn active_generation_id(&self) -> Option<GenerationId> {
        self.active_gen
    }

    /// Next monotonic generation id that will be assigned on [`Self::promote`].
    #[inline]
    #[must_use]
    pub const fn next_generation_id(&self) -> u64 {
        self.next_gen_id
    }

    /// Number of surviving generations currently stored in the log.
    #[inline]
    #[must_use]
    pub fn generation_count(&self) -> usize {
        self.generations.len()
    }

    fn bindings(&self, root: Option<usize>) -> Bindings<'_, 'id> {
        Bindings { nodes: self.nodes.as_slice(), leaves: self.leaves.as_slice(), root }
    }

    fn view(&self, snapshot: Snapshot) -> Generation<'_, 'id> {
        let bindings = self.bindings(snapshot.root);
        Generation {
            id: snapshot.id,
            parent: snapshot.parent,
            pinned: snapshot.pinned,
            root_hash: bindings.hash(),
            bindings,
        }
    }

    /// Surviving generations in strictly increasing id order.
    pub fn generations(&self) -> impl ExactSizeIterator<Item = Generation<'_, 'id>> {
        self.generations.as_slice().iter().map(|g| self.view(*g))
    }

    /// Visit shared bindings once across all retained snapshots. A long run of
    /// pinned, single-command edits can otherwise rescan the same tree per edit.
    pub(crate) fn visit_apps<A: Allocator>(
        &self,
        alloc: &BrandedAlloc<'id, A>,
        retain: impl Fn(GenerationId) -> bool,
        mut visit: impl FnMut(AppHash) -> Result<(), ProfileError>,
    ) -> Result<(), ProfileError> {
        let erased = Erased::new(alloc.alloc());
        let handle = erased.handle();
        let mut seen = LinearGuard::new(
            with alloc = handle { BitCol::try_from_elem(false, self.nodes.len())? },
            |bits| bits.drop_with(handle),
        );
        let mut stack = Frontier::new(None);
        for snapshot in self.generations.as_slice() {
            if retain(snapshot.id) {
                stack.visit_leaves(
                    snapshot.root,
                    self.nodes.as_slice(),
                    |i| {
                        let marked = seen.get(i).ok_or(ProfileError::WireUnsortedBindings)?;
                        seen.set(i, true);
                        Ok(!marked)
                    },
                    |leaf| {
                        let binding = self.leaves.as_slice().get(leaf)
                            .ok_or(ProfileError::WireUnsortedBindings)?;
                        visit(binding.app_hash)
                    },
                )?;
            }
        }
        for pin in self.directory_pins() {
            visit(pin.app_hash)?;
        }
        Ok(())
    }

    fn parent_root(&self, parent: Option<GenerationId>) -> Option<usize> {
        // GC preserves historical parent ids. Encode an orphan's entire
        // surviving tree against the empty root, as for an initial generation.
        let index = *self.gen_index.get(&parent?)?;
        self.generations.as_slice().get(index)?.root
    }

    pub(crate) fn changes<'a>(
        &'a self,
        generation: Generation<'a, 'id>,
    ) -> impl Iterator<Item = (&'a str, Option<AppHash>)> {
        generation.bindings.changes(self.parent_root(generation.parent))
    }

    /// Slice of all active per-directory pins sorted by `(dir, command_name)`.
    #[inline]
    #[must_use]
    pub fn directory_pins(&self) -> &[DirectoryPin<'id>] {
        self.dir_pins.as_slice()
    }

    /// O(1) lookup of a generation by [`GenerationId`].
    #[inline]
    #[must_use]
    pub fn get_generation(&self, id: GenerationId) -> Option<Generation<'_, 'id>> {
        let &idx = self.gen_index.get(&id)?;
        Some(self.view(*self.generations.as_slice().get(idx)?))
    }

    /// O(1) lookup of the currently active generation.
    #[inline]
    #[must_use]
    pub fn active_generation(&self) -> Option<Generation<'_, 'id>> {
        let id = self.active_gen?;
        self.get_generation(id)
    }

    /// Atomically creates `gen N+1` binding `command_name -> app_hash` (inheriting all other
    /// bindings from the current `active_gen`) and flips `active_gen` to `gen N+1`.
    pub fn promote<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        command_name: &str,
        app_hash: AppHash,
    ) -> Result<GenerationId, ProfileError> {
        self.promote_batch(alloc, &[(command_name, app_hash)])
    }

    /// Atomically creates `gen N+1` applying all `(command_name, app_hash)` updates in one
    /// generation commit and flips `active_gen`.
    pub fn promote_batch<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        updates: &[(&str, AppHash)],
    ) -> Result<GenerationId, ProfileError> {
        if updates.is_empty() {
            return Err(ProfileError::EmptyManifest);
        }
        for &(cmd, _) in updates {
            validate_identifier(cmd)?;
        }

        self.commit(alloc, updates.iter().map(|&(name, hash)| (name, Some(hash))))
    }

    /// Removing an absent command creates an unchanged generation.
    pub fn remove_command<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        command_name: &str,
    ) -> Result<GenerationId, ProfileError> {
        validate_identifier(command_name)?;
        self.active_gen.ok_or(ProfileError::NoActiveGeneration)?;
        self.commit(alloc, core::iter::once((command_name, None)))
    }

    fn commit<'a, A: Allocator>(
        &mut self,
        brand: &BrandedAlloc<'id, A>,
        updates: impl Iterator<Item = (&'a str, Option<AppHash>)>,
    ) -> Result<GenerationId, ProfileError> {
        let id = GenerationId::new(self.next_gen_id).ok_or(ProfileError::GenerationIdOverflow)?;
        // The wire decoder reserves MAX. Reject its predecessor before appending.
        let next = self.next_gen_id.checked_add(1)
            .filter(|&n| n != u64::MAX)
            .ok_or(ProfileError::GenerationIdOverflow)?;
        let erased = Erased::new(brand.alloc());
        with alloc = erased.handle() {
            self.append(brand, id, self.active_gen, false, updates, None)?;
        }
        self.next_gen_id = next;
        self.active_gen = Some(id);
        Ok(id)
    }

    // Published nodes are immutable. Only nodes created in this batch may be
    // updated in place. Roll back both pools to the same checkpoint on error.
    fn append<'a, A: Allocator>(
        &mut self,
        brand: &BrandedAlloc<'id, A>,
        id: GenerationId,
        parent: Option<GenerationId>,
        pinned: bool,
        updates: impl Iterator<Item = (&'a str, Option<AppHash>)>,
        expected: Option<GenerationHash>,
    ) -> Result<(), ProfileError> using alloc: Alloc<'_> {
        self.generations.try_reserve(1)?;
        self.gen_index.try_reserve(brand, 1)?;
        let start = self.nodes.len();
        let leaf_start = self.leaves.len();
        let result = (|| {
            let mut root = self.parent_root(parent);
            for (name, value) in updates {
                let (next, changed) = self.edit(brand.brand(), start, root, name, value)?;
                if !changed && expected.is_some() {
                    return Err(ProfileError::WireUnsortedBindings);
                }
                root = next;
            }
            if let Some(expected) = expected {
                let bindings = self.bindings(root);
                if bindings.len() > crate::wire::MAX_WIRE_BINDINGS_PER_GEN {
                    return Err(ProfileError::WireLimitExceeded);
                }
                let actual = bindings.hash();
                if actual != expected {
                    return Err(ProfileError::WireGenerationHashMismatch { expected, actual });
                }
            }
            let index = self.generations.len();
            self.generations.try_push(Snapshot { id, parent, pinned, root })?;
            if let Err(refused) = self.gen_index.try_insert(brand, id, index) {
                let _ = self.generations.pop();
                return Err(ProfileError::AllocFailed(refused.why));
            }
            Ok(())
        })();
        if result.is_err() {
            self.truncate_pools(start, leaf_start)?;
        }
        result
    }

    fn truncate_pools(
        &mut self,
        nodes: usize,
        leaves: usize,
    ) -> Result<(), ProfileError> using alloc: Alloc<'_> {
        self.nodes.truncate(nodes);
        while self.leaves.len() > leaves {
            self.leaves.pop().ok_or(ProfileError::WireUnsortedBindings)?.drop_with(alloc);
        }
        Ok(())
    }

    fn write_node(
        &mut self,
        reuse: Option<usize>,
        node: Node,
    ) -> Result<usize, ProfileError> using alloc: Alloc<'_> {
        if let Some(i) = reuse {
            *self.nodes.as_mut_slice().get_mut(i).ok_or(ProfileError::WireUnsortedBindings)? = node;
            Ok(i)
        } else {
            let i = self.nodes.len();
            self.nodes.try_push(node)?;
            Ok(i)
        }
    }

    fn branch(
        &mut self,
        reuse: Option<usize>,
        branch: Branch,
    ) -> Result<usize, ProfileError> using alloc: Alloc<'_> {
        let [left, right] = branch.children;
        let nodes = self.nodes.as_slice();
        let left = *nodes.get(left).ok_or(ProfileError::WireUnsortedBindings)?;
        let right = *nodes.get(right).ok_or(ProfileError::WireUnsortedBindings)?;
        let bit = u16::try_from(branch.bit).map_err(ProfileError::NameBitOverflow)?.to_le_bytes();
        self.write_node(reuse, Node {
            hash: generation_hash(
                b"BZEX01.radix.branch",
                &[&bit, left.hash.as_bytes(), right.hash.as_bytes()],
            ),
            first: left.first,
            len: left.len.checked_add(right.len).ok_or(ProfileError::SlabOverflow)?,
            branch: Some(branch),
        })
    }

    // Patricia insertion splits at the first differing bit. With no unary
    // nodes this shape depends only on keys, including after a deletion.
    fn edit(
        &mut self,
        brand: Brand<'id>,
        start: usize,
        root: Option<usize>,
        name: &str,
        value: Option<AppHash>,
    ) -> Result<(Option<usize>, bool), ProfileError> using alloc: Alloc<'_> {
        let candidate = self.bindings(root).candidate(name);
        let existing = candidate.filter(|b| b.command_name() == name);
        if existing.map(|b| b.app_hash) == value {
            return Ok((root, false));
        }
        let split = match candidate {
            Some(binding) => split_bit(name, binding.command_name())?,
            None => KEY_BITS,
        };
        let mut path = [0usize; KEY_BITS];
        let mut depth = 0;
        let mut current = root;
        while let Some(i) = current {
            let node = self.nodes.as_slice().get(i).ok_or(ProfileError::WireUnsortedBindings)?;
            let Some(branch) = node.branch else { break };
            if branch.bit >= split {
                break;
            }
            *path.get_mut(depth).ok_or(ProfileError::InvalidName)? = i;
            depth += 1;
            current = Some(*branch.children.get(side(name, branch.bit))
                .ok_or(ProfileError::WireUnsortedBindings)?);
        }

        let mut ancestors = path.get(..depth).ok_or(ProfileError::InvalidName)?;
        let mut child = if let Some(app_hash) = value {
            let reuse = current.filter(|&i| split == KEY_BITS && i >= start);
            let first = if let Some(i) = reuse {
                let first = self.nodes.as_slice().get(i).ok_or(ProfileError::WireUnsortedBindings)?.first;
                self.leaves.as_mut_slice().get_mut(first)
                    .ok_or(ProfileError::WireUnsortedBindings)?.app_hash = app_hash;
                first
            } else {
                let first = self.leaves.len();
                self.leaves.try_reserve(1)?;
                let binding = CommandBinding {
                    _brand: brand,
                    command_name: String::try_from_str(name)?,
                    app_hash,
                };
                if let Err(refused) = self.leaves.try_push(binding) {
                    refused.value.drop_with(alloc);
                    return Err(ProfileError::AllocFailed(refused.why));
                }
                first
            };
            let leaf = self.write_node(reuse, Node {
                hash: generation_hash(b"BZEX01.radix.leaf", &[name.as_bytes(), app_hash.as_bytes()]),
                first, len: 1, branch: None,
            })?;
            if split == KEY_BITS {
                leaf
            } else {
                let peer = current.ok_or(ProfileError::WireUnsortedBindings)?;
                let children = if side(name, split) == 0 { [leaf, peer] } else { [peer, leaf] };
                self.branch(None, Branch { bit: split, children })?
            }
        } else {
            let Some((&parent_index, rest)) = ancestors.split_last() else {
                return Ok((None, true));
            };
            ancestors = rest;
            let parent = self.nodes.as_slice().get(parent_index)
                .and_then(|node| node.branch).ok_or(ProfileError::WireUnsortedBindings)?;
            let [left, right] = parent.children;
            if side(name, parent.bit) == 0 { right } else { left }
        };
        for &i in ancestors.iter().rev() {
            let mut branch = self.nodes.as_slice().get(i)
                .and_then(|node| node.branch).ok_or(ProfileError::WireUnsortedBindings)?;
            *branch.children.get_mut(side(name, branch.bit))
                .ok_or(ProfileError::WireUnsortedBindings)? = child;
            child = self.branch((i >= start).then_some(i), branch)?;
        }
        Ok((Some(child), true))
    }

    /// O(1) atomic rollback flipping `active_gen` back to the active generation's parent.
    pub fn rollback(&mut self) -> Result<GenerationId, ProfileError> {
        let active_id = self.active_gen.ok_or(ProfileError::NoActiveGeneration)?;
        let active = self
            .get_generation(active_id)
            .ok_or(ProfileError::GenerationNotFound { id: active_id })?;
        let parent_id = active
            .parent
            .ok_or(ProfileError::NoParentGeneration { id: active_id })?;
        if !self.gen_index.contains_key(&parent_id) {
            return Err(ProfileError::GenerationNotFound { id: parent_id });
        }
        self.active_gen = Some(parent_id);
        Ok(parent_id)
    }

    /// O(1) atomic switch of `active_gen` to any surviving generation `id`.
    pub fn switch_to(&mut self, id: GenerationId) -> Result<(), ProfileError> {
        if !self.gen_index.contains_key(&id) {
            return Err(ProfileError::GenerationNotFound { id });
        }
        self.active_gen = Some(id);
        Ok(())
    }

    /// Marks generation `id` as pinned so GC will retain it and every app/CodeRecord it reaches.
    pub fn pin_generation(&mut self, id: GenerationId) -> Result<(), ProfileError> {
        let &idx = self
            .gen_index
            .get(&id)
            .ok_or(ProfileError::GenerationNotFound { id })?;
        self.generations.as_mut_slice().get_mut(idx)
            .ok_or(ProfileError::GenerationNotFound { id })?.pinned = true;
        Ok(())
    }

    /// Removes the explicit pin on generation `id`.
    pub fn unpin_generation(&mut self, id: GenerationId) -> Result<(), ProfileError> {
        let &idx = self
            .gen_index
            .get(&id)
            .ok_or(ProfileError::GenerationNotFound { id })?;
        self.generations.as_mut_slice().get_mut(idx)
            .ok_or(ProfileError::GenerationNotFound { id })?.pinned = false;
        Ok(())
    }

    /// Pins `command_name -> app_hash` for directory `dir` (and its descendants unless overridden
    /// by a deeper directory pin). Rejects path traversal and invalid paths.
    pub fn pin_directory<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        dir: &str,
        command_name: &str,
        app_hash: AppHash,
    ) -> Result<(), ProfileError> {
        validate_identifier(command_name)?;
        let erased = Erased::new(alloc.alloc());
        let handle = erased.handle();
        let canonical = LinearGuard::new(
            with alloc = handle { canonicalize_dir_path(dir)? },
            |s| s.drop_with(handle),
        );

        let pos = self.dir_pins.as_slice().binary_search_by(|pin| {
            pin.dir
                .as_str()
                .cmp(canonical.as_str())
                .then_with(|| pin.command_name.as_str().cmp(command_name))
        });

        match pos {
            Ok(idx) => {
                self.dir_pins.as_mut_slice().get_mut(idx)
                    .ok_or(ProfileError::WireUnsortedDirectoryPins)?.app_hash = app_hash;
                Ok(())
            }
            Err(insert_at) => {
                let pin_brand = alloc.brand();
                with alloc = handle {
                    self.dir_pins.try_reserve(1)?;
                    let cmd = String::try_from_str(command_name)?;
                    let pin = DirectoryPin {
                        _brand: pin_brand,
                        dir: LinearGuard::dismiss(canonical),
                        command_name: cmd,
                        app_hash,
                    };
                    if let Err(refused) = self.dir_pins.try_insert_shift(insert_at, pin) {
                        refused.value.drop_with(handle);
                        return Err(ProfileError::AllocFailed(refused.why));
                    }
                }
                Ok(())
            }
        }
    }

    /// Removes a per-directory pin for `(dir, command_name)`. Returns `true` if a pin existed.
    pub fn unpin_directory<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        dir: &str,
        command_name: &str,
    ) -> Result<bool, ProfileError> {
        validate_identifier(command_name)?;
        let erased = Erased::new(alloc.alloc());
        let handle = erased.handle();
        let canonical = LinearGuard::new(
            with alloc = handle { canonicalize_dir_path(dir)? },
            |s| s.drop_with(handle),
        );

        let pos = self.dir_pins.as_slice().binary_search_by(|pin| {
            pin.dir
                .as_str()
                .cmp(canonical.as_str())
                .then_with(|| pin.command_name.as_str().cmp(command_name))
        });
        match pos {
            Ok(idx) => {
                let removed = self.dir_pins.remove_shift(idx);
                removed.free(alloc);
                Ok(true)
            }
            Err(_) => Ok(false),
        }
    }

    /// Deterministically resolves `command_name` from `cwd`:
    /// 1. Validates and canonicalizes `cwd` (rejecting any `..`, `.`, NUL, relative path, or
    ///    duplicate separators).
    /// 2. Walks `cwd` and each ancestor directory from deepest to shallowest, returning the first
    ///    matching per-directory pin.
    /// 3. Falls back to `active_gen`'s binding for `command_name`.
    pub fn resolve_command<A: Allocator>(
        &self,
        alloc: &BrandedAlloc<'id, A>,
        cwd: &str,
        command_name: &str,
    ) -> Result<Option<ResolvedCommand>, ProfileError> {
        validate_identifier(command_name)?;
        let erased = Erased::new(alloc.alloc());
        let handle = erased.handle();
        let canonical = LinearGuard::new(
            with alloc = handle { canonicalize_dir_path(cwd)? },
            |s| s.drop_with(handle),
        );

        let mut cursor: Option<&str> = Some(canonical.as_str());
        let mut depth = 0u32;
        while let Some(dir) = cursor {
            if let Ok(idx) = self.dir_pins.as_slice().binary_search_by(|pin| {
                pin.dir
                    .as_str()
                    .cmp(dir)
                    .then_with(|| pin.command_name.as_str().cmp(command_name))
            }) {
                return Ok(Some(ResolvedCommand {
                    app_hash: self.dir_pins.as_slice().get(idx)
                        .ok_or(ProfileError::WireUnsortedDirectoryPins)?.app_hash,
                    source: ResolutionSource::DirectoryPin { ancestor_depth: depth },
                }));
            }
            cursor = parent_canonical_dir(dir);
            depth = depth.saturating_add(1);
        }

        if let Some(active_id) = self.active_gen {
            if let Some(gen_entry) = self.get_generation(active_id) {
                if let Some(app_hash) = gen_entry.lookup(command_name) {
                    return Ok(Some(ResolvedCommand {
                        app_hash,
                        source: ResolutionSource::ActiveGeneration(active_id),
                    }));
                }
            }
        }

        Ok(None)
    }

    /// Zero-allocation fast path for resolving `command_name` from an already-canonical POSIX or
    /// uppercase-drive Windows path (still strictly rejects traversal and invalid paths!).
    pub fn resolve_command_canonical(
        &self,
        canonical_cwd: &str,
        command_name: &str,
    ) -> Result<Option<ResolvedCommand>, ProfileError> {
        validate_identifier(command_name)?;
        validate_canonical_path(canonical_cwd)?;

        let mut cursor: Option<&str> = Some(canonical_cwd);
        let mut depth = 0u32;
        while let Some(dir) = cursor {
            if let Ok(idx) = self.dir_pins.as_slice().binary_search_by(|pin| {
                pin.dir
                    .as_str()
                    .cmp(dir)
                    .then_with(|| pin.command_name.as_str().cmp(command_name))
            }) {
                return Ok(Some(ResolvedCommand {
                    app_hash: self.dir_pins.as_slice().get(idx)
                        .ok_or(ProfileError::WireUnsortedDirectoryPins)?.app_hash,
                    source: ResolutionSource::DirectoryPin { ancestor_depth: depth },
                }));
            }
            cursor = parent_canonical_dir(dir);
            depth = depth.saturating_add(1);
        }

        if let Some(active_id) = self.active_gen {
            if let Some(gen_entry) = self.get_generation(active_id) {
                if let Some(app_hash) = gen_entry.lookup(command_name) {
                    return Ok(Some(ResolvedCommand {
                        app_hash,
                        source: ResolutionSource::ActiveGeneration(active_id),
                    }));
                }
            }
        }

        Ok(None)
    }

    /// Removes dead generations selected by GC, retaining historical parent ids
    /// while compacting shared nodes reachable from any surviving root.
    pub(crate) fn remove_dead_generations<A: Allocator>(
        &mut self,
        brand: &BrandedAlloc<'id, A>,
        dead_generations: &[GenerationId],
    ) -> Result<u64, ProfileError> using alloc: Alloc<'_> {
        if dead_generations.is_empty() {
            return Ok(0);
        }

        // Verify none of the dead generations is active or pinned before mutating.
        for &dead_id in dead_generations {
            if self.active_gen == Some(dead_id) {
                return Err(ProfileError::CannotReclaimLiveGeneration { id: dead_id });
            }
            if let Some(g) = self.get_generation(dead_id) {
                if g.pinned {
                    return Err(ProfileError::CannotReclaimLiveGeneration { id: dead_id });
                }
            }
        }

        let mut dead_set = LinearGuard::new(
            UnmanagedMap::try_with_capacity_and_hasher_in(
                brand,
                dead_generations.len().min(self.generations.len()),
                BuildKeyHasher::new(),
            )?,
            |m| m.free(brand),
        );
        for &id in dead_generations {
            dead_set.try_insert(brand, id, ())?;
        }

        // Stage all fallible work before changing any published root.
        let mut survivors = LinearGuard::new(
            CompactVec::try_with_capacity(self.generations.len())?,
            |v| v.drop_with(alloc),
        );
        let mut index = LinearGuard::new(
            UnmanagedMap::try_with_capacity_and_hasher_in(
                brand, self.generations.len(), BuildKeyHasher::new(),
            )?,
            |m| m.free(brand),
        );
        let mut nodes = LinearGuard::new(
            CompactVec::try_with_capacity(self.nodes.len())?,
            |v| v.drop_with(alloc),
        );
        let mut leaves = LinearGuard::new(
            CompactVec::try_with_capacity(self.leaves.len())?,
            |v| v.drop_with(alloc),
        );
        for _ in self.nodes.as_slice() {
            nodes.try_push(None::<usize>)?;
        }
        for _ in self.leaves.as_slice() {
            leaves.try_push(None::<usize>)?;
        }
        let mut removed = 0;
        let mut stack = Frontier::new(None);
        for &g in self.generations.as_slice() {
            if dead_set.contains_key(&g.id) {
                removed += 1;
                continue;
            }
            index.try_insert(brand, g.id, survivors.len())?;
            survivors.try_push(g)?;
            stack.visit_leaves(
                g.root,
                self.nodes.as_slice(),
                |i| {
                    let slot = nodes.as_mut_slice().get_mut(i)
                        .ok_or(ProfileError::WireUnsortedBindings)?;
                    Ok(slot.replace(i).is_none())
                },
                |leaf| {
                    *leaves.as_mut_slice().get_mut(leaf)
                        .ok_or(ProfileError::WireUnsortedBindings)? = Some(leaf);
                    Ok(())
                },
            )?;
        }

        // The traversal marked every child and root. Check cached first-leaf
        // references too before moving any live data.
        for (node, mark) in self.nodes.as_slice().iter().zip(nodes.as_slice()) {
            if mark.is_some() && !matches!(leaves.as_slice().get(node.first), Some(Some(_))) {
                return Err(ProfileError::WireUnsortedBindings);
            }
        }

        // Compact in place. Counts never exceed the corresponding source indices.
        let mut leaf_count = 0;
        for (i, slot) in leaves.as_mut_slice().iter_mut().enumerate() {
            if slot.is_some() {
                *slot = Some(leaf_count);
                if i != leaf_count {
                    let Some([dest, .., src]) = self.leaves.as_mut_slice().get_mut(leaf_count..=i) else {
                        return Err(ProfileError::WireUnsortedBindings);
                    };
                    swap_linear(dest, src);
                }
                leaf_count += 1;
            }
        }
        let mut node_count = 0;
        for (i, slot) in nodes.as_mut_slice().iter_mut().enumerate() {
            if slot.is_some() {
                *slot = Some(node_count);
                if i != node_count {
                    let Some([dest, .., src]) = self.nodes.as_mut_slice().get_mut(node_count..=i) else {
                        return Err(ProfileError::WireUnsortedBindings);
                    };
                    core::mem::swap(dest, src);
                }
                node_count += 1;
            }
        }
        let remap = |i: usize| nodes.as_slice().get(i).copied().flatten()
            .ok_or(ProfileError::WireUnsortedBindings);
        for node in self.nodes.as_mut_slice().iter_mut().take(node_count) {
            node.first = leaves.as_slice().get(node.first).copied().flatten()
                .ok_or(ProfileError::WireUnsortedBindings)?;
            if let Some(branch) = &mut node.branch {
                let [left, right] = branch.children;
                branch.children = [remap(left)?, remap(right)?];
            }
        }
        for g in survivors.as_mut_slice() {
            g.root = g.root.map(remap).transpose()?;
        }
        self.truncate_pools(node_count, leaf_count)?;
        replace_linear(&mut self.gen_index, LinearGuard::dismiss(index)).free(brand);
        replace_linear(&mut self.generations, LinearGuard::dismiss(survivors)).drop_with(alloc);
        Ok(removed)
    }

    /// Replay a strictly sorted delta against a historical root and verify it
    /// before publishing. GC may have pruned the parent, but never a future id.
    pub(crate) fn push_verified_wire_generation<A: Allocator>(
        &mut self,
        brand: &BrandedAlloc<'id, A>,
        id: GenerationId,
        parent: Option<GenerationId>,
        pinned: bool,
        expected_root_hash: GenerationHash,
        updates: &[(&str, Option<AppHash>)],
    ) -> Result<(), ProfileError> using alloc: Alloc<'_> {
        if let Some(pid) = parent {
            if pid >= id {
                return Err(ProfileError::WireInvalidParent { id, parent: pid });
            }
        }
        if let Some(last) = self.generations.as_slice().last() {
            if id == last.id {
                return Err(ProfileError::WireDuplicateGeneration { id });
            }
            if id < last.id {
                return Err(ProfileError::WireNonMonotonicGeneration { prev: last.id, next: id });
            }
        }
        let mut previous = None;
        for &(name, _) in updates {
            validate_identifier(name)?;
            if previous.is_some_and(|prev| prev >= name) {
                return Err(ProfileError::WireUnsortedBindings);
            }
            previous = Some(name);
        }
        self.append(brand, id, parent, pinned, updates.iter().copied(), Some(expected_root_hash))
    }

    pub(crate) fn push_verified_wire_dir_pin(
        &mut self,
        brand: Brand<'id>,
        dir: &str,
        command_name: &str,
        app_hash: AppHash,
    ) -> Result<(), ProfileError> using alloc: Alloc<'_> {
        validate_identifier(command_name)?;
        let canonical = LinearGuard::new(canonicalize_dir_path(dir)?, |s| s.drop_with(alloc));
        if canonical.as_str() != dir {
            return Err(ProfileError::InvalidPath);
        }
        if let Some(last) = self.dir_pins.as_slice().last() {
            let ord = last
                .dir
                .as_str()
                .cmp(canonical.as_str())
                .then_with(|| last.command_name.as_str().cmp(command_name));
            if ord != Ordering::Less {
                return Err(ProfileError::WireUnsortedDirectoryPins);
            }
        }
        self.dir_pins.try_reserve(1)?;
        let cmd = String::try_from_str(command_name)?;
        let pin = DirectoryPin {
            _brand: brand,
            dir: LinearGuard::dismiss(canonical),
            command_name: cmd,
            app_hash,
        };
        if let Err(refused) = self.dir_pins.try_push(pin) {
            refused.value.drop_with(alloc);
            return Err(ProfileError::AllocFailed(refused.why));
        }
        Ok(())
    }

    pub(crate) fn set_wire_header_state(
        &mut self,
        next_gen_id: u64,
        active_gen: Option<GenerationId>,
    ) -> Result<(), ProfileError> {
        if next_gen_id == 0 || next_gen_id == u64::MAX {
            return Err(ProfileError::GenerationIdOverflow);
        }
        if let Some(last) = self.generations.as_slice().last() {
            if next_gen_id <= last.id.raw() {
                return Err(ProfileError::GenerationIdOverflow);
            }
        }
        if !self.generations.is_empty() && active_gen.is_none() {
            return Err(ProfileError::WireMissingActiveGeneration);
        }
        if let Some(aid) = active_gen {
            if !self.gen_index.contains_key(&aid) {
                return Err(ProfileError::GenerationNotFound { id: aid });
            }
        }
        self.next_gen_id = next_gen_id;
        self.active_gen = active_gen;
        Ok(())
    }

    /// Frees all generations, bindings, index maps, and directory pins back to `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let erased = Erased::new(alloc.alloc());
        let handle = erased.handle();
        self.dir_pins.drop_with_alloc_elems(handle);
        self.gen_index.free(alloc);
        self.leaves.drop_with_alloc_elems(handle);
        self.nodes.drop_with(handle);
        self.generations.drop_with(handle);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for GenerationLog<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}

#[test]
fn radix_paths_share_siblings_and_authenticate_canonical_prefixes() {
    use blaze_own::testing::{Counting, heap};
    use crate::tests::{ok, some};

    let counting = Counting::new(heap().alloc());
    BrandedAlloc::scope(&counting, |alloc| {
        let mut log = LinearGuard::new(GenerationLog::new(), |l| l.free(alloc));
        let mut reverse = LinearGuard::new(GenerationLog::new(), |l| l.free(alloc));
        let a = AppHash([1; 32]);
        let b = AppHash([2; 32]);
        let names = [("aa", a), ("a", a), ("aaa", a), ("b", a), ("é", a)];
        let base = ok(log.promote_batch(alloc, &names), "base");
        for &(name, hash) in names.iter().rev() {
            ok(reverse.promote(alloc, name, hash), "reverse insertion");
        }
        let digest = some(log.get_generation(base), "base").root_hash;
        assert_eq!(digest, some(reverse.active_generation(), "reverse").root_hash);
        assert_eq!(log.nodes.len(), 2 * names.len() - 1);
        let count = log.nodes.len();
        ok(log.promote_batch(alloc, &[("é", a), ("é", b)]), "replace");
        // Only the root and the high-bit leaf change. All ASCII keys share a subtree.
        assert_eq!(log.nodes.len(), count + 2);
        assert_eq!(log.leaves.len(), names.len() + 1);
        let mut visited = 0;
        ok(log.visit_apps(alloc, |_| true, |_| {
            visited += 1;
            Ok(())
        }), "visit shared leaves");
        assert_eq!(visited, names.len() + 1);
        assert_eq!(some(log.get_generation(base), "base").lookup("é"), Some(a));
        let replaced = some(log.active_generation(), "replacement");
        assert_ne!(digest, replaced.root_hash);
        assert!(log.changes(replaced).eq([("é", Some(b))]));
        ok(log.remove_command(alloc, "é"), "remove");
        assert!(log.changes(some(log.active_generation(), "removed")).eq([("é", None)]));
        ok(log.promote(alloc, "é", a), "restore");
        assert_eq!(some(log.active_generation(), "restored").root_hash, digest);
    });
    counting.assert_empty();
}
