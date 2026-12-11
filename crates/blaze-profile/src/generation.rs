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

use blaze_blake3::{Engine, Hasher as Blake3Hasher, Mode};
use blaze_hash::{BuildKeyHasher, UnmanagedMap};
use blaze_own::{
    BrandedAlloc, DropWith, LinearGuard, UnmanagedString, UnmanagedVec, replace_linear, swap_linear,
};

use crate::dedup::{AppHash, GenerationHash, ProfileError, hash_bytes, validate_identifier};

/// Domain tag for `GenerationHash`.
const DOMAIN_GENERATION: &[u8] = b"blaze-profile.v1.generation";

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
    pub command_name: UnmanagedString<'id>,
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

    pub fn try_clone_in<A: Allocator>(
        &self,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<Self, ProfileError> {
        let name = self.command_name.try_clone_in(alloc)?;
        Ok(Self { command_name: name, app_hash: self.app_hash })
    }

    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.command_name.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for CommandBinding<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}

/// Immutable profile generation snapshot.
///
/// `bindings` are strictly sorted by `command_name` so lookups run in O(log N) and wire
/// encoding / root hashing are 100% canonical.
#[blaze::linear]
pub struct Generation<'id> {
    pub id: GenerationId,
    pub parent: Option<GenerationId>,
    pub pinned: bool,
    pub root_hash: GenerationHash,
    pub bindings: UnmanagedVec<'id, CommandBinding<'id>>,
}

impl<'id> Generation<'id> {
    /// O(log N) lookup of `command_name` in this generation's sorted binding table.
    #[must_use]
    pub fn lookup(&self, command_name: &str) -> Option<AppHash> {
        let slice = self.bindings.as_slice();
        let idx = slice
            .binary_search_by(|b| b.command_name.as_str().cmp(command_name))
            .ok()?;
        Some(slice[idx].app_hash)
    }

    #[blaze::consumes]
    pub fn free<A: Allocator>(mut self, alloc: &BrandedAlloc<'id, A>) {
        while let Some(b) = self.bindings.pop() {
            b.free(alloc);
        }
        self.bindings.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for Generation<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}

/// Computes the deterministic BLAKE3 [`GenerationHash`] for a generation's metadata and sorted
/// bindings.
#[must_use]
pub fn compute_generation_hash(
    id: GenerationId,
    parent: Option<GenerationId>,
    bindings: &[(&str, AppHash)],
) -> GenerationHash {
    let mut h = Blake3Hasher::on(Engine::SCALAR, Mode::Hash);
    hash_bytes(&mut h, DOMAIN_GENERATION);
    h.update(&id.raw().to_le_bytes());
    let parent_raw = parent.map_or(0u64, GenerationId::raw);
    h.update(&parent_raw.to_le_bytes());
    let count = u64::try_from(bindings.len()).unwrap_or(u64::MAX);
    h.update(&count.to_le_bytes());
    for &(cmd, app_hash) in bindings {
        hash_bytes(&mut h, cmd.as_bytes());
        h.update(app_hash.as_bytes());
    }
    GenerationHash(h.finalize())
}

fn compute_generation_hash_from_owned(
    id: GenerationId,
    parent: Option<GenerationId>,
    bindings: &[CommandBinding<'_>],
) -> GenerationHash {
    let mut h = Blake3Hasher::on(Engine::SCALAR, Mode::Hash);
    hash_bytes(&mut h, DOMAIN_GENERATION);
    h.update(&id.raw().to_le_bytes());
    let parent_raw = parent.map_or(0u64, GenerationId::raw);
    h.update(&parent_raw.to_le_bytes());
    let count = u64::try_from(bindings.len()).unwrap_or(u64::MAX);
    h.update(&count.to_le_bytes());
    for b in bindings {
        hash_bytes(&mut h, b.command_name.as_str().as_bytes());
        h.update(b.app_hash.as_bytes());
    }
    GenerationHash(h.finalize())
}

/// Per-directory override pinning `(canonical_dir, command_name) -> AppHash`.
#[blaze::linear]
pub struct DirectoryPin<'id> {
    pub dir: UnmanagedString<'id>,
    pub command_name: UnmanagedString<'id>,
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
        self.command_name.free(alloc);
        self.dir.free(alloc);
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
pub fn canonicalize_dir_path<'id, A: Allocator>(
    alloc: &BrandedAlloc<'id, A>,
    raw: &str,
) -> Result<UnmanagedString<'id>, ProfileError> {
    if raw.is_empty() || raw.len() > MAX_PATH_LEN {
        return Err(ProfileError::InvalidPath);
    }
    let bytes = raw.as_bytes();
    for &b in bytes {
        if b == b'\0' || b < 0x20 || b == 0x7f {
            return Err(ProfileError::InvalidPath);
        }
    }

    let (prefix_len, is_windows_drive) = if bytes[0] == b'/' {
        // Reject literal backslashes inside POSIX paths to avoid cross-platform separator aliasing.
        if bytes.contains(&b'\\') {
            return Err(ProfileError::InvalidPath);
        }
        (1usize, false)
    } else if bytes.len() >= 3
        && bytes[0].is_ascii_alphabetic()
        && bytes[1] == b':'
        && (bytes[2] == b'/' || bytes[2] == b'\\')
    {
        (3usize, true)
    } else {
        if raw == ".." || raw.starts_with("../") || raw.starts_with("..\\") {
            return Err(ProfileError::PathTraversal);
        }
        return Err(ProfileError::InvalidPath);
    };

    let mut out = LinearGuard::new(
        UnmanagedString::try_with_capacity_in(alloc, raw.len())?,
        |s| s.free(alloc),
    );

    if is_windows_drive {
        let upper = bytes[0].to_ascii_uppercase();
        out.try_push(alloc, char::from(upper))?;
        out.try_push(alloc, ':')?;
        out.try_push(alloc, '/')?;
    } else {
        out.try_push(alloc, '/')?;
    }

    let rest = &raw[prefix_len..];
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
            out.try_push(alloc, '/')?;
        }
        first = false;
        out.try_push_str(alloc, segment)?;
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
    let (prefix_len, is_windows_drive) = if bytes[0] == b'/' {
        (1usize, false)
    } else if bytes.len() >= 3
        && bytes[0].is_ascii_uppercase()
        && bytes[1] == b':'
        && bytes[2] == b'/'
    {
        (3usize, true)
    } else {
        if canonical == ".." || canonical.starts_with("../") {
            return Err(ProfileError::PathTraversal);
        }
        return Err(ProfileError::InvalidPath);
    };

    let rest = &canonical[prefix_len..];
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
    } else if bytes.len() >= 3 && bytes[1] == b':' && bytes[2] == b'/' {
        3usize
    } else {
        return None;
    };
    if canonical.len() <= root_len {
        return None;
    }
    let sep_pos = canonical.rfind('/')?;
    if sep_pos < root_len {
        Some(&canonical[..root_len])
    } else {
        Some(&canonical[..sep_pos])
    }
}

/// Immutable append-only generation log with O(1) atomic generation pointer flips and
/// deterministic per-directory pinning.
#[blaze::linear]
pub struct GenerationLog<'id> {
    generations: UnmanagedVec<'id, Generation<'id>>,
    gen_index: UnmanagedMap<'id, GenerationId, usize, BuildKeyHasher>,
    active_gen: Option<GenerationId>,
    next_gen_id: u64,
    dir_pins: UnmanagedVec<'id, DirectoryPin<'id>>,
}

impl<'id> GenerationLog<'id> {
    /// Creates an empty generation log with zero allocations.
    #[inline]
    #[must_use]
    pub const fn new() -> Self {
        Self {
            generations: UnmanagedVec::new(),
            gen_index: UnmanagedMap::with_hasher(BuildKeyHasher::new()),
            active_gen: None,
            next_gen_id: 1,
            dir_pins: UnmanagedVec::new(),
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

    /// Slice of all surviving generations in strictly ascending [`GenerationId`] order.
    #[inline]
    #[must_use]
    pub fn generations(&self) -> &[Generation<'id>] {
        self.generations.as_slice()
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
    pub fn get_generation(&self, id: GenerationId) -> Option<&Generation<'id>> {
        let &idx = self.gen_index.get(&id)?;
        self.generations.as_slice().get(idx)
    }

    /// O(1) lookup of the currently active generation.
    #[inline]
    #[must_use]
    pub fn active_generation(&self) -> Option<&Generation<'id>> {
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

        let new_id = GenerationId::new(self.next_gen_id).ok_or(ProfileError::GenerationIdOverflow)?;
        let next_after = self
            .next_gen_id
            .checked_add(1)
            .ok_or(ProfileError::GenerationIdOverflow)?;

        let parent = self.active_gen;
        let base_len = parent
            .and_then(|pid| self.get_generation(pid))
            .map_or(0usize, |g| g.bindings.len());

        let mut bindings = LinearGuard::new(
            UnmanagedVec::<CommandBinding<'id>>::try_with_capacity_in(
                alloc,
                base_len.saturating_add(updates.len()),
            )?,
            |mut v| {
                while let Some(b) = v.pop() {
                    b.free(alloc);
                }
                v.free(alloc);
            },
        );

        // Clone existing bindings from active generation (already sorted).
        if let Some(base_gen) = parent.and_then(|pid| self.get_generation(pid)) {
            for b in base_gen.bindings.as_slice() {
                let cloned = b.try_clone_in(alloc)?;
                if let Err(refused) = bindings.try_push(alloc, cloned) {
                    refused.value.free(alloc);
                    return Err(ProfileError::AllocFailed);
                }
            }
        }

        // Apply each update maintaining strict sorted order by `command_name`.
        for &(cmd, app_hash) in updates {
            let pos = bindings
                .as_slice()
                .binary_search_by(|b| b.command_name.as_str().cmp(cmd));
            match pos {
                Ok(idx) => {
                    bindings.as_mut_slice()[idx].app_hash = app_hash;
                }
                Err(insert_at) => {
                    let name = UnmanagedString::try_from_str_in(alloc, cmd)?;
                    let binding = CommandBinding { command_name: name, app_hash };
                    if let Err(refused) = bindings.try_push(alloc, binding) {
                        refused.value.free(alloc);
                        return Err(ProfileError::AllocFailed);
                    }
                    let slice = bindings.as_mut_slice();
                    let mut i = slice.len().saturating_sub(1);
                    while i > insert_at {
                        if let [prev, curr] = &mut slice[i - 1..=i] {
                            swap_linear(prev, curr);
                        }
                        i -= 1;
                    }
                }
            }
        }

        let root_hash = compute_generation_hash_from_owned(new_id, parent, bindings.as_slice());

        self.generations.try_reserve(alloc, 1)?;
        self.gen_index.try_reserve(alloc, 1)?;

        let slot_idx = self.generations.len();
        let generation = Generation {
            id: new_id,
            parent,
            pinned: false,
            root_hash,
            bindings: LinearGuard::dismiss(bindings),
        };

        if let Err(refused) = self.generations.try_push(alloc, generation) {
            refused.value.free(alloc);
            return Err(ProfileError::AllocFailed);
        }
        if self.gen_index.try_insert(alloc, new_id, slot_idx).is_err() {
            if let Some(g) = self.generations.pop() {
                g.free(alloc);
            }
            return Err(ProfileError::AllocFailed);
        }

        // Single atomic pointer flip.
        self.next_gen_id = next_after;
        self.active_gen = Some(new_id);
        Ok(new_id)
    }

    /// Atomically creates `gen N+1` with `command_name` removed from the active generation's
    /// bindings and flips `active_gen`.
    pub fn remove_command<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        command_name: &str,
    ) -> Result<GenerationId, ProfileError> {
        validate_identifier(command_name)?;
        let parent_id = self.active_gen.ok_or(ProfileError::NoActiveGeneration)?;
        let base_gen = self
            .get_generation(parent_id)
            .ok_or(ProfileError::GenerationNotFound { id: parent_id })?;

        let new_id = GenerationId::new(self.next_gen_id).ok_or(ProfileError::GenerationIdOverflow)?;
        let next_after = self
            .next_gen_id
            .checked_add(1)
            .ok_or(ProfileError::GenerationIdOverflow)?;

        let mut bindings = LinearGuard::new(
            UnmanagedVec::<CommandBinding<'id>>::try_with_capacity_in(alloc, base_gen.bindings.len())?,
            |mut v| {
                while let Some(b) = v.pop() {
                    b.free(alloc);
                }
                v.free(alloc);
            },
        );

        for b in base_gen.bindings.as_slice() {
            if b.command_name.as_str() == command_name {
                continue;
            }
            let cloned = b.try_clone_in(alloc)?;
            if let Err(refused) = bindings.try_push(alloc, cloned) {
                refused.value.free(alloc);
                return Err(ProfileError::AllocFailed);
            }
        }

        let root_hash =
            compute_generation_hash_from_owned(new_id, Some(parent_id), bindings.as_slice());

        self.generations.try_reserve(alloc, 1)?;
        self.gen_index.try_reserve(alloc, 1)?;

        let slot_idx = self.generations.len();
        let generation = Generation {
            id: new_id,
            parent: Some(parent_id),
            pinned: false,
            root_hash,
            bindings: LinearGuard::dismiss(bindings),
        };

        if let Err(refused) = self.generations.try_push(alloc, generation) {
            refused.value.free(alloc);
            return Err(ProfileError::AllocFailed);
        }
        if self.gen_index.try_insert(alloc, new_id, slot_idx).is_err() {
            if let Some(g) = self.generations.pop() {
                g.free(alloc);
            }
            return Err(ProfileError::AllocFailed);
        }

        self.next_gen_id = next_after;
        self.active_gen = Some(new_id);
        Ok(new_id)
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
        self.generations.as_mut_slice()[idx].pinned = true;
        Ok(())
    }

    /// Removes the explicit pin on generation `id`.
    pub fn unpin_generation(&mut self, id: GenerationId) -> Result<(), ProfileError> {
        let &idx = self
            .gen_index
            .get(&id)
            .ok_or(ProfileError::GenerationNotFound { id })?;
        self.generations.as_mut_slice()[idx].pinned = false;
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
        let canonical = LinearGuard::new(canonicalize_dir_path(alloc, dir)?, |s| s.free(alloc));

        let pos = self.dir_pins.as_slice().binary_search_by(|pin| {
            pin.dir
                .as_str()
                .cmp(canonical.as_str())
                .then_with(|| pin.command_name.as_str().cmp(command_name))
        });

        match pos {
            Ok(idx) => {
                self.dir_pins.as_mut_slice()[idx].app_hash = app_hash;
                Ok(())
            }
            Err(insert_at) => {
                let cmd = UnmanagedString::try_from_str_in(alloc, command_name)?;
                let pin = DirectoryPin {
                    dir: LinearGuard::dismiss(canonical),
                    command_name: cmd,
                    app_hash,
                };
                if let Err(refused) = self.dir_pins.try_push(alloc, pin) {
                    refused.value.free(alloc);
                    return Err(ProfileError::AllocFailed);
                }
                let slice = self.dir_pins.as_mut_slice();
                let mut i = slice.len().saturating_sub(1);
                while i > insert_at {
                    if let [prev, curr] = &mut slice[i - 1..=i] {
                        swap_linear(prev, curr);
                    }
                    i -= 1;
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
        let canonical = LinearGuard::new(canonicalize_dir_path(alloc, dir)?, |s| s.free(alloc));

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
        let canonical = LinearGuard::new(canonicalize_dir_path(alloc, cwd)?, |s| s.free(alloc));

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
                    app_hash: self.dir_pins.as_slice()[idx].app_hash,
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
                    app_hash: self.dir_pins.as_slice()[idx].app_hash,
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

    /// Removes dead generations selected by GC, rebuilding `gen_index` cleanly and clearing any
    /// `parent` pointer that referenced a reclaimed generation.
    pub(crate) fn remove_dead_generations<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        dead_generations: &[GenerationId],
    ) -> Result<u64, ProfileError> {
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
                alloc,
                dead_generations.len(),
                BuildKeyHasher::new(),
            )?,
            |m| m.free(alloc),
        );
        for &id in dead_generations {
            dead_set
                .try_insert(alloc, id, ())
                .map_err(|_| ProfileError::AllocFailed)?;
        }

        let gen_len = self.generations.len();
        let mut survivors = LinearGuard::new(
            UnmanagedVec::<Generation<'id>>::try_with_capacity_in(alloc, gen_len)?,
            |mut v| {
                while let Some(g) = v.pop() {
                    g.free(alloc);
                }
                v.free(alloc);
            },
        );
        let mut reversed = LinearGuard::new(
            UnmanagedVec::<Generation<'id>>::try_with_capacity_in(alloc, gen_len)?,
            |mut v| {
                while let Some(g) = v.pop() {
                    g.free(alloc);
                }
                v.free(alloc);
            },
        );
        let mut new_index = LinearGuard::new(
            UnmanagedMap::try_with_capacity_and_hasher_in(alloc, gen_len, BuildKeyHasher::new())?,
            |m| m.free(alloc),
        );

        let mut removed_count = 0u64;
        // Pre-reserved `reversed`, `survivors`, and `new_index` with full `gen_len` capacity,
        // so moving generations out of `self.generations` cannot trigger growth.
        let mut old_gens = LinearGuard::new(
            replace_linear(&mut self.generations, UnmanagedVec::new()),
            |mut v| {
                while let Some(g) = v.pop() {
                    g.free(alloc);
                }
                v.free(alloc);
            },
        );
        while let Some(g) = old_gens.pop() {
            if let Err(refused) = reversed.try_push(alloc, g) {
                refused.value.free(alloc);
                return Err(ProfileError::AllocFailed);
            }
        }

        while let Some(g) = reversed.pop() {
            if dead_set.contains_key(&g.id) {
                g.free(alloc);
                removed_count = removed_count.saturating_add(1);
            } else {
                // Keep `g.parent` intact so `g` remains immutable and its `root_hash` stays valid.
                let idx = survivors.len();
                let gid = g.id;
                if let Err(refused) = survivors.try_push(alloc, g) {
                    refused.value.free(alloc);
                    return Err(ProfileError::AllocFailed);
                }
                if new_index.try_insert(alloc, gid, idx).is_err() {
                    return Err(ProfileError::AllocFailed);
                }
            }
        }

        let old_index = replace_linear(&mut self.gen_index, LinearGuard::dismiss(new_index));
        old_index.free(alloc);
        let empty_prev = replace_linear(&mut self.generations, LinearGuard::dismiss(survivors));
        empty_prev.free(alloc);
        Ok(removed_count)
    }

    /// Sets metadata and pushes a verified generation during wire decoding.
    pub(crate) fn push_verified_wire_generation<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        id: GenerationId,
        parent: Option<GenerationId>,
        pinned: bool,
        expected_root_hash: GenerationHash,
        bindings: UnmanagedVec<'id, CommandBinding<'id>>,
    ) -> Result<(), ProfileError> {
        let mut bindings = LinearGuard::new(bindings, |mut v| {
            while let Some(b) = v.pop() {
                b.free(alloc);
            }
            v.free(alloc);
        });

        // Enforce strictly historical parent invariant (`parent < id` prevents self-parents and cycles).
        if let Some(pid) = parent {
            if pid >= id {
                return Err(ProfileError::WireInvalidParent { id, parent: pid });
            }
        }

        // Validate every command identifier and verify strictly sorted unique command names.
        for b in bindings.as_slice() {
            validate_identifier(b.command_name.as_str())?;
        }
        for pair in bindings.as_slice().windows(2) {
            if pair[0].command_name.as_str().cmp(pair[1].command_name.as_str()) != Ordering::Less {
                return Err(ProfileError::WireUnsortedBindings);
            }
        }

        if let Some(last) = self.generations.as_slice().last() {
            if id <= last.id {
                return Err(ProfileError::WireNonMonotonicGeneration { prev: last.id, next: id });
            }
        }
        if self.gen_index.contains_key(&id) {
            return Err(ProfileError::WireDuplicateGeneration { id });
        }

        let actual_root = compute_generation_hash_from_owned(id, parent, bindings.as_slice());
        if actual_root != expected_root_hash {
            return Err(ProfileError::WireGenerationHashMismatch {
                expected: expected_root_hash,
                actual: actual_root,
            });
        }

        self.generations.try_reserve(alloc, 1)?;
        self.gen_index.try_reserve(alloc, 1)?;
        let idx = self.generations.len();
        let generation = Generation {
            id,
            parent,
            pinned,
            root_hash: actual_root,
            bindings: LinearGuard::dismiss(bindings),
        };
        if let Err(refused) = self.generations.try_push(alloc, generation) {
            refused.value.free(alloc);
            return Err(ProfileError::AllocFailed);
        }
        if self.gen_index.try_insert(alloc, id, idx).is_err() {
            if let Some(g) = self.generations.pop() {
                g.free(alloc);
            }
            return Err(ProfileError::AllocFailed);
        }
        Ok(())
    }

    pub(crate) fn push_verified_wire_dir_pin<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        dir: &str,
        command_name: &str,
        app_hash: AppHash,
    ) -> Result<(), ProfileError> {
        validate_identifier(command_name)?;
        let canonical = LinearGuard::new(canonicalize_dir_path(alloc, dir)?, |s| s.free(alloc));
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
        let cmd = UnmanagedString::try_from_str_in(alloc, command_name)?;
        let pin = DirectoryPin {
            dir: LinearGuard::dismiss(canonical),
            command_name: cmd,
            app_hash,
        };
        if let Err(refused) = self.dir_pins.try_push(alloc, pin) {
            refused.value.free(alloc);
            return Err(ProfileError::AllocFailed);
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
    pub fn free<A: Allocator>(mut self, alloc: &BrandedAlloc<'id, A>) {
        while let Some(pin) = self.dir_pins.pop() {
            pin.free(alloc);
        }
        self.dir_pins.free(alloc);
        self.gen_index.free(alloc);
        while let Some(g) = self.generations.pop() {
            g.free(alloc);
        }
        self.generations.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for GenerationLog<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}
