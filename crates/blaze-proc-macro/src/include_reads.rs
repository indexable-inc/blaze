//! Compile-time inputs, distinct from the reads performed by a running macro or script.
//! Record the exact bytes returned to the compiler (including negative lookups). The
//! portable key contains logical names only. A local sidecar additionally binds each
//! scope to its root for loaders that have no checkout argument. Publish it in the
//! private staging directory together with the artifact, before renaming the directory.
//! Local roots are trusted store metadata. The seal detects corruption, it does not
//! authenticate a publisher. For imported records use the portable set and verify
//! against caller-supplied roots with [`ReadSet::verify_with`].

#![blaze::host_glue]

use std::collections::BTreeMap;
use std::fs::{self, File};
use std::io::{self, ErrorKind, Read, Write};
use std::path::{Path, PathBuf};

pub const SIDECAR: &str = "include-reads";
const MAGIC: &[u8] = b"BZIR01";
const LOCAL: &[u8] = b"BZIL01";
const MAX_PATH: usize = 4096;
const MAX_COUNT: usize = 65_536;
const MAX_BYTES: usize = 16 * 1024 * 1024;
const MAX_LOCAL: usize = MAX_BYTES + 4 * (4 + MAX_PATH) + 64;

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
#[repr(u8)]
pub enum Scope {
    Package = 0,
    Workspace = 1,
    /// Prefix names with the stable dependency or mount identity under this root.
    External = 2,
    /// Use the pack's logical path, including its identity when multiple packs contribute.
    Pack = 3,
}

fn invalid(message: impl Into<String>) -> io::Error {
    io::Error::new(ErrorKind::InvalidData, message.into())
}

pub(crate) fn validate(path: &str) -> io::Result<()> {
    if path.len() > MAX_PATH {
        return Err(invalid("oversized include path"));
    }
    if !blaze_expand::is_root_relative(path) {
        return Err(invalid(format!("non-canonical include path {path:?}")));
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn logical_paths_have_only_portable_normal_components() {
    for path in ["", ".", "a/../b", "a//b", "/abs", "C:rel", "a\\b", "a\0b", "a\nb", "a\u{85}b"] {
        assert!(validate(path).is_err(), "{path:?}");
    }
    assert!(validate("a/name with spaces").is_ok());
    assert!(validate(&"x".repeat(MAX_PATH)).is_ok());
    assert!(validate(&"x".repeat(MAX_PATH + 1)).is_err());
}

/// A missing file is different from an empty file. Repeated observations must agree.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct ReadSet {
    entries: BTreeMap<(Scope, String), Option<[u8; 32]>>,
    payload: usize,
}

impl ReadSet {
    /// Wrap a compiler read without reopening the input or copying the returned bytes.
    /// The reader may borrow from a pack, a source arena, or return an owned buffer.
    pub fn capture<B: AsRef<[u8]>>(
        &mut self,
        scope: Scope,
        path: &str,
        read: impl FnOnce(Scope, &str) -> io::Result<Option<B>>,
    ) -> io::Result<Option<B>> {
        validate(path)?;
        let bytes = read(scope, path)?;
        self.record(scope, path, bytes.as_ref().map(|b| b.as_ref()))?;
        Ok(bytes)
    }

    /// Pass None only for a definite absence, never for an I/O or decoding failure.
    pub fn record(&mut self, scope: Scope, path: &str, bytes: Option<&[u8]>) -> io::Result<()> {
        self.record_digest(scope, path, bytes.map(blaze_sha256::digest))
    }

    /// For readers that already hashed the bytes.
    pub fn record_digest(&mut self, scope: Scope, path: &str, digest: Option<[u8; 32]>) -> io::Result<()> {
        validate(path)?;
        let key = (scope, path.to_owned());
        if let Some(old) = self.entries.get(&key) {
            if *old != digest {
                return Err(invalid(format!("conflicting include reads for {scope:?}/{path}")));
            }
            return Ok(());
        }
        let payload = self.payload + 6 + path.len() + if digest.is_some() { 32 } else { 0 };
        if self.entries.len() >= MAX_COUNT || payload + MAGIC.len() + 4 > MAX_BYTES {
            return Err(invalid("include read set exceeds size limit"));
        }
        self.entries.insert(key, digest);
        self.payload = payload;
        Ok(())
    }

    /// BZIR01, count, then (scope, length, path, present, optional SHA-256).
    /// Counts and lengths are little-endian u32. Both tags are single bytes.
    pub fn encode(&self, mut write: impl FnMut(&[u8])) {
        write(MAGIC);
        write(&size_bytes(self.entries.len()));
        for ((scope, path), digest) in &self.entries {
            write(&[match scope {
                Scope::Package => 0,
                Scope::Workspace => 1,
                Scope::External => 2,
                Scope::Pack => 3,
            }]);
            write(&size_bytes(path.len()));
            write(path.as_bytes());
            write(&[u8::from(digest.is_some())]);
            if let Some(hash) = digest {
                write(hash);
            }
        }
    }

    pub fn decode(mut bytes: &[u8]) -> io::Result<Self> {
        if bytes.len() > MAX_BYTES || take(&mut bytes, MAGIC.len())? != MAGIC {
            return Err(invalid("invalid include read-set header or size"));
        }
        let count = size(&mut bytes, MAX_COUNT)?;
        let mut set = Self::default();
        let mut previous = None;
        for _ in 0..count {
            let scope = match byte(&mut bytes)? {
                0 => Scope::Package,
                1 => Scope::Workspace,
                2 => Scope::External,
                3 => Scope::Pack,
                tag => return Err(invalid(format!("unknown include scope {tag}"))),
            };
            let path = name(&mut bytes)?;
            if matches!(previous, Some(last) if last >= (scope, path)) {
                return Err(invalid("duplicate or unordered include read"));
            }
            previous = Some((scope, path));
            let digest = match byte(&mut bytes)? {
                0 => None,
                1 => Some(array(&mut bytes)?),
                tag => return Err(invalid(format!("invalid include presence {tag}"))),
            };
            set.record_digest(scope, path, digest)?;
        }
        if !bytes.is_empty() {
            return Err(invalid("trailing include read-set bytes"));
        }
        Ok(set)
    }

    pub fn digest(&self) -> [u8; 32] {
        let mut hasher = blaze_sha256::Sha256::new();
        hasher.update(b"blaze compile-time include reads 1\0");
        self.encode(|part| { hasher.update(part); });
        hasher.finish()
    }

    /// Fold the portable read set into an existing module or script SHA-256 key.
    pub fn cache_key(&self, base: &[u8; 32]) -> [u8; 32] {
        let mut hasher = blaze_sha256::Sha256::new();
        hasher.update(b"blaze native artifact with includes 1\0");
        hasher.update(base);
        hasher.update(&self.digest());
        hasher.finish()
    }

    /// A pack or virtual source reader returns SHA-256 of the current bytes, or None
    /// for absence. Propagate all other failures.
    pub fn verify_with(&self, mut read: impl FnMut(Scope, &str) -> io::Result<Option<[u8; 32]>>) -> io::Result<()> {
        for ((scope, path), expected) in &self.entries {
            let actual = read(*scope, path)
                .map_err(|e| io::Error::new(e.kind(), format!("include {scope:?}/{path}: {e}")))?;
            if actual != *expected {
                return Err(invalid(format!("stale compile-time include {scope:?}/{path}")));
            }
        }
        Ok(())
    }

    /// Convenience for a package-only set. Supply an absolute, symlink-free root.
    pub fn verify_at(&self, package: &Path) -> io::Result<()> {
        let root = open_root(package)?;
        self.verify_with(|scope, path| {
            if scope != Scope::Package {
                return Err(invalid("missing non-package include root"));
            }
            file_digest(&root, path)
        })
    }

    fn scopes(&self) -> impl Iterator<Item = Scope> + '_ {
        let mut last = None;
        self.entries.keys().filter_map(move |(scope, _)| {
            let previous = last.replace(*scope);
            (previous != Some(*scope)).then_some(*scope)
        })
    }

    /// Encode for an existing atomic directory publisher. Each used scope has one
    /// canonical local root, in scope order. Pack inputs need a materialized tree here.
    pub fn sidecar_bytes(&self, mut root: impl FnMut(Scope) -> io::Result<PathBuf>) -> io::Result<Vec<u8>> {
        let portable_len = MAGIC.len() + 4 + self.payload;
        let mut out = Vec::with_capacity(LOCAL.len() + 4 + portable_len + 32);
        out.extend_from_slice(LOCAL);
        out.extend_from_slice(&size_bytes(portable_len));
        self.encode(|part| out.extend_from_slice(part));
        for scope in self.scopes() {
            let dir = root(scope)?.canonicalize()?;
            let path = dir.to_str().ok_or_else(|| invalid("non-UTF-8 include root"))?;
            #[cfg(windows)]
            let normalized = path.strip_prefix(r"\\?\").unwrap_or(path).replace('\\', "/");
            #[cfg(windows)]
            let path = normalized.as_str();
            validate_root(path)?;
            out.extend_from_slice(&size_bytes(path.len()));
            out.extend_from_slice(path.as_bytes());
        }
        let seal = hash(LOCAL, &out);
        out.extend_from_slice(&seal);
        verify_local(&out)?;
        Ok(out)
    }

    /// Install a complete manifest atomically inside a caller-owned staging directory.
    pub fn write_sidecar(&self, dir: &Path, root: impl FnMut(Scope) -> io::Result<PathBuf>) -> io::Result<()> {
        let bytes = self.sidecar_bytes(root)?;
        let tmp = dir.join("include-reads.tmp");
        let mut file = File::create_new(&tmp)?;
        let publish = || -> io::Result<()> {
            file.write_all(&bytes)?;
            file.sync_all()?;
            drop(file);
            fs::rename(&tmp, dir.join(SIDECAR))
        };
        if let Err(error) = publish() {
            fs::remove_file(&tmp).map_err(|cleanup| {
                io::Error::new(cleanup.kind(), format!("{error}; removing {}: {cleanup}", tmp.display()))
            })?;
            return Err(error);
        }
        #[cfg(unix)]
        File::open(dir)?.sync_all()?;
        Ok(())
    }
}

fn hash(domain: &[u8], data: &[u8]) -> [u8; 32] {
    let mut hasher = blaze_sha256::Sha256::new();
    hasher.update(domain);
    hasher.update(data);
    hasher.finish()
}

fn size_bytes(n: usize) -> [u8; 4] {
    // All lengths are bounded by MAX_LOCAL before encoding. Saturation
    // produces an invalid field (above every decoder limit) if a bound changes.
    u32::try_from(n).unwrap_or(u32::MAX).to_le_bytes()
}

fn take<'a>(bytes: &mut &'a [u8], n: usize) -> io::Result<&'a [u8]> {
    if n > bytes.len() {
        return Err(invalid("truncated include manifest"));
    }
    let (part, rest) = bytes.split_at(n);
    *bytes = rest;
    Ok(part)
}

fn array<const N: usize>(bytes: &mut &[u8]) -> io::Result<[u8; N]> {
    take(bytes, N)?.try_into().map_err(|error| io::Error::new(ErrorKind::InvalidData, error))
}

fn byte(bytes: &mut &[u8]) -> io::Result<u8> {
    let [value] = array(bytes)?;
    Ok(value)
}

fn size(bytes: &mut &[u8], limit: usize) -> io::Result<usize> {
    let n = usize::try_from(u32::from_le_bytes(array(bytes)?))
        .map_err(|error| io::Error::new(ErrorKind::InvalidData, error))?;
    if n > limit {
        return Err(invalid("oversized include field"));
    }
    Ok(n)
}

fn name<'a>(bytes: &mut &'a [u8]) -> io::Result<&'a str> {
    let n = size(bytes, MAX_PATH)?;
    std::str::from_utf8(take(bytes, n)?).map_err(|error| invalid(format!("non-UTF-8 include path: {error}")))
}

fn validate_root(root: &str) -> io::Result<()> {
    #[cfg(windows)]
    let rel = match root.as_bytes() {
        [drive, b':', b'/', ..] if drive.is_ascii_alphabetic() => root.get(3..).ok_or_else(|| invalid("invalid drive prefix"))?,
        _ => return Err(invalid("expected absolute drive path for include root")),
    };
    #[cfg(not(windows))]
    let rel = root.strip_prefix('/').ok_or_else(|| invalid("expected absolute include root"))?;
    if root.len() > MAX_PATH || rel.is_empty() {
        return Err(invalid("invalid include root"));
    }
    validate(rel)
}

fn verify_local(bytes: &[u8]) -> io::Result<()> {
    let n = bytes.len().checked_sub(32).ok_or_else(|| invalid("short include sidecar"))?;
    let (body, seal) = bytes.split_at(n);
    if bytes.len() > MAX_LOCAL || hash(LOCAL, body).as_slice() != seal {
        return Err(invalid("invalid include sidecar seal or size"));
    }
    let mut input = body.strip_prefix(LOCAL).ok_or_else(|| invalid("invalid include sidecar version"))?;
    let length = size(&mut input, MAX_BYTES)?;
    let set = ReadSet::decode(take(&mut input, length)?)?;
    let mut roots = BTreeMap::new();
    for scope in set.scopes() {
        let root = name(&mut input)?;
        validate_root(root)?;
        roots.insert(scope, open_root(Path::new(root))?);
    }
    if !input.is_empty() {
        return Err(invalid("trailing include sidecar bytes"));
    }
    set.verify_with(|scope, path| {
        let root = roots.get(&scope).ok_or_else(|| invalid("missing include root"))?;
        file_digest(root, path)
    })
}

/// Missing sidecars predate capture. A present but unreadable or corrupt one is fatal.
/// The module directory itself is supplied by the store, never by the manifest.
pub fn verify_sidecar(dir: &Path) -> io::Result<()> {
    let file = match open_nofollow(&dir.join(SIDECAR)) {
        Ok(file) => file,
        Err(error) if error.kind() == ErrorKind::NotFound => return Ok(()),
        Err(error) => return Err(error),
    };
    let meta = regular(&file)?;
    if meta.len() > crate::wire_len(MAX_LOCAL) {
        return Err(invalid("oversized include sidecar"));
    }
    verify_local(&read_bytes(file, &meta)?)
}

fn open_nofollow(path: &Path) -> io::Result<File> {
    if !cfg!(any(unix, windows)) {
        fs::symlink_metadata(path)?;
        return Err(io::Error::new(ErrorKind::Unsupported, "cannot open artifact without following links"));
    }
    let mut options = fs::OpenOptions::new();
    options.read(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        use blaze_sys::posix::io::OpenFlags;
        options.custom_flags(i32::from_ne_bytes((OpenFlags::NO_FOLLOW | OpenFlags::NONBLOCK).bits().to_ne_bytes()));
    }
    #[cfg(windows)]
    {
        use std::os::windows::fs::OpenOptionsExt;
        options.custom_flags(blaze_sys::windows::fs::FILE_FLAG_OPEN_REPARSE_POINT);
    }
    options.open(path)
}

pub(crate) fn open_artifact(path: &Path) -> io::Result<(File, fs::Metadata)> {
    let file = open_nofollow(path)?;
    let meta = regular(&file)?;
    Ok((file, meta))
}

/// Reopen a resolved absolute path with no links in any component, even if a
/// directory was replaced after resolution. Keep the descriptor for the read.
#[cfg(feature = "runtime")]
pub(crate) fn open_resolved(path: &Path) -> io::Result<(File, fs::Metadata)> {
    let parent = path.parent().ok_or_else(|| invalid("expected a file beneath a directory"))?;
    let name = path.file_name().ok_or_else(|| invalid("missing resolved file name"))?;
    let file = child(&open_root(parent)?, name, false)?;
    let meta = regular(&file)?;
    Ok((file, meta))
}

pub(crate) fn read_artifact(path: &Path) -> io::Result<Vec<u8>> {
    let (file, meta) = open_artifact(path)?;
    read_bytes(file, &meta)
}

pub(crate) fn read_bytes(file: File, meta: &fs::Metadata) -> io::Result<Vec<u8>> {
    let mut bytes = Vec::new();
    let mut input = file.take(meta.len().saturating_add(1));
    input.read_to_end(&mut bytes)?;
    verify_unchanged(&input, meta)?;
    Ok(bytes)
}

fn regular(file: &File) -> io::Result<fs::Metadata> {
    let metadata = file.metadata()?;
    if !metadata.is_file() {
        return Err(invalid("expected a regular file"));
    }
    #[cfg(windows)]
    reject_reparse(&metadata)?;
    Ok(metadata)
}

fn file_digest(root: &File, path: &str) -> io::Result<Option<[u8; 32]>> {
    open_relative(root, path)?.map(|file| digest_file(file, &mut io::sink())).transpose()
}

/// Open a regular package input relative to a pinned directory, without following links.
pub(crate) fn open_relative(root: &File, path: &str) -> io::Result<Option<File>> {
    validate(path)?;
    open_native(root, Path::new(path))
}

pub(crate) fn open_native(root: &File, path: &Path) -> io::Result<Option<File>> {
    let mut parent = None;
    let mut parts = path.components().peekable();
    while let Some(part) = parts.next() {
        let std::path::Component::Normal(part) = part else { return Err(invalid("invalid package path")) };
        let directory = parts.peek().is_some();
        let file = match child(parent.as_ref().unwrap_or(root), part, directory) {
            Ok(file) => file,
            Err(error) if error.kind() == ErrorKind::NotFound => return Ok(None),
            Err(error) => return Err(error),
        };
        if directory {
            parent = Some(file);
        } else {
            regular(&file)?;
            return Ok(Some(file));
        }
    }
    Err(invalid("empty include path"))
}

// The type check, length bound and digest all use the same open handle. Bound the
// read by its initial length so a concurrently growing input cannot keep it alive.
pub(crate) fn digest_file(file: File, output: &mut impl Write) -> io::Result<[u8; 32]> {
    let before = file.metadata()?;
    let mut input = file.take(before.len().saturating_add(1));
    let mut hash = blaze_sha256::Sha256::new();
    let mut buffer = [0; 32 * 1024];
    loop {
        let n = input.read(&mut buffer)?;
        if n == 0 {
            break;
        }
        let data = buffer.get(..n).ok_or_else(|| invalid("oversized include read"))?;
        output.write_all(data)?;
        hash.update(data);
    }
    verify_unchanged(&input, &before)?;
    Ok(hash.finish())
}

/// After reading to EOF with a limit of the original size plus one, reject growth,
/// truncation and changes to the open file's modification time.
pub(crate) fn verify_unchanged(input: &io::Take<File>, before: &fs::Metadata) -> io::Result<()> {
    let after = input.get_ref().metadata()?;
    if input.limit() != 1 || after.len() != before.len() || after.modified()? != before.modified()? {
        return Err(invalid("file changed during verification"));
    }
    Ok(())
}

// Open every directory relative to its parent's handle. In particular, a link
// substituted for a previously checked parent cannot redirect the next open.
pub(crate) fn open_root(root: &Path) -> io::Result<File> {
    let mut components = root.components();
    let mut base = PathBuf::new();
    while let Some(component) = components.clone().next() {
        match component {
            std::path::Component::Prefix(_) | std::path::Component::RootDir => base.push(component),
            std::path::Component::Normal(_) => break,
            std::path::Component::CurDir | std::path::Component::ParentDir => return Err(invalid("invalid include root")),
        }
        let _ = components.next();
    }
    if !base.is_absolute() {
        return Err(invalid("include root must be absolute"));
    }
    let mut options = fs::OpenOptions::new();
    options.read(true);
    #[cfg(windows)]
    {
        use std::os::windows::fs::OpenOptionsExt;
        options.custom_flags(blaze_sys::windows::fs::FILE_FLAG_BACKUP_SEMANTICS);
    }
    let mut dir = options.open(base)?;
    for part in components {
        let std::path::Component::Normal(part) = part else { return Err(invalid("invalid include root")) };
        dir = child(&dir, part, true)?;
    }
    Ok(dir)
}

#[cfg(not(any(unix, windows)))]
fn child(_dir: &File, _name: &std::ffi::OsStr, _directory: bool) -> io::Result<File> {
    Err(io::Error::new(ErrorKind::Unsupported, "handle-relative include reads unavailable"))
}

#[cfg(unix)]
fn child(dir: &File, name: &std::ffi::OsStr, directory: bool) -> io::Result<File> {
    use std::os::fd::{AsRawFd, FromRawFd};
    use blaze_sys::posix::io::{OpenFlags, openat};
    use std::os::unix::ffi::OsStrExt;
    let name = std::ffi::CString::new(name.as_bytes()).map_err(|error| invalid(format!("NUL in include name: {error}")))?;
    let flags = OpenFlags::READ | OpenFlags::NO_FOLLOW | OpenFlags::CLOSE_ON_EXEC | OpenFlags::NONBLOCK;
    let flags = if directory { flags | OpenFlags::DIRECTORY } else { flags };
    let fd = openat(blaze_sys::Fd::new(dir.as_raw_fd()), blaze_sys::Path::new(&name), flags, 0)
        .map_err(|errno| io::Error::from_raw_os_error(i32::from(errno.raw())))?;
    // SAFETY: into_raw transfers sole ownership of the descriptor returned by openat.
    Ok(unsafe { File::from_raw_fd(fd.into_raw()) })
}

#[cfg(windows)]
fn reject_reparse(meta: &fs::Metadata) -> io::Result<()> {
    use std::os::windows::fs::MetadataExt;
    if meta.file_attributes() & blaze_sys::windows::fs::FILE_ATTRIBUTE_REPARSE_POINT != 0 {
        return Err(invalid("include path contains a reparse point"));
    }
    Ok(())
}

#[cfg(windows)]
fn child(dir: &File, name: &std::ffi::OsStr, directory: bool) -> io::Result<File> {
    use std::os::windows::io::{AsRawHandle, FromRawHandle};
    use blaze_sys::windows::{Handle, fs as win, open_beneath};
    let kind = if directory { win::FILE_DIRECTORY_FILE } else { win::FILE_NON_DIRECTORY_FILE };
    use std::os::windows::ffi::OsStrExt;
    let storage = blaze_own::Erased::new(std::alloc::Global);
    let mut wide = blaze_build_script::guarded::GuardedVec::new_in(storage.handle());
    wide.extend_from_iter(name.encode_wide());
    let handle = open_beneath(
        Handle::from_raw(dir.as_raw_handle()), &wide,
        win::FILE_READ_DATA | win::FILE_READ_ATTRIBUTES | win::SYNCHRONIZE,
        win::FILE_SHARE_READ, win::FILE_OPEN,
        win::FILE_SYNCHRONOUS_IO_NONALERT | win::FILE_OPEN_REPARSE_POINT | kind,
    ).map_err(|error| io::Error::from_raw_os_error(i32::from_ne_bytes(error.0.to_ne_bytes())))?;
    // SAFETY: open_beneath returned a new owned handle, transferred exactly once.
    let file = unsafe { File::from_raw_handle(handle.into_raw().raw()) };
    reject_reparse(&file.metadata()?)?;
    Ok(file)
}

#[cfg(feature = "runtime")]
pub(crate) use publication::{ensure_child, stage_file};

#[cfg(feature = "runtime")]
mod publication {
    use super::{ErrorKind, File, invalid, io, validate};
    #[cfg(unix)]
    use super::child;
    #[cfg(windows)]
    use super::reject_reparse;

    fn leaf(name: &str) -> io::Result<()> {
        validate(name)?;
        if name.contains(['/', '\\']) {
            return Err(invalid("expected a single directory entry"));
        }
        Ok(())
    }

    #[cfg(unix)]
    fn errno(error: blaze_sys::Errno) -> io::Error {
        io::Error::from_raw_os_error(i32::from(error.raw()))
    }

    #[cfg(unix)]
    fn fd(file: &File) -> blaze_sys::Fd {
        use std::os::fd::AsRawFd;
        blaze_sys::Fd::new(file.as_raw_fd())
    }

    #[cfg(windows)]
    fn handle(file: &File) -> blaze_sys::windows::Handle {
        use std::os::windows::io::AsRawHandle;
        blaze_sys::windows::Handle::from_raw(file.as_raw_handle())
    }

    #[cfg(windows)]
    fn create(dir: &File, name: &str, directory: bool) -> io::Result<File> {
        use blaze_sys::windows::{fs as win, open_beneath};
        use std::os::windows::io::FromRawHandle;
        let (kind, access, disposition, share) = if directory {
            (win::FILE_DIRECTORY_FILE, win::FILE_READ_DATA, win::FILE_OPEN_IF, win::FILE_SHARE_READ)
        } else {
            (win::FILE_NON_DIRECTORY_FILE, win::FILE_WRITE_DATA | win::DELETE, win::FILE_CREATE, 0)
        };
        let storage = blaze_own::Erased::new(std::alloc::Global);
        let mut wide = blaze_build_script::guarded::GuardedVec::new_in(storage.handle());
        wide.extend_from_iter(name.encode_utf16());
        let opened = open_beneath(
            handle(dir), &wide, access | win::FILE_READ_ATTRIBUTES | win::SYNCHRONIZE, share, disposition,
            win::FILE_SYNCHRONOUS_IO_NONALERT | win::FILE_OPEN_REPARSE_POINT | kind,
        ).map_err(|error| io::Error::from_raw_os_error(i32::from_ne_bytes(error.0.to_ne_bytes())))?;
        // SAFETY: transfer the newly created handle to its sole owner.
        let file = unsafe { File::from_raw_handle(opened.into_raw().raw()) };
        if directory {
            reject_reparse(&file.metadata()?)?;
        }
        Ok(file)
    }

    pub(crate) fn ensure_child(dir: &File, name: &str) -> io::Result<File> {
        leaf(name)?;
        #[cfg(unix)]
        {
            let entry = std::ffi::CString::new(name)?;
            if let Err(error) = blaze_sys::posix::io::mkdirat(fd(dir), blaze_sys::Path::new(&entry), 0o700).map_err(errno) {
                if error.kind() != ErrorKind::AlreadyExists {
                    return Err(error);
                }
            }
            child(dir, name.as_ref(), true)
        }
        #[cfg(windows)]
        { create(dir, name, true) }
        #[cfg(not(any(unix, windows)))]
        { Err(io::Error::new(ErrorKind::Unsupported, "handle-relative directory creation unavailable")) }
    }

    #[cfg(windows)]
    fn rename(dir: &File, file: &File, name: &str) -> io::Result<()> {
        use blaze_sys::windows::{Handle, fs as win};
        #[repr(C)]
        struct Rename {
            flags: u32,
            root: Handle,
            bytes: u32,
            name: [u16; 255],
        }
        let mut info = Rename {
            flags: win::FILE_RENAME_FLAG_REPLACE_IF_EXISTS | win::FILE_RENAME_FLAG_POSIX_SEMANTICS,
            root: handle(dir), bytes: 0, name: [0; 255],
        };
        for (index, unit) in name.encode_utf16().enumerate() {
            *info.name.get_mut(index).ok_or_else(|| invalid("publication name too long"))? = unit;
            info.bytes += 2;
        }
        let size = u32::try_from(core::mem::size_of::<Rename>()).map_err(|error| invalid(format!("oversized rename information: {error}")))?;
        // SAFETY: FILE_RENAME_INFO has this C layout. Its counted UTF-16 leaf
        // fits in the inline array, and both handles remain live across the call.
        unsafe {
            win::SetFileInformationByHandle(handle(file), win::FileRenameInfoEx,
                core::ptr::addr_of!(info).cast(), size)
        }.ok().map_err(|error| io::Error::from_raw_os_error(i32::from_ne_bytes(error.0.to_ne_bytes())))
    }

    /// A writer chooses a final leaf after streaming, or None for an existing hit.
    /// All namespace operations use the same directory, including error cleanup.
    pub(crate) fn stage_file<T, E: core::fmt::Display>(
        dir: &File,
        io_error: impl Fn(io::Error) -> E,
        write: impl FnOnce(&mut File) -> Result<(Option<String>, T), E>,
    ) -> Result<T, E> {
        use std::sync::atomic::{AtomicUsize, Ordering};
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let mut attempts = 0;
        let (mut temp, entry) = loop {
            let part = format!(".part.{}.{}", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed));
            #[cfg(unix)]
            let entry = std::ffi::CString::new(part).map_err(|error| io_error(invalid(format!("invalid staging name: {error}"))))?;
            #[cfg(unix)]
            let opened = {
                use std::os::fd::FromRawFd;
                use blaze_sys::posix::io::{OpenFlags, openat};
                let flags = OpenFlags::WRITE | OpenFlags::NO_FOLLOW | OpenFlags::CREATE | OpenFlags::EXCLUSIVE | OpenFlags::CLOSE_ON_EXEC;
                openat(fd(dir), blaze_sys::Path::new(&entry), flags, 0o600).map_err(errno)
                    // SAFETY: openat returns a fresh owned descriptor, consumed once.
                    .map(|file| unsafe { File::from_raw_fd(file.into_raw()) })
            };
            #[cfg(not(unix))]
            let entry = ();
            #[cfg(windows)]
            let opened = create(dir, &part, false);
            #[cfg(not(any(unix, windows)))]
            let opened: io::Result<File> = Err(io::Error::new(ErrorKind::Unsupported, "handle-relative staging unavailable"));
            match opened {
                Ok(file) => break (file, entry),
                Err(e) if e.kind() == ErrorKind::AlreadyExists && attempts < 128 => attempts += 1,
                Err(e) => return Err(io_error(e)),
            }
        };
        #[cfg(not(unix))]
        let () = entry;

        let result = write(&mut temp).and_then(|(name, value)| {
            if let Some(name) = name {
                leaf(&name).map_err(&io_error)?;
                #[cfg(unix)]
                {
                    let to = std::ffi::CString::new(name).map_err(|error| io_error(invalid(format!("invalid publication name: {error}"))))?;
                    blaze_sys::posix::proc::rename_at(fd(dir), blaze_sys::Path::new(&entry), fd(dir), blaze_sys::Path::new(&to))
                        .map_err(|e| io_error(errno(e)))?;
                }
                #[cfg(windows)]
                rename(dir, &temp, &name).map_err(&io_error)?;
                return Ok(Ok(value));
            }
            Ok(Err(value))
        });
        let discarded = match result {
            Ok(Ok(value)) => return Ok(value),
            Ok(Err(value)) => Ok(value),
            Err(error) => Err(error),
        };
        #[cfg(unix)]
        let cleanup = blaze_sys::posix::proc::unlink_at(fd(dir), blaze_sys::Path::new(&entry), blaze_sys::posix::proc::Unlink::File).map_err(errno);
        #[cfg(windows)]
        let cleanup = blaze_sys::windows::fs::dispose_posix(handle(&temp)).map_err(|e| io::Error::from_raw_os_error(i32::from_ne_bytes(e.0.to_ne_bytes())));
        #[cfg(any(unix, windows))]
        if let Err(error) = cleanup {
            return Err(io_error(match discarded {
                Ok(_) => error,
                Err(cause) => io::Error::new(error.kind(), format!("{cause}; removing staged file: {error}")),
            }));
        }
        discarded
    }
}
