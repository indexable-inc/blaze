//! Driver: the cache's settings, read once at the entry point. It reads two files of the
//! settings directory, so it names `std` by path for exactly that: `std::fs::File` and its
//! metadata (the mode a credentials file must have), `std::io` (the read and its error) and
//! `std::path::Path` (the directory the caller hands in). The environment is not read here: the
//! caller hands a view of it ([`EnvView`], rule 75). Everything it keeps is in the allocator its
//! caller names.
//!
//! - `<root>/remote.json`: what the cache is. No file, or `"enabled": false`, means blaze
//!   contacts nothing ([`Settings::contacts`] is `None`). Example shape, with no real value:
//!   `{"enabled": true, "bucket": {"endpoint": "https://<account>.r2.cloudflarestorage.com",
//!   "name": "<bucket>", "public_url": "https://<public host>", "cas": true}, "namespaces":
//!   [{"name": "public", "anchors": ["<64 hex>"]}], "root": "main", "sample_per_1024": 64}`.
//! - `<root>/remote-credentials.json`, private (Unix mode 0600 or a restricted Windows ACL), for a machine
//!   that writes: `{"access_key_id": ..., "secret_access_key": ..., "signing_seed": ...,
//!   "key_list": "<path>"}`.
//! - In CI the same come from the environment: `BLAZE_CACHE_ENDPOINT`, `BLAZE_CACHE_BUCKET`,
//!   `BLAZE_CACHE_PUBLIC_URL`, `BLAZE_CACHE_PUBLIC_ANCHORS` (comma-separated hex),
//!   `BLAZE_CACHE_ACCESS_KEY_ID`, `BLAZE_CACHE_SECRET_ACCESS_KEY`, `BLAZE_CACHE_SIGNING_SEED`,
//!   `BLAZE_CACHE_KEY_LIST`. A value set both in a file and in the environment is refused,
//!   naming both.
//! - `bucket.transport` (`BLAZE_CACHE_TRANSPORT`): what anonymous reads of the public address
//!   go over, `"h1"` (HTTP/1.1 over TLS, the default) or `"h3"` (HTTP/3 over QUIC, with
//!   resumption and 0-RTT; [`crate::http3`]). Signed requests always go over HTTP/1.1. There is
//!   no fallback between them: a public address that does not speak HTTP/3 fails each read,
//!   naming this setting.
//!
//! Secrets are held as [`Secret`], whose Debug and Display are `<redacted>`. Nothing here
//! prints a secret, and an error about one names the setting, never its value.

use core::fmt;

use blaze_cas::plain::Namespace;
use blaze_data::{Cursor, FromValue, ShapeError};
use blaze_own::{Alloc, DropWith, EnvView, LinearGuard, OsStr, String, cap};
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;

use crate::{
    name::{self, BadName},
    trust::{BadSeed, PublicKey, Signer},
};

pub const FILE: &str = "remote.json";
pub const CREDENTIALS: &str = "remote-credentials.json";

/// The most bytes a settings or credentials file may be: a few hundred are expected.
pub const FILE_MOST: u64 = 1 << FILE_BITS;
const FILE_BYTES: usize = 1 << FILE_BITS;
const FILE_BITS: u32 = 20;

/// The environment, as the entry point hands it down: the pairs it chose (rule 75).
pub type Env<'e> = EnvView<'e>;

/// A secret: shown as `<redacted>`.
#[derive(Clone, PartialEq, Eq)]
pub struct Secret<'a>(String<Alloc<'a>>);

impl<'a> Secret<'a> {
    pub fn new(text: String<Alloc<'a>>) -> Secret<'a> {
        Secret(text)
    }

    pub(crate) fn expose(&self) -> &str {
        &self.0
    }
}

impl fmt::Debug for Secret<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("<redacted>")
    }
}

impl fmt::Display for Secret<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("<redacted>")
    }
}

/// `remote.json`: every field optional, `enabled` true when absent, unknown fields refused.
struct FileForm<'a> {
    enabled: bool,
    bucket: Option<BucketForm<'a>>,
    namespaces: cap::Vec<NamespaceForm<'a>>,
    root: Option<String<Alloc<'a>>>,
    sample_per_1024: Option<u32>,
}

impl<'a> FileForm<'a> {
    /// No file: enabled, nothing else set.
    fn absent() -> FileForm<'a> {
        FileForm { enabled: true, bucket: None, namespaces: cap::Vec::new(), root: None, sample_per_1024: None }
    }
}

impl<'a> FromValue<Alloc<'a>> for FileForm<'a> {
    fn from_value(c: &Cursor<'_, '_, Alloc<'a>>) -> Result<FileForm<'a>, ShapeError<Alloc<'a>>> {
        let alloc = *c.alloc();
        let mut namespaces = LinearGuard::new(cap::Vec::new(), |v| v.drop_with(alloc));
        let (enabled, bucket, root, sample_per_1024) = c.fields(|f| {
            let enabled = f.take_opt("enabled")?.unwrap_or(true);
            let bucket = f.take_opt("bucket")?;
            if let Some(list) = f.cursor_opt("namespaces")? {
                read_form_list(&list, &mut namespaces)?;
            }
            Ok::<_, ShapeError<Alloc<'a>>>((enabled, bucket, f.take_opt("root")?, f.take_opt("sample_per_1024")?))
        })?;
        Ok(FileForm { enabled, bucket, namespaces: LinearGuard::dismiss(namespaces), root, sample_per_1024 })
    }
}

struct BucketForm<'a> {
    endpoint: Option<String<Alloc<'a>>>,
    name: Option<String<Alloc<'a>>>,
    public_url: Option<String<Alloc<'a>>>,
    cas: Option<bool>,
    transport: Option<String<Alloc<'a>>>,
}

impl BucketForm<'_> {
    const ABSENT: BucketForm<'static> = BucketForm { endpoint: None, name: None, public_url: None, cas: None, transport: None };
}

impl<'a> FromValue<Alloc<'a>> for BucketForm<'a> {
    fn from_value(c: &Cursor<'_, '_, Alloc<'a>>) -> Result<BucketForm<'a>, ShapeError<Alloc<'a>>> {
        c.fields(|f| {
            Ok(BucketForm {
                endpoint: f.take_opt("endpoint")?,
                name: f.take_opt("name")?,
                public_url: f.take_opt("public_url")?,
                cas: f.take_opt("cas")?,
                transport: f.take_opt("transport")?,
            })
        })
    }
}

struct NamespaceForm<'a> {
    name: String<Alloc<'a>>,
    anchors: cap::Vec<String<Alloc<'a>>>,
}

impl Drop for NamespaceForm<'_> {
    fn drop(&mut self) {
        // The name and list were decoded by the same cursor.
        blaze_own::replace_linear(&mut self.anchors, cap::Vec::new()).drop_with(*self.name.allocator());
    }
}

impl<'a> FromValue<Alloc<'a>> for NamespaceForm<'a> {
    fn from_value(c: &Cursor<'_, '_, Alloc<'a>>) -> Result<NamespaceForm<'a>, ShapeError<Alloc<'a>>> {
        c.fields(|f| {
            let name = f.take("name")?;
            let mut anchors = LinearGuard::new(cap::Vec::new(), |v| v.drop_with(*c.alloc()));
            read_form_list(&f.cursor("anchors")?, &mut anchors)?;
            Ok(NamespaceForm { name, anchors: LinearGuard::dismiss(anchors) })
        })
    }
}

struct CredentialsForm<'a> {
    access_key_id: Option<String<Alloc<'a>>>,
    secret_access_key: Option<String<Alloc<'a>>>,
    signing_seed: Option<String<Alloc<'a>>>,
    key_list: Option<String<Alloc<'a>>>,
}

impl CredentialsForm<'_> {
    const ABSENT: CredentialsForm<'static> = CredentialsForm { access_key_id: None, secret_access_key: None, signing_seed: None, key_list: None };
}

impl<'a> FromValue<Alloc<'a>> for CredentialsForm<'a> {
    fn from_value(c: &Cursor<'_, '_, Alloc<'a>>) -> Result<CredentialsForm<'a>, ShapeError<Alloc<'a>>> {
        c.fields(|f| {
            Ok(CredentialsForm {
                access_key_id: f.take_opt("access_key_id")?,
                secret_access_key: f.take_opt("secret_access_key")?,
                signing_seed: f.take_opt("signing_seed")?,
                key_list: f.take_opt("key_list")?,
            })
        })
    }
}

/// Why JSON `bytes` are no `T`: where in the text, or which field; never a value, which may be
/// a secret.
#[derive(Debug)]
pub enum Unread<'a> {
    Json(blaze_json::Error),
    Shape(ShapeError<Alloc<'a>>),
}

impl fmt::Display for Unread<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Unread::Json(e) => e.fmt(f),
            Unread::Shape(e) => e.fmt(f),
        }
    }
}

/// `bytes` read as JSON, then as a `T`, both in `alloc`.
pub(crate) fn read_json<'a, T: FromValue<Alloc<'a>>>(bytes: &[u8], alloc: Alloc<'a>) -> Result<T, Unread<'a>> {
    let limits = blaze_json::Limits { most_bytes: FILE_BYTES, ..blaze_json::Limits::DEFAULT };
    let value = blaze_json::read_in(bytes, limits, alloc).map_err(Unread::Json)?;
    Cursor::root(&value, alloc).get().map_err(Unread::Shape)
}

/// Keep the caller's guard live through item decoding and strict field validation.
pub(crate) fn read_form_list<'a, T: FromValue<Alloc<'a>>>(
    list: &Cursor<'_, '_, Alloc<'a>>, out: &mut cap::Vec<T>,
) -> Result<(), ShapeError<Alloc<'a>>> {
    let alloc = *list.alloc();
    with alloc = alloc {
        // Match the initial item bound used by blaze_data's list decoder.
        out.reserve_exact(list.list()?.len().min(32));
        list.each(|item| {
            out.push(item.get()?);
            Ok(())
        })
    }
}

/// Why a file was not read.
#[derive(Debug)]
pub enum FileWhy {
    Allocation(blaze_own::AllocFailure),
    /// The system's error.
    Io(std::io::Error),
    /// It is longer than `most` bytes.
    TooBig { most: u64 },
}

impl fmt::Display for FileWhy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            FileWhy::Allocation(why) => write!(f, "allocating the cache file buffer: {why}"),
            FileWhy::Io(e) => write!(f, "{e}"),
            FileWhy::TooBig { most } => write!(f, "longer than the {most} bytes it may be"),
        }
    }
}

/// A file read whole, with its permission bits on Unix.
pub(crate) struct Whole<F: FnOnce(cap::Vec<u8>)> {
    pub(crate) bytes: LinearGuard<cap::Vec<u8>, F>,
    #[cfg(unix)]
    pub(crate) mode: u32,
}

/// Walk from the local root outward, never probing a child beneath a known link.
/// Missing components are allowed for staging. Callers must control concurrent renames.
pub(crate) fn reject_symlinks(path: &std::path::Path) -> std::io::Result<()> {
    use std::{io::{Error, ErrorKind}, path::Component};
    let invalid = || Error::new(ErrorKind::InvalidInput, "unsafe cache path component");
    if path.as_os_str().len() > 32768 {
        return Err(invalid());
    }
    let mut prefixes = blaze_own::FixedVec::<_, 256>::new();
    for prefix in path.ancestors() {
        match prefix.components().next_back() {
            Some(Component::ParentDir) => return Err(invalid()),
            Some(Component::Normal(name)) => {
                if !name::valid_component(name.as_encoded_bytes()) {
                    return Err(invalid());
                }
                if prefixes.try_push(prefix).is_err() {
                    return Err(Error::new(ErrorKind::InvalidInput, "cache path exceeds 256 components"));
                }
            }
            Some(Component::RootDir | Component::CurDir | Component::Prefix(_)) | None => {}
        }
    }
    while let Some(prefix) = prefixes.pop() {
        match std::fs::symlink_metadata(prefix) {
            Ok(meta) if meta.is_symlink() => return Err(Error::new(ErrorKind::InvalidInput, "symlink in cache path")),
            Ok(_) => {}
            Err(e) if e.kind() == ErrorKind::NotFound => break,
            Err(e) => return Err(e),
        }
    }
    Ok(())
}

/// The file at `path` read whole into `alloc`, at most `most` bytes; `None` when there is no
/// such file. The mode is the opened file's own (no second lookup of the name).
pub(crate) fn read_whole<'a>(
    path: &std::path::Path, most: u64, alloc: Alloc<'a>,
) -> Result<Option<Whole<impl FnOnce(cap::Vec<u8>) + use<'a>>>, FileWhy> {
    read_file(path, most, alloc, false)
}

pub(crate) fn read_secret<'a>(
    path: &std::path::Path, most: u64, alloc: Alloc<'a>,
) -> Result<Option<Whole<impl FnOnce(cap::Vec<u8>) + use<'a>>>, FileWhy> {
    read_file(path, most, alloc, true)
}

fn read_file<'a>(
    path: &std::path::Path, most: u64, alloc: Alloc<'a>, _secret: bool,
) -> Result<Option<Whole<impl FnOnce(cap::Vec<u8>) + use<'a>>>, FileWhy> {
    use std::io::Read;
    reject_symlinks(path).map_err(FileWhy::Io)?;
    let file = match std::fs::File::open(path) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(FileWhy::Io(e)),
        Ok(file) => file,
    };
    let metadata = file.metadata().map_err(FileWhy::Io)?;
    if !metadata.is_file() {
        return Err(FileWhy::Io(std::io::Error::new(std::io::ErrorKind::InvalidInput, "expected a regular cache file")));
    }
    #[cfg(windows)]
    if _secret {
        blaze_core::fs::check_secret_file(&file).map_err(FileWhy::Io)?;
    }
    #[cfg(unix)]
    let mode = metadata.permissions().mode();
    let mut bytes = LinearGuard::new(cap::Vec::<u8>::new(), move |v| v.drop_with(alloc));
    let mut chunk = [0u8; 8192];
    // One byte past the bound, so a file past it is seen to be.
    let mut reader = file.take(most.saturating_add(1));
    loop {
        match reader.read(&mut chunk) {
            Ok(0) => break,
            Ok(n) => {
                let part = chunk.get(..n).ok_or_else(|| {
                    FileWhy::Io(std::io::Error::new(std::io::ErrorKind::InvalidData, "cache read exceeded buffer"))
                })?;
                with alloc = alloc {
                    bytes.try_extend_from_slice(part).map_err(FileWhy::Allocation)?;
                }
            }
            // A signal arrived before any byte: the read is the same read, not a second try.
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {}
            Err(e) => return Err(FileWhy::Io(e)),
        }
    }
    if crate::wide(bytes.len()) > most {
        return Err(FileWhy::TooBig { most });
    }
    Ok(Some(Whole {
        bytes,
        #[cfg(unix)]
        mode,
    }))
}

/// `dir`/`file` as a path's bytes, in `alloc`: [`as_path`] reads them as a path (no `PathBuf`
/// in the global heap).
#[cfg(unix)]
pub(crate) fn joined<'a>(
    dir: &std::path::Path, file: &str, alloc: Alloc<'a>,
) -> LinearGuard<cap::Vec<u8>, impl FnOnce(cap::Vec<u8>) + use<'a>> {
    use std::os::unix::ffi::OsStrExt;
    let dir = dir.as_os_str().as_bytes();
    let mut out = LinearGuard::new(cap::Vec::<u8>::new(), move |v| v.drop_with(alloc));
    with alloc = alloc {
        out.extend_from_slice(dir);
        if !dir.is_empty() && !dir.ends_with(b"/") {
            out.push(b'/');
        }
        out.extend_from_slice(file.as_bytes());
    }
    out
}

/// A path's bytes as the path std opens.
#[cfg(unix)]
pub(crate) fn as_path(bytes: &[u8]) -> &std::path::Path {
    use std::os::unix::ffi::OsStrExt;
    std::path::Path::new(std::ffi::OsStr::from_bytes(bytes))
}

/// Let std preserve native path encodings and separators outside Unix.
#[cfg(not(unix))]
pub(crate) fn joined(dir: &std::path::Path, file: &str, _alloc: Alloc<'_>) -> std::path::PathBuf {
    dir.join(file)
}

#[cfg(not(unix))]
pub(crate) fn as_path(path: &std::path::Path) -> &std::path::Path {
    path
}

/// A settings file: the directory and the file's name in it.
#[derive(Clone, Copy, Debug)]
pub struct Place<'a> {
    pub dir: &'a std::path::Path,
    pub file: &'static str,
}

impl fmt::Display for Place<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let dir = self.dir.display();
        match self.dir.as_os_str().is_empty() {
            true => f.write_str(self.file),
            false => write!(f, "{}/{}", dir, self.file),
        }
    }
}

/// Whose anchors a key text was given as.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum AnchorsOf<'a> {
    /// The namespace of this name in `remote.json`.
    Namespace(String<Alloc<'a>>),
    /// `BLAZE_CACHE_PUBLIC_ANCHORS`.
    PublicVar,
}

impl fmt::Display for AnchorsOf<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            AnchorsOf::Namespace(name) => write!(f, "namespace {name}"),
            AnchorsOf::PublicVar => f.write_str("BLAZE_CACHE_PUBLIC_ANCHORS"),
        }
    }
}

/// Why the settings were not read: each names the file or the setting, never a secret's value.
#[derive(Debug)]
pub enum SettingsError<'a> {
    Allocation(blaze_own::AllocFailure),
    /// A settings file could not be read.
    File { at: Place<'a>, why: FileWhy },
    /// `remote.json` is not its form.
    Form { at: Place<'a>, why: Unread<'a> },
    /// The credentials file is not JSON, at this line and column (its text is never quoted).
    CredentialsNotJson { at: Place<'a>, line: usize, column: usize },
    /// The credentials file is JSON of another shape: the path of field names, never a value.
    CredentialsShape { at: Place<'a>, why: ShapeError<Alloc<'a>> },
    /// The credentials file can be read by others than its owner.
    CredentialsMode { at: Place<'a>, mode: u32 },
    /// A variable is set to bytes that are not UTF-8.
    NotUtf8 { var: &'static str },
    /// A setting is in a file and in the environment.
    Twice { what: &'static str },
    /// The transport is neither `h1` nor `h3`.
    Transport(String<Alloc<'a>>),
    /// A bucket address that is not `https://<host>`.
    Address(String<Alloc<'a>>),
    /// A name (the bucket's, the root's, a namespace's) is refused.
    Name(BadName),
    /// An anchor key that is not 64 hex digits.
    Anchor { of: AnchorsOf<'a>, text: String<Alloc<'a>> },
    /// The public namespace's anchors are in `remote.json` and in the environment.
    PublicAnchorsTwice,
    /// An access key id without its secret.
    AccessWithoutSecret,
    /// A secret access key without its id.
    SecretWithoutAccess,
    /// The signing seed is not one.
    Seed(BadSeed),
}

impl From<BadName> for SettingsError<'_> {
    fn from(it: BadName) -> Self {
        SettingsError::Name(it)
    }
}

impl fmt::Display for SettingsError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SettingsError::Allocation(why) => write!(f, "allocating remote settings: {why}"),
            SettingsError::File { at, why } => write!(f, "{at}: {why}"),
            SettingsError::Form { at, why } => write!(f, "{at}: {why}"),
            SettingsError::CredentialsNotJson { at, line, column } => write!(f, "{at}: not the credentials form (line {line}, column {column})"),
            SettingsError::CredentialsShape { at, why } => write!(f, "{at}: not the credentials form ({why})"),
            SettingsError::CredentialsMode { at, mode } => write!(f, "{at}: its mode is {:o}: a file of credentials is read only when no one but its owner can read it (chmod 600)", mode & 0o777),
            SettingsError::NotUtf8 { var } => write!(f, "{var} is not UTF-8"),
            SettingsError::Twice { what } => write!(f, "{what} is set both in a settings file and in the environment: set it in one"),
            SettingsError::Transport(text) => write!(f, "{TRANSPORT_SETTING} is {:?}: it is \"h1\" or \"h3\"", text.as_str()),
            SettingsError::Address(url) => write!(f, "the bucket address {:?} is refused: it is `https://<host>` with no path and no credentials in it", url.as_str()),
            SettingsError::Name(it) => write!(f, "{it}"),
            SettingsError::Anchor { of, text } => write!(f, "{of}: {:?} is not 64 hex digits (an Ed25519 public key)", text.as_str()),
            SettingsError::PublicAnchorsTwice => f.write_str("the public namespace's anchors are set both in remote.json and in BLAZE_CACHE_PUBLIC_ANCHORS: set them in one"),
            SettingsError::AccessWithoutSecret => f.write_str("an access key id is set without its secret access key (BLAZE_CACHE_SECRET_ACCESS_KEY)"),
            SettingsError::SecretWithoutAccess => f.write_str("a secret access key is set without its access key id (BLAZE_CACHE_ACCESS_KEY_ID)"),
            SettingsError::Seed(it) => write!(f, "{it}"),
        }
    }
}

impl core::error::Error for SettingsError<'_> {}

/// The bucket.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct BucketSettings<'a> {
    /// The S3 endpoint, for signed requests (writes, and reads of a private namespace).
    pub endpoint: Option<String<Alloc<'a>>>,
    pub name: Option<String<Alloc<'a>>>,
    /// Where public objects are read without a login.
    pub public_url: Option<String<Alloc<'a>>>,
    pub cas: bool,
    /// What anonymous reads go over.
    pub transport: Transport,
}

/// What anonymous reads of the public address go over (`bucket.transport`,
/// `BLAZE_CACHE_TRANSPORT`).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum Transport {
    /// HTTP/1.1 over TLS: the default until both are measured on the real bucket.
    #[default]
    H1,
    /// HTTP/3 over QUIC.
    H3,
}

impl Transport {
    /// The setting's text: `h1` or `h3`.
    pub fn name(self) -> &'static str {
        match self {
            Transport::H1 => "h1",
            Transport::H3 => "h3",
        }
    }

    /// The transport `text` names, if it names one.
    fn parse(text: &str) -> Option<Transport> {
        match text {
            "h1" => Some(Transport::H1),
            "h3" => Some(Transport::H3),
            _ => None,
        }
    }
}

/// The transport setting, by both of its names.
pub const TRANSPORT_SETTING: &str = "bucket.transport (BLAZE_CACHE_TRANSPORT)";

#[derive(PartialEq, Eq, Debug)]
pub struct NamespaceSettings<'a> {
    name: String<Alloc<'a>>,
    pub namespace: Namespace,
    anchors: cap::Vec<PublicKey>,
}

impl NamespaceSettings<'_> {
    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn anchors(&self) -> &[PublicKey] {
        self.anchors.as_slice()
    }
}

impl Drop for NamespaceSettings<'_> {
    fn drop(&mut self) {
        blaze_own::replace_linear(&mut self.anchors, cap::Vec::new()).drop_with(*self.name.allocator());
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Credentials<'a> {
    pub access_key_id: String<Alloc<'a>>,
    pub secret: Secret<'a>,
}

/// What can leave this machine, as `blaze cache status` says it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Leaves {
    /// Nothing: no cache configured, or it is disabled.
    Nothing,
    /// Only requests for objects by digest and name (reads): no source, name of the
    /// workspace's, or record leaves.
    Reads,
    /// Pushes too: records of the namespaces listed go to the bucket.
    Pushes,
}

#[derive(Debug)]
pub struct Settings<'a> {
    pub enabled: bool,
    pub bucket: Option<BucketSettings<'a>>,
    namespaces: cap::Vec<NamespaceSettings<'a>>,
    alloc: Alloc<'a>,
    pub root: String<Alloc<'a>>,
    pub sample_per_1024: u32,
    pub credentials: Option<Credentials<'a>>,
    pub signer: Option<Signer>,
    /// The signed key list's path, as text.
    pub key_list: Option<String<Alloc<'a>>>,
    /// The directory the settings were read from: what the cache keeps of its own (the
    /// HTTP/3 tickets, [`crate::http3::TICKETS_FILE`]) goes there too.
    pub dir: &'a std::path::Path,
    /// Where each setting came from, for `status`: (setting, "file" or "environment").
    from: cap::Vec<(&'static str, &'static str)>,
}

impl Drop for Settings<'_> {
    fn drop(&mut self) {
        blaze_own::replace_linear(&mut self.namespaces, cap::Vec::new()).drop_with(self.alloc);
        blaze_own::replace_linear(&mut self.from, cap::Vec::new()).drop_with(self.alloc);
    }
}

/// The variable `name` as text in `alloc`; `None` when unset or empty.
fn env_text<'a>(env: Env<'_>, name: &'static str, alloc: Alloc<'a>) -> Result<Option<String<Alloc<'a>>>, SettingsError<'a>> {
    match env.get_str(OsStr::from_text(name)) {
        Err(_) => Err(SettingsError::NotUtf8 { var: name }),
        Ok(None) => Ok(None),
        Ok(Some(value)) if value.is_empty() => Ok(None),
        Ok(Some(value)) if value.len() > FILE_BYTES => Err(SettingsError::Name(BadName {
            what: name,
            name: name::cut_to("<redacted>"),
            len: value.len(),
            why: name::NameWhy::TooLong,
        })),
        Ok(Some(value)) => String::try_from_str_in(value, alloc).map(Some).map_err(SettingsError::Allocation),
    }
}

/// One setting from a file or the environment, refused when it is in both.
fn one<'a, T>(what: &'static str, file: Option<T>, env: Option<T>, from: &mut cap::Vec<(&'static str, &'static str)>, alloc: Alloc<'a>) -> Result<Option<T>, SettingsError<'a>> {
    match (file, env) {
        (Some(_), Some(_)) => Err(SettingsError::Twice { what }),
        (Some(it), None) => {
            with alloc = alloc { from.try_push((what, "file")).map_err(|err| SettingsError::Allocation(err.why))?; }
            Ok(Some(it))
        }
        (None, Some(it)) => {
            with alloc = alloc { from.try_push((what, "environment")).map_err(|err| SettingsError::Allocation(err.why))?; }
            Ok(Some(it))
        }
        (None, None) => Ok(None),
    }
}

/// The anchor keys from a named namespace or the public environment variable.
fn anchors<'a, S: AsRef<str>>(namespace: Option<&str>, texts: &[S], alloc: Alloc<'a>) -> Result<cap::Vec<PublicKey>, SettingsError<'a>> {
    let mut out = LinearGuard::new(cap::Vec::new(), |v| v.drop_with(alloc));
    for text in texts {
        let text = text.as_ref();
        match PublicKey::from_hex(text) {
            Some(key) => {
                with alloc = alloc { out.try_push(key).map_err(|err| SettingsError::Allocation(err.why))?; }
            }
            None => {
                let of = match namespace {
                    Some(name) => AnchorsOf::Namespace(String::try_from_str_in(name, alloc).map_err(SettingsError::Allocation)?),
                    None => AnchorsOf::PublicVar,
                };
                let text = String::try_from_str_in(text, alloc).map_err(SettingsError::Allocation)?;
                return Err(SettingsError::Anchor { of, text });
            }
        }
    }
    Ok(LinearGuard::dismiss(out))
}

/// The same HTTPS origin grammar for settings, SigV4 and HTTP/3.
pub(crate) fn parse_origin(url: &str) -> Option<(&str, &str, u16)> {
    let rest = url.strip_prefix("https://")?;
    let authority = rest.strip_suffix('/').unwrap_or(rest);
    let (host, suffix) = if let Some(literal) = authority.strip_prefix('[') {
        let (host, suffix) = literal.split_once(']')?;
        host.parse::<core::net::Ipv6Addr>().ok()?;
        (host, suffix)
    } else {
        let mid = authority.find(':').unwrap_or(authority.len());
        let (host, suffix) = (authority.get(..mid)?, authority.get(mid..)?);
        if host.len() > 253 || host.split('.').any(|label| {
            label.is_empty() || label.len() > 63 || label.starts_with('-') || label.ends_with('-')
                || !label.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-')
        }) {
            return None;
        }
        (host, suffix)
    };
    let port = if suffix.is_empty() {
        443
    } else {
        let digits = suffix.strip_prefix(':')?;
        if !digits.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        digits.parse::<u16>().ok()?
    };
    (port != 0).then_some((host, authority, port))
}

impl<'a> Settings<'a> {
    pub fn namespaces(&self) -> &[NamespaceSettings<'a>] {
        self.namespaces.as_slice()
    }

    pub fn from(&self) -> &[(&'static str, &'static str)] {
        self.from.as_slice()
    }

    /// The settings of `root` and `env`, kept in `alloc`.
    pub fn read(root: &'a std::path::Path, env: Env<'_>, alloc: Alloc<'a>) -> Result<Settings<'a>, SettingsError<'a>> {
        let at = Place { dir: root, file: FILE };
        reject_symlinks(root).map_err(|e| SettingsError::File { at, why: FileWhy::Io(e) })?;
        let form: FileForm<'a> = match read_whole(as_path(&joined(root, FILE, alloc)), FILE_MOST, alloc) {
            Err(why) => return Err(SettingsError::File { at, why }),
            Ok(None) => FileForm::absent(),
            Ok(Some(file)) => read_json(&file.bytes, alloc).map_err(|why| SettingsError::Form { at, why })?,
        };
        let configured = LinearGuard::new(form.namespaces, |v| v.drop_with(alloc));
        let cat = Place { dir: root, file: CREDENTIALS };
        let creds: CredentialsForm<'a> = match read_secret(as_path(&joined(root, CREDENTIALS, alloc)), FILE_MOST, alloc) {
            Err(why) => return Err(SettingsError::File { at: cat, why }),
            Ok(None) => CredentialsForm::ABSENT,
            Ok(Some(file)) => {
                #[cfg(unix)]
                if file.mode & 0o077 != 0 {
                    return Err(SettingsError::CredentialsMode { at: cat, mode: file.mode });
                }
                // The error never quotes the file: it holds secrets.
                read_json(&file.bytes, alloc).map_err(|e| match e {
                    Unread::Json(e) => {
                        let (line, column) = e.line_col(&file.bytes);
                        SettingsError::CredentialsNotJson { at: cat, line, column }
                    }
                    // A path of field names, never a value.
                    Unread::Shape(why) => SettingsError::CredentialsShape { at: cat, why },
                })?
            }
        };
        let mut from = LinearGuard::new(cap::Vec::new(), |v| v.drop_with(alloc));
        let bucket_form = form.bucket.unwrap_or(BucketForm::ABSENT);
        let endpoint = one("bucket.endpoint (BLAZE_CACHE_ENDPOINT)", bucket_form.endpoint, env_text(env, "BLAZE_CACHE_ENDPOINT", alloc)?, &mut from, alloc)?;
        let name = one("bucket.name (BLAZE_CACHE_BUCKET)", bucket_form.name, env_text(env, "BLAZE_CACHE_BUCKET", alloc)?, &mut from, alloc)?;
        let public_url = one("bucket.public_url (BLAZE_CACHE_PUBLIC_URL)", bucket_form.public_url, env_text(env, "BLAZE_CACHE_PUBLIC_URL", alloc)?, &mut from, alloc)?;
        let transport = match one(TRANSPORT_SETTING, bucket_form.transport, env_text(env, "BLAZE_CACHE_TRANSPORT", alloc)?, &mut from, alloc)? {
            None => Transport::default(),
            Some(text) => Transport::parse(&text).ok_or(SettingsError::Transport(text))?,
        };
        let bucket = (endpoint.is_some() || name.is_some() || public_url.is_some()).then(|| BucketSettings { endpoint, name, public_url, cas: bucket_form.cas.unwrap_or(true), transport });
        for url in bucket.iter().flat_map(|it| it.endpoint.iter().chain(it.public_url.iter())) {
            if parse_origin(url).is_none() {
                return Err(SettingsError::Address(String::try_from_str_in("<redacted>", alloc).map_err(SettingsError::Allocation)?));
            }
        }
        if let Some(name) = bucket.as_ref().and_then(|it| it.name.as_ref()) {
            name::part("bucket", name)?;
        }

        let mut namespaces = LinearGuard::new(cap::Vec::<NamespaceSettings<'a>>::new(), |v| v.drop_with(alloc));
        let mut seen = blaze_own::BTreeSet::new_in(alloc);
        for it in configured.iter() {
            let namespace = name::namespace_named(&it.name)?;
            if !seen.try_insert(namespace).map_err(|err| SettingsError::Allocation(err.why))? {
                let why = FileWhy::Io(std::io::Error::new(std::io::ErrorKind::InvalidData, "duplicate namespace"));
                return Err(SettingsError::File { at, why });
            }
            let name = it.name.try_clone_in(alloc).map_err(SettingsError::Allocation)?;
            let anchors = anchors(Some(name.as_str()), &it.anchors, alloc)?;
            with alloc = alloc {
                namespaces.try_push(NamespaceSettings { name, namespace, anchors }).map_err(|err| SettingsError::Allocation(err.why))?;
            }
        }
        if let Some(text) = env_text(env, "BLAZE_CACHE_PUBLIC_ANCHORS", alloc)? {
            if namespaces.iter().any(|it| it.namespace == Namespace::PUBLIC) {
                return Err(SettingsError::PublicAnchorsTwice);
            }
            let mut texts = LinearGuard::new(cap::Vec::<&str>::new(), |v| v.drop_with(alloc));
            with alloc = alloc {
                texts.try_extend_from_iter(text.split(',').map(str::trim).filter(|it| !it.is_empty())).map_err(SettingsError::Allocation)?;
            }
            let name = String::try_from_str_in("public", alloc).map_err(SettingsError::Allocation)?;
            let anchors = anchors(None, texts.as_slice(), alloc)?;
            with alloc = alloc {
                namespaces.try_push(NamespaceSettings { name, namespace: Namespace::PUBLIC, anchors }).map_err(|err| SettingsError::Allocation(err.why))?;
            }
            with alloc = alloc { from.try_push(("namespaces.public.anchors (BLAZE_CACHE_PUBLIC_ANCHORS)", "environment")).map_err(|err| SettingsError::Allocation(err.why))?; }
        }

        let access = one("access_key_id (BLAZE_CACHE_ACCESS_KEY_ID)", creds.access_key_id, env_text(env, "BLAZE_CACHE_ACCESS_KEY_ID", alloc)?, &mut from, alloc)?;
        let secret = one("secret_access_key (BLAZE_CACHE_SECRET_ACCESS_KEY)", creds.secret_access_key, env_text(env, "BLAZE_CACHE_SECRET_ACCESS_KEY", alloc)?, &mut from, alloc)?;
        let credentials = match (access, secret) {
            (Some(access_key_id), Some(secret)) => Some(Credentials { access_key_id, secret: Secret(secret) }),
            (None, None) => None,
            (Some(_), None) => return Err(SettingsError::AccessWithoutSecret),
            (None, Some(_)) => return Err(SettingsError::SecretWithoutAccess),
        };
        let seed = one("signing_seed (BLAZE_CACHE_SIGNING_SEED)", creds.signing_seed, env_text(env, "BLAZE_CACHE_SIGNING_SEED", alloc)?, &mut from, alloc)?;
        let signer = match seed {
            None => None,
            Some(it) => Some(Signer::from_hex("the signing seed (BLAZE_CACHE_SIGNING_SEED)", &it).map_err(SettingsError::Seed)?),
        };
        let key_list = one("key_list (BLAZE_CACHE_KEY_LIST)", creds.key_list, env_text(env, "BLAZE_CACHE_KEY_LIST", alloc)?, &mut from, alloc)?;
        if let Some(text) = key_list.as_ref() {
            let path = std::path::Path::new(text.as_str());
            if !name::valid_relative(text) {
                let why = FileWhy::Io(std::io::Error::new(std::io::ErrorKind::InvalidInput, "invalid key_list path"));
                return Err(SettingsError::File { at: cat, why });
            }
            reject_symlinks(path).map_err(|e| SettingsError::File { at: cat, why: FileWhy::Io(e) })?;
        }
        let root_name = match form.root {
            Some(name) => name,
            None => String::try_from_str_in("main", alloc).map_err(SettingsError::Allocation)?,
        };
        name::part("root", &root_name)?;
        Ok(Settings {
            enabled: form.enabled,
            bucket,
            namespaces: LinearGuard::dismiss(namespaces),
            alloc,
            root: root_name,
            sample_per_1024: form.sample_per_1024.unwrap_or(64).min(1024),
            credentials,
            signer,
            key_list,
            dir: root,
            from: LinearGuard::dismiss(from),
        })
    }

    /// The bucket, when anything may contact it: enabled and configured. `None` means blaze
    /// contacts nothing.
    pub fn contacts(&self) -> Option<&BucketSettings<'a>> {
        self.bucket.as_ref().filter(|_| self.enabled)
    }

    /// What can leave this machine.
    pub fn leaves(&self) -> Leaves {
        match self.contacts() {
            None => Leaves::Nothing,
            Some(bucket) if bucket.endpoint.is_some() && self.credentials.is_some() && self.signer.is_some() => Leaves::Pushes,
            Some(_) => Leaves::Reads,
        }
    }

    pub fn namespace(&self, namespace: Namespace) -> Option<&NamespaceSettings<'a>> {
        self.namespaces.iter().find(|it| it.namespace == namespace)
    }
}
