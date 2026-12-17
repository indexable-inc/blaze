//! Object names. Every name in the bucket is built here from parts that are validated or that
//! are digests. Nothing read from the bucket becomes a path except a digest's hex, so no name
//! can leave its namespace or climb out of its directory.
//!
//! A name is an [`ObjectName`]: inline, at most [`NAME_MOST`] bytes, which every name built
//! here fits by construction (each part is at most [`PART_MOST`] bytes), so no name allocates.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use core::{cmp::Ordering, fmt, ops::Deref};

use blaze_cas::plain::Namespace;
use blaze_ids::ContentId;
use blaze_own::FixedString;

use crate::wire::hex;

/// The longest part of a name.
pub const PART_MOST: usize = 64;

/// The longest object name: past the longest one built here, a bundle's
/// (`<ns:16>/t/<tc>/bundles/<target>/<cfg>`, 221 bytes).
pub const NAME_MOST: usize = 256;

const _: () = assert!(16 + "/t/".len() + PART_MOST + "/bundles/".len() + PART_MOST + 1 + PART_MOST <= NAME_MOST);
const _: () = assert!(16 + "/t/".len() + PART_MOST + "/index/".len() + 16 + 1 + 64 <= NAME_MOST);
const _: () = assert!(16 + "/t/".len() + PART_MOST + "/segments/".len() + 64 + ".statement".len() <= NAME_MOST);

/// `text`'s first `N` bytes at most, cut at a character's boundary.
pub(crate) fn cut_to<const N: usize>(text: &str) -> FixedString<N> {
    let mut end = text.len().min(N);
    while !text.is_char_boundary(end) {
        end -= 1;
    }
    let mut held = FixedString::new();
    // A fresh buffer has N bytes free and end only decreases from min(len, N).
    if let Some(prefix) = text.get(..end) {
        let _ = held.try_push_str(prefix);
    }
    held
}

/// An object's name in the bucket, or the object a refusal names: inline, never allocated.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct ObjectName {
    text: FixedString<NAME_MOST>,
    /// The bytes of the text it was made of: more than `text` holds only when cut
    /// ([`ObjectName::cut`]); never for a name built here.
    len: usize,
}

impl ObjectName {
    /// `text` as a refusal names an object: whole when it is at most [`NAME_MOST`] bytes (every
    /// name built here is), else its first bytes up to a character's boundary, the cut shown.
    pub fn cut(text: &str) -> ObjectName {
        ObjectName { text: cut_to(text), len: text.len() }
    }

    /// A name of validated parts: at most [`NAME_MOST`] bytes by the assertions above.
    fn built(parts: fmt::Arguments<'_>) -> Result<ObjectName, BadName> {
        let mut text = FixedString::new();
        fmt::Write::write_fmt(&mut text, parts)
            .map_err(|_| BadName::of("object", text.as_str(), NameWhy::TooLong))?;
        let len = text.len();
        Ok(ObjectName { text, len })
    }

    pub fn as_str(&self) -> &str {
        self.text.as_str()
    }

    /// Whether this holds only the first bytes of the text it was made of.
    pub fn is_cut(&self) -> bool {
        self.len > self.text.len()
    }
}

impl Deref for ObjectName {
    type Target = str;

    fn deref(&self) -> &str {
        self.as_str()
    }
}

impl fmt::Display for ObjectName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())?;
        if self.is_cut() {
            write!(f, "... (the first {} of {} bytes)", self.text.len(), self.len)?;
        }
        Ok(())
    }
}

impl fmt::Debug for ObjectName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_str(), f)?;
        if self.is_cut() {
            write!(f, "... ({} bytes)", self.len)?;
        }
        Ok(())
    }
}

/// Why a part of a name is refused.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NameWhy {
    Empty,
    TooLong,
    /// It starts or ends with a dot.
    Dot,
    /// A reserved Windows device name.
    Reserved,
    /// It holds a byte outside `[0-9a-z._-]`.
    Byte { at: usize, byte: u8 },
    /// The local namespace, which never leaves this machine.
    Local,
}

impl fmt::Display for NameWhy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            NameWhy::Empty => f.write_str("it is empty"),
            NameWhy::TooLong => f.write_str("it is too long"),
            NameWhy::Dot => f.write_str("it starts or ends with '.'"),
            NameWhy::Reserved => f.write_str("it names a reserved device"),
            NameWhy::Byte { at, byte } => write!(f, "it holds byte {byte:#04x} at {at}, outside [0-9a-z._-]"),
            NameWhy::Local => f.write_str("the local namespace never leaves this machine"),
        }
    }
}

/// A part of a name that is refused, with why.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BadName {
    /// What the part is: "toolchain", "target", "cfg", "root".
    pub what: &'static str,
    /// The part, its first [`PART_MOST`] bytes when longer (`len` says how long it is).
    pub name: FixedString<PART_MOST>,
    pub len: usize,
    pub why: NameWhy,
}

impl BadName {
    fn of(what: &'static str, name: &str, why: NameWhy) -> BadName {
        BadName { what, name: cut_to(name), len: name.len(), why }
    }
}

impl fmt::Display for BadName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "the {} name {:?}", self.what, self.name.as_str())?;
        if self.len > self.name.len() {
            write!(f, "... ({} bytes)", self.len)?;
        }
        write!(f, " is refused: {} (a name part is [0-9a-z._-], 1 to {PART_MOST} bytes, not starting with '.')", self.why)
    }
}

impl core::error::Error for BadName {}

/// Checks one part of a name: `[0-9a-z._-]{1,64}`, never starting with `.` (so never `.` or
/// `..`), never holding `/`.
pub fn part(what: &'static str, name: &str) -> Result<(), BadName> {
    let bad = |why| Err(BadName::of(what, name, why));
    if name.is_empty() {
        return bad(NameWhy::Empty);
    }
    if name.len() > PART_MOST {
        return bad(NameWhy::TooLong);
    }
    if name.starts_with('.') || name.ends_with('.') {
        return bad(NameWhy::Dot);
    }
    if let Some((at, &byte)) = name.as_bytes().iter().enumerate().find(|(_, b)| !(b.is_ascii_digit() || b.is_ascii_lowercase() || **b == b'.' || **b == b'_' || **b == b'-')) {
        return bad(NameWhy::Byte { at, byte });
    }
    if !valid_component(name.as_bytes()) {
        return bad(NameWhy::Reserved);
    }
    Ok(())
}

/// A toolchain identity: the pinned nightly and blaze's own identity, as one name part.
/// Everything under a namespace except key lists is under one, so a toolchain's objects can
/// expire together ([`crate::expire`]). Inline: a part is at most [`PART_MOST`] bytes.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Toolchain(FixedString<PART_MOST>);

impl Toolchain {
    pub fn new(name: &str) -> Result<Toolchain, BadName> {
        part("toolchain", name)?;
        Ok(Toolchain(cut_to(name)))
    }

    pub fn as_str(&self) -> &str {
        self.0.as_str()
    }

    /// What a statement binds: the digest of the name.
    pub fn digest(&self) -> ContentId {
        ContentId::of("blaze-remote toolchain 1", self.0.as_bytes())
    }
}

// By the text, as the `String` it was before ordered it.
impl PartialOrd for Toolchain {
    fn partial_cmp(&self, other: &Toolchain) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Toolchain {
    fn cmp(&self, other: &Toolchain) -> Ordering {
        self.as_str().cmp(other.as_str())
    }
}

/// The namespace's directory, or a refusal for [`Namespace::LOCAL`], which never leaves the
/// machine.
pub fn space(namespace: Namespace) -> Result<ObjectName, BadName> {
    if namespace == Namespace::LOCAL {
        return Err(BadName::of("namespace", "local", NameWhy::Local));
    }
    if namespace == Namespace::PUBLIC { ObjectName::built(format_args!("public")) } else { ObjectName::built(format_args!("{:016x}", namespace.0)) }
}

/// The namespace a settings file names: `public`, or an organisation's name hashed as the
/// store hashes it ([`Namespace::named`]).
pub fn namespace_named(name: &str) -> Result<Namespace, BadName> {
    part("namespace", name)?;
    Ok(match name {
        "public" => Namespace::PUBLIC,
        "local" => return Err(BadName::of("namespace", name, NameWhy::Local)),
        _ => Namespace::named(name),
    })
}

fn under(namespace: Namespace, toolchain: &Toolchain) -> Result<ObjectName, BadName> {
    ObjectName::built(format_args!("{}/t/{}", space(namespace)?, toolchain.as_str()))
}

pub fn keys(namespace: Namespace, serial: u64) -> Result<ObjectName, BadName> {
    ObjectName::built(format_args!("{}/keys/{serial:016x}", space(namespace)?))
}

pub fn segment(namespace: Namespace, toolchain: &Toolchain, digest: &ContentId) -> Result<ObjectName, BadName> {
    ObjectName::built(format_args!("{}/segments/{}", under(namespace, toolchain)?, hex(digest)))
}

pub fn statement(namespace: Namespace, toolchain: &Toolchain, digest: &ContentId) -> Result<ObjectName, BadName> {
    ObjectName::built(format_args!("{}/segments/{}.statement", under(namespace, toolchain)?, hex(digest)))
}

pub fn shard(namespace: Namespace, toolchain: &Toolchain, generation: u64, digest: &ContentId) -> Result<ObjectName, BadName> {
    ObjectName::built(format_args!("{}/index/{generation:016x}/{}", under(namespace, toolchain)?, hex(digest)))
}

pub fn root(namespace: Namespace, toolchain: &Toolchain, name: &str) -> Result<ObjectName, BadName> {
    part("root", name)?;
    ObjectName::built(format_args!("{}/roots/{name}", under(namespace, toolchain)?))
}

pub fn bundle(namespace: Namespace, toolchain: &Toolchain, target: &str, cfg: &str) -> Result<ObjectName, BadName> {
    part("target", target)?;
    part("cfg", cfg)?;
    ObjectName::built(format_args!("{}/bundles/{target}/{cfg}", under(namespace, toolchain)?))
}

pub(crate) fn bundle_sketch(namespace: Namespace, toolchain: &Toolchain, digest: &ContentId) -> Result<ObjectName, BadName> {
    ObjectName::built(format_args!("{}/bundle-sketches/{}", under(namespace, toolchain)?, hex(digest)))
}

/// The prefix of everything of one toolchain in a namespace: what expiry deletes.
pub fn toolchain_prefix(namespace: Namespace, toolchain: &Toolchain) -> Result<ObjectName, BadName> {
    ObjectName::built(format_args!("{}/", under(namespace, toolchain)?))
}

/// Portable component, including Windows' device names even when followed by an extension.
pub(crate) fn valid_component(bytes: &[u8]) -> bool {
    if bytes.is_empty() || bytes == b"." || bytes == b".." || matches!(bytes.last(), Some(b'.' | b' '))
        || bytes.eq_ignore_ascii_case(b".git") || bytes.eq_ignore_ascii_case(b".bgit")
        || bytes.iter().any(|b| matches!(*b, 0..=31 | b'/' | b'\\' | b':' | b'<' | b'>' | b'"' | b'|' | b'?' | b'*'))
    {
        return false;
    }
    let mut stem = bytes.split(|&b| b == b'.').next().unwrap_or_default();
    while let [prefix @ .., last] = stem {
        if !last.is_ascii_whitespace() {
            break;
        }
        stem = prefix;
    }
    if [b"con", b"prn", b"aux", b"nul"].iter().any(|name| stem.eq_ignore_ascii_case(*name)) {
        return false;
    }
    // Windows also treats superscript ¹, ² and ³ as device numbers.
    !matches!(stem, [prefix @ .., b'1'..=b'9'] | [prefix @ .., 0xc2, 0xb9 | 0xb2 | 0xb3]
        if prefix.eq_ignore_ascii_case(b"com") || prefix.eq_ignore_ascii_case(b"lpt"))
}

#[cfg(feature = "sign")]
pub(crate) fn valid_relative(path: &str) -> bool {
    path.len() <= 32768 && path.split('/').all(|part| valid_component(part.as_bytes()))
}

/// Diagnostic names may contain arbitrary text. Only accept canonical object keys.
pub(crate) fn valid_object(name: &str) -> bool {
    let Some((space, tail)) = name.split_once('/') else {
        return false;
    };
    let namespace = space == "public" || (space.len() == 16
        && space.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
        && space > "0000000000000001");
    namespace && name.len() <= NAME_MOST && tail.split('/').all(|part| {
        !part.starts_with('.') && valid_component(part.as_bytes())
            && part.bytes().all(|b| b.is_ascii_digit() || b.is_ascii_lowercase() || matches!(b, b'.' | b'_' | b'-'))
    })
}

/// Whether `name` is under the namespace `namespace`: the oracle's check that nothing of one
/// namespace was written under another.
pub fn is_under(name: &str, namespace: Namespace) -> bool {
    match space(namespace) {
        Ok(space) => valid_object(name) && name.strip_prefix(space.as_str()).is_some_and(|rest| rest.starts_with('/')),
        Err(_) => false,
    }
}
