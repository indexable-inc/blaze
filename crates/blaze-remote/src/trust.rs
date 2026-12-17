//! Trust: Ed25519. Every signature is verified by blaze-ed25519 (RFC 8032's strict check,
//! remote-read.md, "Ed25519, written here"), in both of the crate's shapes; a refusal carries
//! that crate's reason ([`Why::Signature`]) and is never retried. Signing ([`Signer`]) holds a
//! secret and is `ring` 0.17's, built only under the `sign` feature: blaze writes no signer.
//!
//! - An anchor key is trusted per namespace in settings. It signs key lists only, and is kept
//!   offline by the owner.
//! - A key list (`<ns>/keys/<serial>`) names builder keys with roles ([`Roles::BUILD`] signs
//!   statements and bundles, [`Roles::ROOT`] signs roots), a validity window and a revoked flag.
//!   Rotation is a new list with a higher serial. Revocation is a list with the key marked
//!   revoked, which refuses every object it signed, old ones included. A client keeps the
//!   highest serial it has seen per namespace and refuses a lower one ([`Why::StaleKeyList`]),
//!   so a revocation cannot be rolled back by serving an old list.
//! - A statement ([`Statement`], blaze-keyed's, the one layout) binds (namespace, toolchain,
//!   tier, segment id, length, record count, issued, signer) and is signed by the builder. The
//!   segment id is the digest over every byte of the segment, so it binds every key in the
//!   segment to its value. Its check is a [`Verifier`] bound to one namespace
//!   ([`Trusted::verifier`]); the digest of the fetched bytes is the store's.
//!
//! A signed message of this crate's own objects is `domain || 0x00 || body`, with a domain per
//! object kind, so a signature over one kind of object is never valid for another. A statement
//! is signed over [`Statement::body`] as it is: its magic `BLRT` and format are its domain, and
//! no domain here starts with `B`, so no message of one kind is a message of the other.
//!
//! Verify once (decision 18) is counted in a [`Ledger`]: one client's value, handed to every
//! check as its last parameter (or held by the verifier a trait calls, [`Bound`]), never a
//! thread's or the process's.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use core::{
    cell::{Cell, RefCell},
    fmt,
};

use blaze_cas::plain::Namespace;
use blaze_ids::ContentId;
pub use blaze_keyed::kind::Tier;
use blaze_keyed::store::{Refused, SegmentRef, StoreError, Verifier, WireError};
pub use blaze_keyed::store::Statement;
use blaze_hex::Hex;
use blaze_own::{Alloc, BTreeMap, BTreeSet, DropWith, Vec, btree::Entry, cap, replace_linear};
#[cfg(feature = "sign")]
use blaze_pqc::ed25519_sign::Ed25519SigningKey;

use crate::{
    name::{BadName, ObjectName, Toolchain},
    wire::{Bounded, hex, key_at, sig_at, u32_at, u64_at},
};
#[cfg(feature = "sign")]
use crate::wire::{put_u32, put_u64};

/// An Ed25519 public key.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PublicKey(pub [u8; 32]);

impl PublicKey {
    pub fn from_hex(text: &str) -> Option<PublicKey> {
        blaze_hex::decode_array::<32>(text.trim().as_bytes()).ok().map(PublicKey)
    }
}

impl fmt::Display for PublicKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", Hex(&self.0))
    }
}

/// The keys a published set (published/set.rs) is believed from with nothing named: the
/// trusted builders' (CI's, later the remote workers'), compiled into blaze (D137), never read
/// from a file a project or a toolchain manifest could change. EMPTY until CI has its key: so
/// today every published set is believed only through the key a command names for its origin
/// (`--origin-key`), and with none named a set is refused `UnknownSigner`, by name.
pub const PUBLISHED_KEYS: &[PublicKey] = &[];

/// The one answer to "is `signer` trusted for this origin": one of the compiled-in
/// [`PUBLISHED_KEYS`], or one of `named`, the keys the command granted that origin by name
/// (`--origin-key`; none named: empty). Nothing else makes a key trusted.
pub fn trusted_for(signer: &PublicKey, named: &[PublicKey]) -> bool {
    PUBLISHED_KEYS.contains(signer) || named.contains(signer)
}

impl fmt::Debug for PublicKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "PublicKey({self})")
    }
}

/// A signing key: an Ed25519 seed held only in memory. Its Debug shows the public key alone.
#[cfg(feature = "sign")]
pub struct Signer {
    key: Ed25519SigningKey,
    public: PublicKey,
}

#[cfg(feature = "sign")]
impl fmt::Debug for Signer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Signer {{ public: {}, seed: <redacted> }}", self.public)
    }
}

#[cfg(feature = "sign")]
impl Signer {
    /// The signer of a 32-byte seed.
    pub fn from_seed(seed: &[u8; 32]) -> Signer {
        let key = Ed25519SigningKey::from_seed(seed);
        let public = PublicKey(*key.public_key());
        Signer { key, public }
    }

    /// The signer of a seed in hex (64 digits), `what` naming where it came from. The error
    /// never holds the text.
    pub fn from_hex(what: &'static str, text: &str) -> Result<Signer, BadSeed> {
        // Deliberately redact all decoder details, which can include a byte of the seed.
        use blaze_hex::DecodeError;
        match blaze_hex::decode_array::<32>(text.trim().as_bytes()) {
            Ok(seed) => Ok(Signer::from_seed(&seed)),
            Err(DecodeError::Length { .. } | DecodeError::OddLength { .. }
                | DecodeError::NotADigit { .. } | DecodeError::OutputTooSmall(_)) => Err(BadSeed { what }),
        }
    }

    pub fn public(&self) -> PublicKey {
        self.public
    }

    /// Its signature over `domain || 0x00 || body`, the form every object of this crate but a
    /// statement is signed in.
    pub fn sign(&self, domain: &str, body: &[u8], _alloc: Alloc<'_>) -> [u8; 64] {
        self.key.sign_parts(&[domain.as_bytes(), &[0], body])
    }

    /// Signs `statement` as this builder: its signer becomes this key, its signature the one over
    /// [`Statement::body`].
    pub fn sign_statement(&self, statement: &mut Statement) {
        statement.signer = self.public.0;
        statement.signature = self.key.sign(&statement.body());
    }
}

/// A seed that is not 64 hex digits: where it came from, never its text.
#[cfg(feature = "sign")]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BadSeed {
    pub what: &'static str,
}

#[cfg(feature = "sign")]
impl fmt::Display for BadSeed {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} is not 64 hex digits (an Ed25519 seed); its value is not shown", self.what)
    }
}

#[cfg(feature = "sign")]
impl core::error::Error for BadSeed {}

/// Whether `statement`'s signature holds over its body under the key it names, by
/// blaze-ed25519: `Err` carries its reason. Counted once, in `ledger`.
fn statement_holds(statement: &Statement, ledger: &Ledger<'_>) -> Result<(), blaze_ed25519::Refused> {
    ledger.note_signature(&statement.signature);
    if crate::planted(crate::Plant::SkipSignature) {
        return Ok(());
    }
    blaze_ed25519::verify(&statement.signer, &statement.body(), &statement.signature)
}

/// Whether `signature` is `key`'s over `domain || 0x00 || body`, by blaze-ed25519 (its parts
/// hashed in turn, nothing copied): `Err` carries its reason. Counted once, in `ledger`.
pub(crate) fn verify_sig(key: &PublicKey, domain: &str, body: &[u8], signature: &[u8; 64], ledger: &Ledger<'_>) -> Result<(), blaze_ed25519::Refused> {
    ledger.note_signature(signature);
    if crate::planted(crate::Plant::SkipSignature) {
        return Ok(());
    }
    blaze_ed25519::verify_parts(&key.0, &[domain.as_bytes(), &[0], body], signature)
}

/// Whether `signature` is `key`'s over `domain || 0x00 || bound || body`: a signature bound to
/// what `bound` names (a published set's id, published/set.rs), so it stands for that alone.
/// Counted once, in `ledger`, as [`verify_sig`].
pub(crate) fn verify_bound(key: &PublicKey, domain: &str, bound: &[u8], body: &[u8], signature: &[u8; 64], ledger: &Ledger<'_>) -> Result<(), blaze_ed25519::Refused> {
    ledger.note_signature(signature);
    if crate::planted(crate::Plant::SkipSignature) {
        return Ok(());
    }
    blaze_ed25519::verify_parts(&key.0, &[domain.as_bytes(), &[0], bound, body], signature)
}

/// What a check was of.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Check {
    Signature,
    Digest,
}

/// The checks a [`Ledger`] counted since it was made or [`Ledger::reset`] (decision 18: verify
/// once, by construction). `twice` counts a check of one object (a signature, by its first 32
/// bytes; a digest, by its value) made again: the simulation's oracle requires zero.
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct Checks {
    pub signatures: u64,
    pub digests: u64,
    pub twice: u64,
}

/// One client's count of the checks it made, and of which objects it checked: a value the
/// client is handed, so two clients (two pushers a simulation steps in turn) are each held to
/// once per object on their own. Observation only: nothing decides on it.
pub struct Ledger<'a> {
    checks: Cell<Checks>,
    checked: RefCell<BTreeSet<(Check, [u8; 32]), Alloc<'a>>>,
}

impl<'a> Ledger<'a> {
    /// No checks yet; the objects checked are kept in `alloc`.
    pub fn new(alloc: Alloc<'a>) -> Ledger<'a> {
        Ledger { checks: Cell::new(Checks::default()), checked: RefCell::new(BTreeSet::new_in(alloc)) }
    }

    /// The checks counted since it was made or reset.
    pub fn checks(&self) -> Checks {
        self.checks.get()
    }

    /// Starts the count again, as for a new client.
    pub fn reset(&self) {
        self.checks.set(Checks::default());
        self.checked.borrow_mut().clear();
    }

    fn note_signature(&self, signature: &[u8; 64]) {
        self.note(Check::Signature, core::array::from_fn(|i| signature[i]));
    }

    /// Counts one check of `what`.
    pub(crate) fn note(&self, check: Check, what: [u8; 32]) {
        let again = !self.checked.borrow_mut().insert((check, what));
        let mut checks = self.checks.get();
        match check {
            Check::Signature => checks.signatures += 1,
            Check::Digest => checks.digests += 1,
        }
        checks.twice += u64::from(again);
        self.checks.set(checks);
    }
}

impl fmt::Debug for Ledger<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Ledger").field("checks", &self.checks.get()).field("objects", &self.checked.borrow().len()).finish()
    }
}

/// Why an object was refused.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Why {
    /// The allocator refused storage for the object.
    Allocation(blaze_own::AllocFailure),
    /// Its signature does not verify under the key it names: blaze-ed25519's reason.
    Signature(blaze_ed25519::Refused),
    /// Its signer is not in the namespace's key list (or, for a key list, not an anchor).
    UnknownSigner,
    /// Its signer is revoked.
    Revoked,
    /// Its signer was not valid when it was issued.
    NotValid { from: u64, until: u64, at: u64 },
    /// Its signer lacks the role this object needs.
    Role { wanted: &'static str },
    /// It is of another namespace.
    Namespace { found: u64, wanted: u64 },
    /// It is of another toolchain.
    Toolchain,
    /// Its bytes are not the ones its digest, or the digest naming it, say.
    Digest,
    /// It is larger than anything of its kind may be.
    TooLarge { len: u64, most: u64 },
    /// It holds more items than its kind may ([`crate::Bounded`]).
    TooMany { count: u64, most: u64 },
    /// The plain store's own check of a segment refuses it: what the store says.
    Segment(StoreError),
    /// A segment's statement is refused by the verifier of its namespace.
    Statement(Refused),
    /// Bytes on the wire (a statement, a segment reference) are not of their form.
    Wire(WireError),
    /// Its length is not the one named for it.
    Length { len: u64, wanted: u64 },
    /// It is not well formed: what is wrong.
    Malformed(&'static str),
    /// An index entry places a record outside its segment.
    OutsideSegment,
    /// A key list older than one already seen.
    StaleKeyList { serial: u64, seen: u64 },
    /// Two builders made different values under one key.
    NotDeterministic { ours: ContentId, theirs: ContentId },
    /// A segment of an organisation's namespace was to go to another namespace.
    Private { segment: u64, wanted: u64 },
    /// The fast tier for a public namespace: what is shared is the top tier only.
    Tier,
    /// A name part is refused.
    Name(BadName),
}

/// What a refusal is about beside its object: a signer, a record's key or a segment.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum About {
    Signer(PublicKey),
    Record([u8; 32]),
    Segment(ContentId),
}

impl fmt::Display for About {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            About::Signer(key) => write!(f, "key {key}"),
            About::Record(key) => write!(f, "key {}", Hex(key)),
            About::Segment(id) => write!(f, "segment {}", hex(id)),
        }
    }
}

/// A refusal: the object (its name, or what it is), what it is about, and why. Inline: an
/// object's name is at most [`crate::name::NAME_MOST`] bytes.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Refusal {
    pub object: ObjectName,
    pub key: Option<About>,
    pub why: Why,
}

impl Refusal {
    /// `object` is a name [`crate::name`] built (always whole) or words naming the object; a
    /// longer text is kept cut, the cut shown ([`ObjectName::cut`]).
    pub(crate) fn new(object: &str, key: Option<About>, why: Why) -> Refusal {
        Refusal { object: ObjectName::cut(object), key, why }
    }
}

impl From<BadName> for crate::bucket::Failure<'_> {
    fn from(why: BadName) -> Self {
        Self::Refused(Refusal::new(why.name.as_str(), None, Why::Name(why)))
    }
}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} refused", self.object)?;
        if let Some(about) = &self.key {
            write!(f, " ({about})")?;
        }
        write!(f, ": {}", self.why)
    }
}

impl core::error::Error for Refusal {}

impl fmt::Display for Why {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Why::Signature(why) => write!(f, "its signature does not verify: {why}"),
            Why::UnknownSigner => write!(f, "its signer is not trusted for this namespace"),
            Why::Revoked => write!(f, "its signer is revoked"),
            Why::NotValid { from, until, at } => write!(f, "its signer is valid {from}..{until} (unix s), not at {at}"),
            Why::Role { wanted } => write!(f, "its signer may not sign a {wanted}"),
            Why::Namespace { found, wanted } => write!(f, "it is of namespace {found:016x}, not {wanted:016x}"),
            Why::Toolchain => write!(f, "it is of another toolchain"),
            Why::Digest => write!(f, "its bytes are not the ones its digest names (forged, torn or cut short)"),
            Why::TooLarge { len, most } => write!(f, "it is {len} bytes, at most {most} may be read"),
            Why::TooMany { count, most } => write!(f, "it holds {count} items, at most {most} may be"),
            Why::Segment(what) => write!(f, "the plain store refuses it as a segment: {what}"),
            Why::Statement(why) => write!(f, "{why}"),
            Why::Wire(why) => write!(f, "{why}"),
            Why::Length { len, wanted } => write!(f, "it is {len} bytes, {wanted} named"),
            Why::Allocation(error) => write!(f, "{error}"),
            Why::Malformed(what) => write!(f, "{what}"),
            Why::OutsideSegment => write!(f, "an index entry places a record outside its segment"),
            Why::StaleKeyList { serial, seen } => write!(f, "key list serial {serial} is older than serial {seen} already seen"),
            Why::NotDeterministic { ours, theirs } => write!(f, "two builders made different values under one key (digest {} here, {} in the bucket); rule deterministic-output", hex(ours), hex(theirs)),
            Why::Private { segment, wanted } => write!(f, "a segment of namespace {segment:016x} may not go to namespace {wanted:016x}"),
            Why::Tier => write!(f, "only the top tier is shared in a public namespace"),
            Why::Name(why) => write!(f, "{why}"),
        }
    }
}

/// What a builder key may sign.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Roles(pub u32);

impl Roles {
    pub const BUILD: Roles = Roles(1);
    pub const ROOT: Roles = Roles(2);

    pub fn has(self, role: Roles) -> bool {
        self.0 & role.0 == role.0
    }
}

/// One key of a key list.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct KeyEntry {
    pub key: PublicKey,
    pub roles: Roles,
    pub revoked: bool,
    /// Valid from, until (unix seconds, inclusive).
    pub from: u64,
    pub until: u64,
}

/// A namespace's builder keys, signed by an anchor.
///
/// Layout: a 48-byte header (`BLRK`, format u32, namespace u64, serial u64, issued u64,
/// count u32, zero u32, zero u64), then `count` entries of 56 bytes (key 32, roles u32,
/// revoked u32, from u64, until u64), then the anchor's key (32) and signature (64).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct KeyList<'a> {
    pub namespace: Namespace,
    pub serial: u64,
    pub issued: u64,
    pub keys: Bounded<KeyEntry, KEYS_MOST, Alloc<'a>>,
}

const KEYS_DOMAIN: &str = "blaze-remote key list 1";
const KEYS_HEADER: usize = 48;
const KEY_ENTRY: usize = 56;
/// The most keys a list may name.
pub const KEYS_MOST: usize = 1024;
/// The most bytes a key list may be.
pub const KEY_LIST_MOST: u64 = crate::wide(KEYS_HEADER + KEYS_MOST * KEY_ENTRY + 96);

impl<'a> KeyList<'a> {
    /// Its bytes in `alloc`, signed by `anchor`.
    #[cfg(feature = "sign")]
    pub fn encode<'o>(&self, anchor: &Signer, alloc: Alloc<'o>) -> Vec<u8, Alloc<'o>> {
        let mut out = Vec::with_capacity_in(KEYS_HEADER + self.keys.len() * KEY_ENTRY + 96, alloc);
        out.extend_from_slice(b"BLRK");
        put_u32(&mut out, 1);
        put_u64(&mut out, self.namespace.0);
        put_u64(&mut out, self.serial);
        put_u64(&mut out, self.issued);
        // Bounded limits the count to KEYS_MOST. An overflow marker is invalid on decode.
        put_u32(&mut out, u32::try_from(self.keys.len()).unwrap_or(u32::MAX));
        put_u32(&mut out, 0);
        put_u64(&mut out, 0);
        for key in &self.keys {
            out.extend_from_slice(&key.key.0);
            put_u32(&mut out, key.roles.0);
            put_u32(&mut out, u32::from(key.revoked));
            put_u64(&mut out, key.from);
            put_u64(&mut out, key.until);
        }
        out.extend_from_slice(&anchor.public().0);
        let signature = anchor.sign(KEYS_DOMAIN, &out, alloc);
        out.extend_from_slice(&signature);
        out
    }

    /// The list in `bytes`, checked: its form, its namespace, and its signature by one of
    /// `anchors` (counted in `ledger`); its keys in `alloc`.
    pub fn decode(object: &str, bytes: &[u8], namespace: Namespace, anchors: &[PublicKey], alloc: Alloc<'a>, ledger: &Ledger<'_>) -> Result<KeyList<'a>, Refusal> {
        let refuse = |why| Refusal::new(object, None, why);
        let truncated = || refuse(Why::Malformed("truncated key list"));
        crate::name::space(namespace).map_err(|why| refuse(Why::Name(why)))?;
        let len = crate::wide(bytes.len());
        if len > KEY_LIST_MOST {
            return Err(refuse(Why::TooLarge { len, most: KEY_LIST_MOST }));
        }
        if bytes.len() < KEYS_HEADER + 96 || !bytes.starts_with(b"BLRK") || u32_at(bytes, 4).ok_or_else(truncated)? != 1 {
            return Err(refuse(Why::Malformed("not a key list of format 1")));
        }
        let count = crate::index(u32_at(bytes, 32).ok_or_else(truncated)?);
        if count > KEYS_MOST || bytes.len() != KEYS_HEADER + count * KEY_ENTRY + 96 {
            return Err(refuse(Why::Length { len, wanted: crate::wide(KEYS_HEADER + count.min(KEYS_MOST) * KEY_ENTRY + 96) }));
        }
        let body_len = bytes.len() - 64;
        let anchor = PublicKey(key_at(bytes, body_len - 32).ok_or_else(truncated)?);
        if !anchors.contains(&anchor) {
            return Err(Refusal::new(object, Some(About::Signer(anchor)), Why::UnknownSigner));
        }
        let signed = bytes.get(..body_len).ok_or_else(truncated)?;
        if let Err(why) = verify_sig(&anchor, KEYS_DOMAIN, signed, &sig_at(bytes, body_len).ok_or_else(truncated)?, ledger) {
            return Err(Refusal::new(object, Some(About::Signer(anchor)), Why::Signature(why)));
        }
        let found = u64_at(bytes, 8).ok_or_else(truncated)?;
        if found != namespace.0 && !crate::planted(crate::Plant::SkipNamespace) {
            return Err(refuse(Why::Namespace { found, wanted: namespace.0 }));
        }
        let padding = signed.get(36..KEYS_HEADER).ok_or_else(|| refuse(Why::Malformed("truncated key list header")))?;
        if padding.iter().any(|byte| *byte != 0) {
            return Err(refuse(Why::Malformed("nonzero key list padding")));
        }
        let mut unique = BTreeSet::new_in(alloc);
        let mut keys = Vec::try_with_capacity_in(count, alloc).map_err(|error| refuse(Why::Allocation(error)))?;
        for i in 0..count {
            let at = KEYS_HEADER + i * KEY_ENTRY;
            let key = PublicKey(key_at(bytes, at).ok_or_else(truncated)?);
            if !unique.try_insert(key).map_err(|failure| refuse(Why::Allocation(failure.why)))? {
                return Err(Refusal::new(object, Some(About::Signer(key)), Why::Malformed("duplicate builder key")));
            }
            let revoked = match u32_at(bytes, at + 36).ok_or_else(truncated)? {
                0 => false,
                1 => true,
                _ => return Err(refuse(Why::Malformed("a key's revoked flag is neither 0 nor 1"))),
            };
            let roles = Roles(u32_at(bytes, at + 32).ok_or_else(truncated)?);
            if roles.0 & !(Roles::BUILD.0 | Roles::ROOT.0) != 0 {
                return Err(Refusal::new(object, Some(About::Signer(key)), Why::Malformed("unknown builder role bits")));
            }
            let from = u64_at(bytes, at + 40).ok_or_else(truncated)?;
            let until = u64_at(bytes, at + 48).ok_or_else(truncated)?;
            if from > until {
                return Err(Refusal::new(object, Some(About::Signer(key)), Why::Malformed("inverted builder key validity window")));
            }
            keys.push(KeyEntry { key, roles, revoked, from, until });
        }
        Ok(KeyList {
            namespace,
            serial: u64_at(bytes, 16).ok_or_else(truncated)?,
            issued: u64_at(bytes, 24).ok_or_else(truncated)?,
            keys: Bounded::new(keys).map_err(refuse)?,
        })
    }

    /// Whether `key` may sign an object needing `role` issued at `at`.
    pub fn allows(&self, object: &str, key: &PublicKey, role: Roles, at: u64) -> Result<(), Refusal> {
        self.entry_allows(key, role, at).map_err(|why| Refusal::new(object, Some(About::Signer(*key)), why))
    }

    /// Whether `key` may sign an object needing `role` issued at `at`, and why not.
    fn entry_allows(&self, key: &PublicKey, role: Roles, at: u64) -> Result<(), Why> {
        let Some(entry) = self.keys.iter().find(|it| it.key == *key) else { return Err(Why::UnknownSigner) };
        if entry.revoked {
            return Err(Why::Revoked);
        }
        if !entry.roles.has(role) {
            return Err(Why::Role { wanted: if role == Roles::ROOT { "root" } else { "statement or bundle" } });
        }
        if at < entry.from || at > entry.until {
            return Err(Why::NotValid { from: entry.from, until: entry.until, at });
        }
        Ok(())
    }
}

/// The tier named `name` (`top` or `fast`), as `blaze cache push` takes it. What is shared
/// publicly is the top tier only (the owner, 2026-11-13: everything pulled is maximally
/// optimized; the fast tier is never pushed for dependencies): [`Why::Tier`].
pub fn tier_named(name: &str) -> Result<Tier, NotATier> {
    match name {
        "top" => Ok(Tier::Top),
        "fast" => Ok(Tier::Fast),
        _ => Err(NotATier),
    }
}

/// A tier's name that is neither `top` nor `fast`: the caller names the text it was given.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct NotATier;

impl fmt::Display for NotATier {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("a tier is `top` or `fast`")
    }
}

impl core::error::Error for NotATier {}

/// The verifier of one namespace's statements, under what a [`Trusted`] holds, counting its
/// checks in the [`Ledger`] it was handed: what the store calls before a byte of a fetched
/// segment is read ([`Verifier`]). Made by [`Trusted::verifier`]. `'t` is the borrow of both
/// (the trusted set's own allocator is shortened to it), `'l` the ledger's allocator: kept apart
/// because a `Ledger` is invariant in it.
#[derive(Clone, Copy, Debug)]
pub struct Bound<'t, 'l> {
    trusted: &'t Trusted<'t>,
    ledger: &'t Ledger<'l>,
    namespace: Namespace,
}

impl Bound<'_, '_> {
    pub fn namespace(&self) -> Namespace {
        self.namespace
    }
}

impl Verifier for Bound<'_, '_> {
    /// In order: the namespace is the one bound; the toolchain the one this machine reads; the
    /// segment, length and record count are `segment`'s; the public tier is top;
    /// the signer is a builder of the namespace's key
    /// list (not revoked, with the build role) valid when the statement was issued; and the
    /// signature holds over [`Statement::body`].
    fn verify(&self, statement: &Statement, segment: &SegmentRef) -> Result<(), Refused> {
        if statement.namespace != self.namespace && !crate::planted(crate::Plant::SkipNamespace) {
            return Err(Refused::Namespace { found: statement.namespace, wanted: self.namespace });
        }
        let toolchain = self.trusted.toolchain.digest();
        if statement.toolchain != toolchain {
            return Err(Refused::Toolchain { found: statement.toolchain, wanted: toolchain });
        }
        if statement.segment != segment.digest() {
            return Err(Refused::Segment { found: statement.segment, wanted: segment.digest() });
        }
        if statement.len != segment.segment_len() {
            return Err(Refused::Length { found: statement.len, wanted: segment.segment_len() });
        }
        let signer = statement.signer;
        if statement.records != segment.count() {
            // The shared refusal has no separate variant for conflicting segment geometry.
            return Err(Refused::Untrusted { signer });
        }
        if self.namespace == Namespace::PUBLIC && statement.tier != Tier::Top {
            return Err(Refused::Role { signer });
        }
        let Some(list) = self.trusted.list(self.namespace) else { return Err(Refused::Untrusted { signer }) };
        match list.entry_allows(&PublicKey(signer), Roles::BUILD, statement.issued) {
            Ok(()) => {}
            Err(Why::NotValid { .. }) => return Err(Refused::Expired { signer, issued: statement.issued }),
            Err(Why::Revoked) => return Err(Refused::Revoked { signer }),
            Err(Why::Role { .. }) => return Err(Refused::Role { signer }),
            Err(
                Why::Allocation(_) | Why::UnknownSigner | Why::Signature(_) | Why::Namespace { .. } | Why::Toolchain | Why::Digest
                | Why::TooLarge { .. } | Why::TooMany { .. } | Why::Segment(_) | Why::Statement(_) | Why::Wire(_)
                | Why::Length { .. } | Why::Malformed(_) | Why::OutsideSegment | Why::StaleKeyList { .. }
                | Why::NotDeterministic { .. } | Why::Private { .. } | Why::Tier | Why::Name(_),
            ) => return Err(Refused::Untrusted { signer }),
        }
        // blaze-keyed's `Refused::Signature` has no field for blaze-ed25519's reason.
        if statement_holds(statement, self.ledger).is_err() {
            return Err(Refused::Signature { signer });
        }
        Ok(())
    }
}

/// One grant for every namespace. Keep teardown here so callers may still move
/// the public toolchain out of `Trusted`.
#[derive(Debug)]
struct Anchors<'a> {
    alloc: Alloc<'a>,
    keys: BTreeMap<u64, cap::Vec<PublicKey>, Alloc<'a>>,
}

impl Anchors<'_> {
    fn set(&mut self, namespace: u64, keys: &[PublicKey]) {
        let slot = self.keys.entry(namespace).or_insert_with(cap::Vec::new);
        let replacement = with alloc = self.alloc { cap::Vec::from_slice(keys) };
        replace_linear(slot, replacement).drop_with(self.alloc);
    }
}

impl Clone for Anchors<'_> {
    fn clone(&self) -> Self {
        let mut copy = Self { alloc: self.alloc, keys: BTreeMap::new_in(self.alloc) };
        for (&namespace, keys) in &self.keys {
            copy.set(namespace, keys.as_slice());
        }
        copy
    }
}

impl Drop for Anchors<'_> {
    fn drop(&mut self) {
        while let Some((_, keys)) = self.keys.pop_first() {
            keys.drop_with(self.alloc);
        }
    }
}

/// What this machine trusts: per namespace, the anchors from settings, the highest key list
/// serial seen, and the key list verified for this session; and the one toolchain it reads.
/// Its tables are in the allocator it was made with.
#[derive(Clone, Debug)]
pub struct Trusted<'a> {
    pub toolchain: Toolchain,
    anchors: Anchors<'a>,
    seen: BTreeMap<u64, u64, Alloc<'a>>,
    lists: BTreeMap<u64, KeyList<'a>, Alloc<'a>>,
}

impl<'a> Trusted<'a> {
    pub fn new(toolchain: Toolchain, alloc: Alloc<'a>) -> Trusted<'a> {
        Trusted { toolchain, anchors: Anchors { alloc, keys: BTreeMap::new_in(alloc) }, seen: BTreeMap::new_in(alloc), lists: BTreeMap::new_in(alloc) }
    }

    /// Trusts `keys` as `namespace`'s anchors, in place of any before.
    pub fn anchor(&mut self, namespace: Namespace, keys: &[PublicKey]) {
        if self.anchors(namespace) != keys {
            self.lists.remove(&namespace.0);
        }
        self.anchors.set(namespace.0, keys);
    }

    pub fn anchors(&self, namespace: Namespace) -> &[PublicKey] {
        self.anchors.keys.get(&namespace.0).map_or(&[], |it| it.as_slice())
    }

    /// Records a serial already seen (persisted by the caller between processes).
    pub fn saw(&mut self, namespace: Namespace, serial: u64) -> Result<(), blaze_own::AllocFailure> {
        let seen = match self.seen.entry(namespace.0) {
            Entry::Vacant(slot) => slot.try_insert(serial).map_err(|failure| failure.why)?,
            Entry::Occupied(slot) => slot.into_mut(),
        };
        *seen = (*seen).max(serial);
        if self.lists.get(&namespace.0).is_some_and(|list| list.serial < *seen) {
            self.lists.remove(&namespace.0);
        }
        Ok(())
    }

    pub fn seen(&self, namespace: Namespace) -> u64 {
        self.seen.get(&namespace.0).copied().unwrap_or(0)
    }

    pub fn list(&self, namespace: Namespace) -> Option<&KeyList<'a>> {
        self.lists.get(&namespace.0)
    }

    /// Decodes and takes the key list in `bytes` for `namespace`, refusing one older than any
    /// seen; its signature counted in `ledger`.
    pub fn take_list(&mut self, object: &str, namespace: Namespace, bytes: &[u8], ledger: &Ledger<'_>) -> Result<&KeyList<'a>, Refusal> {
        let list = KeyList::decode(object, bytes, namespace, self.anchors(namespace), self.anchors.alloc, ledger)?;
        self.install_list(object, list)
    }

    /// A bucket key list is immutable and is addressed by its signed serial.
    pub(crate) fn take_named_list(&mut self, object: &str, namespace: Namespace, serial: u64, bytes: &[u8], ledger: &Ledger<'_>) -> Result<&KeyList<'a>, Refusal> {
        let list = KeyList::decode(object, bytes, namespace, self.anchors(namespace), self.anchors.alloc, ledger)?;
        if list.serial != serial {
            return Err(Refusal::new(object, None, Why::Malformed("a key list under another serial")));
        }
        self.install_list(object, list)
    }

    fn install_list(&mut self, object: &str, list: KeyList<'a>) -> Result<&KeyList<'a>, Refusal> {
        let namespace = list.namespace;
        let seen = self.seen(namespace);
        if list.serial < seen {
            return Err(Refusal::new(object, None, Why::StaleKeyList { serial: list.serial, seen }));
        }
        if self.list(namespace).is_some_and(|old| old.serial == list.serial && old != &list) {
            return Err(Refusal::new(object, None, Why::Malformed("conflicting key lists under one serial")));
        }
        let allocation = |error| Refusal::new(object, None, Why::Allocation(error));
        self.saw(namespace, list.serial).map_err(allocation)?;
        match self.lists.entry(namespace.0) {
            Entry::Vacant(slot) => Ok(slot.try_insert(list).map_err(|failure| allocation(failure.why))?),
            Entry::Occupied(slot) => {
                let current = slot.into_mut();
                *current = list;
                Ok(current)
            }
        }
    }

    /// The verifier of `namespace`'s statements under what this holds now (its key list for
    /// `namespace`, taken before), counting in `ledger`.
    pub fn verifier<'t, 'l>(&'t self, namespace: Namespace, ledger: &'t Ledger<'l>) -> Bound<'t, 'l> {
        Bound { trusted: self, ledger, namespace }
    }

    /// The statement in `bytes` (the object `object`) for `segment` in `namespace`: decoded by
    /// the one layout ([`Statement::decode`]) and checked by `namespace`'s verifier, counted in
    /// `ledger`.
    pub fn statement(&self, object: &str, namespace: Namespace, segment: &SegmentRef, bytes: &[u8], ledger: &Ledger<'_>) -> Result<Statement, Refusal> {
        let statement = Statement::decode(bytes).map_err(|why| Refusal::new(object, None, Why::Wire(why)))?;
        self.verifier(namespace, ledger).verify(&statement, segment).map_err(|why| Refusal::new(object, Some(About::Signer(PublicKey(statement.signer))), Why::Statement(why)))?;
        Ok(statement)
    }
}
