//! What bytes are pinned by: a [`Digest`], one of [`Algo`]'s, written `<algo>:<hex>`
//! (`sha256:9f86…`), and the one streaming pass ([`Hashing`]) that computes the pinned digest
//! and the BLAKE3 the store files the bytes by.
//!
//! The names are the lower-case ones `sha256sum`, `sha512sum` and `b3sum` are named after, and
//! nothing else: SRI's base64 (`sha256-…`), Nix's base32 and upper-case names are refused, so a
//! digest has one spelling and a pin compares as text. md5 and sha1 are refused as weak by name,
//! and every other algorithm as unknown, naming the three that are taken. A git commit id is not
//! a digest: it selects a commit, whose objects git's own ids then bind ([`crate::plan::Unit::Git`]).
//! blaze-audit pins sources by these; the fetch of a lock's crates checks its SHA-256 directly
//! ([`crate::fetch`]).

use core::fmt;

use blaze_own::FixedString;
use blaze_text::Writes;

/// An algorithm a pin may be in.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum Algo {
    Sha256,
    Sha512,
    /// Plain BLAKE3, as `b3sum` prints it: no key, no derive-key context.
    Blake3,
}

impl Algo {
    pub const ALL: [Algo; 3] = [Algo::Sha256, Algo::Sha512, Algo::Blake3];

    /// The name before the `:`.
    pub const fn name(self) -> &'static str {
        match self {
            Algo::Sha256 => "sha256",
            Algo::Sha512 => "sha512",
            Algo::Blake3 => "blake3",
        }
    }

    /// How many bytes a digest of it is.
    pub const fn len(self) -> usize {
        match self {
            Algo::Sha256 | Algo::Blake3 => 32,
            Algo::Sha512 => 64,
        }
    }


    fn named(name: &str) -> Option<Algo> {
        Algo::ALL.into_iter().find(|it| it.name() == name)
    }
}

/// The digest of some bytes in one [`Algo`]: what a fetch is pinned by and checked against.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Digest {
    algo: Algo,
    /// The first `algo.len()` bytes are the digest; the rest are zero.
    bytes: [u8; 64],
}

/// A weak algorithm a digest was written in, refused by name.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum WeakAlgo {
    Md5,
    /// `sha1` or `sha-1`, of any case.
    Sha1,
}

impl WeakAlgo {
    pub const fn name(self) -> &'static str {
        match self {
            WeakAlgo::Md5 => "md5",
            WeakAlgo::Sha1 => "sha1",
        }
    }

    /// `name` (any case) as a weak algorithm, if it is one.
    fn named(name: &str) -> Option<WeakAlgo> {
        if name.eq_ignore_ascii_case("md5") {
            Some(WeakAlgo::Md5)
        } else if name.eq_ignore_ascii_case("sha1") || name.eq_ignore_ascii_case("sha-1") {
            Some(WeakAlgo::Sha1)
        } else {
            None
        }
    }
}

/// Why a text is not a [`Digest`]: what it lacks. The text is the caller's, which names it
/// (the error holds no copy of it, so a refusal allocates nothing).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DigestRefused {
    /// No `<algo>:` before the hex.
    NoAlgo,
    /// md5 or sha1: collisions can be made for both, so neither pins anything.
    Weak { algo: WeakAlgo },
    /// An algorithm blaze does not take, named before the `:`.
    Unknown,
    /// The part after `:` is not hex.
    NotHex { algo: Algo },
    /// The hex is not as long as a digest of `algo`.
    Length { algo: Algo, digits: usize },
}

impl fmt::Display for DigestRefused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let taken = "sha256, sha512 or blake3";
        match self {
            DigestRefused::NoAlgo => write!(f, "a digest is `<algo>:<hex>`, the algo {taken}"),
            DigestRefused::Weak { algo } => write!(
                f,
                "its algorithm, {}, is refused as weak (collisions can be made for it, so it pins \
                 nothing): pin the bytes by {taken}",
                algo.name()
            ),
            DigestRefused::Unknown => {
                write!(f, "its algorithm is not one blaze takes: the algo is {taken}, in lower case")
            }
            DigestRefused::NotHex { algo } => write!(f, "the part after `{}:` is not hex", algo.name()),
            DigestRefused::Length { algo, digits } => write!(
                f,
                "it has {digits} hex digits, and a {} digest has {}",
                algo.name(),
                algo.len() * 2
            ),
        }
    }
}

impl core::error::Error for DigestRefused {}

impl Digest {
    /// The digest `bytes` in `algo`; `None` when `bytes` is not as long as one.
    pub fn new(algo: Algo, bytes: &[u8]) -> Option<Digest> {
        if bytes.len() != algo.len() {
            return None;
        }
        let mut all = [0; 64];
        all.get_mut(..bytes.len())?.copy_from_slice(bytes);
        Some(Digest { algo, bytes: all })
    }

    /// `<algo>:<hex>`, as [`Digest`]'s `Display` writes it; hex digits of either case.
    pub fn parse(text: &str) -> Result<Digest, DigestRefused> {
        let Some((name, hex)) = text.split_once(':') else {
            return Err(DigestRefused::NoAlgo);
        };
        let Some(algo) = Algo::named(name) else {
            return Err(match WeakAlgo::named(name) {
                Some(algo) => DigestRefused::Weak { algo },
                None => DigestRefused::Unknown,
            });
        };
        let digits = hex.len();
        if digits != algo.len() * 2 {
            // Preserve the diagnostic for non-hex text even when its length is wrong.
            if !hex.bytes().all(|it| it.is_ascii_hexdigit()) {
                return Err(DigestRefused::NotHex { algo });
            }
            return Err(DigestRefused::Length { algo, digits });
        }
        // The fixed array and exact digit count rule out buffer and length errors.
        // NotHex identifies the algorithm without retaining any input bytes.
        let refused = |error| match error {
            blaze_hex::DecodeError::NotADigit { .. } => DigestRefused::NotHex { algo },
            blaze_hex::DecodeError::Length { actual, .. } => DigestRefused::Length { algo, digits: actual },
            blaze_hex::DecodeError::OddLength { len } => DigestRefused::Length { algo, digits: len },
            blaze_hex::DecodeError::OutputTooSmall(_) => DigestRefused::Length { algo, digits },
        };
        match algo {
            Algo::Sha256 | Algo::Blake3 => {
                let decoded = blaze_hex::decode_array::<32>(hex.as_bytes()).map_err(refused)?;
                Self::new(algo, &decoded).ok_or(DigestRefused::Length { algo, digits })
            }
            Algo::Sha512 => {
                let bytes = blaze_hex::decode_array::<64>(hex.as_bytes()).map_err(refused)?;
                Ok(Digest { algo, bytes })
            }
        }
    }

    /// The digest of `bytes` in `algo`, in one pass.
    pub fn of(algo: Algo, bytes: &[u8]) -> Digest {
        Hashed::of(algo, bytes).digest
    }

    pub fn algo(&self) -> Algo {
        self.algo
    }

    pub fn bytes(&self) -> &[u8] {
        self.bytes.get(..self.algo.len()).unwrap_or(&self.bytes)
    }

    /// The hex digits, lower case, without the algo: inline, at most 128 (SHA-512's).
    pub fn hex(&self) -> FixedString<128> {
        hex_inline(self.bytes())
    }
}

impl fmt::Display for Digest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}", self.algo.name(), blaze_hex::Hex(self.bytes()))
    }
}

impl fmt::Debug for Digest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl core::str::FromStr for Digest {
    type Err = DigestRefused;

    fn from_str(text: &str) -> Result<Digest, DigestRefused> {
        Digest::parse(text)
    }
}

/// Compare all 32 digest bytes without an early exit.
#[inline]
pub(crate) fn ct_eq_32(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut diff = 0u8;
    for (&left, &right) in a.iter().zip(b) {
        diff |= left ^ right;
    }
    diff == 0
}

/// `bytes` as lower-case hex in an inline string of `N` digits; every caller passes at most
/// `N / 2` bytes (a digest's length), so it always fits.
pub(crate) fn hex_inline<const N: usize>(bytes: &[u8]) -> FixedString<N> {
    let mut out = FixedString::new();
    for &byte in bytes {
        out.hex_fixed(byte, 2);
    }
    out
}

pub use blaze_pack::Blake3;

/// The pinned algorithm's hasher and BLAKE3's, fed together: bytes are read once, whatever
/// the pin is in. A blake3 pin is one hasher, the store's.
pub struct Hashing {
    other: Other,
    blake3: blaze_ids::b3::Hasher,
    len: u64,
}

enum Other {
    None,
    Sha256(blaze_sha256::Sha256),
    Sha512(blaze_ed25519::sha512::Sha512),
}

/// What a [`Hashing`] came to.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Hashed {
    /// In the pin's algorithm.
    pub digest: Digest,
    pub blake3: Blake3,
    pub len: u64,
}

impl Hashed {
    /// `bytes` hashed in `algo` and BLAKE3, in one pass.
    pub fn of(algo: Algo, bytes: &[u8]) -> Hashed {
        let mut hashing = Hashing::new(algo);
        hashing.update(bytes);
        hashing.finish()
    }
}

impl Hashing {
    pub fn new(algo: Algo) -> Hashing {
        let other = match algo {
            Algo::Sha256 => Other::Sha256(blaze_sha256::Sha256::new()),
            Algo::Sha512 => Other::Sha512(blaze_ed25519::sha512::Sha512::new()),
            Algo::Blake3 => Other::None,
        };
        Hashing { other, blake3: blaze_ids::b3::Hasher::new(), len: 0 }
    }

    pub fn update(&mut self, bytes: &[u8]) {
        self.blake3.update(bytes);
        match &mut self.other {
            Other::None => {}
            Other::Sha256(it) => {
                it.update(bytes);
            }
            Other::Sha512(it) => it.update(bytes),
        }
        self.len = self.len.saturating_add(u64::try_from(bytes.len()).unwrap_or(u64::MAX));
    }

    pub fn finish(self) -> Hashed {
        let blake3 = Blake3(self.blake3.finalize());
        let short = |algo, hash: [u8; 32]| {
            let mut bytes = [0; 64];
            for (slot, byte) in bytes.iter_mut().zip(hash) {
                *slot = byte;
            }
            Digest { algo, bytes }
        };
        let digest = match self.other {
            Other::None => short(Algo::Blake3, blake3.0),
            Other::Sha256(it) => short(Algo::Sha256, it.finish()),
            Other::Sha512(it) => Digest { algo: Algo::Sha512, bytes: it.finalize() },
        };
        Hashed { digest, blake3, len: self.len }
    }
}
