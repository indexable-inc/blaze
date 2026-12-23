//! Persistent memoization beneath a directory. Automatic identity accepts function
//! items and zero-sized closures. Put every input affecting the result in the key.
//! Hashes detect stale or damaged records. They do not authenticate an untrusted writer.
//! Host tools can use explicit identities without compiler reflection.
//! `Durable::Yes` waits for the data and name. Use `Durable::Barrier` for
//! old-or-new replacement without a full flush. With `No` or `Started`, a crash
//! can leave a torn replacement, which reads as a corrupt miss.

#![forbid(unsafe_code)]

use core::{convert::Infallible, fmt};

use blaze_ids::b3;
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, cap::{String, Vec}};

use crate::{Key, KeyError, Kv, KvError};
use blaze_runtime::{
    cx::Cx,
    fs::{Dir, Durable, ReadWrite, Rights},
};
pub use blaze_reflect::fn_code_hash;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CacheTtl {
    Forever,
    Seconds(u64),
}

/// TTL is recorded at write time. Changing it takes effect on the next write.
/// A forced refresh skips the read and replaces the record only on success.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CachePolicy {
    pub ttl: CacheTtl,
    pub durability: Durable,
    pub refresh: bool,
}

impl CachePolicy {
    /// By default wait for a durable replacement before reporting a successful write.
    pub const fn forever() -> Self {
        Self { ttl: CacheTtl::Forever, durability: Durable::Yes, refresh: false }
    }

    pub const fn ttl(seconds: u64) -> Self {
        Self { ttl: CacheTtl::Seconds(seconds), ..Self::forever() }
    }

    pub const fn with_durability(self, durability: Durable) -> Self {
        Self { durability, ..self }
    }

    pub const fn with_refresh(self, refresh: bool) -> Self {
        Self { refresh, ..self }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CacheIdentity {
    pub code_hash: [u8; 32],
    pub key_schema_hash: [u8; 32],
    pub val_schema_hash: [u8; 32],
}

#[cfg(blaze)]
impl CacheIdentity {
    fn of<K: 'static, V: 'static, F>() -> Self {
        const {
            Self {
                code_hash: fn_code_hash::<F>(),
                key_schema_hash: blaze_reflect::type_schema_hash::<K>(),
                val_schema_hash: blaze_reflect::type_schema_hash::<V>(),
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CacheKey([u8; 64]);

impl CacheKey {
    pub fn derive(hashes: CacheIdentity, key_bytes: &[u8]) -> Self {
        let mut h = b3::Hasher::new_derive_key("blaze.cache.key.v1");
        h.update(&hashes.code_hash);
        h.update(&hashes.key_schema_hash);
        h.update(&hashes.val_schema_hash);
        h.update(key_bytes);
        Self(blaze_hex::encode_array(&h.finalize()))
    }

    pub fn as_str(&self) -> &str {
        core::str::from_utf8(&self.0).expect("CacheKey contains only lowercase hexadecimal ASCII")
    }

    pub fn as_bytes(&self) -> &[u8] {
        &self.0
    }

    fn key<E>(hashes: CacheIdentity, key_bytes: &[u8]) -> Result<Key, CacheError<E>> {
        Key::new(Self::derive(hashes, key_bytes).as_str()).map_err(CacheError::Key)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EnvelopeError {
    Truncated { actual: usize },
    BadMagic,
    PayloadLength { declared: u32, actual: usize },
    PayloadHash,
    TooLong(usize),
    Allocation(AllocFailure),
    UnrepresentableExpiry { stored_at_s: u64, seconds: u64 },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MissReason {
    Absent,
    Expired { stored_at_s: u64, expires_at_s: u64, now_unix_s: u64 },
    Corrupt(EnvelopeError),
    SchemaOrCodeChanged,
    ForcedRefresh,
}

#[derive(Debug, PartialEq, Eq)]
pub enum CacheLookup<T> {
    Hit(T),
    Miss(MissReason),
}

#[derive(Debug, PartialEq, Eq)]
pub enum CacheError<E = Infallible> {
    Key(KeyError),
    Kv(KvError),
    Envelope(EnvelopeError),
    EncodeKey(CodecError),
    EncodeValue(CodecError),
    DecodeValue(CodecError),
    Compute(E),
}

impl<E: fmt::Display> fmt::Display for CacheError<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Key(error) => write!(f, "invalid cache key: {error}"),
            Self::Kv(error) => write!(f, "cache storage: {error}"),
            Self::Envelope(error) => write!(f, "cannot encode cache envelope: {error:?}"),
            Self::EncodeKey(error) => write!(f, "cannot encode cache key: {error:?}"),
            Self::EncodeValue(error) => write!(f, "cannot encode cache value: {error:?}"),
            Self::DecodeValue(error) => write!(f, "cannot decode cache value: {error:?}"),
            Self::Compute(error) => write!(f, "cache computation failed: {error}"),
        }
    }
}

impl<E: core::error::Error> core::error::Error for CacheError<E> {}

#[derive(Default, Clone, Copy, Debug, PartialEq, Eq)]
pub struct CacheStats {
    pub hits: u64,
    pub misses_absent: u64,
    pub misses_expired: u64,
    pub misses_corrupt: u64,
    pub misses_schema_or_code_changed: u64,
    pub misses_forced_refresh: u64,
    pub writes: u64,
}

impl CacheStats {
    pub fn total_misses(&self) -> u64 {
        self.misses_absent
            .saturating_add(self.misses_expired)
            .saturating_add(self.misses_corrupt)
            .saturating_add(self.misses_schema_or_code_changed)
            .saturating_add(self.misses_forced_refresh)
    }

    fn miss<T>(&mut self, reason: MissReason) -> CacheLookup<T> {
        let counter = match reason {
            MissReason::Absent => &mut self.misses_absent,
            MissReason::Expired { .. } => &mut self.misses_expired,
            MissReason::Corrupt(_) => &mut self.misses_corrupt,
            MissReason::SchemaOrCodeChanged => &mut self.misses_schema_or_code_changed,
            MissReason::ForcedRefresh => &mut self.misses_forced_refresh,
        };
        *counter = counter.saturating_add(1);
        CacheLookup::Miss(reason)
    }
}

const MAGIC: [u8; 8] = *b"BZCA01\0\0";
pub const HEADER_LEN: usize = 156;

/// The logical record. Length and digest are always computed from this payload.
pub struct CacheEnvelope<'a> {
    pub hashes: CacheIdentity,
    pub stored_at_s: u64,
    pub expires_at_s: u64,
    pub payload: &'a [u8],
}

pub fn encode_envelope(entry: CacheEnvelope<'_>) -> Result<Vec<u8>, EnvelopeError> using alloc: Alloc<'_> {
    let len = entry.payload.len();
    let length = u32::try_from(len).map_err(|_| EnvelopeError::TooLong(len))?;
    let capacity = HEADER_LEN.checked_add(len).ok_or(EnvelopeError::TooLong(len))?;
    let mut out = Vec::try_with_capacity(capacity).map_err(EnvelopeError::Allocation)?;
    out.extend_from_slice(&MAGIC);
    out.extend_from_slice(&entry.hashes.code_hash);
    out.extend_from_slice(&entry.hashes.key_schema_hash);
    out.extend_from_slice(&entry.hashes.val_schema_hash);
    out.extend_from_slice(&entry.stored_at_s.to_le_bytes());
    out.extend_from_slice(&entry.expires_at_s.to_le_bytes());
    out.extend_from_slice(&length.to_le_bytes());
    out.extend_from_slice(&b3::hash(entry.payload));
    out.extend_from_slice(entry.payload);
    Ok(out)
}

/// Verify the complete record once and lend its payload without copying it.
pub fn decode_and_verify_envelope(
    raw: &[u8],
    expected_code_hash: [u8; 32],
    expected_key_schema_hash: [u8; 32],
    expected_val_schema_hash: [u8; 32],
    now_unix_s: u64,
) -> Result<&[u8], MissReason> {
    let truncated = MissReason::Corrupt(EnvelopeError::Truncated { actual: raw.len() });
    let (header, payload) = raw.split_first_chunk::<HEADER_LEN>().ok_or(truncated)?;
    if header[..8] != MAGIC {
        return Err(MissReason::Corrupt(EnvelopeError::BadMagic));
    }
    // Fixed ranges within the checked 156-byte header. Compare the remaining length
    // directly to avoid overflowing the host word size on malformed input.
    let declared = u32::from_le_bytes(header[120..124].try_into().map_err(|_| truncated)?);
    if u32::try_from(payload.len()) != Ok(declared) {
        return Err(MissReason::Corrupt(EnvelopeError::PayloadLength { declared, actual: payload.len() }));
    }
    if header[124..] != b3::hash(payload) {
        return Err(MissReason::Corrupt(EnvelopeError::PayloadHash));
    }
    if header[8..40] != expected_code_hash || header[40..72] != expected_key_schema_hash
        || header[72..104] != expected_val_schema_hash
    {
        return Err(MissReason::SchemaOrCodeChanged);
    }
    let expires_at_s = u64::from_le_bytes(header[112..120].try_into().map_err(|_| truncated)?);
    if expires_at_s != 0 && now_unix_s >= expires_at_s {
        let stored_at_s = u64::from_le_bytes(header[104..112].try_into().map_err(|_| truncated)?);
        return Err(MissReason::Expired { stored_at_s, expires_at_s, now_unix_s });
    }
    Ok(payload)
}

pub struct Cache<#[blaze::linear] R: Rights> {
    kv: Kv<R>,
    stats: CacheStats,
}

impl<#[blaze::linear] R: Rights> Cache<R> {
    pub fn beneath(dir: &Dir<R>) -> Self {
        Self::from_kv(Kv::beneath(dir))
    }

    pub fn from_kv(kv: Kv<R>) -> Self {
        Self { kv, stats: CacheStats::default() }
    }

    pub fn kv(&self) -> &Kv<R> {
        &self.kv
    }

    pub fn into_kv(self) -> Kv<R> {
        self.kv
    }

    pub fn stats(&self) -> CacheStats {
        self.stats
    }

    pub fn reset_stats(&mut self) {
        self.stats = CacheStats::default();
    }

    pub fn get_bytes(
        &mut self, cx: &Cx, hashes: CacheIdentity, key_bytes: &[u8], now_unix_s: u64, policy: CachePolicy,
    ) -> Result<CacheLookup<Vec<u8>>, CacheError> using alloc: Alloc<'_> {
        let key = CacheKey::key(hashes, key_bytes)?;
        self.read(cx, hashes, &key, now_unix_s, policy, |bytes| with alloc = alloc { copy_bytes(bytes) })
    }

    // Decode directly from Kv's read buffer. Only get_bytes needs a second owned copy.
    fn read<V, E>(
        &mut self, cx: &Cx, hashes: CacheIdentity, key: &Key, now_unix_s: u64, policy: CachePolicy,
        decode: impl FnOnce(&[u8]) -> Result<V, CodecError>,
    ) -> Result<CacheLookup<V>, CacheError<E>> {
        if policy.refresh {
            return Ok(self.stats.miss(MissReason::ForcedRefresh));
        }
        let mut raw = cx.bytes();
        if self.kv.get(cx, key, &mut raw).map_err(CacheError::Kv)?.is_none() {
            return Ok(self.stats.miss(MissReason::Absent));
        }
        match decode_and_verify_envelope(
            raw.as_slice(), hashes.code_hash, hashes.key_schema_hash, hashes.val_schema_hash, now_unix_s,
        ) {
            Ok(payload) => {
                let value = decode(payload).map_err(CacheError::DecodeValue)?;
                self.stats.hits = self.stats.hits.saturating_add(1);
                Ok(CacheLookup::Hit(value))
            }
            Err(reason) => Ok(self.stats.miss(reason)),
        }
    }
}

impl Cache<ReadWrite> {
    pub fn put_bytes(
        &mut self, cx: &Cx, hashes: CacheIdentity, key_bytes: &[u8], val_bytes: &[u8],
        now_unix_s: u64, policy: CachePolicy,
    ) -> Result<(), CacheError> using alloc: Alloc<'_> {
        let key = CacheKey::key(hashes, key_bytes)?;
        self.write(cx, hashes, &key, val_bytes, now_unix_s, policy)
    }

    fn write<E>(
        &mut self, cx: &Cx, hashes: CacheIdentity, key: &Key, payload: &[u8], stored_at_s: u64, policy: CachePolicy,
    ) -> Result<(), CacheError<E>> using alloc: Alloc<'_> {
        let expires_at_s = match policy.ttl {
            CacheTtl::Forever => 0,
            CacheTtl::Seconds(seconds) => stored_at_s.checked_add(seconds)
                .filter(|expiry| *expiry != 0)
                .ok_or(CacheError::Envelope(EnvelopeError::UnrepresentableExpiry { stored_at_s, seconds }))?,
        };
        let raw = encode_envelope(CacheEnvelope { hashes, stored_at_s, expires_at_s, payload })
            .map_err(CacheError::Envelope)?;
        let result = self.kv.put(cx, key, raw.as_slice(), policy.durability);
        raw.free();
        result.map_err(CacheError::Kv)?;
        self.stats.writes = self.stats.writes.saturating_add(1);
        Ok(())
    }

    /// Explicit identity and codecs, also usable without compiler reflection.
    /// Both encoders must return vectors owned by the active allocator.
    /// Computation errors and codec errors leave the previous record untouched.
    pub fn get_or_try_with_hashes<K, V, E, EncK, EncV, DecV, Compute>(
        &mut self, cx: &Cx, hashes: CacheIdentity, key: &K, now_unix_s: u64, policy: CachePolicy,
        encode_key: EncK, encode_value: EncV, decode_value: DecV, compute: Compute,
    ) -> Result<V, CacheError<E>>
    using alloc: Alloc<'_>
    where
        EncK: FnOnce(&K) -> Result<Vec<u8>, CodecError>,
        EncV: FnOnce(&V) -> Result<Vec<u8>, CodecError>,
        DecV: FnOnce(&[u8]) -> Result<V, CodecError>,
        Compute: FnOnce(&K) -> Result<V, E>,
    {
        let encoded_key = encode_key(key).map_err(CacheError::EncodeKey)?;
        let derived = CacheKey::key(hashes, encoded_key.as_slice());
        encoded_key.free();
        let derived = derived?;
        match self.read(cx, hashes, &derived, now_unix_s, policy, decode_value)? {
            CacheLookup::Hit(value) => Ok(value),
            CacheLookup::Miss(_) => {
                let value = compute(key).map_err(CacheError::Compute)?;
                let bytes = encode_value(&value).map_err(CacheError::EncodeValue)?;
                let result = self.write(cx, hashes, &derived, bytes.as_slice(), now_unix_s, policy);
                bytes.free();
                result?;
                Ok(value)
            }
        }
    }

    /// Use a function item or zero-sized closure and encode all inputs in the key.
    #[cfg(blaze)]
    pub fn get_or_try<K: CacheCodec + 'static, V: CacheCodec + 'static, E, F: FnOnce(&K) -> Result<V, E>>(
        &mut self, cx: &Cx, key: &K, now_unix_s: u64, policy: CachePolicy, compute: F,
    ) -> Result<V, CacheError<E>> using alloc: Alloc<'_> {
        self.get_or_try_with_hashes(
            cx, CacheIdentity::of::<K, V, F>(), key, now_unix_s, policy,
            |k| with alloc = alloc { k.encode_cache_bytes() },
            |v: &V| with alloc = alloc { v.encode_cache_bytes() },
            |raw| with alloc = alloc { V::decode_cache_bytes(raw) },
            compute,
        )
    }

    /// Infallible computation, cached indefinitely. Hash the original function,
    /// never the adapter that wraps its result in Ok.
    #[cfg(blaze)]
    pub fn memo<K: CacheCodec + 'static, V: CacheCodec + 'static, F: FnOnce(&K) -> V>(
        &mut self, cx: &Cx, key: &K, compute: F,
    ) -> Result<V, CacheError> using alloc: Alloc<'_> {
        self.get_or_try_with_hashes(
            cx, CacheIdentity::of::<K, V, F>(), key, 0, CachePolicy::forever(),
            |k| with alloc = alloc { k.encode_cache_bytes() },
            |v: &V| with alloc = alloc { v.encode_cache_bytes() },
            |raw| with alloc = alloc { V::decode_cache_bytes(raw) },
            |k| Ok(compute(k)),
        )
    }
}

/// Failure to serialize a key or value, or to interpret a verified payload.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CodecError {
    Allocation(blaze_own::AllocFailure),
    Length { expected: usize, actual: usize },
    TooLong(usize),
    InvalidTag(u8),
    Utf8(core::str::Utf8Error),
    Invalid(&'static str),
}

/// Stable and injective within a schema. A decoder must consume the entire input.
/// Custom codecs must version changes to their encoding in their schema or identity.
pub trait CacheCodec: Sized {
    fn encode_cache_bytes(&self) -> Result<Vec<u8>, CodecError> using alloc: Alloc<'_>;
    fn decode_cache_bytes(raw: &[u8]) -> Result<Self, CodecError> using alloc: Alloc<'_>;
}

fn copy_bytes(raw: &[u8]) -> Result<Vec<u8>, CodecError> using alloc: Alloc<'_> {
    Vec::try_from_slice(raw).map_err(CodecError::Allocation)
}

impl CacheCodec for Vec<u8> {
    fn encode_cache_bytes(&self) -> Result<Vec<u8>, CodecError> using alloc: Alloc<'_> {
        copy_bytes(self.as_slice())
    }

    fn decode_cache_bytes(raw: &[u8]) -> Result<Self, CodecError> using alloc: Alloc<'_> {
        copy_bytes(raw)
    }
}

impl CacheCodec for String {
    fn encode_cache_bytes(&self) -> Result<Vec<u8>, CodecError> using alloc: Alloc<'_> {
        copy_bytes(self.as_str().as_bytes())
    }

    fn decode_cache_bytes(raw: &[u8]) -> Result<Self, CodecError> using alloc: Alloc<'_> {
        let text = core::str::from_utf8(raw).map_err(CodecError::Utf8)?;
        String::try_from_str(text).map_err(CodecError::Allocation)
    }
}

impl<const N: usize> CacheCodec for [u8; N] {
    fn encode_cache_bytes(&self) -> Result<Vec<u8>, CodecError> using alloc: Alloc<'_> {
        copy_bytes(self)
    }

    fn decode_cache_bytes(raw: &[u8]) -> Result<Self, CodecError> using alloc: Alloc<'_> {
        raw.try_into().map_err(|_| CodecError::Length { expected: N, actual: raw.len() })
    }
}

// Associate each scalar with its exact byte array so array decoding
// enforces the length check for integers and floating-point bits alike.
trait CacheNumber: Copy {
    type Bytes: CacheCodec;
    const ENCODE: fn(Self) -> Self::Bytes;
    const DECODE: fn(Self::Bytes) -> Self;
}

impl<T: CacheNumber> CacheCodec for T {
    fn encode_cache_bytes(&self) -> Result<Vec<u8>, CodecError> using alloc: Alloc<'_> {
        T::ENCODE(*self).encode_cache_bytes()
    }

    fn decode_cache_bytes(raw: &[u8]) -> Result<Self, CodecError> using alloc: Alloc<'_> {
        T::Bytes::decode_cache_bytes(raw).map(T::DECODE)
    }
}

impl CacheNumber for u8 {
    type Bytes = [u8; 1];
    const ENCODE: fn(Self) -> Self::Bytes = Self::to_le_bytes;
    const DECODE: fn(Self::Bytes) -> Self = Self::from_le_bytes;
}

impl CacheNumber for u16 {
    type Bytes = [u8; 2];
    const ENCODE: fn(Self) -> Self::Bytes = Self::to_le_bytes;
    const DECODE: fn(Self::Bytes) -> Self = Self::from_le_bytes;
}

impl CacheNumber for u32 {
    type Bytes = [u8; 4];
    const ENCODE: fn(Self) -> Self::Bytes = Self::to_le_bytes;
    const DECODE: fn(Self::Bytes) -> Self = Self::from_le_bytes;
}

impl CacheNumber for u64 {
    type Bytes = [u8; 8];
    const ENCODE: fn(Self) -> Self::Bytes = Self::to_le_bytes;
    const DECODE: fn(Self::Bytes) -> Self = Self::from_le_bytes;
}

impl CacheNumber for u128 {
    type Bytes = [u8; 16];
    const ENCODE: fn(Self) -> Self::Bytes = Self::to_le_bytes;
    const DECODE: fn(Self::Bytes) -> Self = Self::from_le_bytes;
}

impl CacheNumber for i8 {
    type Bytes = [u8; 1];
    const ENCODE: fn(Self) -> Self::Bytes = Self::to_le_bytes;
    const DECODE: fn(Self::Bytes) -> Self = Self::from_le_bytes;
}

impl CacheNumber for i16 {
    type Bytes = [u8; 2];
    const ENCODE: fn(Self) -> Self::Bytes = Self::to_le_bytes;
    const DECODE: fn(Self::Bytes) -> Self = Self::from_le_bytes;
}

impl CacheNumber for i32 {
    type Bytes = [u8; 4];
    const ENCODE: fn(Self) -> Self::Bytes = Self::to_le_bytes;
    const DECODE: fn(Self::Bytes) -> Self = Self::from_le_bytes;
}

impl CacheNumber for i64 {
    type Bytes = [u8; 8];
    const ENCODE: fn(Self) -> Self::Bytes = Self::to_le_bytes;
    const DECODE: fn(Self::Bytes) -> Self = Self::from_le_bytes;
}

impl CacheNumber for i128 {
    type Bytes = [u8; 16];
    const ENCODE: fn(Self) -> Self::Bytes = Self::to_le_bytes;
    const DECODE: fn(Self::Bytes) -> Self = Self::from_le_bytes;
}

impl CacheNumber for f32 {
    type Bytes = [u8; 4];
    const ENCODE: fn(Self) -> Self::Bytes = Self::to_le_bytes;
    const DECODE: fn(Self::Bytes) -> Self = Self::from_le_bytes;
}

impl CacheNumber for f64 {
    type Bytes = [u8; 8];
    const ENCODE: fn(Self) -> Self::Bytes = Self::to_le_bytes;
    const DECODE: fn(Self::Bytes) -> Self = Self::from_le_bytes;
}

impl CacheCodec for bool {
    fn encode_cache_bytes(&self) -> Result<Vec<u8>, CodecError> using alloc: Alloc<'_> {
        copy_bytes(&[u8::from(*self)])
    }

    fn decode_cache_bytes(raw: &[u8]) -> Result<Self, CodecError> using alloc: Alloc<'_> {
        match u8::decode_cache_bytes(raw)? {
            0 => Ok(false),
            1 => Ok(true),
            tag => Err(CodecError::InvalidTag(tag)),
        }
    }
}

impl<T: CacheCodec> CacheCodec for Option<T> {
    fn encode_cache_bytes(&self) -> Result<Vec<u8>, CodecError> using alloc: Alloc<'_> {
        match self {
            None => copy_bytes(&[0]),
            Some(value) => {
                let body = LinearGuard::new(value.encode_cache_bytes()?, move |v| v.drop_with(alloc));
                let capacity = body.len().checked_add(1).ok_or(CodecError::TooLong(body.len()))?;
                let mut out = Vec::try_with_capacity(capacity).map_err(CodecError::Allocation)?;
                out.extend_from_slice(&[1]);
                out.extend_from_slice(body.as_slice());
                Ok(out)
            }
        }
    }

    fn decode_cache_bytes(raw: &[u8]) -> Result<Self, CodecError> using alloc: Alloc<'_> {
        match raw.split_first() {
            None => Err(CodecError::Length { expected: 1, actual: 0 }),
            Some((&0, [])) => Ok(None),
            Some((&0, _)) => Err(CodecError::Length { expected: 1, actual: raw.len() }),
            Some((&1, body)) => T::decode_cache_bytes(body).map(Some),
            Some((&tag, _)) => Err(CodecError::InvalidTag(tag)),
        }
    }
}

impl CacheCodec for () {
    fn encode_cache_bytes(&self) -> Result<Vec<u8>, CodecError> using alloc: Alloc<'_> {
        Ok(Vec::new())
    }

    fn decode_cache_bytes(raw: &[u8]) -> Result<Self, CodecError> using alloc: Alloc<'_> {
        <[u8; 0]>::decode_cache_bytes(raw)?;
        Ok(())
    }
}

// Prefix every field with its byte length so ("a", "bc") and ("ab", "c") never alias.
fn take_field<'a>(raw: &mut &'a [u8]) -> Result<&'a [u8], CodecError> {
    let (&prefix, rest) = raw.split_first_chunk::<4>()
        .ok_or(CodecError::Length { expected: 4, actual: raw.len() })?;
    let len = usize::try_from(u32::from_le_bytes(prefix))
        .map_err(|_| CodecError::Invalid("cache field length exceeds host capacity"))?;
    if len > rest.len() {
        return Err(CodecError::Length { expected: len, actual: rest.len() });
    }
    let (field, tail) = rest.split_at(len);
    *raw = tail;
    Ok(field)
}

fn append_field<T: CacheCodec>(
    out: &mut Vec<u8>, value: &T,
) -> Result<(), CodecError> using alloc: Alloc<'_> {
    let body = LinearGuard::new(value.encode_cache_bytes()?, move |v| v.drop_with(alloc));
    let Ok(len) = u32::try_from(body.len()) else {
        return Err(CodecError::TooLong(body.len()));
    };
    out.try_extend_from_slice(&len.to_le_bytes()).map_err(CodecError::Allocation)?;
    out.try_extend_from_slice(body.as_slice()).map_err(CodecError::Allocation)
}

fn decode_field<T: CacheCodec>(raw: &mut &[u8]) -> Result<T, CodecError> using alloc: Alloc<'_> {
    T::decode_cache_bytes(take_field(raw)?)
}

impl<A: CacheCodec> CacheCodec for (A,) {
    fn encode_cache_bytes(&self) -> Result<Vec<u8>, CodecError> using alloc: Alloc<'_> {
        let mut out = LinearGuard::new(Vec::<u8>::new(), move |v| v.drop_with(alloc));
        append_field(&mut out, &self.0)?;
        Ok(LinearGuard::dismiss(out))
    }

    fn decode_cache_bytes(mut raw: &[u8]) -> Result<Self, CodecError> using alloc: Alloc<'_> {
        let value = (
            decode_field::<A>(&mut raw)?,
        );
        <()>::decode_cache_bytes(raw)?;
        Ok(value)
    }
}

impl<A: CacheCodec, B: CacheCodec> CacheCodec for (A, B) {
    fn encode_cache_bytes(&self) -> Result<Vec<u8>, CodecError> using alloc: Alloc<'_> {
        let mut out = LinearGuard::new(Vec::<u8>::new(), move |v| v.drop_with(alloc));
        append_field(&mut out, &self.0)?;
        append_field(&mut out, &self.1)?;
        Ok(LinearGuard::dismiss(out))
    }

    fn decode_cache_bytes(mut raw: &[u8]) -> Result<Self, CodecError> using alloc: Alloc<'_> {
        let value = (
            decode_field::<A>(&mut raw)?,
            decode_field::<B>(&mut raw)?,
        );
        <()>::decode_cache_bytes(raw)?;
        Ok(value)
    }
}

impl<A: CacheCodec, B: CacheCodec, C: CacheCodec> CacheCodec for (A, B, C) {
    fn encode_cache_bytes(&self) -> Result<Vec<u8>, CodecError> using alloc: Alloc<'_> {
        let mut out = LinearGuard::new(Vec::<u8>::new(), move |v| v.drop_with(alloc));
        append_field(&mut out, &self.0)?;
        append_field(&mut out, &self.1)?;
        append_field(&mut out, &self.2)?;
        Ok(LinearGuard::dismiss(out))
    }

    fn decode_cache_bytes(mut raw: &[u8]) -> Result<Self, CodecError> using alloc: Alloc<'_> {
        let value = (
            decode_field::<A>(&mut raw)?,
            decode_field::<B>(&mut raw)?,
            decode_field::<C>(&mut raw)?,
        );
        <()>::decode_cache_bytes(raw)?;
        Ok(value)
    }
}

impl<A: CacheCodec, B: CacheCodec, C: CacheCodec, D: CacheCodec> CacheCodec for (A, B, C, D) {
    fn encode_cache_bytes(&self) -> Result<Vec<u8>, CodecError> using alloc: Alloc<'_> {
        let mut out = LinearGuard::new(Vec::<u8>::new(), move |v| v.drop_with(alloc));
        append_field(&mut out, &self.0)?;
        append_field(&mut out, &self.1)?;
        append_field(&mut out, &self.2)?;
        append_field(&mut out, &self.3)?;
        Ok(LinearGuard::dismiss(out))
    }

    fn decode_cache_bytes(mut raw: &[u8]) -> Result<Self, CodecError> using alloc: Alloc<'_> {
        let value = (
            decode_field::<A>(&mut raw)?,
            decode_field::<B>(&mut raw)?,
            decode_field::<C>(&mut raw)?,
            decode_field::<D>(&mut raw)?,
        );
        <()>::decode_cache_bytes(raw)?;
        Ok(value)
    }
}

impl<A: CacheCodec, B: CacheCodec, C: CacheCodec, D: CacheCodec, E: CacheCodec> CacheCodec for (A, B, C, D, E) {
    fn encode_cache_bytes(&self) -> Result<Vec<u8>, CodecError> using alloc: Alloc<'_> {
        let mut out = LinearGuard::new(Vec::<u8>::new(), move |v| v.drop_with(alloc));
        append_field(&mut out, &self.0)?;
        append_field(&mut out, &self.1)?;
        append_field(&mut out, &self.2)?;
        append_field(&mut out, &self.3)?;
        append_field(&mut out, &self.4)?;
        Ok(LinearGuard::dismiss(out))
    }

    fn decode_cache_bytes(mut raw: &[u8]) -> Result<Self, CodecError> using alloc: Alloc<'_> {
        let value = (
            decode_field::<A>(&mut raw)?,
            decode_field::<B>(&mut raw)?,
            decode_field::<C>(&mut raw)?,
            decode_field::<D>(&mut raw)?,
            decode_field::<E>(&mut raw)?,
        );
        <()>::decode_cache_bytes(raw)?;
        Ok(value)
    }
}

impl<A: CacheCodec, B: CacheCodec, C: CacheCodec, D: CacheCodec, E: CacheCodec, F: CacheCodec> CacheCodec for (A, B, C, D, E, F) {
    fn encode_cache_bytes(&self) -> Result<Vec<u8>, CodecError> using alloc: Alloc<'_> {
        let mut out = LinearGuard::new(Vec::<u8>::new(), move |v| v.drop_with(alloc));
        append_field(&mut out, &self.0)?;
        append_field(&mut out, &self.1)?;
        append_field(&mut out, &self.2)?;
        append_field(&mut out, &self.3)?;
        append_field(&mut out, &self.4)?;
        append_field(&mut out, &self.5)?;
        Ok(LinearGuard::dismiss(out))
    }

    fn decode_cache_bytes(mut raw: &[u8]) -> Result<Self, CodecError> using alloc: Alloc<'_> {
        let value = (
            decode_field::<A>(&mut raw)?,
            decode_field::<B>(&mut raw)?,
            decode_field::<C>(&mut raw)?,
            decode_field::<D>(&mut raw)?,
            decode_field::<E>(&mut raw)?,
            decode_field::<F>(&mut raw)?,
        );
        <()>::decode_cache_bytes(raw)?;
        Ok(value)
    }
}

#[cfg(test)]
mod tests {
    use core::time::Duration;

    use blaze_own::testing::heap;

    use super::*;
    use blaze_runtime::{io::Io, mem::TASK_FRAME, path::Path};

    const ID: CacheIdentity = CacheIdentity {
        code_hash: [1; 32],
        key_schema_hash: [2; 32],
        val_schema_hash: [3; 32],
    };

    fn open(io: &Io) -> (Cx, Cache<ReadWrite>) {
        let cx = io.cx(Duration::from_secs(3600), TASK_FRAME).expect("root frame");
        let dir = io.need_fs().expect("filesystem").open_dir(&cx, &Path::new("store").expect("path")).expect("store");
        (cx, Cache::beneath(&dir))
    }

    fn key(id: CacheIdentity) -> Key {
        let derived = CacheKey::derive(id, b"k");
        assert_eq!(derived.as_bytes().len(), 64);
        assert!(derived.as_bytes().iter().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(b)));
        Key::new(derived.as_str()).expect("hex key")
    }

    fn read(
        cache: &mut Cache<ReadWrite>, cx: &Cx, id: CacheIdentity, now: u64, policy: CachePolicy,
    ) -> CacheLookup<[u8; 4]> using alloc: Alloc<'_> {
        match cache.get_bytes(cx, id, b"k", now, policy).expect("lookup") {
            CacheLookup::Hit(bytes) => {
                let value = bytes.as_slice().try_into().expect("whole value");
                bytes.free();
                CacheLookup::Hit(value)
            }
            CacheLookup::Miss(reason) => CacheLookup::Miss(reason),
        }
    }

    #[cfg(blaze)]
    fn plus_one(k: &u32) -> u32 { *k + 1 }

    #[cfg(blaze)]
    fn plus_two(k: &u32) -> u32 { *k + 2 }

    #[cfg(blaze)]
    #[test]
    fn memo_uses_the_function_item_for_identity() {
        let (cx, mut cache) = open(&Io::sim(11));
        with alloc = heap().alloc() {
            assert_eq!(cache.memo(&cx, &42, plus_one).expect("first"), 43);
            assert_eq!(cache.memo(&cx, &42, plus_one).expect("hit"), 43);
            assert_eq!(cache.memo(&cx, &42, plus_two).expect("changed code"), 44);
        }
        assert_eq!((cache.stats().hits, cache.stats().writes), (1, 2));
    }

    #[cfg(blaze)]
    #[test]
    fn fallible_zero_sized_closure_uses_its_own_identity() {
        let (cx, mut cache) = open(&Io::sim(12));
        let compute = |key: &u32| key.checked_add(1).ok_or(7u8);
        with alloc = heap().alloc() {
            let policy = CachePolicy::forever();
            assert_eq!(cache.get_or_try(&cx, &42, 1, policy, compute), Ok(43));
            assert_eq!(cache.get_or_try(&cx, &42, 2, policy, compute), Ok(43));
            assert_eq!(cache.get_or_try(&cx, &u32::MAX, 3, policy, compute), Err(CacheError::Compute(7)));
        }
        assert_eq!((cache.stats().hits, cache.stats().writes), (1, 1));
    }

    #[test]
    fn nested_codec_rejects_trailing_bytes_and_bad_tags() {
        with alloc = heap().alloc() {
            type Pair = (Option<bool>, [u8; 2]);
            let pair = (Some(true), [1u8, 2]);
            let mut raw = pair.encode_cache_bytes().expect("tuple");
            assert_eq!(Pair::decode_cache_bytes(raw.as_slice()), Ok(pair));
            raw.push(0);
            assert!(Pair::decode_cache_bytes(raw.as_slice()).is_err());
            raw.free();
            assert_eq!(bool::decode_cache_bytes(&[2]), Err(CodecError::InvalidTag(2)));
            assert_eq!(Option::<u8>::decode_cache_bytes(&[3]), Err(CodecError::InvalidTag(3)));
        }
    }

    #[test]
    fn impossible_expiries_never_turn_into_forever() {
        let (cx, mut cache) = open(&Io::sim(12));
        with alloc = heap().alloc() {
            for (stored_at_s, seconds) in [(0, 0), (u64::MAX, 1)] {
                assert_eq!(
                    cache.put_bytes(&cx, ID, b"k", b"held", stored_at_s, CachePolicy::ttl(seconds)),
                    Err(CacheError::Envelope(EnvelopeError::UnrepresentableExpiry { stored_at_s, seconds })),
                );
            }
        }
        assert_eq!(cache.stats().writes, 0);
    }

    #[test]
    fn expiry_boundary_refresh_and_stats() {
        let (cx, mut cache) = open(&Io::sim(13));
        let ttl = CachePolicy::ttl(60);
        let forever = CachePolicy::forever();
        let refresh = forever.with_refresh(true);
        let alloc = heap().alloc();
        with alloc = alloc {
            assert_eq!(read(&mut cache, &cx, ID, 100, ttl), CacheLookup::Miss(MissReason::Absent));
            cache.put_bytes(&cx, ID, b"k", b"warm", 100, ttl).expect("put");
            assert_eq!(read(&mut cache, &cx, ID, 159, ttl), CacheLookup::Hit(*b"warm"));
            assert_eq!(
                read(&mut cache, &cx, ID, 160, ttl),
                CacheLookup::Miss(MissReason::Expired { stored_at_s: 100, expires_at_s: 160, now_unix_s: 160 }),
            );
            cache.put_bytes(&cx, ID, b"k", b"keep", 160, forever).expect("replace");
            assert_eq!(read(&mut cache, &cx, ID, u64::MAX, forever), CacheLookup::Hit(*b"keep"));
            assert_eq!(read(&mut cache, &cx, ID, 161, refresh), CacheLookup::Miss(MissReason::ForcedRefresh));
            cache.put_bytes(&cx, ID, b"k", b"next", 161, refresh).expect("refresh");
            assert_eq!(read(&mut cache, &cx, ID, 162, forever), CacheLookup::Hit(*b"next"));
        }
        let stats = cache.stats();
        assert_eq!((stats.hits, stats.writes), (3, 3));
        assert_eq!((stats.misses_absent, stats.misses_expired), (1, 1));
        assert_eq!((stats.misses_forced_refresh, stats.total_misses()), (1, 3));
        cache.reset_stats();
        assert_eq!((cache.stats().hits, cache.stats().writes, cache.stats().total_misses()), (0, 0, 0));
    }

    #[test]
    fn each_identity_component_is_checked_in_both_key_and_value() {
        let (cx, mut cache) = open(&Io::sim(17));
        let policy = CachePolicy::forever();
        let alloc = heap().alloc();
        with alloc = alloc {
            cache.put_bytes(&cx, ID, b"k", b"held", 0, policy).expect("put");
            let mut raw = cx.bytes();
            assert_eq!(cache.kv().get(&cx, &key(ID), &mut raw).expect("raw"), Some(HEADER_LEN + 4));
            for other in [
                CacheIdentity { code_hash: [9; 32], ..ID },
                CacheIdentity { key_schema_hash: [9; 32], ..ID },
                CacheIdentity { val_schema_hash: [9; 32], ..ID },
            ] {
                assert_ne!(key(ID), key(other));
                assert_eq!(read(&mut cache, &cx, other, 1, policy), CacheLookup::Miss(MissReason::Absent));
                cache.kv().put_synced(&cx, &key(other), raw.as_slice()).expect("misplaced envelope");
                assert_eq!(read(&mut cache, &cx, other, 1, policy), CacheLookup::Miss(MissReason::SchemaOrCodeChanged));
            }
        }
        assert_eq!(cache.stats().misses_schema_or_code_changed, 3);
        assert_eq!(cache.stats().total_misses(), 6);
    }

    #[test]
    fn every_truncation_trailing_bytes_bad_magic_and_payload_damage_are_misses() {
        let (cx, mut cache) = open(&Io::sim(19));
        let policy = CachePolicy::forever();
        let alloc = heap().alloc();
        with alloc = alloc {
            cache.put_bytes(&cx, ID, b"k", b"held", 0, policy).expect("put");
            let mut raw = cx.bytes();
            let k = key(ID);
            assert_eq!(cache.kv().get(&cx, &k, &mut raw).expect("raw"), Some(156 + 4));
            let len = raw.len();
            let mut corrupt = |bytes: &[u8]| {
                cache.kv().put_synced(&cx, &k, bytes).expect("inject corruption");
                assert!(matches!(read(&mut cache, &cx, ID, 1, policy), CacheLookup::Miss(MissReason::Corrupt(_))));
            };
            for end in 0..len {
                corrupt(&raw.as_slice()[..end]);
            }
            for offset in [0, HEADER_LEN - 1, HEADER_LEN] {
                raw.as_mut_slice()[offset] ^= 1;
                corrupt(raw.as_slice());
                raw.as_mut_slice()[offset] ^= 1;
            }
            raw.try_extend(&[0]).expect("trailing byte");
            corrupt(raw.as_slice());
            assert_eq!(cache.stats().misses_corrupt, u64::try_from(len).expect("fixture length") + 4);
            assert_eq!(cache.stats().hits, 0);
        }
    }

    #[test]
    fn memo_hit_skips_compute_and_failed_refresh_preserves_the_entry() {
        let (cx, mut cache) = open(&Io::sim(23));
        let alloc = heap().alloc();
        with alloc = alloc {
            let mut call = |policy, result: Result<u32, u8>| {
                cache.get_or_try_with_hashes(
                    &cx, ID, &42u32, 0, policy,
                    |k| with alloc = alloc { k.encode_cache_bytes() },
                    |v: &u32| with alloc = alloc { v.encode_cache_bytes() },
                    |raw| with alloc = alloc { u32::decode_cache_bytes(raw) },
                    |k| {
                        assert_eq!(*k, 42);
                        result
                    },
                )
            };
            let policy = CachePolicy::forever();
            assert_eq!(call(policy, Ok(43)).expect("compute"), 43);
            assert_eq!(call(policy, Err(1)).expect("hit"), 43);
            assert!(matches!(call(policy.with_refresh(true), Err(7)), Err(CacheError::Compute(7))));
            assert_eq!(call(policy, Err(2)).expect("hit after failed refresh"), 43);
            assert_eq!(call(policy.with_refresh(true), Ok(44)).expect("refresh"), 44);
            assert_eq!(call(policy, Err(3)).expect("new hit"), 44);
            assert_eq!((cache.stats().hits, cache.stats().writes), (3, 2));
        }
    }

    #[test]
    fn barrier_never_exposes_a_torn_replacement() {
        let synced = CachePolicy::forever();
        let ordered = synced.with_durability(Durable::Barrier);
        with alloc = heap().alloc() {
            for seed in 0..64 {
                let io = Io::sim(seed);
                let (cx, mut cache) = open(&io);
                cache.put_bytes(&cx, ID, b"k", b"safe", 1, synced).expect("synced put");
                cache.put_bytes(&cx, ID, b"k", b"next", 2, ordered).expect("ordered put");
                assert!(io.crash());
                let (cx, mut cache) = open(&io);
                let observed = read(&mut cache, &cx, ID, 3, synced);
                assert!(observed == CacheLookup::Hit(*b"safe") || observed == CacheLookup::Hit(*b"next"), "seed {seed}");
            }
        }
    }

    #[test]
    fn synced_value_survives_restart_and_a_lost_unsynced_rename() {
        let synced = CachePolicy::forever().with_durability(Durable::Yes);
        let unsynced = synced.with_durability(Durable::No);
        let mut lost = 0;
        let alloc = heap().alloc();
        with alloc = alloc {
            for seed in 0..64 {
                let io = Io::sim(seed);
                let (cx, mut cache) = open(&io);
                cache.put_bytes(&cx, ID, b"k", b"safe", 1, synced).expect("synced put");
                assert!(io.crash());
                let (cx, mut cache) = open(&io);
                assert_eq!(read(&mut cache, &cx, ID, 2, synced), CacheLookup::Hit(*b"safe"));
                let k = key(ID);
                let mut prior = cx.bytes();
                assert_eq!(cache.kv().get(&cx, &k, &mut prior).expect("prior"), Some(HEADER_LEN + 4));
                cache.put_bytes(&cx, ID, b"k", b"next", 2, unsynced).expect("unsynced put");
                assert_eq!(read(&mut cache, &cx, ID, 2, synced), CacheLookup::Hit(*b"next"));
                let mut replacement = cx.bytes();
                assert_eq!(cache.kv().get(&cx, &k, &mut replacement).expect("replacement"), Some(HEADER_LEN + 4));
                assert!(io.crash());
                let (cx, mut cache) = open(&io);
                let mut disk = cx.bytes();
                assert!(cache.kv().get(&cx, &k, &mut disk).expect("after crash").is_some());
                let observed = read(&mut cache, &cx, ID, 3, synced);
                if disk.as_slice() == prior.as_slice() {
                    lost += 1;
                    assert_eq!(observed, CacheLookup::Hit(*b"safe"), "seed {seed}");
                } else if disk.as_slice() == replacement.as_slice() {
                    assert_eq!(observed, CacheLookup::Hit(*b"next"), "seed {seed}");
                } else {
                    // Kv can keep the rename but tear the new file. The old
                    // name is then gone and only a corrupt miss is valid.
                    assert!(matches!(observed, CacheLookup::Miss(MissReason::Corrupt(_))), "seed {seed}");
                    assert_eq!(cache.stats().misses_corrupt, 1);
                }
            }
        }
        assert!(lost > 0, "no seed lost the unsynced rename");
    }
}
