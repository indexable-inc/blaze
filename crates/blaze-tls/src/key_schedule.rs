//! RFC 8446 §7.1 TLS 1.3 key schedule and HKDF-Expand-Label over SHA-256 and SHA-384.
//!
//! All ephemeral secrets are held in [`SecretBytes`], redact themselves in `Debug`, and wipe
//! their backing storage via [`blaze_pqc::zeroize_bytes`] on `Drop`.

#![blaze::sans_io]

use core::fmt;

use blaze_ed25519::sha512::{self, Sha384};
use blaze_pqc::ct::ct_eq_bytes;
use blaze_pqc::hmac::{HmacSha256Key, HmacSha384Key};
use blaze_pqc::zeroize_bytes;
use blaze_sha256::Sha256;

/// Maximum hash digest / secret length supported (SHA-384 = 48 bytes).
pub const MAX_HASH_LEN: usize = 48;

/// Hash algorithm paired with a TLS 1.3 cipher suite.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HashAlgorithm {
    /// SHA-256 (32-byte digest): `TLS_AES_128_GCM_SHA256`, `TLS_CHACHA20_POLY1305_SHA256`.
    Sha256,
    /// SHA-384 (48-byte digest): `TLS_AES_256_GCM_SHA384`.
    Sha384,
}

impl HashAlgorithm {
    /// Output digest length in bytes (`32` for SHA-256, `48` for SHA-384).
    #[inline]
    #[must_use]
    pub const fn hash_len(self) -> usize {
        match self {
            Self::Sha256 => 32,
            Self::Sha384 => 48,
        }
    }

    /// Hash of the empty message `Hash("")` (RFC 8446 §7.1).
    #[must_use]
    pub fn empty_hash(self) -> Digest {
        match self {
            Self::Sha256 => Digest::from_sha256(blaze_sha256::digest(&[])),
            Self::Sha384 => Digest::from_sha384(sha512::hash_384(&[])),
        }
    }

    /// One-shot hash of `data`.
    #[must_use]
    pub fn digest(self, data: &[u8]) -> Digest {
        match self {
            Self::Sha256 => Digest::from_sha256(blaze_sha256::digest(data)),
            Self::Sha384 => Digest::from_sha384(sha512::hash_384(data)),
        }
    }
}

/// Public hash digest (32 bytes for SHA-256 or 48 bytes for SHA-384).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Digest {
    bytes: [u8; MAX_HASH_LEN],
    len: usize,
}

impl Digest {
    #[inline]
    #[must_use]
    pub const fn from_sha256(d: [u8; 32]) -> Self {
        let mut bytes = [0u8; MAX_HASH_LEN];
        let mut i = 0;
        while i < 32 {
            bytes[i] = d[i];
            i += 1;
        }
        Self { bytes, len: 32 }
    }

    #[inline]
    #[must_use]
    pub const fn from_sha384(d: [u8; 48]) -> Self {
        Self { bytes: d, len: 48 }
    }

    #[inline]
    #[must_use]
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes[..self.len]
    }

    #[inline]
    #[must_use]
    pub const fn len(&self) -> usize {
        self.len
    }
}

impl fmt::Debug for Digest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Digest({} bytes)", self.len)
    }
}

/// Secret bytes (32 or 48 bytes) that redact themselves in `Debug` and zeroize on `Drop`.
pub struct SecretBytes {
    bytes: [u8; MAX_HASH_LEN],
    len: usize,
}

impl SecretBytes {
    /// Construct from a slice of length `<= MAX_HASH_LEN`.
    #[must_use]
    pub fn from_slice(src: &[u8]) -> Self {
        let len = src.len().min(MAX_HASH_LEN);
        let mut bytes = [0u8; MAX_HASH_LEN];
        bytes[..len].copy_from_slice(&src[..len]);
        Self { bytes, len }
    }

    /// Construct an all-zero secret of `len` bytes.
    #[must_use]
    pub const fn zeros(len: usize) -> Self {
        let clamped = if len > MAX_HASH_LEN { MAX_HASH_LEN } else { len };
        Self { bytes: [0u8; MAX_HASH_LEN], len: clamped }
    }

    /// Borrow the active secret bytes.
    #[inline]
    #[must_use]
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes[..self.len]
    }

    /// Length in bytes (`32` or `48`).
    #[inline]
    #[must_use]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Clone secret material explicitly (redacted and zeroized on drop).
    #[must_use]
    pub fn clone_secret(&self) -> Self {
        Self { bytes: self.bytes, len: self.len }
    }
}

impl fmt::Debug for SecretBytes {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("SecretBytes([REDACTED])")
    }
}

impl Drop for SecretBytes {
    fn drop(&mut self) {
        zeroize_bytes(&mut self.bytes);
        self.len = 0;
    }
}

/// RFC 5869 §2.2 `HKDF-Extract(salt, IKM)`.
///
/// An empty `salt` is treated as `HashLen` zero bytes per RFC 5869 §2.2.
#[must_use]
pub fn hkdf_extract(alg: HashAlgorithm, salt: &[u8], ikm: &[u8]) -> SecretBytes {
    let zeros = [0u8; MAX_HASH_LEN];
    let key_bytes = if salt.is_empty() { &zeros[..alg.hash_len()] } else { salt };
    match alg {
        HashAlgorithm::Sha256 => {
            let mut prk = HmacSha256Key::new(key_bytes).sign_parts(&[ikm]);
            let out = SecretBytes::from_slice(&prk);
            zeroize_bytes(&mut prk);
            out
        }
        HashAlgorithm::Sha384 => {
            let mut prk = HmacSha384Key::new(key_bytes).sign_parts(&[ikm]);
            let out = SecretBytes::from_slice(&prk);
            zeroize_bytes(&mut prk);
            out
        }
    }
}

/// RFC 5869 §2.3 `HKDF-Expand(PRK, info, L)` writing `out.len()` bytes into `out`.
///
/// # Panics
/// Never panics; if `out.len() > 255 * alg.hash_len()`, returns `false`.
#[must_use]
pub fn hkdf_expand(alg: HashAlgorithm, prk: &[u8], info: &[u8], out: &mut [u8]) -> bool {
    let hash_len = alg.hash_len();
    if out.len() > 255 * hash_len {
        return false;
    }
    if out.is_empty() {
        return true;
    }

    let mut prev = [0u8; MAX_HASH_LEN];
    let mut prev_len = 0usize;
    let mut written = 0usize;
    let mut counter = 1u8;

    match alg {
        HashAlgorithm::Sha256 => {
            let key = HmacSha256Key::new(prk);
            while written < out.len() {
                let mut block = key.sign_concat(&prev[..prev_len], &[info], &[counter]);
                let take = (out.len() - written).min(32);
                out[written..written + take].copy_from_slice(&block[..take]);
                prev[..32].copy_from_slice(&block);
                prev_len = 32;
                zeroize_bytes(&mut block);
                written += take;
                counter = counter.wrapping_add(1);
            }
        }
        HashAlgorithm::Sha384 => {
            let key = HmacSha384Key::new(prk);
            while written < out.len() {
                let mut block = key.sign_concat(&prev[..prev_len], &[info], &[counter]);
                let take = (out.len() - written).min(48);
                out[written..written + take].copy_from_slice(&block[..take]);
                prev[..48].copy_from_slice(&block);
                prev_len = 48;
                zeroize_bytes(&mut block);
                written += take;
                counter = counter.wrapping_add(1);
            }
        }
    }
    zeroize_bytes(&mut prev);
    true
}

/// RFC 8446 §7.1 `HKDF-Expand-Label(Secret, Label, Context, Length)`.
///
/// Builds:
/// ```text
/// struct {
///     uint16 length = out.len();
///     opaque label<7..255> = "tls13 " + label;
///     opaque context<0..255> = context;
/// } HkdfLabel;
/// ```
/// Returns `false` if `label`, `context`, or `out.len()` exceeds RFC 8446 bounds.
#[must_use]
pub fn hkdf_expand_label(
    alg: HashAlgorithm,
    secret: &[u8],
    label: &[u8],
    context: &[u8],
    out: &mut [u8],
) -> bool {
    const PREFIX: &[u8] = b"tls13 ";
    let Ok(out_len_u16) = u16::try_from(out.len()) else {
        return false;
    };
    let full_label_len = PREFIX.len().saturating_add(label.len());
    let Ok(label_len_u8) = u8::try_from(full_label_len) else {
        return false;
    };
    let Ok(ctx_len_u8) = u8::try_from(context.len()) else {
        return false;
    };

    // Max possible HkdfLabel size: 2 + 1 + 255 + 1 + 255 = 514 bytes.
    let mut info = [0u8; 514];
    let mut pos = 0usize;
    let [len_hi, len_lo] = out_len_u16.to_be_bytes();
    info[pos] = len_hi;
    info[pos + 1] = len_lo;
    pos += 2;

    info[pos] = label_len_u8;
    pos += 1;
    info[pos..pos + PREFIX.len()].copy_from_slice(PREFIX);
    pos += PREFIX.len();
    info[pos..pos + label.len()].copy_from_slice(label);
    pos += label.len();

    info[pos] = ctx_len_u8;
    pos += 1;
    info[pos..pos + context.len()].copy_from_slice(context);
    pos += context.len();

    hkdf_expand(alg, secret, &info[..pos], out)
}

/// RFC 8446 §7.1 `Derive-Secret(Secret, Label, Transcript-Hash)`.
///
/// # Panics
/// Panics if the prefixed label or transcript hash exceeds 255 bytes.
#[must_use]
pub fn derive_secret(
    alg: HashAlgorithm,
    secret: &[u8],
    label: &[u8],
    transcript_hash: &[u8],
) -> SecretBytes {
    let len = alg.hash_len();
    let mut out = [0u8; MAX_HASH_LEN];
    assert!(
        hkdf_expand_label(alg, secret, label, transcript_hash, &mut out[..len]),
        "HKDF-Expand-Label bounds exceeded"
    );
    let res = SecretBytes::from_slice(&out[..len]);
    zeroize_bytes(&mut out);
    res
}

/// Derive a `finished_key` = `HKDF-Expand-Label(base_key, "finished", "", Hash.length)`
/// and compute `HMAC(finished_key, transcript_hash)` (RFC 8446 §4.4.4).
#[must_use]
pub fn compute_finished_verify_data(
    alg: HashAlgorithm,
    base_traffic_secret: &SecretBytes,
    transcript_hash: &Digest,
) -> Digest {
    let mut finished_key = derive_secret(alg, base_traffic_secret.as_bytes(), b"finished", &[]);
    let out = match alg {
        HashAlgorithm::Sha256 => {
            let tag = HmacSha256Key::new(finished_key.as_bytes())
                .sign_parts(&[transcript_hash.as_bytes()]);
            Digest::from_sha256(tag)
        }
        HashAlgorithm::Sha384 => {
            let tag = HmacSha384Key::new(finished_key.as_bytes())
                .sign_parts(&[transcript_hash.as_bytes()]);
            Digest::from_sha384(tag)
        }
    };
    zeroize_bytes(&mut finished_key.bytes);
    out
}

/// Constant-time verification of a received `Finished.verify_data` against the expected MAC.
#[must_use]
pub fn verify_finished_mac(
    alg: HashAlgorithm,
    base_traffic_secret: &SecretBytes,
    transcript_hash: &Digest,
    received_verify_data: &[u8],
) -> bool {
    let expected = compute_finished_verify_data(alg, base_traffic_secret, transcript_hash);
    ct_eq_bytes(expected.as_bytes(), received_verify_data).declassify_bool()
}

/// Derive the next application traffic secret for RFC 8446 §7.2 `KeyUpdate`:
/// `HKDF-Expand-Label(current_secret, "traffic upd", "", Hash.length)`.
#[must_use]
pub fn update_traffic_secret(alg: HashAlgorithm, current_secret: &SecretBytes) -> SecretBytes {
    derive_secret(alg, current_secret.as_bytes(), b"traffic upd", &[])
}

/// Derive AEAD traffic key (`key_len` bytes, 16 or 32) and 12-byte IV from a traffic secret
/// (RFC 8446 §7.3).
#[must_use]
pub fn derive_traffic_key_and_iv(
    alg: HashAlgorithm,
    traffic_secret: &SecretBytes,
    key_len: usize,
) -> (SecretBytes, [u8; 12]) {
    let mut key_buf = [0u8; 32];
    let clamped_key = key_len.min(32);
    assert!(
        hkdf_expand_label(
            alg,
            traffic_secret.as_bytes(),
            b"key",
            &[],
            &mut key_buf[..clamped_key],
        ),
        "HKDF-Expand-Label bounds exceeded"
    );
    let key = SecretBytes::from_slice(&key_buf[..clamped_key]);
    zeroize_bytes(&mut key_buf);

    let mut iv = [0u8; 12];
    assert!(
        hkdf_expand_label(alg, traffic_secret.as_bytes(), b"iv", &[], &mut iv),
        "HKDF-Expand-Label bounds exceeded"
    );
    (key, iv)
}

/// Dual-hash handshake transcript (tracks both SHA-256 and SHA-384 until `ServerHello` picks
/// the cipher suite, then continues hashing under the chosen algorithm).
#[derive(Clone)]
pub struct TranscriptHash {
    sha256: Sha256,
    sha384: Sha384,
}

impl TranscriptHash {
    /// Start an empty handshake transcript.
    #[must_use]
    pub const fn new() -> Self {
        Self { sha256: Sha256::new(), sha384: Sha384::new() }
    }

    /// Append a complete handshake message (`msg_type || uint24 len || body`) to the transcript.
    pub fn update(&mut self, handshake_msg: &[u8]) {
        self.sha256.update(handshake_msg);
        self.sha384.update(handshake_msg);
    }

    /// Snapshot the current transcript hash for `alg` without consuming the hasher.
    #[must_use]
    pub fn current_hash(&self, alg: HashAlgorithm) -> Digest {
        match alg {
            HashAlgorithm::Sha256 => Digest::from_sha256(self.sha256.finish()),
            HashAlgorithm::Sha384 => Digest::from_sha384(self.sha384.clone().finalize()),
        }
    }

    /// RFC 8446 §4.4.1 `HelloRetryRequest` transcript transformation:
    /// replaces `ClientHello1` with synthetic handshake message
    /// `message_hash = [254, 0, 0, Hash.length] || Hash(ClientHello1)`.
    pub fn replace_for_hello_retry(&mut self, alg: HashAlgorithm) {
        let ch1_hash = self.current_hash(alg);
        let len_u8 = match alg {
            HashAlgorithm::Sha256 => 32u8,
            HashAlgorithm::Sha384 => 48u8,
        };
        let header = [254u8, 0u8, 0u8, len_u8];
        self.sha256 = Sha256::new();
        self.sha384 = Sha384::new();
        self.update(&header);
        self.update(ch1_hash.as_bytes());
    }
}

/// Stateful RFC 8446 §7.1 key schedule (full 1-RTT or PSK 0-RTT handshake).
///
/// Automatically zeroizes all intermediate secrets on transition and on `Drop`.
pub struct KeySchedule {
    alg: HashAlgorithm,
    current_secret: SecretBytes,
}

/// Master secret retained briefly after Server Finished to derive `resumption_master_secret`
/// once Client Finished enters the transcript (RFC 8446 §7.1). Zeroized on `Drop`.
pub struct MasterSecret {
    alg: HashAlgorithm,
    secret: SecretBytes,
}

impl MasterSecret {
    /// Derive `resumption_master_secret = Derive-Secret(master_secret, "res master", Hash(CH..CF))`.
    #[must_use]
    pub fn derive_resumption_master_secret(&self, ch_to_cf_hash: &Digest) -> SecretBytes {
        derive_secret(self.alg, self.secret.as_bytes(), b"res master", ch_to_cf_hash.as_bytes())
    }
}

/// Derive a resumption PSK from `resumption_master_secret` and `ticket_nonce` (RFC 8446 §4.6.1):
/// `HKDF-Expand-Label(resumption_master_secret, "resumption", ticket_nonce, Hash.length)`.
#[must_use]
pub fn derive_resumption_psk(
    alg: HashAlgorithm,
    resumption_master_secret: &SecretBytes,
    ticket_nonce: &[u8],
) -> SecretBytes {
    derive_secret(alg, resumption_master_secret.as_bytes(), b"resumption", ticket_nonce)
}

impl KeySchedule {
    /// Initialize the key schedule with `early_secret = HKDF-Extract(0, 0)` (no PSK).
    #[must_use]
    pub fn new(alg: HashAlgorithm) -> Self {
        let zeros = [0u8; MAX_HASH_LEN];
        let hash_len = alg.hash_len();
        let early_secret = hkdf_extract(alg, &zeros[..hash_len], &zeros[..hash_len]);
        Self { alg, current_secret: early_secret }
    }

    /// Initialize the key schedule with a resumption PSK:
    /// `early_secret = HKDF-Extract(0, psk)` (RFC 8446 §7.1).
    #[must_use]
    pub fn new_with_psk(alg: HashAlgorithm, psk: &[u8]) -> Self {
        let zeros = [0u8; MAX_HASH_LEN];
        let hash_len = alg.hash_len();
        let early_secret = hkdf_extract(alg, &zeros[..hash_len], psk);
        Self { alg, current_secret: early_secret }
    }

    /// Derive the resumption binder key: `Derive-Secret(early_secret, "res binder", "")`.
    #[must_use]
    pub fn derive_binder_key(&self) -> SecretBytes {
        let empty = self.alg.empty_hash();
        derive_secret(self.alg, self.current_secret.as_bytes(), b"res binder", empty.as_bytes())
    }

    /// Derive `client_early_traffic_secret = Derive-Secret(early_secret, "c e traffic", Hash(CH))`.
    #[must_use]
    pub fn derive_client_early_traffic_secret(&self, ch_hash: &Digest) -> SecretBytes {
        derive_secret(self.alg, self.current_secret.as_bytes(), b"c e traffic", ch_hash.as_bytes())
    }

    /// Hash algorithm of this key schedule.
    #[inline]
    #[must_use]
    pub const fn algorithm(&self) -> HashAlgorithm {
        self.alg
    }

    /// Advance from `early_secret` -> `handshake_secret` using the ECDHE/KEM `shared_secret`,
    /// returning `(client_handshake_traffic_secret, server_handshake_traffic_secret)`.
    #[must_use]
    pub fn derive_handshake_traffic_secrets(
        &mut self,
        shared_secret: &[u8],
        ch_to_sh_hash: &Digest,
    ) -> (SecretBytes, SecretBytes) {
        let empty = self.alg.empty_hash();
        let derived = derive_secret(
            self.alg,
            self.current_secret.as_bytes(),
            b"derived",
            empty.as_bytes(),
        );
        let handshake_secret = hkdf_extract(self.alg, derived.as_bytes(), shared_secret);
        let client_hs = derive_secret(
            self.alg,
            handshake_secret.as_bytes(),
            b"c hs traffic",
            ch_to_sh_hash.as_bytes(),
        );
        let server_hs = derive_secret(
            self.alg,
            handshake_secret.as_bytes(),
            b"s hs traffic",
            ch_to_sh_hash.as_bytes(),
        );
        // Replace (and zeroize old) current_secret with handshake_secret.
        self.current_secret = handshake_secret;
        (client_hs, server_hs)
    }

    /// Advance from `handshake_secret` -> `master_secret` and consume the schedule,
    /// returning `(client_application_traffic_secret_0, server_application_traffic_secret_0)`.
    #[must_use]
    pub fn derive_application_traffic_secrets(
        self,
        ch_to_sf_hash: &Digest,
    ) -> (SecretBytes, SecretBytes) {
        let (c, s, _master) = self.derive_application_and_master_secrets(ch_to_sf_hash);
        (c, s)
    }

    /// Advance from `handshake_secret` -> `master_secret` and return
    /// `(client_app_0, server_app_0, master_secret)` so callers can also derive
    /// `resumption_master_secret` after Client Finished (RFC 8446 §7.1).
    #[must_use]
    pub fn derive_application_and_master_secrets(
        self,
        ch_to_sf_hash: &Digest,
    ) -> (SecretBytes, SecretBytes, MasterSecret) {
        let empty = self.alg.empty_hash();
        let derived = derive_secret(
            self.alg,
            self.current_secret.as_bytes(),
            b"derived",
            empty.as_bytes(),
        );
        let zeros = [0u8; MAX_HASH_LEN];
        let master_secret =
            hkdf_extract(self.alg, derived.as_bytes(), &zeros[..self.alg.hash_len()]);
        let client_ap = derive_secret(
            self.alg,
            master_secret.as_bytes(),
            b"c ap traffic",
            ch_to_sf_hash.as_bytes(),
        );
        let server_ap = derive_secret(
            self.alg,
            master_secret.as_bytes(),
            b"s ap traffic",
            ch_to_sf_hash.as_bytes(),
        );
        (client_ap, server_ap, MasterSecret { alg: self.alg, secret: master_secret })
    }
}
