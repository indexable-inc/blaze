//! Pure-Rust post-quantum and hybrid `rustls::crypto::CryptoProvider` built on `blaze-pqc`
//! ML-KEM-768 / ML-KEM-1024 and `rustls`'s `ring` classical primitives.
//!
//! Provides:
//! - [`X25519MLKEM768`] (`NamedGroup::X25519MLKEM768`, PQ share first per
//!   `draft-ietf-tls-ecdhe-mlkem`, advertising `X25519` as `hybrid_component()` for zero-HRR
//!   interoperability with classical-only servers).
//! - [`SECP256R1MLKEM768`] (`NamedGroup::secp256r1MLKEM768`, classical share first per
//!   `draft-ietf-tls-ecdhe-mlkem`).
//! - [`MLKEM768`] (`NamedGroup::MLKEM768`) and [`MLKEM1024`] (`NamedGroup::MLKEM1024`).
//! - [`default_provider`] / [`provider_with_policy`] prioritizing hybrid PQ key exchange and
//!   256-bit TLS 1.3 cipher suites (`TLS13_AES_256_GCM_SHA384`, `TLS13_CHACHA20_POLY1305_SHA256`).

use rustls::crypto::ring::{self, cipher_suite, kx_group};
use rustls::crypto::{
    ActiveKeyExchange, CompletedKeyExchange, CryptoProvider, SharedSecret as RustlsSharedSecret,
    SupportedKxGroup,
};
use rustls::ffdhe_groups::FfdheGroup;
use rustls::{Error, NamedGroup, PeerMisbehaved, ProtocolVersion};

use crate::frodokem::{
    FRODO976_CT_LEN, FRODO976_ENCAPS_SEED_LEN, FRODO976_KEYGEN_SEED_LEN, FRODO976_PK_LEN,
    FRODO976_SK_LEN, decapsulate_ss32 as frodo_decapsulate_ss32,
    encapsulate_ss32_into as frodo_encapsulate_ss32_into, keygen_into as frodo_keygen_into,
};
use crate::hqc::{
    HQC128_CT_LEN, HQC128_ENCAPS_SEED_LEN, HQC128_KEYGEN_SEED_LEN, HQC128_PK_LEN,
    Hqc128Ciphertext, Hqc128KeyPair, Hqc128PublicKey, Hqc128SecretKey,
};
use crate::ml_kem::{
    MLKEM768_CT_LEN, MLKEM768_EK_LEN, MlKem768Ciphertext, MlKem768DecapKey, MlKem768EncapKey,
    MlKem768KeyPair, MlKem1024Ciphertext, MlKem1024DecapKey, MlKem1024EncapKey, MlKem1024KeyPair,
};
use crate::zeroize_bytes;

const INVALID_KEY_SHARE: Error = Error::PeerMisbehaved(PeerMisbehaved::InvalidKeyShare);
const X25519_SHARE_LEN: usize = 32;
const SECP256R1_SHARE_LEN: usize = 65;

/// RFC 8446 Private Use TLS 1.3 `NamedGroup` codepoint (`0xFE01`) for Blaze's 4-family
/// Quad-Hybrid key exchange: `X25519` (ECC) + `ML-KEM-768` (structured lattice) +
/// `FrodoKEM-976-SHAKE` (unstructured LWE lattice) + `HQC-128` (error-correcting codes).
///
/// Client key share is `1,184 + 32 + 15,632 + 2,249 = 19,097` bytes; server key share is
/// `1,088 + 32 + 15,744 + 4,434 = 21,298` bytes (both well under TLS 1.3's 65,535-byte
/// `u16` wire cap). Classic McEliece (`261,120` B PK) exceeds TLS 1.3's `u16` limit and is
/// carried in [`crate::channel`] (`u32`-framed Blaze-to-Blaze Secure Channel) instead.
pub const BLAZE_QUAD_HYBRID_GROUP: NamedGroup = NamedGroup::Unknown(0xFE01);

/// TLS post-quantum cryptographic negotiation policy.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TlsPolicy {
    /// Default client policy: send `X25519MLKEM768` on flight 1 (1-RTT with Cloudflare, GitHub,
    /// Google, and standard PQ servers), advertise [`BLAZE_QUAD_HYBRID_GROUP`] (`0xFE01`) so
    /// Blaze servers automatically upgrade to the 4-family Quad-Hybrid, and retain classical
    /// ECDHE groups (`X25519`, `SECP384R1`, `SECP256R1`) for legacy internet peers.
    HybridPostQuantumPreferred,
    /// Default Blaze server policy: prioritize [`BLAZE_QUAD_HYBRID_GROUP`] (`0xFE01`) first so
    /// Blaze clients automatically negotiate the 4-family Quad-Hybrid (`X25519 + ML-KEM-768 +
    /// FrodoKEM-976 + HQC-128`), while still serving `X25519MLKEM768` to browsers and curl.
    BlazeServerQuadHybridPreferred,
    /// Require post-quantum or hybrid post-quantum key exchange (`X25519MLKEM768`,
    /// `BLAZE_QUAD_HYBRID`, `secp256r1MLKEM768`, `MLKEM768`, `MLKEM1024`) and 256-bit TLS 1.3
    /// cipher suites ONLY. Handshakes with classical-only peers are refused.
    PostQuantumRequired,
    /// Require Blaze's 4-family Quad-Hybrid (`0xFE01`: `X25519 + ML-KEM-768 + FrodoKEM-976 +
    /// HQC-128`) and 256-bit TLS 1.3 cipher suites ONLY. Refuses every peer that does not speak
    /// all four cryptographic families.
    BlazeQuadHybridRequired,
}

fn fill_random(buf: &mut [u8]) -> Result<(), Error> {
    ring::default_provider()
        .secure_random
        .fill(buf)
        .map_err(|_| Error::General(std::string::String::from("secure random generation failed")))
}

// ---------------------------------------------------------------------------
// Pure ML-KEM-768 SupportedKxGroup
// ---------------------------------------------------------------------------

#[derive(Debug)]
struct MlKem768Group;

struct ActiveMlKem768 {
    decap_key: MlKem768DecapKey,
    encap_key: MlKem768EncapKey,
}

impl SupportedKxGroup for MlKem768Group {
    fn start(&self) -> Result<Box<dyn ActiveKeyExchange>, Error> {
        let mut d = [0u8; 32];
        let mut z = [0u8; 32];
        fill_random(&mut d)?;
        fill_random(&mut z)?;
        let kp = MlKem768KeyPair::generate(d, z);
        zeroize_bytes(&mut d);
        zeroize_bytes(&mut z);
        let (encap_key, decap_key) = kp.into_parts();
        Ok(Box::new(ActiveMlKem768 { decap_key, encap_key }))
    }

    fn start_and_complete(&self, client_share: &[u8]) -> Result<CompletedKeyExchange, Error> {
        let ek = MlKem768EncapKey::from_bytes(client_share).map_err(|_| INVALID_KEY_SHARE)?;
        let mut m = [0u8; 32];
        fill_random(&mut m)?;
        let (ct, ss) = ek.encapsulate(m);
        zeroize_bytes(&mut m);
        Ok(CompletedKeyExchange {
            group: NamedGroup::MLKEM768,
            pub_key: ct.as_bytes().to_vec(),
            secret: RustlsSharedSecret::from(ss.as_bytes().as_slice()),
        })
    }

    fn ffdhe_group(&self) -> Option<FfdheGroup<'static>> {
        None
    }

    fn name(&self) -> NamedGroup {
        NamedGroup::MLKEM768
    }

    fn usable_for_version(&self, version: ProtocolVersion) -> bool {
        version == ProtocolVersion::TLSv1_3
    }
}

impl ActiveKeyExchange for ActiveMlKem768 {
    fn complete(self: Box<Self>, peer_pub_key: &[u8]) -> Result<RustlsSharedSecret, Error> {
        let ct = MlKem768Ciphertext::from_bytes(peer_pub_key).map_err(|_| INVALID_KEY_SHARE)?;
        let ss = self.decap_key.decapsulate(&ct);
        Ok(RustlsSharedSecret::from(ss.as_bytes().as_slice()))
    }

    fn pub_key(&self) -> &[u8] {
        self.encap_key.as_bytes()
    }

    fn ffdhe_group(&self) -> Option<FfdheGroup<'static>> {
        None
    }

    fn group(&self) -> NamedGroup {
        NamedGroup::MLKEM768
    }
}

// ---------------------------------------------------------------------------
// Pure ML-KEM-1024 SupportedKxGroup
// ---------------------------------------------------------------------------

#[derive(Debug)]
struct MlKem1024Group;

struct ActiveMlKem1024 {
    decap_key: MlKem1024DecapKey,
    encap_key: MlKem1024EncapKey,
}

impl SupportedKxGroup for MlKem1024Group {
    fn start(&self) -> Result<Box<dyn ActiveKeyExchange>, Error> {
        let mut d = [0u8; 32];
        let mut z = [0u8; 32];
        fill_random(&mut d)?;
        fill_random(&mut z)?;
        let kp = MlKem1024KeyPair::generate(d, z);
        zeroize_bytes(&mut d);
        zeroize_bytes(&mut z);
        let (encap_key, decap_key) = kp.into_parts();
        Ok(Box::new(ActiveMlKem1024 { decap_key, encap_key }))
    }

    fn start_and_complete(&self, client_share: &[u8]) -> Result<CompletedKeyExchange, Error> {
        let ek = MlKem1024EncapKey::from_bytes(client_share).map_err(|_| INVALID_KEY_SHARE)?;
        let mut m = [0u8; 32];
        fill_random(&mut m)?;
        let (ct, ss) = ek.encapsulate(m);
        zeroize_bytes(&mut m);
        Ok(CompletedKeyExchange {
            group: NamedGroup::MLKEM1024,
            pub_key: ct.as_bytes().to_vec(),
            secret: RustlsSharedSecret::from(ss.as_bytes().as_slice()),
        })
    }

    fn ffdhe_group(&self) -> Option<FfdheGroup<'static>> {
        None
    }

    fn name(&self) -> NamedGroup {
        NamedGroup::MLKEM1024
    }

    fn usable_for_version(&self, version: ProtocolVersion) -> bool {
        version == ProtocolVersion::TLSv1_3
    }
}

impl ActiveKeyExchange for ActiveMlKem1024 {
    fn complete(self: Box<Self>, peer_pub_key: &[u8]) -> Result<RustlsSharedSecret, Error> {
        let ct = MlKem1024Ciphertext::from_bytes(peer_pub_key).map_err(|_| INVALID_KEY_SHARE)?;
        let ss = self.decap_key.decapsulate(&ct);
        Ok(RustlsSharedSecret::from(ss.as_bytes().as_slice()))
    }

    fn pub_key(&self) -> &[u8] {
        self.encap_key.as_bytes()
    }

    fn ffdhe_group(&self) -> Option<FfdheGroup<'static>> {
        None
    }

    fn group(&self) -> NamedGroup {
        NamedGroup::MLKEM1024
    }
}

// ---------------------------------------------------------------------------
// Hybrid SupportedKxGroup (draft-ietf-tls-ecdhe-mlkem)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug)]
struct HybridLayout {
    classical_share_len: usize,
    post_quantum_client_share_len: usize,
    post_quantum_server_share_len: usize,
    post_quantum_first: bool,
}

impl HybridLayout {
    fn split_client_share<'a>(&self, share: &'a [u8]) -> Option<(&'a [u8], &'a [u8])> {
        self.split(share, self.post_quantum_client_share_len)
    }

    fn split_server_share<'a>(&self, share: &'a [u8]) -> Option<(&'a [u8], &'a [u8])> {
        self.split(share, self.post_quantum_server_share_len)
    }

    fn split<'a>(&self, share: &'a [u8], pq_len: usize) -> Option<(&'a [u8], &'a [u8])> {
        if share.len() != self.classical_share_len + pq_len {
            return None;
        }
        if self.post_quantum_first {
            share.split_at_checked(pq_len)
        } else {
            let (classical, pq) = share.split_at_checked(self.classical_share_len)?;
            Some((pq, classical))
        }
    }

    fn concat(&self, post_quantum: &[u8], classical: &[u8]) -> Vec<u8> {
        let mut out = Vec::with_capacity(post_quantum.len() + classical.len());
        if self.post_quantum_first {
            out.extend_from_slice(post_quantum);
            out.extend_from_slice(classical);
        } else {
            out.extend_from_slice(classical);
            out.extend_from_slice(post_quantum);
        }
        out
    }
}

#[derive(Debug)]
struct HybridGroup {
    classical: &'static dyn SupportedKxGroup,
    post_quantum: &'static dyn SupportedKxGroup,
    name: NamedGroup,
    layout: HybridLayout,
}

struct ActiveHybrid {
    classical: Box<dyn ActiveKeyExchange>,
    post_quantum: Box<dyn ActiveKeyExchange>,
    name: NamedGroup,
    layout: HybridLayout,
    combined_pub_key: Vec<u8>,
}

impl SupportedKxGroup for HybridGroup {
    fn start(&self) -> Result<Box<dyn ActiveKeyExchange>, Error> {
        let classical = self.classical.start()?;
        let post_quantum = self.post_quantum.start()?;
        let combined_pub_key = self.layout.concat(post_quantum.pub_key(), classical.pub_key());
        Ok(Box::new(ActiveHybrid {
            classical,
            post_quantum,
            name: self.name,
            layout: self.layout,
            combined_pub_key,
        }))
    }

    fn start_and_complete(&self, client_share: &[u8]) -> Result<CompletedKeyExchange, Error> {
        let (pq_share, cl_share) =
            self.layout.split_client_share(client_share).ok_or(INVALID_KEY_SHARE)?;
        let cl = self.classical.start_and_complete(cl_share)?;
        let pq = self.post_quantum.start_and_complete(pq_share)?;

        let combined_pub_key = self.layout.concat(&pq.pub_key, &cl.pub_key);
        let secret = self.layout.concat(pq.secret.secret_bytes(), cl.secret.secret_bytes());

        Ok(CompletedKeyExchange {
            group: self.name,
            pub_key: combined_pub_key,
            secret: RustlsSharedSecret::from(secret),
        })
    }

    fn ffdhe_group(&self) -> Option<FfdheGroup<'static>> {
        None
    }

    fn name(&self) -> NamedGroup {
        self.name
    }

    fn usable_for_version(&self, version: ProtocolVersion) -> bool {
        version == ProtocolVersion::TLSv1_3
    }
}

impl ActiveKeyExchange for ActiveHybrid {
    fn complete(self: Box<Self>, peer_pub_key: &[u8]) -> Result<RustlsSharedSecret, Error> {
        let (pq_share, cl_share) =
            self.layout.split_server_share(peer_pub_key).ok_or(INVALID_KEY_SHARE)?;
        let cl = self.classical.complete(cl_share)?;
        let pq = self.post_quantum.complete(pq_share)?;
        let secret = self.layout.concat(pq.secret_bytes(), cl.secret_bytes());
        Ok(RustlsSharedSecret::from(secret))
    }

    fn hybrid_component(&self) -> Option<(NamedGroup, &[u8])> {
        Some((self.classical.group(), self.classical.pub_key()))
    }

    fn complete_hybrid_component(
        self: Box<Self>,
        peer_pub_key: &[u8],
    ) -> Result<RustlsSharedSecret, Error> {
        self.classical.complete(peer_pub_key)
    }

    fn pub_key(&self) -> &[u8] {
        &self.combined_pub_key
    }

    fn ffdhe_group(&self) -> Option<FfdheGroup<'static>> {
        None
    }

    fn group(&self) -> NamedGroup {
        self.name
    }
}

/// Stand-alone FIPS 203 ML-KEM-768 TLS 1.3 key exchange group (`NamedGroup::MLKEM768`).
pub static MLKEM768: &dyn SupportedKxGroup = &MlKem768Group;

/// Stand-alone FIPS 203 ML-KEM-1024 TLS 1.3 key exchange group (`NamedGroup::MLKEM1024`).
pub static MLKEM1024: &dyn SupportedKxGroup = &MlKem1024Group;

/// Hybrid `X25519MLKEM768` TLS 1.3 key exchange group (`draft-ietf-tls-ecdhe-mlkem`,
/// ML-KEM-768 share first).
pub static X25519MLKEM768: &dyn SupportedKxGroup = &HybridGroup {
    classical: kx_group::X25519,
    post_quantum: MLKEM768,
    name: NamedGroup::X25519MLKEM768,
    layout: HybridLayout {
        classical_share_len: X25519_SHARE_LEN,
        post_quantum_client_share_len: MLKEM768_EK_LEN,
        post_quantum_server_share_len: MLKEM768_CT_LEN,
        post_quantum_first: true,
    },
};

/// Hybrid `secp256r1MLKEM768` TLS 1.3 key exchange group (`draft-ietf-tls-ecdhe-mlkem`,
/// classical P-256 share first).
pub static SECP256R1MLKEM768: &dyn SupportedKxGroup = &HybridGroup {
    classical: kx_group::SECP256R1,
    post_quantum: MLKEM768,
    name: NamedGroup::secp256r1MLKEM768,
    layout: HybridLayout {
        classical_share_len: SECP256R1_SHARE_LEN,
        post_quantum_client_share_len: MLKEM768_EK_LEN,
        post_quantum_server_share_len: MLKEM768_CT_LEN,
        post_quantum_first: false,
    },
};

// ---------------------------------------------------------------------------
// Blaze 4-Family Quad-Hybrid TLS 1.3 Group (`0xFE01`):
// X25519 (ECC) + ML-KEM-768 (structured lattice) +
// FrodoKEM-976 (unstructured LWE) + HQC-128 (error-correcting codes)
// ---------------------------------------------------------------------------

const QUAD_CLIENT_SHARE_LEN: usize =
    MLKEM768_EK_LEN + X25519_SHARE_LEN + FRODO976_PK_LEN + HQC128_PK_LEN;
const QUAD_SERVER_SHARE_LEN: usize =
    MLKEM768_CT_LEN + X25519_SHARE_LEN + FRODO976_CT_LEN + HQC128_CT_LEN;

#[derive(Debug)]
struct BlazeQuadHybridGroup;

struct ZeroizingFrodoSk(Box<[u8; FRODO976_SK_LEN]>);

impl Drop for ZeroizingFrodoSk {
    fn drop(&mut self) {
        zeroize_bytes(self.0.as_mut());
    }
}

struct ActiveBlazeQuadHybrid {
    x25519: Box<dyn ActiveKeyExchange>,
    mlkem_dk: MlKem768DecapKey,
    frodo_sk: ZeroizingFrodoSk,
    hqc_sk: Box<Hqc128SecretKey>,
    combined_pub_key: Vec<u8>,
}

impl SupportedKxGroup for BlazeQuadHybridGroup {
    fn start(&self) -> Result<Box<dyn ActiveKeyExchange>, Error> {
        let x25519 = kx_group::X25519.start()?;

        let mut ml_d = [0u8; 32];
        let mut ml_z = [0u8; 32];
        fill_random(&mut ml_d)?;
        fill_random(&mut ml_z)?;
        let ml_kp = MlKem768KeyPair::generate(ml_d, ml_z);
        zeroize_bytes(&mut ml_d);
        zeroize_bytes(&mut ml_z);
        let (ml_ek, mlkem_dk) = ml_kp.into_parts();

        let mut frodo_seed = [0u8; FRODO976_KEYGEN_SEED_LEN];
        fill_random(&mut frodo_seed)?;
        let mut frodo_pk = Box::new([0u8; FRODO976_PK_LEN]);
        let mut frodo_sk = Box::new([0u8; FRODO976_SK_LEN]);
        frodo_keygen_into(&frodo_seed, &mut frodo_pk, &mut frodo_sk);
        zeroize_bytes(&mut frodo_seed);

        let mut hqc_seed = [0u8; HQC128_KEYGEN_SEED_LEN];
        fill_random(&mut hqc_seed)?;
        let hqc_kp = Hqc128KeyPair::generate(&hqc_seed);
        zeroize_bytes(&mut hqc_seed);
        let hqc_pk_bytes = *hqc_kp.public_key().as_bytes();
        let hqc_sk = Box::new(
            Hqc128SecretKey::from_bytes(hqc_kp.secret_key().as_bytes())
                .map_err(|_| INVALID_KEY_SHARE)?,
        );

        let mut combined_pub_key = Vec::with_capacity(QUAD_CLIENT_SHARE_LEN);
        combined_pub_key.extend_from_slice(ml_ek.as_bytes());
        combined_pub_key.extend_from_slice(x25519.pub_key());
        combined_pub_key.extend_from_slice(frodo_pk.as_ref());
        combined_pub_key.extend_from_slice(&hqc_pk_bytes);

        Ok(Box::new(ActiveBlazeQuadHybrid {
            x25519,
            mlkem_dk,
            frodo_sk: ZeroizingFrodoSk(frodo_sk),
            hqc_sk,
            combined_pub_key,
        }))
    }

    fn start_and_complete(&self, client_share: &[u8]) -> Result<CompletedKeyExchange, Error> {
        if client_share.len() != QUAD_CLIENT_SHARE_LEN {
            return Err(INVALID_KEY_SHARE);
        }
        let (ml_ek_slice, rest) =
            client_share.split_at_checked(MLKEM768_EK_LEN).ok_or(INVALID_KEY_SHARE)?;
        let (x25519_slice, rest) =
            rest.split_at_checked(X25519_SHARE_LEN).ok_or(INVALID_KEY_SHARE)?;
        let (frodo_pk_slice, hqc_pk_slice) =
            rest.split_at_checked(FRODO976_PK_LEN).ok_or(INVALID_KEY_SHARE)?;

        let ml_ek = MlKem768EncapKey::from_bytes(ml_ek_slice).map_err(|_| INVALID_KEY_SHARE)?;
        let frodo_pk: &[u8; FRODO976_PK_LEN] =
            frodo_pk_slice.try_into().map_err(|_| INVALID_KEY_SHARE)?;
        let hqc_pk = Hqc128PublicKey::from_bytes(hqc_pk_slice).map_err(|_| INVALID_KEY_SHARE)?;

        let x_done = kx_group::X25519.start_and_complete(x25519_slice)?;

        let mut ml_m = [0u8; 32];
        fill_random(&mut ml_m)?;
        let (ml_ct, ml_ss) = ml_ek.encapsulate(ml_m);
        zeroize_bytes(&mut ml_m);

        let mut frodo_mu = [0u8; FRODO976_ENCAPS_SEED_LEN];
        fill_random(&mut frodo_mu)?;
        let mut frodo_ct = Box::new([0u8; FRODO976_CT_LEN]);
        let frodo_ss = frodo_encapsulate_ss32_into(frodo_pk, &frodo_mu, &mut frodo_ct);
        zeroize_bytes(&mut frodo_mu);

        let mut hqc_rand = [0u8; HQC128_ENCAPS_SEED_LEN];
        fill_random(&mut hqc_rand)?;
        let (hqc_ct, hqc_ss) = hqc_pk.encapsulate(&hqc_rand);
        zeroize_bytes(&mut hqc_rand);

        let mut pub_key = Vec::with_capacity(QUAD_SERVER_SHARE_LEN);
        pub_key.extend_from_slice(ml_ct.as_bytes());
        pub_key.extend_from_slice(&x_done.pub_key);
        pub_key.extend_from_slice(frodo_ct.as_ref());
        pub_key.extend_from_slice(hqc_ct.as_bytes());

        let mut secret = Vec::with_capacity(128);
        secret.extend_from_slice(ml_ss.as_bytes());
        secret.extend_from_slice(x_done.secret.secret_bytes());
        secret.extend_from_slice(frodo_ss.as_bytes());
        secret.extend_from_slice(hqc_ss.as_bytes());

        Ok(CompletedKeyExchange {
            group: BLAZE_QUAD_HYBRID_GROUP,
            pub_key,
            secret: RustlsSharedSecret::from(secret),
        })
    }

    fn ffdhe_group(&self) -> Option<FfdheGroup<'static>> {
        None
    }

    fn name(&self) -> NamedGroup {
        BLAZE_QUAD_HYBRID_GROUP
    }

    fn usable_for_version(&self, version: ProtocolVersion) -> bool {
        version == ProtocolVersion::TLSv1_3
    }
}

impl ActiveKeyExchange for ActiveBlazeQuadHybrid {
    fn complete(self: Box<Self>, peer_pub_key: &[u8]) -> Result<RustlsSharedSecret, Error> {
        if peer_pub_key.len() != QUAD_SERVER_SHARE_LEN {
            return Err(INVALID_KEY_SHARE);
        }
        let (ml_ct_slice, rest) =
            peer_pub_key.split_at_checked(MLKEM768_CT_LEN).ok_or(INVALID_KEY_SHARE)?;
        let (x25519_slice, rest) =
            rest.split_at_checked(X25519_SHARE_LEN).ok_or(INVALID_KEY_SHARE)?;
        let (frodo_ct_slice, hqc_ct_slice) =
            rest.split_at_checked(FRODO976_CT_LEN).ok_or(INVALID_KEY_SHARE)?;

        let ml_ct = MlKem768Ciphertext::from_bytes(ml_ct_slice).map_err(|_| INVALID_KEY_SHARE)?;
        let frodo_ct: &[u8; FRODO976_CT_LEN] =
            frodo_ct_slice.try_into().map_err(|_| INVALID_KEY_SHARE)?;
        let hqc_ct = Hqc128Ciphertext::from_bytes(hqc_ct_slice).map_err(|_| INVALID_KEY_SHARE)?;

        let ml_ss = self.mlkem_dk.decapsulate(&ml_ct);
        let frodo_ss = frodo_decapsulate_ss32(&self.frodo_sk.0, frodo_ct);
        let hqc_ss = self.hqc_sk.decapsulate(&hqc_ct);
        let x_ss = self.x25519.complete(x25519_slice)?;

        let mut secret = Vec::with_capacity(128);
        secret.extend_from_slice(ml_ss.as_bytes());
        secret.extend_from_slice(x_ss.secret_bytes());
        secret.extend_from_slice(frodo_ss.as_bytes());
        secret.extend_from_slice(hqc_ss.as_bytes());
        Ok(RustlsSharedSecret::from(secret))
    }

    fn pub_key(&self) -> &[u8] {
        &self.combined_pub_key
    }

    fn ffdhe_group(&self) -> Option<FfdheGroup<'static>> {
        None
    }

    fn group(&self) -> NamedGroup {
        BLAZE_QUAD_HYBRID_GROUP
    }
}

/// Blaze 4-family Quad-Hybrid TLS 1.3 key exchange group (`0xFE01`):
/// `X25519` (ECC) + `ML-KEM-768` (structured lattice) + `FrodoKEM-976` (unstructured LWE) +
/// `HQC-128` (error-correcting codes).
pub static BLAZE_QUAD_HYBRID: &dyn SupportedKxGroup = &BlazeQuadHybridGroup;

/// Default blaze post-quantum-preferred client `rustls::crypto::CryptoProvider`.
///
/// Sends `X25519MLKEM768` on flight 1 (1-RTT with public PQ servers) and advertises
/// [`BLAZE_QUAD_HYBRID`] (`0xFE01`) so Blaze servers automatically upgrade to all 4 families.
#[must_use]
pub fn default_provider() -> CryptoProvider {
    provider_with_policy(TlsPolicy::HybridPostQuantumPreferred)
}

/// Default blaze server `rustls::crypto::CryptoProvider`.
///
/// Prioritizes [`BLAZE_QUAD_HYBRID`] (`0xFE01`) first so Blaze clients automatically negotiate
/// all 4 cryptographic families (`X25519 + ML-KEM-768 + FrodoKEM-976 + HQC-128`), while still
/// serving `X25519MLKEM768` to browsers and standard clients.
#[must_use]
pub fn default_server_provider() -> CryptoProvider {
    provider_with_policy(TlsPolicy::BlazeServerQuadHybridPreferred)
}

/// Build a `rustls::crypto::CryptoProvider` configured for `policy`.
#[must_use]
pub fn provider_with_policy(policy: TlsPolicy) -> CryptoProvider {
    let base = ring::default_provider();
    let suites_256_first = vec![
        // 256-bit TLS 1.3 suites first.
        cipher_suite::TLS13_AES_256_GCM_SHA384,
        cipher_suite::TLS13_CHACHA20_POLY1305_SHA256,
        cipher_suite::TLS13_AES_128_GCM_SHA256,
        // Remaining TLS 1.2 suites (256-bit before 128-bit).
        cipher_suite::TLS_ECDHE_ECDSA_WITH_AES_256_GCM_SHA384,
        cipher_suite::TLS_ECDHE_ECDSA_WITH_CHACHA20_POLY1305_SHA256,
        cipher_suite::TLS_ECDHE_RSA_WITH_AES_256_GCM_SHA384,
        cipher_suite::TLS_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256,
        cipher_suite::TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256,
        cipher_suite::TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256,
    ];
    let suites_tls13_256_only = vec![
        cipher_suite::TLS13_AES_256_GCM_SHA384,
        cipher_suite::TLS13_CHACHA20_POLY1305_SHA256,
    ];
    match policy {
        TlsPolicy::HybridPostQuantumPreferred => CryptoProvider {
            kx_groups: vec![
                X25519MLKEM768,
                BLAZE_QUAD_HYBRID,
                SECP256R1MLKEM768,
                MLKEM768,
                MLKEM1024,
                kx_group::X25519,
                kx_group::SECP384R1,
                kx_group::SECP256R1,
            ],
            cipher_suites: suites_256_first,
            ..base
        },
        TlsPolicy::BlazeServerQuadHybridPreferred => CryptoProvider {
            kx_groups: vec![
                BLAZE_QUAD_HYBRID,
                X25519MLKEM768,
                SECP256R1MLKEM768,
                MLKEM768,
                MLKEM1024,
                kx_group::X25519,
                kx_group::SECP384R1,
                kx_group::SECP256R1,
            ],
            cipher_suites: suites_256_first,
            ..base
        },
        TlsPolicy::PostQuantumRequired => CryptoProvider {
            kx_groups: vec![
                X25519MLKEM768,
                BLAZE_QUAD_HYBRID,
                SECP256R1MLKEM768,
                MLKEM768,
                MLKEM1024,
            ],
            cipher_suites: suites_tls13_256_only,
            ..base
        },
        TlsPolicy::BlazeQuadHybridRequired => CryptoProvider {
            kx_groups: vec![BLAZE_QUAD_HYBRID],
            cipher_suites: suites_tls13_256_only,
            ..base
        },
    }
}

#[cfg(all(test, feature = "rustls"))]
mod tests {
    use rustls::CipherSuite;

    use super::*;

    #[test]
    fn x25519_mlkem768_full_key_exchange_and_hybrid_component() {
        assert_eq!(X25519MLKEM768.name(), NamedGroup::X25519MLKEM768);
        assert!(X25519MLKEM768.usable_for_version(ProtocolVersion::TLSv1_3));
        assert!(!X25519MLKEM768.usable_for_version(ProtocolVersion::TLSv1_2));

        let client = X25519MLKEM768.start().expect("client start");
        assert_eq!(client.pub_key().len(), MLKEM768_EK_LEN + X25519_SHARE_LEN);

        // Hybrid component advertises X25519 so rustls offers both shares in ClientHello.
        let (comp_group, comp_share) = client.hybrid_component().expect("hybrid component");
        assert_eq!(comp_group, NamedGroup::X25519);
        assert_eq!(comp_share.len(), X25519_SHARE_LEN);

        let server = X25519MLKEM768
            .start_and_complete(client.pub_key())
            .expect("server start_and_complete");
        assert_eq!(server.group, NamedGroup::X25519MLKEM768);
        assert_eq!(server.pub_key.len(), MLKEM768_CT_LEN + X25519_SHARE_LEN);

        let client_secret = client.complete(&server.pub_key).expect("client complete");
        assert_eq!(client_secret.secret_bytes(), server.secret.secret_bytes());
        assert_eq!(client_secret.secret_bytes().len(), 64);
    }

    #[test]
    fn secp256r1_mlkem768_and_standalone_mlkem_groups() {
        for group in [SECP256R1MLKEM768, MLKEM768, MLKEM1024] {
            let client = group.start().expect("start");
            let server = group.start_and_complete(client.pub_key()).expect("start_and_complete");
            let client_secret = client.complete(&server.pub_key).expect("complete");
            assert_eq!(client_secret.secret_bytes(), server.secret.secret_bytes());
        }
    }

    #[test]
    fn policies_enforce_expected_groups_and_256_bit_suite_priority() {
        let pref = default_provider();
        assert_eq!(pref.kx_groups.first().map(|g| g.name()), Some(NamedGroup::X25519MLKEM768));
        assert_eq!(
            pref.cipher_suites.first().map(|s| s.suite()),
            Some(CipherSuite::TLS13_AES_256_GCM_SHA384)
        );
        assert_eq!(
            pref.cipher_suites.get(1).map(|s| s.suite()),
            Some(CipherSuite::TLS13_CHACHA20_POLY1305_SHA256)
        );

        let strict = provider_with_policy(TlsPolicy::PostQuantumRequired);
        assert_eq!(strict.kx_groups.len(), 5);
        assert_eq!(strict.cipher_suites.len(), 2);
        assert_eq!(
            strict.cipher_suites.first().map(|s| s.suite()),
            Some(CipherSuite::TLS13_AES_256_GCM_SHA384)
        );
        assert_eq!(
            strict.cipher_suites.get(1).map(|s| s.suite()),
            Some(CipherSuite::TLS13_CHACHA20_POLY1305_SHA256)
        );

        let server = default_server_provider();
        assert_eq!(server.kx_groups.first().map(|g| g.name()), Some(BLAZE_QUAD_HYBRID_GROUP));

        let quad_only = provider_with_policy(TlsPolicy::BlazeQuadHybridRequired);
        assert_eq!(quad_only.kx_groups.len(), 1);
        assert_eq!(quad_only.kx_groups.first().map(|g| g.name()), Some(BLAZE_QUAD_HYBRID_GROUP));
    }

    #[test]
    fn blaze_quad_hybrid_4_family_key_exchange() {
        assert_eq!(BLAZE_QUAD_HYBRID.name(), BLAZE_QUAD_HYBRID_GROUP);
        assert!(BLAZE_QUAD_HYBRID.usable_for_version(ProtocolVersion::TLSv1_3));
        assert!(!BLAZE_QUAD_HYBRID.usable_for_version(ProtocolVersion::TLSv1_2));

        let client = BLAZE_QUAD_HYBRID.start().expect("quad client start");
        assert_eq!(client.pub_key().len(), QUAD_CLIENT_SHARE_LEN);

        let server = BLAZE_QUAD_HYBRID
            .start_and_complete(client.pub_key())
            .expect("quad server start_and_complete");
        assert_eq!(server.group, BLAZE_QUAD_HYBRID_GROUP);
        assert_eq!(server.pub_key.len(), QUAD_SERVER_SHARE_LEN);
        assert_eq!(server.secret.secret_bytes().len(), 128);

        let client_secret = client.complete(&server.pub_key).expect("quad client complete");
        assert_eq!(client_secret.secret_bytes(), server.secret.secret_bytes());
    }
}
