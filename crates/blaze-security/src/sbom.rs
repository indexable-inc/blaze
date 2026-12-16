//! Signed SBOM (`BZSBM01` binary + CycloneDX-compatible JSON) and Mathematical Reachability
//! Proof Engine.
//!
//! - Deterministic canonical serialization with zero timestamps and zero host paths.
//! - Ed25519 signature + BLAKE3 canonical digest verified strictly **before** any SBOM field is
//!   parsed or trusted (Rule 74 verify-once proof token [`VerifiedSbom`]).
//! - [`audit_cve`] answers CVE reachability mathematically from the signed reachable call graph:
//!   either [`CveAuditVerdict::Unreachable`] (`emitted_bytes: 0`, bound to `signed_proof_digest`)
//!   or [`CveAuditVerdict::Reachable`] with exact reconstructed call chains from root (`main`) to
//!   every matching symbol.

#![blaze::sans_io]

use core::fmt;

use bstd::brand::LinearGuard;
use bstd::cap::{Alloc, DropWith, String, Vec};

use crate::signing::{Ed25519SigningKey, Refused, VerifyingKey, ct_eq_32};

/// Magic prefix for Blaze canonical SBOM records (`BZSBM01`).
pub const SBOM_MAGIC: [u8; 7] = *b"BZSBM01";
/// Current canonical SBOM wire format version.
pub const SBOM_VERSION: u8 = 1;
/// Domain separation prefix for Ed25519 SBOM attestation signatures.
pub const SBOM_SIGN_DOMAIN: &[u8] = b"blaze-sbom-attestation-v1\0";
/// Hard upper bound on serialized SBOM bytes verified/parsed (16 MiB).
pub const MAX_SBOM_BYTES: usize = 16 * 1024 * 1024;
/// Hard upper bound on packages in one SBOM record.
pub const MAX_SBOM_PACKAGES: u32 = 65_536;
/// Hard upper bound on reachable functions in one SBOM record.
pub const MAX_SBOM_FNS: u32 = 262_144;

const NO_CALLER_SENTINEL: u32 = u32::MAX;

/// One package included in the build graph of a binary.
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub struct SbomPackage {
    pub name: String,
    pub version: String,
    pub source_digest: [u8; 32],
    pub license: String,
}

impl fmt::Debug for SbomPackage {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SbomPackage")
            .field("name", &self.name.as_str())
            .field("version", &self.version.as_str())
            .field("source_digest", &self.source_digest)
            .field("license", &self.license.as_str())
            .finish()
    }
}

impl<'a> DropWith<Alloc<'a>> for SbomPackage {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { name, version, source_digest: _, license } = self;
        name.drop_with(alloc);
        version.drop_with(alloc);
        license.drop_with(alloc);
    }
}

/// One statically reachable function emitted into the final binary, with its parent caller index
/// forming a shortest-path reachability tree rooted at entrypoints (`caller_idx == None`).
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub struct ReachableFn {
    pub def_hash: [u8; 32],
    pub crate_name: String,
    pub symbol_path: String,
    pub emitted_bytes: u32,
    pub caller_idx: Option<u32>,
}

impl fmt::Debug for ReachableFn {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ReachableFn")
            .field("def_hash", &self.def_hash)
            .field("crate_name", &self.crate_name.as_str())
            .field("symbol_path", &self.symbol_path.as_str())
            .field("emitted_bytes", &self.emitted_bytes)
            .field("caller_idx", &self.caller_idx)
            .finish()
    }
}

impl<'a> DropWith<Alloc<'a>> for ReachableFn {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { def_hash: _, crate_name, symbol_path, emitted_bytes: _, caller_idx: _ } = self;
        crate_name.drop_with(alloc);
        symbol_path.drop_with(alloc);
    }
}

/// Deterministic input used to synthesize a signed SBOM attestation (zero timestamps, zero host paths).
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub struct BuildSbomInput {
    pub binary_name: String,
    pub target_triple: String,
    pub binary_sha256: [u8; 32],
    pub packages: Vec<SbomPackage>,
    pub reachable_fns: Vec<ReachableFn>,
}

impl fmt::Debug for BuildSbomInput {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("BuildSbomInput")
            .field("binary_name", &self.binary_name.as_str())
            .field("target_triple", &self.target_triple.as_str())
            .field("binary_sha256", &self.binary_sha256)
            .field("packages", &self.packages.as_slice())
            .field("reachable_fns", &self.reachable_fns.as_slice())
            .finish()
    }
}

impl<'a> DropWith<Alloc<'a>> for BuildSbomInput {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { binary_name, target_triple, binary_sha256: _, packages, reachable_fns } = self;
        binary_name.drop_with(alloc);
        target_triple.drop_with(alloc);
        packages.drop_with_alloc_elems(alloc);
        reachable_fns.drop_with_alloc_elems(alloc);
    }
}

/// Signed SBOM attestation envelope carrying canonical `BZSBM01` bytes, their BLAKE3 digest,
/// the signer's Ed25519 public key, and the Ed25519 signature.
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub struct SignedSbomAttestation {
    pub canonical_bytes: Vec<u8>,
    pub canonical_digest: [u8; 32],
    pub signer_pubkey: [u8; 32],
    pub signature: [u8; 64],
}

impl fmt::Debug for SignedSbomAttestation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SignedSbomAttestation")
            .field("canonical_bytes_len", &self.canonical_bytes.len())
            .field("canonical_digest", &self.canonical_digest)
            .field("signer_pubkey", &self.signer_pubkey)
            .finish()
    }
}

impl<'a> DropWith<Alloc<'a>> for SignedSbomAttestation {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { canonical_bytes, canonical_digest: _, signer_pubkey: _, signature: _ } = self;
        canonical_bytes.drop_with(alloc);
    }
}

/// Proof-carrying verified SBOM minted exclusively by [`verify_attestation`] after checking
/// payload bounds, BLAKE3 digest, Ed25519 signature, and canonical `BZSBM01` structure.
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub struct VerifiedSbom {
    binary_name: String,
    target_triple: String,
    binary_sha256: [u8; 32],
    packages: Vec<SbomPackage>,
    reachable_fns: Vec<ReachableFn>,
    canonical_digest: [u8; 32],
    signer_pubkey: [u8; 32],
}

impl fmt::Debug for VerifiedSbom {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("VerifiedSbom")
            .field("binary_name", &self.binary_name.as_str())
            .field("target_triple", &self.target_triple.as_str())
            .field("binary_sha256", &self.binary_sha256)
            .field("packages", &self.packages.as_slice())
            .field("reachable_fns", &self.reachable_fns.as_slice())
            .field("canonical_digest", &self.canonical_digest)
            .field("signer_pubkey", &self.signer_pubkey)
            .finish()
    }
}

impl<'a> DropWith<Alloc<'a>> for VerifiedSbom {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self {
            binary_name,
            target_triple,
            binary_sha256: _,
            packages,
            reachable_fns,
            canonical_digest: _,
            signer_pubkey: _,
        } = self;
        binary_name.drop_with(alloc);
        target_triple.drop_with(alloc);
        packages.drop_with_alloc_elems(alloc);
        reachable_fns.drop_with_alloc_elems(alloc);
    }
}

impl VerifiedSbom {
    #[inline]
    #[must_use]
    pub fn binary_name(&self) -> &str {
        self.binary_name.as_str()
    }

    #[inline]
    #[must_use]
    pub fn target_triple(&self) -> &str {
        self.target_triple.as_str()
    }

    #[inline]
    #[must_use]
    pub const fn binary_sha256(&self) -> &[u8; 32] {
        &self.binary_sha256
    }

    #[inline]
    #[must_use]
    pub fn packages(&self) -> &[SbomPackage] {
        self.packages.as_slice()
    }

    #[inline]
    #[must_use]
    pub fn reachable_fns(&self) -> &[ReachableFn] {
        self.reachable_fns.as_slice()
    }

    #[inline]
    #[must_use]
    pub const fn canonical_digest(&self) -> [u8; 32] {
        self.canonical_digest
    }

    #[inline]
    #[must_use]
    pub const fn signer_pubkey(&self) -> &[u8; 32] {
        &self.signer_pubkey
    }
}

/// Errors refused when building/encoding a canonical SBOM.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SbomBuildError {
    TooManyPackages { count: usize },
    TooManyFunctions { count: usize },
    InvalidCallerIndex { fn_index: u32, caller_idx: u32, fn_count: u32 },
    CallerCycle { fn_index: u32 },
    PayloadTooLarge { len: usize, max: usize },
}

/// Errors refused when verifying or decoding a [`SignedSbomAttestation`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SbomVerifyError {
    PayloadTooLarge { len: usize, max: usize },
    PublicKeyMismatch,
    DigestMismatch,
    InvalidSignature(Refused),
    InvalidMagic,
    UnsupportedVersion { version: u8 },
    Truncated,
    InvalidUtf8,
    TooManyPackages { count: u32 },
    TooManyFunctions { count: u32 },
    InvalidCallerIndex { fn_index: u32, caller_idx: u32, fn_count: u32 },
    CallerCycle { fn_index: u32 },
    TrailingBytes { remaining: usize },
}

/// Mathematical reachability verdict for a CVE query against a [`VerifiedSbom`].
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub enum CveAuditVerdict {
    /// Zero matching functions exist in the binary's signed reachable function set.
    Unreachable {
        crate_present: bool,
        emitted_bytes: u32,
        signed_proof_digest: [u8; 32],
    },
    /// One or more matching functions are reachable, with exact reconstructed call chains
    /// ordered from root entrypoint (`main`) down to each vulnerable symbol.
    Reachable {
        matched_symbols: Vec<String>,
        call_chains: Vec<Vec<String>>,
    },
}

impl fmt::Debug for CveAuditVerdict {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CveAuditVerdict::Unreachable {
                crate_present,
                emitted_bytes,
                signed_proof_digest,
            } => f
                .debug_struct("Unreachable")
                .field("crate_present", crate_present)
                .field("emitted_bytes", emitted_bytes)
                .field("signed_proof_digest", signed_proof_digest)
                .finish(),
            CveAuditVerdict::Reachable { matched_symbols, call_chains } => f
                .debug_struct("Reachable")
                .field("matched_count", &matched_symbols.len())
                .field("chain_count", &call_chains.len())
                .finish(),
        }
    }
}

impl<'a> DropWith<Alloc<'a>> for CveAuditVerdict {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        match self {
            CveAuditVerdict::Unreachable {
                crate_present: _,
                emitted_bytes: _,
                signed_proof_digest: _,
            } => {}
            CveAuditVerdict::Reachable { matched_symbols, call_chains } => {
                matched_symbols.drop_with_alloc_elems(alloc);
                let mut chains = call_chains;
                while let Some(chain) = chains.pop() {
                    chain.drop_with_alloc_elems(alloc);
                }
                chains.drop_with(alloc);
            }
        }
    }
}

fn validate_caller_graph(fns: &[ReachableFn]) -> Result<(), (u32, Option<u32>)>
using alloc: Alloc<'_>
{
    const UNVISITED: u8 = 0;
    const VISITING: u8 = 1;
    const ACYCLIC: u8 = 2;
    let cap = alloc;
    let mut state = LinearGuard::new(Vec::<u8>::new(), |v| v.drop_with(cap));
    let mut path = LinearGuard::new(Vec::<usize>::new(), |v| v.drop_with(cap));
    let fn_count = u32::try_from(fns.len()).expect("fn count fits u32");
    for (idx, f) in fns.iter().enumerate() {
        if let Some(caller) = f.caller_idx {
            if caller >= fn_count {
                return Err((u32::try_from(idx).expect("fn index fits u32"), Some(caller)));
            }
        }
        state.push(UNVISITED);
    }
    // Each node enters and leaves the path at most once, even across shared tails.
    for idx in 0..fns.len() {
        let mut cur = idx;
        while state.as_slice()[cur] != ACYCLIC {
            if state.as_slice()[cur] == VISITING {
                return Err((u32::try_from(idx).expect("fn index fits u32"), None));
            }
            state.as_mut_slice()[cur] = VISITING;
            path.push(cur);
            match fns[cur].caller_idx {
                Some(parent) => cur = usize::try_from(parent).expect("parent fits usize"),
                None => break,
            }
        }
        while let Some(node) = path.pop() {
            state.as_mut_slice()[node] = ACYCLIC;
        }
    }
    Ok(())
}

fn push_u32(out: &mut Vec<u8>, v: u32) using alloc: Alloc<'_> {
    out.extend_from_slice(&v.to_le_bytes());
}

fn push_str(out: &mut Vec<u8>, s: &str) using alloc: Alloc<'_> {
    let len = u32::try_from(s.len()).expect("str length fits u32");
    push_u32(out, len);
    out.extend_from_slice(s.as_bytes());
}

/// Serializes `input` into the deterministic canonical `BZSBM01` binary format.
///
/// Packages and reachable functions are canonically sorted (with `caller_idx` remapped across the
/// canonical permutation) so identical build graphs always emit byte-identical output.
pub fn encode_canonical_sbom(input: &BuildSbomInput) -> Result<Vec<u8>, SbomBuildError>
using alloc: Alloc<'_>
{
    let cap = alloc;
    let pkg_count = input.packages.len();
    if pkg_count > usize::try_from(MAX_SBOM_PACKAGES).expect("u32 fits usize") {
        return Err(SbomBuildError::TooManyPackages { count: pkg_count });
    }
    let fn_count = input.reachable_fns.len();
    if fn_count > usize::try_from(MAX_SBOM_FNS).expect("u32 fits usize") {
        return Err(SbomBuildError::TooManyFunctions { count: fn_count });
    }

    if let Err((fn_index, bad_caller)) = validate_caller_graph(input.reachable_fns.as_slice()) {
        return match bad_caller {
            Some(caller_idx) => Err(SbomBuildError::InvalidCallerIndex {
                fn_index,
                caller_idx,
                fn_count: u32::try_from(fn_count).expect("fn_count fits u32"),
            }),
            None => Err(SbomBuildError::CallerCycle { fn_index }),
        };
    }

    // Canonical package permutation.
    let mut pkg_order = LinearGuard::new(Vec::<usize>::new(), |v| v.drop_with(cap));
    for i in 0..pkg_count {
        pkg_order.push(i);
    }
    let pkgs = input.packages.as_slice();
    pkg_order.as_mut_slice().sort_by(|&a, &b| {
        pkgs[a]
            .name
            .as_str()
            .cmp(pkgs[b].name.as_str())
            .then_with(|| pkgs[a].version.as_str().cmp(pkgs[b].version.as_str()))
            .then_with(|| pkgs[a].source_digest.cmp(&pkgs[b].source_digest))
            .then_with(|| pkgs[a].license.as_str().cmp(pkgs[b].license.as_str()))
    });

    // Canonical reachable function permutation + inverse index map for `caller_idx`.
    let mut fn_order = LinearGuard::new(Vec::<usize>::new(), |v| v.drop_with(cap));
    for i in 0..fn_count {
        fn_order.push(i);
    }
    let fns = input.reachable_fns.as_slice();
    fn_order.as_mut_slice().sort_by(|&a, &b| {
        fns[a]
            .crate_name
            .as_str()
            .cmp(fns[b].crate_name.as_str())
            .then_with(|| fns[a].symbol_path.as_str().cmp(fns[b].symbol_path.as_str()))
            .then_with(|| fns[a].def_hash.cmp(&fns[b].def_hash))
            .then_with(|| fns[a].emitted_bytes.cmp(&fns[b].emitted_bytes))
    });

    let mut old_to_new = LinearGuard::new(Vec::<u32>::new(), |v| v.drop_with(cap));
    for _ in 0..fn_count {
        old_to_new.push(0);
    }
    for (new_idx, &old_idx) in fn_order.as_slice().iter().enumerate() {
        old_to_new.as_mut_slice()[old_idx] = u32::try_from(new_idx).expect("new_idx fits u32");
    }

    let mut out = LinearGuard::new(Vec::<u8>::new(), |v| v.drop_with(cap));
    out.extend_from_slice(&SBOM_MAGIC);
    out.push(SBOM_VERSION);
    push_str(&mut out, input.binary_name.as_str());
    push_str(&mut out, input.target_triple.as_str());
    out.extend_from_slice(&input.binary_sha256);

    push_u32(&mut out, u32::try_from(pkg_count).expect("pkg_count fits u32"));
    for &idx in pkg_order.as_slice() {
        let p = &pkgs[idx];
        push_str(&mut out, p.name.as_str());
        push_str(&mut out, p.version.as_str());
        out.extend_from_slice(&p.source_digest);
        push_str(&mut out, p.license.as_str());
    }

    push_u32(&mut out, u32::try_from(fn_count).expect("fn_count fits u32"));
    for &old_idx in fn_order.as_slice() {
        let f = &fns[old_idx];
        out.extend_from_slice(&f.def_hash);
        push_str(&mut out, f.crate_name.as_str());
        push_str(&mut out, f.symbol_path.as_str());
        push_u32(&mut out, f.emitted_bytes);
        let remapped_caller = match f.caller_idx {
            Some(old_parent) => {
                old_to_new.as_slice()[usize::try_from(old_parent).expect("parent fits usize")]
            }
            None => NO_CALLER_SENTINEL,
        };
        push_u32(&mut out, remapped_caller);
    }

    if out.len() > MAX_SBOM_BYTES {
        return Err(SbomBuildError::PayloadTooLarge { len: out.len(), max: MAX_SBOM_BYTES });
    }

    Ok(LinearGuard::dismiss(out))
}

/// Encodes `input` into canonical `BZSBM01`, computes its BLAKE3 digest, and signs it with
/// `signing_key` using domain-separated Ed25519.
pub fn sign_sbom(
    input: &BuildSbomInput,
    signing_key: &Ed25519SigningKey,
) -> Result<SignedSbomAttestation, SbomBuildError>
using alloc: Alloc<'_>
{
    let canonical_bytes = encode_canonical_sbom(input)?;
    let canonical_digest = blaze_blake3::hash(canonical_bytes.as_slice());
    let signature = signing_key.sign_parts(&[
        SBOM_SIGN_DOMAIN,
        &canonical_digest,
        canonical_bytes.as_slice(),
    ]);
    Ok(SignedSbomAttestation {
        canonical_bytes,
        canonical_digest,
        signer_pubkey: *signing_key.public_key(),
        signature,
    })
}

struct Cursor<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Cursor<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    fn remaining(&self) -> usize {
        self.bytes.len().saturating_sub(self.pos)
    }

    fn take_exact<const N: usize>(&mut self) -> Result<[u8; N], SbomVerifyError> {
        let end = self.pos.checked_add(N).ok_or(SbomVerifyError::Truncated)?;
        let slice = self.bytes.get(self.pos..end).ok_or(SbomVerifyError::Truncated)?;
        self.pos = end;
        slice.try_into().map_err(|_| SbomVerifyError::Truncated)
    }

    fn take_u8(&mut self) -> Result<u8, SbomVerifyError> {
        let [b] = self.take_exact::<1>()?;
        Ok(b)
    }

    fn take_u32(&mut self) -> Result<u32, SbomVerifyError> {
        Ok(u32::from_le_bytes(self.take_exact::<4>()?))
    }

    fn take_str(&mut self) -> Result<String, SbomVerifyError> using alloc: Alloc<'_> {
        let len = usize::try_from(self.take_u32()?).map_err(|_| SbomVerifyError::Truncated)?;
        let end = self.pos.checked_add(len).ok_or(SbomVerifyError::Truncated)?;
        let slice = self.bytes.get(self.pos..end).ok_or(SbomVerifyError::Truncated)?;
        self.pos = end;
        let text = core::str::from_utf8(slice).map_err(|_| SbomVerifyError::InvalidUtf8)?;
        Ok(String::from_str(text))
    }
}

/// Verifies `attestation` against `public_key` **before** parsing or trusting any SBOM field:
/// 1. Enforces [`MAX_SBOM_BYTES`].
/// 2. Checks `attestation.signer_pubkey == *public_key`.
/// 3. Recomputes BLAKE3 over `canonical_bytes` and checks equality with `canonical_digest`.
/// 4. Strictly verifies the Ed25519 signature via [`VerifyingKey::decode`] + `verify_parts`.
/// 5. Decodes and validates the canonical `BZSBM01` binary record (header, counts, UTF-8,
///    `caller_idx` bounds, acyclicity, and zero trailing bytes).
pub fn verify_attestation(
    public_key: &[u8; 32],
    attestation: &SignedSbomAttestation,
) -> Result<VerifiedSbom, SbomVerifyError>
using alloc: Alloc<'_>
{
    let cap = alloc;
    let payload = attestation.canonical_bytes.as_slice();
    if payload.len() > MAX_SBOM_BYTES {
        return Err(SbomVerifyError::PayloadTooLarge { len: payload.len(), max: MAX_SBOM_BYTES });
    }
    if !ct_eq_32(&attestation.signer_pubkey, public_key) {
        return Err(SbomVerifyError::PublicKeyMismatch);
    }
    let computed_digest = blaze_blake3::hash(payload);
    if !ct_eq_32(&computed_digest, &attestation.canonical_digest) {
        return Err(SbomVerifyError::DigestMismatch);
    }
    let vk = VerifyingKey::decode(public_key).map_err(SbomVerifyError::InvalidSignature)?;
    vk.verify_parts(
        &[SBOM_SIGN_DOMAIN, &attestation.canonical_digest, payload],
        &attestation.signature,
    )
    .map_err(SbomVerifyError::InvalidSignature)?;

    // Cryptographic authenticity is now proven; parse `BZSBM01` strictly.
    let mut cur = Cursor::new(payload);
    let magic = cur.take_exact::<7>()?;
    if magic != SBOM_MAGIC {
        return Err(SbomVerifyError::InvalidMagic);
    }
    let version = cur.take_u8()?;
    if version != SBOM_VERSION {
        return Err(SbomVerifyError::UnsupportedVersion { version });
    }

    let binary_name = LinearGuard::new(cur.take_str()?, |s| s.drop_with(cap));
    let target_triple = LinearGuard::new(cur.take_str()?, |s| s.drop_with(cap));
    let binary_sha256 = cur.take_exact::<32>()?;

    let pkg_count = cur.take_u32()?;
    if pkg_count > MAX_SBOM_PACKAGES {
        return Err(SbomVerifyError::TooManyPackages { count: pkg_count });
    }
    let mut packages = LinearGuard::new(Vec::<SbomPackage>::new(), |v| {
        v.drop_with_alloc_elems(cap);
    });
    for _ in 0..pkg_count {
        let name = LinearGuard::new(cur.take_str()?, |s| s.drop_with(cap));
        let version_str = LinearGuard::new(cur.take_str()?, |s| s.drop_with(cap));
        let source_digest = cur.take_exact::<32>()?;
        let license = LinearGuard::new(cur.take_str()?, |s| s.drop_with(cap));
        packages.push(SbomPackage {
            name: LinearGuard::dismiss(name),
            version: LinearGuard::dismiss(version_str),
            source_digest,
            license: LinearGuard::dismiss(license),
        });
    }

    let fn_count = cur.take_u32()?;
    if fn_count > MAX_SBOM_FNS {
        return Err(SbomVerifyError::TooManyFunctions { count: fn_count });
    }
    let mut reachable_fns = LinearGuard::new(Vec::<ReachableFn>::new(), |v| {
        v.drop_with_alloc_elems(cap);
    });
    for _ in 0..fn_count {
        let def_hash = cur.take_exact::<32>()?;
        let crate_name = LinearGuard::new(cur.take_str()?, |s| s.drop_with(cap));
        let symbol_path = LinearGuard::new(cur.take_str()?, |s| s.drop_with(cap));
        let emitted_bytes = cur.take_u32()?;
        let caller_raw = cur.take_u32()?;
        let caller_idx = if caller_raw == NO_CALLER_SENTINEL { None } else { Some(caller_raw) };
        reachable_fns.push(ReachableFn {
            def_hash,
            crate_name: LinearGuard::dismiss(crate_name),
            symbol_path: LinearGuard::dismiss(symbol_path),
            emitted_bytes,
            caller_idx,
        });
    }

    if cur.remaining() != 0 {
        return Err(SbomVerifyError::TrailingBytes { remaining: cur.remaining() });
    }

    if let Err((fn_index, bad_caller)) = validate_caller_graph(reachable_fns.as_slice()) {
        return match bad_caller {
            Some(caller_idx) => {
                Err(SbomVerifyError::InvalidCallerIndex { fn_index, caller_idx, fn_count })
            }
            None => Err(SbomVerifyError::CallerCycle { fn_index }),
        };
    }

    Ok(VerifiedSbom {
        binary_name: LinearGuard::dismiss(binary_name),
        target_triple: LinearGuard::dismiss(target_triple),
        binary_sha256,
        packages: LinearGuard::dismiss(packages),
        reachable_fns: LinearGuard::dismiss(reachable_fns),
        canonical_digest: attestation.canonical_digest,
        signer_pubkey: attestation.signer_pubkey,
    })
}

/// Audits a [`VerifiedSbom`] for reachability of `target_crate` functions matching
/// `target_symbol_prefix`.
///
/// - When zero reachable functions match, returns [`CveAuditVerdict::Unreachable`] with
///   `emitted_bytes: 0` and the SBOM's signed BLAKE3 `signed_proof_digest`.
/// - When one or more reachable functions match, reconstructs the exact call chain from the
///   root entrypoint (`caller_idx == None`, e.g. `main`) down to each vulnerable function.
pub fn audit_cve(
    verified_sbom: &VerifiedSbom,
    target_crate: &str,
    target_symbol_prefix: &str,
) -> CveAuditVerdict
using alloc: Alloc<'_>
{
    let cap = alloc;
    let fns = verified_sbom.reachable_fns();

    let mut matched_indices = LinearGuard::new(Vec::<usize>::new(), |v| v.drop_with(cap));
    for (idx, f) in fns.iter().enumerate() {
        if f.crate_name.as_str() == target_crate
            && f.symbol_path.as_str().starts_with(target_symbol_prefix)
        {
            matched_indices.push(idx);
        }
    }

    if matched_indices.is_empty() {
        let crate_present = verified_sbom
            .packages()
            .iter()
            .any(|p| p.name.as_str() == target_crate)
            || fns.iter().any(|f| f.crate_name.as_str() == target_crate);
        return CveAuditVerdict::Unreachable {
            crate_present,
            emitted_bytes: 0,
            signed_proof_digest: verified_sbom.canonical_digest(),
        };
    }

    let mut matched_symbols = LinearGuard::new(Vec::<String>::new(), |v| {
        v.drop_with_alloc_elems(cap);
    });
    let mut call_chains = LinearGuard::new(Vec::<Vec<String>>::new(), |mut v| {
        while let Some(chain) = v.pop() {
            chain.drop_with_alloc_elems(cap);
        }
        v.drop_with(cap);
    });

    for &start_idx in matched_indices.as_slice() {
        matched_symbols.push(String::from_str(fns[start_idx].symbol_path.as_str()));

        // Walk caller_idx upward from matched function to root entrypoint (`caller_idx == None`).
        let mut rev_indices = LinearGuard::new(Vec::<usize>::new(), |v| v.drop_with(cap));
        let mut cur = Some(start_idx);
        let mut guard_steps = 0usize;
        while let Some(idx) = cur {
            rev_indices.push(idx);
            guard_steps += 1;
            if guard_steps > fns.len() {
                break;
            }
            cur = fns[idx].caller_idx.map(|p| usize::try_from(p).expect("caller fits usize"));
        }

        // Reverse into root -> ... -> vulnerable symbol order.
        let mut chain = LinearGuard::new(Vec::<String>::new(), |v| {
            v.drop_with_alloc_elems(cap);
        });
        let mut i = rev_indices.len();
        while i > 0 {
            i -= 1;
            let fn_idx = rev_indices.as_slice()[i];
            chain.push(String::from_str(fns[fn_idx].symbol_path.as_str()));
        }
        call_chains.push(LinearGuard::dismiss(chain));
    }

    CveAuditVerdict::Reachable {
        matched_symbols: LinearGuard::dismiss(matched_symbols),
        call_chains: LinearGuard::dismiss(call_chains),
    }
}

const HEX_UPPER: &[u8; 16] = b"0123456789ABCDEF";

/// Percent-encode a PURL component (RFC 3986 unreserved bytes pass through verbatim;
/// delimiters, whitespace, and control bytes are encoded as `%XX`).
fn push_purl_component(out: &mut String, s: &str) using alloc: Alloc<'_> {
    let mut encoded = [b'%', 0, 0];
    for &b in s.as_bytes() {
        if b.is_ascii_alphanumeric() || matches!(b, b'-' | b'.' | b'_' | b'~') {
            out.push(char::from(b));
        } else {
            encoded[1] = HEX_UPPER[usize::from(b >> 4)];
            encoded[2] = HEX_UPPER[usize::from(b & 0x0f)];
            let pct = core::str::from_utf8(&encoded).expect("ASCII percent-encoding is valid UTF-8");
            out.push_str(pct);
        }
    }
}

const HEX_LOWER: &[u8; 16] = b"0123456789abcdef";

fn push_hex_lower(out: &mut String, bytes: &[u8]) using alloc: Alloc<'_> {
    let mut pair = [0u8; 2];
    for &b in bytes {
        pair[0] = HEX_LOWER[usize::from(b >> 4)];
        pair[1] = HEX_LOWER[usize::from(b & 0x0f)];
        let s = core::str::from_utf8(&pair).expect("ASCII hex digits are valid UTF-8");
        out.push_str(s);
    }
}

fn push_u32_dec(out: &mut String, mut n: u32) using alloc: Alloc<'_> {
    if n == 0 {
        out.push('0');
        return;
    }
    let mut digits = [0u8; 10];
    let mut len = 0usize;
    while n > 0 {
        let d = u8::try_from(n % 10).expect("digit fits u8");
        digits[len] = b'0' + d;
        len += 1;
        n /= 10;
    }
    let mut i = len;
    while i > 0 {
        i -= 1;
        out.push(char::from(digits[i]));
    }
}

fn push_json_str(out: &mut String, text: &str) using alloc: Alloc<'_> {
    out.push('"');
    for ch in text.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if u32::from(c) < 0x20 => {
                let code = u8::try_from(u32::from(c)).expect("control char fits u8");
                out.push_str("\\u00");
                push_hex_lower(out, &[code]);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

/// Emits a deterministic CycloneDX 1.5 compatible JSON SBOM document from a [`VerifiedSbom`].
///
/// Contains zero timestamps and zero host filesystem paths, so two builds of the same binary
/// emit byte-for-byte identical JSON.
pub fn emit_cyclonedx_json(sbom: &VerifiedSbom) -> String using alloc: Alloc<'_> {
    let cap = alloc;
    let mut out = LinearGuard::new(String::new(), |s| s.drop_with(cap));
    out.push_str("{\"bomFormat\":\"CycloneDX\",\"specVersion\":\"1.5\",\"version\":1,\"metadata\":{\"component\":{\"type\":\"application\",\"name\":");
    push_json_str(&mut out, sbom.binary_name());
    out.push_str(",\"hashes\":[{\"alg\":\"SHA-256\",\"content\":\"");
    push_hex_lower(&mut out, sbom.binary_sha256());
    out.push_str("\"}],\"properties\":[{\"name\":\"blaze:target_triple\",\"value\":");
    push_json_str(&mut out, sbom.target_triple());
    out.push_str("},{\"name\":\"blaze:sbom_digest_blake3\",\"value\":\"");
    push_hex_lower(&mut out, &sbom.canonical_digest());
    out.push_str("\"},{\"name\":\"blaze:signer_pubkey_ed25519\",\"value\":\"");
    push_hex_lower(&mut out, sbom.signer_pubkey());
    out.push_str("\"}]}},\"components\":[");

    for (i, pkg) in sbom.packages().iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str("{\"type\":\"library\",\"name\":");
        push_json_str(&mut out, pkg.name.as_str());
        out.push_str(",\"version\":");
        push_json_str(&mut out, pkg.version.as_str());
        out.push_str(",\"purl\":");
        let mut purl_inner = LinearGuard::new(String::new(), |s| s.drop_with(cap));
        purl_inner.push_str("pkg:cargo/");
        push_purl_component(&mut purl_inner, pkg.name.as_str());
        purl_inner.push('@');
        push_purl_component(&mut purl_inner, pkg.version.as_str());
        push_json_str(&mut out, purl_inner.as_str());
        out.push_str(",\"hashes\":[{\"alg\":\"BLAKE3\",\"content\":\"");
        push_hex_lower(&mut out, &pkg.source_digest);
        out.push_str("\"}],\"licenses\":[{\"license\":{\"id\":");
        push_json_str(&mut out, pkg.license.as_str());
        out.push_str("}}]}");
    }

    out.push_str("],\"properties\":[{\"name\":\"blaze:reachable_functions\",\"value\":\"");
    push_u32_dec(
        &mut out,
        u32::try_from(sbom.reachable_fns().len()).expect("reachable fn count fits u32"),
    );
    out.push_str("\"}],\"blazeReachability\":[");

    for (i, f) in sbom.reachable_fns().iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str("{\"crate\":");
        push_json_str(&mut out, f.crate_name.as_str());
        out.push_str(",\"symbol\":");
        push_json_str(&mut out, f.symbol_path.as_str());
        out.push_str(",\"defHash\":\"");
        push_hex_lower(&mut out, &f.def_hash);
        out.push_str("\",\"emittedBytes\":");
        push_u32_dec(&mut out, f.emitted_bytes);
        out.push_str(",\"callerIdx\":");
        match f.caller_idx {
            Some(idx) => push_u32_dec(&mut out, idx),
            None => out.push_str("null"),
        }
        out.push('}');
    }

    out.push_str("]}");
    LinearGuard::dismiss(out)
}
