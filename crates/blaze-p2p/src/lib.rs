//! `blaze-p2p`: P2P LAN/Team `IXTP01` Content-Addressed Artifact Cache.
//!
//! Pure `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`, zero-heap-allocation,
//! zero-third-party-dependencies sans-IO core engineered for the LAN speed-of-light and silicon
//! floor:
//!
//! 1. **[`wire`] (`IXTP01` / `BZP2P1` Zero-Copy UDP Framing):** 0-RTT framed UDP packets strictly
//!    under the 1200-byte MTU (`MAX_UDP_PACKET_BYTES = 1192`) so IPv4/IPv6 never fragments:
//!    `PeerAnnounce`, `RecordHaveBloom`, `RecordWantBatch`, `RecordStatement`, `DataSlice`,
//!    `ParitySlice`, `CancelTransfer`, and `AckNack`.
//! 2. **[`fec`] (Pure `#![no_std]` GF(256) 2-Parity Reed-Solomon FEC):** Over $GF(2^8)$ modulo
//!    primitive polynomial $x^8 + x^4 + x^3 + x^2 + 1$ (`0x11d`) with XOR parity `P` and
//!    generator-weighted Vandermonde parity `Q` so up to 2 dropped UDP packets per stripe recover
//!    in **0 extra RTTs** with zero retransmissions.
//! 3. **[`bloom`] (1-RTT Split-Block BLAKE3 Bloom-Filter Delta Sync):** 64-byte cache-line-aligned
//!    blocked Bloom filter (`1024..=4096` bytes, transmitted in 1–4 UDP packets) with Kirsch-
//!    Mitzenmacher double hashing from a single BLAKE3 block compression per digest.
//! 4. **[`trust`] (Cryptographic Trust Boundary):** Every fetched `CodeRecord` MUST carry a
//!    `SignedRecordStatement` verified against an explicit `TrustedNamespacePolicy` (allowed
//!    `blaze-ed25519` publisher keys decoded once, namespace match, max byte ceiling, strict
//!    RFC 8032 Ed25519 signature check, and exact `blaze-blake3` content digest check) before
//!    minting `VerifiedArtifactBytes`. Untrusted, tampered, forged, over-limit, or cross-namespace
//!    bytes are refused loudly and never returned.
//! 5. **[`mesh`] (Speculative Multi-Peer Racing + Proactive Cancel & BDP Pacing):** Pure sans-IO
//!    `P2pMeshCore` scoring peers by EWMA RTT and loss, batching missing keys into single-flight
//!    `RecordWantBatch` frames, racing the top-2 fastest peers in isolated per-leg slots (so a
//!    Byzantine peer cannot poison an honest peer's buffer), and emitting `CancelTransfer` to
//!    losing peers the instant the winning peer completes verification.

#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(
    blaze::sans_io_core,
    blaze::std_use,
    blaze::implicit_allocator,
    blaze::process_static,
    blaze::as_cast
)]
#![forbid(unsafe_code)]

pub mod bloom;
pub mod fec;
pub mod mesh;
pub mod trust;
pub mod wire;

#[cfg(test)]
mod tests;

pub use bloom::{
    BLOOM_BLOCK_BYTES, BLOOM_DEFAULT_HASH_K, BLOOM_FRAGMENT_MAX_BYTES, BLOOM_MAX_BYTES,
    BLOOM_MAX_HASH_K, BLOOM_MIN_BYTES, BLOOM_MIN_HASH_K, BloomAssembler, BloomError,
    MAX_BLOOM_FRAGMENTS, RecordBloom,
};
pub use fec::{
    FecError, GF_PRIMITIVE_POLY, MAX_STRIPE_DATA_SLICES, PARITY_SLICE_COUNT, fec_encode_stripe,
    fec_encode_stripes, fec_recover_contiguous, fec_recover_missing, gf_add, gf_div, gf_exp,
    gf_inv, gf_mul, gf_mul2,
};
pub use mesh::{
    DEFAULT_STRIPE_DATA_SLICES, MAX_ACTION_WANT_KEYS, MAX_ACTIVE_SLOTS, MAX_OUTBOUND_ACTIONS,
    MAX_PEERS, MAX_SLOT_RECORD_BYTES, MAX_STRIPES_PER_SLOT, MeshConfig, MeshError, OutboundAction,
    P2pMeshCore, P2pPeerResponder, PeerId, PeerScore, Stats, VerifiedDelivery,
};
pub use trust::{
    MAX_NAMESPACE_LEN, MAX_STATEMENT_SIGNING_BYTES, MAX_TRUSTED_PUBLISHERS,
    RECORD_STATEMENT_DOMAIN, SignedRecordStatement, TrustError, TrustedNamespacePolicy,
    VerifiedArtifactBytes, VerifiedStatement, encode_signing_message_parts, namespace_hash,
    verify_record_bytes, verify_statement_only,
};
pub use wire::{
    AckNackFrame, AckStatus, BZP2P_MAGIC, CancelReason, CancelTransferFrame, DataSliceFrame,
    FRAME_HEADER_LEN, Frame, FrameHeader, FrameKind, IXTP_MAGIC, MAX_FRAME_PAYLOAD_BYTES,
    MAX_SLICE_DATA_BYTES, MAX_UDP_PACKET_BYTES, MAX_WANT_BATCH_KEYS, ParitySliceFrame,
    PeerAnnounceFrame, RecordHaveBloomFrame, RecordStatementFrame, RecordWantBatchFrame,
    WIRE_VERSION, WireError, decode_frame, encode_frame,
};
