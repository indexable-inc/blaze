//! Stateless QUIC Merkle-task compute shipping protocol and sans-IO cluster scheduler.
//!
//! Ships deterministic `Heads`, `Bodies`, `BZIR01`, and `SotaScc` task slices to heterogeneous
//! build fleets (`Local`, `LanMac`, `RemoteFleet`) with zero source-tree sync:
//!
//! - [`protocol`]: bounded canonical wire framing (`b"BZQC01\0\0"`), Merkle subtree blob
//!   deduplication (`HaveBlobsOffer` / `WantBlobsReply` / self-verifying `BlobChunk`),
//!   [`TaskSpec`], [`TaskResultRecord`], [`SignedSliceResponse`], [`ResponseVerifier`], and
//!   the verify-once proof type [`VerifiedSliceResponse`].
//! - [`scheduler`]: pure `#![blaze::sans_io]` [`ComputeCluster`] (aliased [`ClusterScheduler`])
//!   state machine with deterministic LPT (Largest-Processing-Time-First) scheduling, per-peer
//!   known-blob filters, bounded timeouts and straggler hedging, zero-trust verification barrier
//!   with immediate peer quarantine, and typed failure without silent fallback.
//!
//! Every owning type is allocator-free (`blaze_own::UnmanagedVec<'id, T>`, zero stored allocator)
//! and implements [`blaze_own::DropWith`] over `&blaze_own::BrandedAlloc<'id, A>` for panic-safe
//! contextual teardown. Pure `#![no_std]`, `#![forbid(unsafe_code)]`, zero `std`, zero `alloc`,
//! zero panicking unwraps or unchecked slice indexing.

#![no_std]
#![forbid(unsafe_code)]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core, blaze::std_use, blaze::implicit_allocator, blaze::process_static)]

mod unmanaged;

pub mod protocol;
pub mod scheduler;

#[cfg(test)]
mod sim_tests;

pub use protocol::{
    AUTH_TAG_LEN, AuthTag, BlobChunk, DIGEST_LEN, Digest, FRAME_HEADER_LEN, HaveBlobsOffer,
    KeyedBlake3Verifier, MAX_BLOB_BYTES, MAX_FRAME_BYTES, MAX_SLICE_TASKS, MAX_SUBTREE_BLOBS,
    ProtocolError, ResponseVerifier, SignedSliceResponse, TASK_SPEC_WIRE_LEN, TaskKind,
    TaskResultRecord, TaskSliceRequest, VerifiedSliceResponse, VerifyError, WIRE_MAGIC,
    WORKER_KEY_ID_LEN, WantBlobsReply, WireFrame, WorkerKeyId, ct_eq_32, decode_frame,
    encode_frame, sign_slice_response_keyed_blake3, verify_slice_response,
};
pub use scheduler::{
    ClusterAction, ClusterConfig, ClusterError, ClusterEvent, ClusterOutcome, ClusterPlant,
    ClusterScheduler, ClusterStats, ComputeCluster, PeerDescriptor, PeerId, PeerKind, PeerState,
    QuarantineReason, TaskSubmission,
};
