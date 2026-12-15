//! Shared Tier-0 worker requests and compilation identity encoding.

use blaze_ids::Hasher;
use blaze_ladder::body_ids::{LocalEnclosers, Order};
use blaze_own::{SharedAlloc, Vec};

use crate::code_pool::{CompileRequest, WorkerVerify};

/// Baseline jobs carry the caller's proof and verification decision, without
/// a separate LIR key or a cross-process code flight.
pub(crate) fn baseline_request<G>(
    row: usize,
    symbol: [u8; 32],
    order: Order,
    proof: G,
    name: Vec<u8, SharedAlloc<'static>>,
    enclosers: LocalEnclosers,
    verify: WorkerVerify,
) -> CompileRequest<G> {
    CompileRequest { row, symbol, order, proof, name, enclosers, lir_key_spec: None, verify, code_flight: None }
}

/// Keep each caller's existing BLAKE3 domain while sharing its byte encoding.
pub(crate) trait DigestSink {
    fn feed(&mut self, bytes: &[u8]);
}

impl DigestSink for Hasher {
    fn feed(&mut self, bytes: &[u8]) {
        self.update(bytes);
    }
}

impl DigestSink for blaze_blake3::Hasher {
    fn feed(&mut self, bytes: &[u8]) {
        self.update(bytes);
    }
}

/// A presence byte followed by the raw digest, without a length prefix.
pub(crate) fn optional_digest(hash: &mut impl DigestSink, digest: Option<[u8; 32]>) {
    hash.feed(&[u8::from(digest.is_some())]);
    if let Some(bytes) = digest {
        hash.feed(&bytes);
    }
}
