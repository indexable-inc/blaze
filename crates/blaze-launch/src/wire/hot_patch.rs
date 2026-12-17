//! Live hot-patch wire types and child -> parent acknowledgements (`HOT_PATCH_SCHEMA`).
//!
//! Shares the exact 4-byte big-endian length framing ([`super::split`]) and RFC 8949 core
//! deterministic CBOR encoding of [`super::run`] and [`super::tier_up`].
//!
//! - Parent -> Child commands live directly on [`super::run::Down`]:
//!   - [`super::run::Down::SlotSig`] registers the live [`FnSigHash`] per slot.
//!   - [`super::run::Down::PatchSlot`] submits an atomic single- or multi-function hot-patch
//!     transaction (`txn`, `binds`, `together`).
//!   - [`super::run::Down::UpdateBlob`] atomically updates a live comptime/shader data blob.
//! - Child -> Parent replies use the dedicated `"ph"` (patch-hot) envelope
//!   `{"id": u64, "ph": HOT_PATCH_SCHEMA, "body": {<variant>: <fields>}}` (keys strictly ordered
//!   by length then bytes: `"id"` (2) < `"ph"` (2) < `"body"` (4)), keeping `wire::run::Up`
//!   non-breaking for existing test-runner decoders while giving live `--live` / `--hot` sessions
//!   typed acknowledgements ([`HotPatchUp::HotPatchAck`], [`HotPatchUp::HotPatchRefused`],
//!   [`HotPatchUp::BlobUpdated`]).

use core::fmt;

use super::cbor::{Reader, Writer};
use super::{LONGEST_FRAME, Listed, RecordId, WireError, id, variant};
use crate::sink::Bytes;
use crate::{Slot, Txn};

/// Schema version of the live hot-patch reply envelope (`"ph"`).
pub const HOT_PATCH_SCHEMA: u32 = 1;

/// Maximum bytes carried in one [`super::run::Down::UpdateBlob`] message (8 MiB, within
/// [`LONGEST_FRAME`] = 16 MiB; Rule 18 bounded).
pub const MAX_HOT_BLOB_BYTES: usize = 8 << 20;

/// Maximum binds allowed in a single [`super::run::Down::PatchSlot`] transaction (Rule 18).
pub const MAX_PATCH_BINDS: usize = 256;

/// Deterministic 32-byte signature / ABI digest of a function slot.
///
/// Checked inside `blaze-launch-rt` before installing any hot patch: if a live edit changes a
/// function's ABI/signature hash, the child refuses loudly with [`HotPatchUp::HotPatchRefused`]
/// (`HotPatchRefuse::SigMismatch`) and leaves the running function intact (Rule 3: no fallback,
/// never crash the live process).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct FnSigHash(pub [u8; 32]);

impl FnSigHash {
    pub const ZERO: FnSigHash = FnSigHash([0u8; 32]);
}

/// Associates a declared wire `slot` with its live [`FnSigHash`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SlotSig {
    pub slot: Slot,
    pub sig_hash: FnSigHash,
}

impl Listed<'_> for SlotSig {
    fn write<O: Bytes>(&self, to: &mut Writer<'_, O>) {
        // Canonical key order: "sig" (3) < "slot" (4).
        to.map(2);
        to.text("sig");
        to.bytes(&self.sig_hash.0);
        to.text("slot");
        to.uint(u64::from(self.slot.0));
    }

    fn read(from: &mut Reader<'_>) -> Result<SlotSig, WireError> {
        from.map(2, "a SlotSig entry, a map of 2")?;
        from.key("sig")?;
        let sig_hash = FnSigHash(id(from, "a FnSigHash is 32 bytes")?);
        from.key("slot")?;
        let slot = Slot(from.uint32("a slot past the 32 bits a table has")?);
        Ok(SlotSig { slot, sig_hash })
    }
}

/// One function body replacement inside [`super::run::Down::PatchSlot`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PatchBind {
    pub slot: Slot,
    pub record: RecordId,
    pub sig_hash: FnSigHash,
}

impl Listed<'_> for PatchBind {
    fn write<O: Bytes>(&self, to: &mut Writer<'_, O>) {
        // Canonical key order: "sig" (3) < "slot" (4) < "record" (6).
        to.map(3);
        to.text("sig");
        to.bytes(&self.sig_hash.0);
        to.text("slot");
        to.uint(u64::from(self.slot.0));
        to.text("record");
        to.bytes(&self.record.0);
    }

    fn read(from: &mut Reader<'_>) -> Result<PatchBind, WireError> {
        from.map(3, "a PatchBind entry, a map of 3")?;
        from.key("sig")?;
        let sig_hash = FnSigHash(id(from, "a FnSigHash is 32 bytes")?);
        from.key("slot")?;
        let slot = Slot(from.uint32("a slot past the 32 bits a table has")?);
        from.key("record")?;
        let record = RecordId(id(from, "a record id is 32 bytes")?);
        Ok(PatchBind { slot, record, sig_hash })
    }
}

/// Typed reason a live child refused a [`super::run::Down::PatchSlot`] transaction without
/// modifying any running slot (Rule 3, Rule 19).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HotPatchRefuse {
    /// Function signature / ABI hash changed between live slot and incoming patch.
    SigMismatch { expected: FnSigHash, got: FnSigHash },
    /// Target wire slot was never declared in this process.
    SlotNotDeclared,
    /// Same slot appeared more than once in one `PatchSlot` transaction.
    DuplicateSlot,
    /// Transaction contained zero binds or exceeded [`MAX_PATCH_BINDS`].
    InvalidBatch,
    /// Target code record bytes were missing or could not be opened.
    RecordUnavailable,
    /// Target code record failed decode, unwind, or placement checks.
    RecordInvalid,
    /// JIT code area or retired-generation ring exhausted capacity.
    AreaFull,
}

impl fmt::Display for HotPatchRefuse {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            HotPatchRefuse::SigMismatch { .. } => {
                f.write_str("signature/ABI hash mismatch (live slot untouched)")
            }
            HotPatchRefuse::SlotNotDeclared => f.write_str("target slot is not declared in child"),
            HotPatchRefuse::DuplicateSlot => f.write_str("duplicate slot in hot-patch transaction"),
            HotPatchRefuse::InvalidBatch => f.write_str("empty or oversized hot-patch batch"),
            HotPatchRefuse::RecordUnavailable => f.write_str("code record bytes unavailable"),
            HotPatchRefuse::RecordInvalid => f.write_str("code record failed validation/placement"),
            HotPatchRefuse::AreaFull => f.write_str("JIT code area or retired ring is full"),
        }
    }
}

impl HotPatchRefuse {
    fn write<O: Bytes>(&self, to: &mut Writer<'_, O>) {
        match *self {
            HotPatchRefuse::SigMismatch { expected, got } => {
                // Canonical key order: "got" (3) < "expected" (8).
                variant(to, "SigMismatch", 2);
                to.text("got");
                to.bytes(&got.0);
                to.text("expected");
                to.bytes(&expected.0);
            }
            HotPatchRefuse::SlotNotDeclared => variant(to, "SlotNotDeclared", 0),
            HotPatchRefuse::DuplicateSlot => variant(to, "DuplicateSlot", 0),
            HotPatchRefuse::InvalidBatch => variant(to, "InvalidBatch", 0),
            HotPatchRefuse::RecordUnavailable => variant(to, "RecordUnavailable", 0),
            HotPatchRefuse::RecordInvalid => variant(to, "RecordInvalid", 0),
            HotPatchRefuse::AreaFull => variant(to, "AreaFull", 0),
        }
    }

    fn read(from: &mut Reader<'_>) -> Result<HotPatchRefuse, WireError> {
        from.map(1, "a HotPatchRefuse, a map of one variant")?;
        let at = from.at();
        match from.text()? {
            "SigMismatch" => {
                from.map(2, "SigMismatch, a map of 2")?;
                from.key("got")?;
                let got = FnSigHash(id(from, "a FnSigHash is 32 bytes")?);
                from.key("expected")?;
                let expected = FnSigHash(id(from, "a FnSigHash is 32 bytes")?);
                Ok(HotPatchRefuse::SigMismatch { expected, got })
            }
            "SlotNotDeclared" => {
                from.map(0, "SlotNotDeclared, a map of 0")?;
                Ok(HotPatchRefuse::SlotNotDeclared)
            }
            "DuplicateSlot" => {
                from.map(0, "DuplicateSlot, a map of 0")?;
                Ok(HotPatchRefuse::DuplicateSlot)
            }
            "InvalidBatch" => {
                from.map(0, "InvalidBatch, a map of 0")?;
                Ok(HotPatchRefuse::InvalidBatch)
            }
            "RecordUnavailable" => {
                from.map(0, "RecordUnavailable, a map of 0")?;
                Ok(HotPatchRefuse::RecordUnavailable)
            }
            "RecordInvalid" => {
                from.map(0, "RecordInvalid, a map of 0")?;
                Ok(HotPatchRefuse::RecordInvalid)
            }
            "AreaFull" => {
                from.map(0, "AreaFull, a map of 0")?;
                Ok(HotPatchRefuse::AreaFull)
            }
            _ => Err(WireError::Variant { at }),
        }
    }
}

/// Child -> Parent acknowledgements and refusals for live hot-patching and blob updates.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HotPatchUp {
    /// Transaction `txn` committed atomically as generation `generation`, patching `patched`
    /// slots and retreating `retreated` optimized callers that had inlined an edited callee.
    HotPatchAck { txn: Txn, generation: u64, patched: u32, retreated: u32 },
    /// Transaction `txn` was refused at `slot` for `reason`; zero live slots were modified.
    HotPatchRefused { txn: Txn, slot: Slot, reason: HotPatchRefuse },
    /// Live comptime/shader blob `asset_id` was swapped atomically to `generation`.
    BlobUpdated { asset_id: u64, generation: u64 },
}

/// Returns `true` iff `item` (one frame payload from [`super::split`]) carries the hot-patch
/// reply envelope (`{"id": uint, "ph": uint, "body": ...}`).
pub fn is_hot_patch_frame(item: &[u8]) -> bool {
    let Ok(mut from) = Reader::frame(item) else {
        return false;
    };
    if from.map(3, "a hot-patch reply, a map of 3").is_err() {
        return false;
    }
    if from.key("id").is_err() || from.uint().is_err() {
        return false;
    }
    from.key("ph").is_ok()
        && from.uint().is_ok()
        && from.key("body").is_ok()
        && from.map(1, "a hot-patch body, a map of one variant").is_ok()
}

impl HotPatchUp {
    /// Encodes this reply as one length-prefixed deterministic CBOR frame onto `out`.
    pub fn encode<O: Bytes>(&self, id: u64, out: &mut O) -> Result<(), WireError> {
        let start = out.as_mut_slice().len();
        out.extend_from_slice(&[0; 4]);
        let mut to = Writer::new(out);
        // Canonical envelope key order: "id" (2) < "ph" (2) < "body" (4).
        to.map(3);
        to.text("id");
        to.uint(id);
        to.text("ph");
        to.uint(u64::from(HOT_PATCH_SCHEMA));
        to.text("body");
        match *self {
            HotPatchUp::HotPatchAck { txn, generation, patched, retreated } => {
                // Canonical key order: "txn" (3) < "patched" (7) < "retreated" (9) < "generation" (10).
                variant(&mut to, "HotPatchAck", 4);
                to.text("txn");
                to.uint(txn.0);
                to.text("patched");
                to.uint(u64::from(patched));
                to.text("retreated");
                to.uint(u64::from(retreated));
                to.text("generation");
                to.uint(generation);
            }
            HotPatchUp::HotPatchRefused { txn, slot, reason } => {
                // Canonical key order: "txn" (3) < "slot" (4) < "reason" (6).
                variant(&mut to, "HotPatchRefused", 3);
                to.text("txn");
                to.uint(txn.0);
                to.text("slot");
                to.uint(u64::from(slot.0));
                to.text("reason");
                reason.write(&mut to);
            }
            HotPatchUp::BlobUpdated { asset_id, generation } => {
                // Canonical key order: "asset_id" (8) < "generation" (10).
                variant(&mut to, "BlobUpdated", 2);
                to.text("asset_id");
                to.uint(asset_id);
                to.text("generation");
                to.uint(generation);
            }
        }
        super::finish_frame(out, start, LONGEST_FRAME)
    }

    /// Decodes one hot-patch reply frame payload (from [`super::split`]).
    pub fn decode(item: &[u8]) -> Result<(u64, HotPatchUp), WireError> {
        let mut from = Reader::frame(item)?;
        from.map(3, "a hot-patch reply, a map of 3")?;
        from.key("id")?;
        let msg_id = from.uint()?;
        from.key("ph")?;
        let said = from.uint()?;
        if said != u64::from(HOT_PATCH_SCHEMA) {
            return Err(WireError::HotPatchSchema { said });
        }
        from.key("body")?;
        from.map(1, "a hot-patch body, a map of one variant")?;
        let named = from.at();
        let body = match from.text()? {
            "HotPatchAck" => {
                from.map(4, "HotPatchAck, a map of 4")?;
                from.key("txn")?;
                let txn = Txn(from.uint()?);
                from.key("patched")?;
                let patched = from.uint32("patched count fits in u32")?;
                from.key("retreated")?;
                let retreated = from.uint32("retreated count fits in u32")?;
                from.key("generation")?;
                let generation = from.uint()?;
                HotPatchUp::HotPatchAck { txn, generation, patched, retreated }
            }
            "HotPatchRefused" => {
                from.map(3, "HotPatchRefused, a map of 3")?;
                from.key("txn")?;
                let txn = Txn(from.uint()?);
                from.key("slot")?;
                let slot = Slot(from.uint32("a slot past the 32 bits a table has")?);
                from.key("reason")?;
                let reason = HotPatchRefuse::read(&mut from)?;
                HotPatchUp::HotPatchRefused { txn, slot, reason }
            }
            "BlobUpdated" => {
                from.map(2, "BlobUpdated, a map of 2")?;
                from.key("asset_id")?;
                let asset_id = from.uint()?;
                from.key("generation")?;
                let generation = from.uint()?;
                HotPatchUp::BlobUpdated { asset_id, generation }
            }
            _ => return Err(WireError::Variant { at: named }),
        };
        from.end()?;
        Ok((msg_id, body))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tests::deterministic;
    use crate::wire::split;

    #[test]
    fn hot_patch_up_round_trips_deterministically() {
        let msgs = [
            HotPatchUp::HotPatchAck { txn: Txn(1), generation: 2, patched: 3, retreated: 1 },
            HotPatchUp::HotPatchRefused {
                txn: Txn(4),
                slot: Slot(9),
                reason: HotPatchRefuse::SigMismatch {
                    expected: FnSigHash([0x11; 32]),
                    got: FnSigHash([0x22; 32]),
                },
            },
            HotPatchUp::HotPatchRefused {
                txn: Txn(5),
                slot: Slot(2),
                reason: HotPatchRefuse::SlotNotDeclared,
            },
            HotPatchUp::BlobUpdated { asset_id: 42, generation: 7 },
        ];
        for (idx, msg) in msgs.iter().enumerate() {
            let mut buf = std::vec::Vec::new();
            msg.encode(crate::wide(idx) + 1, &mut buf).expect("encode");
            let (item, took) = split(&buf).expect("split").expect("frame");
            assert_eq!(took, buf.len());
            assert!(is_hot_patch_frame(item));
            // These single-byte ids put the end of the "ph" key at offset 8.
            assert!(!is_hot_patch_frame(&item[..8]));
            assert_eq!(deterministic(item).map_err(|e| e.to_string()), Ok(()));
            assert_eq!(HotPatchUp::decode(item), Ok((crate::wide(idx) + 1, *msg)));
            for cut in 0..item.len() {
                assert!(HotPatchUp::decode(&item[..cut]).is_err());
            }
            let at = item.len();
            buf.push(0);
            assert_eq!(HotPatchUp::decode(&buf[4..]), Err(WireError::Left { at }));
        }
    }
}
