//! Non-blocking background opt tier-up wire protocol (`TIER_UP_SCHEMA`).
//!
//! Shares the exact 4-byte big-endian length framing ([`super::split`]) and RFC 8949 core
//! deterministic CBOR encoding of [`super::run`], distinguished at the second envelope key (`"tu"`
//! instead of `"run"` or `"body"`) so existing run-wire peers never misread a tier-up frame and
//! opt in explicitly via [`TierUpDown::Enable`].
//!
//! Envelope: `{"id": u64, "tu": TIER_UP_SCHEMA, "body": {<variant>: <fields>}}` (keys ordered by
//! byte length then lexicographically: `"id"` (2) < `"tu"` (2) < `"body"` (4)).
//!
//! - Child -> Parent: [`TierUpUp::Request`] notifies the parent that a hot `-O0` function reached
//!   [`TIER_UP_CALL_THRESHOLD`] calls; the child never blocks waiting for a reply and continues
//!   executing `-O0` code until the parent delivers optimized opt code.
//! - Parent -> Child: [`TierUpDown::Enable`] opts a child into tiered JIT-on-call with bounded
//!   parameters; [`TierUpDown::Ready`] delivers a verified opt `CodeRecord` (plus optional
//!   source-position values) for live atomic slot-word hot-swap into the hot code region.

use core::alloc::Allocator;

use blaze_own::Vec;

use super::cbor::Reader;
use super::run::Symbol;
use super::{LONGEST_FRAME, RecordId, WireError, id};
use crate::Slot;

/// Schema version of the background opt tier-up and mid-loop OSR wire.
pub const TIER_UP_SCHEMA: u32 = 3;

/// Maximum 3-bit OSR urgency (`0..=7`, matching V8's `osr_urgency > loop_depth` gating).
pub const OSR_URGENCY_MAX: u8 = 7;

/// Default call count at which a `-O0` JIT'd function queues a non-blocking opt tier-up.
pub const TIER_UP_CALL_THRESHOLD: u32 = 64;

/// Hard bound on concurrent in-flight background opt tier-up compilations (Rule 18).
pub const MAX_INFLIGHT_TIERUP: usize = 32;

/// Hard bound on `(slot: u32, calls: u32)` entries carried in one [`TierUpUp::Heat`] frame (Rule 18).
pub const MAX_HEAT_ENTRIES: usize = 16_384;

/// Byte length of one packed `(slot: u32, calls: u32)` entry in [`TierUpUp::Heat`].
pub const HEAT_ENTRY_LEN: usize = 8;

/// Hard byte bound on [`TierUpUp::Heat::entries`].
pub const MAX_HEAT_BYTES: usize = MAX_HEAT_ENTRIES * HEAT_ENTRY_LEN;

const UNSIGNED: u8 = 0;
const BYTES: u8 = 2;
const TEXT: u8 = 3;
const MAP: u8 = 5;

/// Non-blocking child -> parent request to compile a hot function at the opt optimizing tier.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TierUpRequest {
    pub slot: Slot,
    pub symbol: Symbol,
}

/// Parent -> child delivery of a compiled opt `CodeRecord` ready for atomic slot-word swap.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TierUpReady<'a> {
    pub slot: Slot,
    pub symbol: Symbol,
    pub record: RecordId,
    pub code_record: &'a [u8],
    pub values: &'a [u8],
}

/// Messages sent from the running child launcher to the parent over descriptor 3.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TierUpUp<'a> {
    Request(TierUpRequest),
    /// Real observed call counts `(slot: u32 LE, calls: u32 LE)` flushed on child exit so
    /// persisted `BPG1` ranks truly hot functions accurately instead of flat cold weights.
    Heat { entries: &'a [u8] },
    /// Non-blocking mid-loop OSR request for loop header index `header` of hot function `slot`
    /// (`loop_depth`: 0 = outermost loop; `urgency`: 3-bit `0..=7`).
    OsrRequest {
        slot: Slot,
        symbol: Symbol,
        header: u32,
        loop_depth: u8,
        urgency: u8,
    },
}

/// Decodes packed little-endian `(Slot, calls)` pairs from [`TierUpUp::Heat::entries`].
pub fn iter_heat_entries(entries: &[u8]) -> impl Iterator<Item = (Slot, u32)> + '_ {
    entries.chunks_exact(HEAT_ENTRY_LEN).map(|chunk| {
        let slot = u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
        let calls = u32::from_le_bytes([chunk[4], chunk[5], chunk[6], chunk[7]]);
        (Slot(slot), calls)
    })
}

/// Messages sent from the parent to the running child launcher over descriptor 3.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TierUpDown<'a> {
    /// Enables tiered JIT-on-call in the child with bounded threshold and inflight limit.
    Enable { threshold: u32, max_inflight: u32 },
    /// Delivers opt machine code for live atomic promotion of `slot`.
    Ready(TierUpReady<'a>),
    /// Declines opt promotion for `slot` so the child frees its `MAX_INFLIGHT_TIERUP` slot
    /// instead of leaking capacity when optimization fails or is ineligible.
    Skip { slot: Slot, symbol: Symbol },
    /// Delivers an opt-compiled OSR loop-entry variant for `(slot, header)` to register in the
    /// runtime `OsrRegistry` and arm `blaze_poll_page` (`PROT_NONE`).
    OsrReady {
        slot: Slot,
        symbol: Symbol,
        header: u32,
        record: RecordId,
        code_record: &'a [u8],
        values: &'a [u8],
    },
}

/// Returns `true` iff `item` (the payload of one frame returned by [`super::split`]) carries the
/// tier-up envelope (`{"id": uint, "tu": uint, "body": ...}`).
///
/// Ordinary run-wire frames (`{"id", "run", "body"}`) and patch-protocol frames
/// (`{"id", "body", "schema"}`) always return `false`.
pub fn is_tier_up_frame(item: &[u8]) -> bool {
    let mut from = Reader::new(item);
    if from.map(3, "a tier-up message, a map of 3").is_err() {
        return false;
    }
    if from.key("id").is_err() || from.uint().is_err() {
        return false;
    }
    from.key("tu").is_ok()
}

struct BufWriter<'a, A: Allocator> {
    out: &'a mut Vec<u8, A>,
}

impl<'a, A: Allocator> BufWriter<'a, A> {
    fn new(out: &'a mut Vec<u8, A>) -> BufWriter<'a, A> {
        BufWriter { out }
    }

    fn head(&mut self, major: u8, value: u64) {
        let major_bits = major << 5;
        let be = value.to_be_bytes();
        if value < 24 {
            self.out.push(major_bits | be[7]);
        } else if value <= 0xff {
            self.out.push(major_bits | 24);
            self.out.push(be[7]);
        } else if value <= 0xffff {
            self.out.push(major_bits | 25);
            self.out.extend_from_slice(&be[6..8]);
        } else if value <= 0xffff_ffff {
            self.out.push(major_bits | 26);
            self.out.extend_from_slice(&be[4..8]);
        } else {
            self.out.push(major_bits | 27);
            self.out.extend_from_slice(&be);
        }
    }

    fn uint(&mut self, value: u64) {
        self.head(UNSIGNED, value);
    }

    fn bytes(&mut self, bytes: &[u8]) {
        let len = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
        self.head(BYTES, len);
        self.out.extend_from_slice(bytes);
    }

    fn text(&mut self, text: &str) {
        let len = u64::try_from(text.len()).unwrap_or(u64::MAX);
        self.head(TEXT, len);
        self.out.extend_from_slice(text.as_bytes());
    }

    fn map(&mut self, entries: usize) {
        let len = u64::try_from(entries).unwrap_or(u64::MAX);
        self.head(MAP, len);
    }

    fn variant(&mut self, name: &str, fields: usize) {
        self.map(1);
        self.text(name);
        self.map(fields);
    }
}

fn tier_up_frame<A: Allocator>(
    id: u64,
    out: &mut Vec<u8, A>,
    body: impl FnOnce(&mut BufWriter<'_, A>),
) -> Result<(), WireError> {
    let start = out.len();
    out.extend_from_slice(&[0; 4]);
    let mut to = BufWriter::new(out);
    to.map(3);
    to.text("id");
    to.uint(id);
    to.text("tu");
    to.uint(u64::from(TIER_UP_SCHEMA));
    to.text("body");
    body(&mut to);
    let body_len = out.len().saturating_sub(start.saturating_add(4));
    let len_u64 = u64::try_from(body_len).unwrap_or(u64::MAX);
    let Ok(len_u32) = u32::try_from(body_len) else {
        out.truncate(start);
        return Err(WireError::Long { len: len_u64 });
    };
    if len_u32 > LONGEST_FRAME {
        out.truncate(start);
        return Err(WireError::Long { len: len_u64 });
    }
    if let Some(prefix) = out.get_mut(start..start + 4) {
        prefix.copy_from_slice(&len_u32.to_be_bytes());
    }
    Ok(())
}

fn tier_up_envelope(item: &[u8]) -> Result<(u64, Reader<'_>), WireError> {
    let mut from = Reader::new(item);
    from.map(3, "a tier-up message, a map of 3")?;
    from.key("id")?;
    let msg_id = from.uint()?;
    from.key("tu")?;
    let said = from.uint()?;
    if said != u64::from(TIER_UP_SCHEMA) {
        return Err(WireError::RunSchema { said });
    }
    from.key("body")?;
    Ok((msg_id, from))
}

impl<'a> TierUpUp<'a> {
    /// Encodes one framed tier-up message onto the end of `out`.
    pub fn encode<A: Allocator>(&self, id: u64, out: &mut Vec<u8, A>) -> Result<(), WireError> {
        tier_up_frame(id, out, |to| match *self {
            TierUpUp::Request(TierUpRequest { slot, symbol }) => {
                // Canonical key order: "slot" (4) < "symbol" (6).
                to.variant("TierUpRequest", 2);
                to.text("slot");
                to.uint(u64::from(slot.0));
                to.text("symbol");
                to.bytes(&symbol.0);
            }
            TierUpUp::Heat { entries } => {
                to.variant("TierUpHeat", 1);
                to.text("entries");
                to.bytes(entries);
            }
            TierUpUp::OsrRequest { slot, symbol, header, loop_depth, urgency } => {
                // Canonical key order: "slot"(4), "header"(6), "symbol"(6), "urgency"(7), "loop_depth"(10).
                to.variant("OsrRequest", 5);
                to.text("slot");
                to.uint(u64::from(slot.0));
                to.text("header");
                to.uint(u64::from(header));
                to.text("symbol");
                to.bytes(&symbol.0);
                to.text("urgency");
                to.uint(u64::from(urgency));
                to.text("loop_depth");
                to.uint(u64::from(loop_depth));
            }
        })
    }

    /// Decodes one frame's item (from [`super::split`]) into `(id, TierUpUp)`.
    pub fn decode(item: &'a [u8]) -> Result<(u64, TierUpUp<'a>), WireError> {
        let (msg_id, mut from) = tier_up_envelope(item)?;
        from.map(1, "a body, a map of one variant")?;
        let named = from.at();
        let msg = match from.text()? {
            "TierUpRequest" => {
                from.map(2, "TierUpRequest, a map of 2")?;
                from.key("slot")?;
                let slot = Slot(from.uint32("a slot past the 32 bits a table has")?);
                from.key("symbol")?;
                let symbol = Symbol(id(&mut from, "a symbol is 32 bytes")?);
                TierUpUp::Request(TierUpRequest { slot, symbol })
            }
            "TierUpHeat" => {
                from.map(1, "TierUpHeat, a map of 1")?;
                from.key("entries")?;
                let entries_at = from.at();
                let entries = from.bytes()?;
                if !entries.len().is_multiple_of(HEAT_ENTRY_LEN) || entries.len() > MAX_HEAT_BYTES {
                    return Err(WireError::Range {
                        at: entries_at,
                        what: "tier-up heat entries must be a bounded multiple of 8 bytes",
                    });
                }
                TierUpUp::Heat { entries }
            }
            "OsrRequest" => {
                from.map(5, "OsrRequest, a map of 5")?;
                from.key("slot")?;
                let slot = Slot(from.uint32("a slot past the 32 bits a table has")?);
                from.key("header")?;
                let header = from.uint32("an OSR loop header index past 32 bits")?;
                from.key("symbol")?;
                let symbol = Symbol(id(&mut from, "a symbol is 32 bytes")?);
                from.key("urgency")?;
                let urgency_at = from.at();
                let urgency_raw = from.uint()?;
                let Ok(urgency) = u8::try_from(urgency_raw) else {
                    return Err(WireError::Range { at: urgency_at, what: "OSR urgency must be 0..=7" });
                };
                if urgency > OSR_URGENCY_MAX {
                    return Err(WireError::Range { at: urgency_at, what: "OSR urgency must be 0..=7" });
                }
                from.key("loop_depth")?;
                let depth_at = from.at();
                let depth_raw = from.uint()?;
                let Ok(loop_depth) = u8::try_from(depth_raw) else {
                    return Err(WireError::Range { at: depth_at, what: "OSR loop_depth past u8" });
                };
                TierUpUp::OsrRequest { slot, symbol, header, loop_depth, urgency }
            }
            _ => return Err(WireError::Variant { at: named }),
        };
        from.end()?;
        Ok((msg_id, msg))
    }
}

impl<'a> TierUpDown<'a> {
    /// Encodes one framed parent -> child tier-up message onto the end of `out`.
    pub fn encode<A: Allocator>(&self, id: u64, out: &mut Vec<u8, A>) -> Result<(), WireError> {
        tier_up_frame(id, out, |to| match *self {
            TierUpDown::Enable { threshold, max_inflight } => {
                // Canonical key order: "threshold" (9) < "max_inflight" (12).
                to.variant("TierUpEnable", 2);
                to.text("threshold");
                to.uint(u64::from(threshold));
                to.text("max_inflight");
                to.uint(u64::from(max_inflight));
            }
            TierUpDown::Ready(TierUpReady { slot, symbol, record, code_record, values }) => {
                // Canonical key order: "slot"(4), "record"(6), "symbol"(6), "values"(6), "code_record"(11).
                to.variant("TierUpReady", 5);
                to.text("slot");
                to.uint(u64::from(slot.0));
                to.text("record");
                to.bytes(&record.0);
                to.text("symbol");
                to.bytes(&symbol.0);
                to.text("values");
                to.bytes(values);
                to.text("code_record");
                to.bytes(code_record);
            }
            TierUpDown::Skip { slot, symbol } => {
                // Canonical key order: "slot" (4) < "symbol" (6).
                to.variant("TierUpSkip", 2);
                to.text("slot");
                to.uint(u64::from(slot.0));
                to.text("symbol");
                to.bytes(&symbol.0);
            }
            TierUpDown::OsrReady { slot, symbol, header, record, code_record, values } => {
                // Canonical key order: "slot"(4), "header"(6), "record"(6), "symbol"(6), "values"(6), "code_record"(11).
                to.variant("OsrReady", 6);
                to.text("slot");
                to.uint(u64::from(slot.0));
                to.text("header");
                to.uint(u64::from(header));
                to.text("record");
                to.bytes(&record.0);
                to.text("symbol");
                to.bytes(&symbol.0);
                to.text("values");
                to.bytes(values);
                to.text("code_record");
                to.bytes(code_record);
            }
        })
    }

    /// Decodes one frame's item (from [`super::split`]) into `(id, TierUpDown<'a>)`.
    pub fn decode(item: &'a [u8]) -> Result<(u64, TierUpDown<'a>), WireError> {
        let (msg_id, mut from) = tier_up_envelope(item)?;
        from.map(1, "a body, a map of one variant")?;
        let named = from.at();
        let msg = match from.text()? {
            "TierUpEnable" => {
                from.map(2, "TierUpEnable, a map of 2")?;
                from.key("threshold")?;
                let threshold_at = from.at();
                let threshold = from.uint32("a tier-up threshold past 32 bits")?;
                if threshold == 0 {
                    return Err(WireError::Range { at: threshold_at, what: "tier-up threshold must be at least 1" });
                }
                from.key("max_inflight")?;
                let inflight_at = from.at();
                let max_inflight = from.uint32("a tier-up inflight bound past 32 bits")?;
                if max_inflight == 0 {
                    return Err(WireError::Range { at: inflight_at, what: "tier-up max_inflight must be at least 1" });
                }
                TierUpDown::Enable { threshold, max_inflight }
            }
            "TierUpReady" => {
                from.map(5, "TierUpReady, a map of 5")?;
                from.key("slot")?;
                let slot = Slot(from.uint32("a slot past the 32 bits a table has")?);
                from.key("record")?;
                let record = RecordId(id(&mut from, "a record id is 32 bytes")?);
                from.key("symbol")?;
                let symbol = Symbol(id(&mut from, "a symbol is 32 bytes")?);
                from.key("values")?;
                let values = from.bytes()?;
                from.key("code_record")?;
                let code_at = from.at();
                let code_record = from.bytes()?;
                if code_record.is_empty() {
                    return Err(WireError::Range { at: code_at, what: "an empty opt code record" });
                }
                TierUpDown::Ready(TierUpReady { slot, symbol, record, code_record, values })
            }
            "TierUpSkip" => {
                from.map(2, "TierUpSkip, a map of 2")?;
                from.key("slot")?;
                let slot = Slot(from.uint32("a slot past the 32 bits a table has")?);
                from.key("symbol")?;
                let symbol = Symbol(id(&mut from, "a symbol is 32 bytes")?);
                TierUpDown::Skip { slot, symbol }
            }
            "OsrReady" => {
                from.map(6, "OsrReady, a map of 6")?;
                from.key("slot")?;
                let slot = Slot(from.uint32("a slot past the 32 bits a table has")?);
                from.key("header")?;
                let header = from.uint32("an OSR loop header index past 32 bits")?;
                from.key("record")?;
                let record = RecordId(id(&mut from, "a record id is 32 bytes")?);
                from.key("symbol")?;
                let symbol = Symbol(id(&mut from, "a symbol is 32 bytes")?);
                from.key("values")?;
                let values = from.bytes()?;
                from.key("code_record")?;
                let code_at = from.at();
                let code_record = from.bytes()?;
                if code_record.is_empty() {
                    return Err(WireError::Range { at: code_at, what: "an empty OSR code record" });
                }
                TierUpDown::OsrReady { slot, symbol, header, record, code_record, values }
            }
            _ => return Err(WireError::Variant { at: named }),
        };
        from.end()?;
        Ok((msg_id, msg))
    }
}

#[cfg(test)]
mod tests {
    use blaze_cbor as cbor;

    use super::*;
    use crate::Thread;
    use crate::wire::run::{Needed, Up};
    use crate::wire::split;

    #[test]
    fn tier_up_messages_round_trip_canonical_cbor_and_reject_cuts() {
        let alloc = blaze_own::testing::heap().alloc();
        let req = TierUpUp::Request(TierUpRequest { slot: Slot(17), symbol: Symbol([0x42; 32]) });
        let mut buf = Vec::new_in(alloc);
        req.encode(9, &mut buf).expect("encode TierUpRequest");
        let (item, took) = split(&buf).expect("split").expect("whole");
        assert_eq!(took, buf.len());
        assert!(is_tier_up_frame(item));
        assert_eq!(cbor::check(item, cbor::Limits::SHIPPED, alloc).map_err(|e| alloc::format!("{e}")), Ok(()));
        assert_eq!(TierUpUp::decode(item), Ok((9, req)));
        assert!(TierUpDown::decode(item).is_err());
        assert!(Up::decode(item).is_err());
        for cut in 0..item.len() {
            assert!(TierUpUp::decode(&item[..cut]).is_err());
        }

        let enable = TierUpDown::Enable { threshold: TIER_UP_CALL_THRESHOLD, max_inflight: 32 };
        buf.clear();
        enable.encode(1, &mut buf).expect("encode TierUpEnable");
        let (item, _) = split(&buf).expect("split").expect("whole");
        assert!(is_tier_up_frame(item));
        assert_eq!(cbor::check(item, cbor::Limits::SHIPPED, alloc).map_err(|e| alloc::format!("{e}")), Ok(()));
        assert_eq!(TierUpDown::decode(item), Ok((1, enable)));

        let ready = TierUpDown::Ready(TierUpReady {
            slot: Slot(17),
            symbol: Symbol([0x42; 32]),
            record: RecordId([0x99; 32]),
            code_record: b"opt-code-record-bytes",
            values: &[1, 0, 0, 0],
        });
        buf.clear();
        ready.encode(10, &mut buf).expect("encode TierUpReady");
        let (item, _) = split(&buf).expect("split").expect("whole");
        assert!(is_tier_up_frame(item));
        assert_eq!(cbor::check(item, cbor::Limits::SHIPPED, alloc).map_err(|e| alloc::format!("{e}")), Ok(()));
        assert_eq!(TierUpDown::decode(item), Ok((10, ready)));
        assert!(TierUpUp::decode(item).is_err());
        for cut in 0..item.len() {
            assert!(TierUpDown::decode(&item[..cut]).is_err());
        }

        let skip = TierUpDown::Skip { slot: Slot(23), symbol: Symbol([0x5a; 32]) };
        buf.clear();
        skip.encode(11, &mut buf).expect("encode TierUpSkip");
        let (item, took) = split(&buf).expect("split").expect("whole");
        assert_eq!(took, buf.len());
        assert!(is_tier_up_frame(item));
        assert_eq!(cbor::check(item, cbor::Limits::SHIPPED, alloc).map_err(|e| alloc::format!("{e}")), Ok(()));
        assert_eq!(TierUpDown::decode(item), Ok((11, skip)));
        assert!(TierUpUp::decode(item).is_err());
        assert!(Up::decode(item).is_err());
        for cut in 0..item.len() {
            assert!(TierUpDown::decode(&item[..cut]).is_err());
        }

        // Ordinary run-wire `Up::Need` must NOT be classified as a tier-up frame.
        let mut run_buf = alloc::vec::Vec::new();
        Up::Need { need: Needed::Slot(Slot(3)), thread: Thread(1) }.encode(1, &mut run_buf).expect("encode Up::Need");
        let (run_item, _) = split(&run_buf).expect("split").expect("whole");
        assert!(!is_tier_up_frame(run_item));

        // Empty opt code_record is refused.
        let empty = TierUpDown::Ready(TierUpReady {
            slot: Slot(1),
            symbol: Symbol([1; 32]),
            record: RecordId([2; 32]),
            code_record: &[],
            values: &[],
        });
        buf.clear();
        empty.encode(2, &mut buf).expect("encode empty");
        let (empty_item, _) = split(&buf).expect("split").expect("whole");
        assert!(matches!(TierUpDown::decode(empty_item), Err(WireError::Range { .. })));

        // TierUpUp::Heat round-trips packed (slot, calls) pairs and rejects misaligned lengths.
        let mut heat_bytes = [0u8; 16];
        heat_bytes[0..4].copy_from_slice(&5u32.to_le_bytes());
        heat_bytes[4..8].copy_from_slice(&42u32.to_le_bytes());
        heat_bytes[8..12].copy_from_slice(&99u32.to_le_bytes());
        heat_bytes[12..16].copy_from_slice(&64u32.to_le_bytes());
        let heat = TierUpUp::Heat { entries: &heat_bytes };
        buf.clear();
        heat.encode(12, &mut buf).expect("encode TierUpHeat");
        let (item, took) = split(&buf).expect("split").expect("whole");
        assert_eq!(took, buf.len());
        assert!(is_tier_up_frame(item));
        assert_eq!(cbor::check(item, cbor::Limits::SHIPPED, alloc).map_err(|e| alloc::format!("{e}")), Ok(()));
        assert_eq!(TierUpUp::decode(item), Ok((12, heat)));
        let decoded: alloc::vec::Vec<(Slot, u32)> = iter_heat_entries(&heat_bytes).collect();
        assert_eq!(decoded, alloc::vec![(Slot(5), 42), (Slot(99), 64)]);

        let bad_heat = TierUpUp::Heat { entries: &[1, 2, 3] };
        buf.clear();
        bad_heat.encode(13, &mut buf).expect("encode bad heat");
        let (bad_item, _) = split(&buf).expect("split").expect("whole");
        assert!(matches!(TierUpUp::decode(bad_item), Err(WireError::Range { .. })));
    }

    #[test]
    fn osr_messages_round_trip_canonical_cbor_and_validate_bounds() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut buf = Vec::new_in(alloc);

        // 1. `TierUpUp::OsrRequest` canonical CBOR round-trip + truncation rejection.
        let osr_req = TierUpUp::OsrRequest {
            slot: Slot(42),
            symbol: Symbol([0x33; 32]),
            header: 2,
            loop_depth: 1,
            urgency: 3,
        };
        osr_req.encode(21, &mut buf).expect("encode OsrRequest");
        let (item, took) = split(&buf).expect("split").expect("whole");
        assert_eq!(took, buf.len());
        assert!(is_tier_up_frame(item));
        assert_eq!(cbor::check(item, cbor::Limits::SHIPPED, alloc).map_err(|e| alloc::format!("{e}")), Ok(()));
        assert_eq!(TierUpUp::decode(item), Ok((21, osr_req)));
        assert!(TierUpDown::decode(item).is_err());
        assert!(Up::decode(item).is_err());
        for cut in 0..item.len() {
            assert!(TierUpUp::decode(&item[..cut]).is_err());
        }

        // Urgency past 3-bit `OSR_URGENCY_MAX` (7) is refused.
        let bad_urgency = TierUpUp::OsrRequest {
            slot: Slot(42),
            symbol: Symbol([0x33; 32]),
            header: 0,
            loop_depth: 0,
            urgency: OSR_URGENCY_MAX + 1,
        };
        buf.clear();
        bad_urgency.encode(22, &mut buf).expect("encode bad urgency");
        let (bad_item, _) = split(&buf).expect("split").expect("whole");
        assert!(matches!(TierUpUp::decode(bad_item), Err(WireError::Range { .. })));

        // 2. `TierUpDown::OsrReady` canonical CBOR round-trip + truncation + empty-record rejection.
        let osr_ready = TierUpDown::OsrReady {
            slot: Slot(42),
            symbol: Symbol([0x33; 32]),
            header: 2,
            record: RecordId([0xaa; 32]),
            code_record: b"opt-osr-loop-variant-record",
            values: &[7, 0, 0, 0, 11, 0, 0, 0],
        };
        buf.clear();
        osr_ready.encode(23, &mut buf).expect("encode OsrReady");
        let (item, took) = split(&buf).expect("split").expect("whole");
        assert_eq!(took, buf.len());
        assert!(is_tier_up_frame(item));
        assert_eq!(cbor::check(item, cbor::Limits::SHIPPED, alloc).map_err(|e| alloc::format!("{e}")), Ok(()));
        assert_eq!(TierUpDown::decode(item), Ok((23, osr_ready)));
        assert!(TierUpUp::decode(item).is_err());
        assert!(Up::decode(item).is_err());
        for cut in 0..item.len() {
            assert!(TierUpDown::decode(&item[..cut]).is_err());
        }

        let empty_osr = TierUpDown::OsrReady {
            slot: Slot(42),
            symbol: Symbol([0x33; 32]),
            header: 0,
            record: RecordId([0xbb; 32]),
            code_record: &[],
            values: &[],
        };
        buf.clear();
        empty_osr.encode(24, &mut buf).expect("encode empty OsrReady");
        let (empty_item, _) = split(&buf).expect("split").expect("whole");
        assert!(matches!(TierUpDown::decode(empty_item), Err(WireError::Range { .. })));
    }
}
