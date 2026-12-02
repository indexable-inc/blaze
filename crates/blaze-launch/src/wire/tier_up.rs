//! Non-blocking background SOTA tier-up wire protocol (`TIER_UP_SCHEMA`).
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
//!   executing `-O0` code until the parent delivers optimized SOTA code.
//! - Parent -> Child: [`TierUpDown::Enable`] opts a child into tiered JIT-on-call with bounded
//!   parameters; [`TierUpDown::Ready`] delivers a verified SOTA `CodeRecord` (plus optional
//!   source-position values) for live atomic slot-word hot-swap into the hot code region.

use core::alloc::Allocator;

use blaze_own::Vec;

use super::cbor::Reader;
use super::run::Symbol;
use super::{LONGEST_FRAME, RecordId, WireError, id};
use crate::Slot;

/// Schema version of the background SOTA tier-up wire.
pub const TIER_UP_SCHEMA: u32 = 1;

/// Default call count at which a `-O0` JIT'd function queues a non-blocking SOTA tier-up.
pub const TIER_UP_CALL_THRESHOLD: u32 = 256;

/// Hard bound on concurrent in-flight background SOTA tier-up compilations (Rule 18).
pub const MAX_INFLIGHT_TIERUP: usize = 32;

const UNSIGNED: u8 = 0;
const BYTES: u8 = 2;
const TEXT: u8 = 3;
const MAP: u8 = 5;

/// Non-blocking child -> parent request to compile a hot function at the SOTA optimizing tier.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TierUpRequest {
    pub slot: Slot,
    pub symbol: Symbol,
}

/// Parent -> child delivery of a compiled SOTA `CodeRecord` ready for atomic slot-word swap.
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
pub enum TierUpUp {
    Request(TierUpRequest),
}

/// Messages sent from the parent to the running child launcher over descriptor 3.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TierUpDown<'a> {
    /// Enables tiered JIT-on-call in the child with bounded threshold and inflight limit.
    Enable { threshold: u32, max_inflight: u32 },
    /// Delivers SOTA machine code for live atomic promotion of `slot`.
    Ready(TierUpReady<'a>),
    /// Declines SOTA promotion for `slot` so the child frees its `MAX_INFLIGHT_TIERUP` slot
    /// instead of leaking capacity when optimization fails or is ineligible.
    Skip { slot: Slot, symbol: Symbol },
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

impl TierUpUp {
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
        })
    }

    /// Decodes one frame's item (from [`super::split`]) into `(id, TierUpUp)`.
    pub fn decode(item: &[u8]) -> Result<(u64, TierUpUp), WireError> {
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
                    return Err(WireError::Range { at: code_at, what: "an empty SOTA code record" });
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
            code_record: b"sota-code-record-bytes",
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

        // Empty SOTA code_record is refused.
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
    }
}
