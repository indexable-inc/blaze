//! The run path's wire (run.md, "The live picture"): what a program started by `blaze run` and
//! its parent say over the socket pair on descriptor 3. Not the patch protocol of the module
//! above ([`super::Ask`], [`super::Tell`], the daemon's): its own versioned schema
//! ([`RUN_SCHEMA`]), in the same core deterministic encoding, framed the same way (a four-byte
//! big-endian length, then one item), read with [`super::split`].
//!
//! The envelope is `{id, run, body}`: the key `run` holds the run wire's schema, so a patch
//! protocol message (`{id, body, schema}`) is refused at its second key by name, and a run
//! message of another schema is refused as [`WireError::RunSchema`] before a byte of its body
//! is read: an old peer is refused, never misread.
//!
//! A code record names its targets by SYMBOL (blaze-code `record::Target`), never by slot. The
//! parent numbers slots ([`Down::Declare`]): before it sends a record whose targets the program
//! has no slot for, it tells the program each new (symbol, slot) pair, so placing a record
//! never meets a symbol without a slot. A need names a slot, or a symbol the program has no
//! slot for yet ([`Needed`]); a symbol the parent cannot resolve is answered
//! [`Down::Failed`] with [`Failure::Unresolved`], naming it.
//!
//! What this schema has now is piece 4 of run.md's "Pieces": the need, the declared pairs, the
//! publish and the failure. The welcome, the start, hooks, heat and the exit come with pieces 5
//! and 6, each a step of [`RUN_SCHEMA`].
//!
//! Nothing here allocates on its own or does IO: a message is written onto the end of the
//! caller's buffer and read in place, borrowing its lists and text from the frame.

use super::cbor::{Reader, Writer};
use super::{LONGEST_FRAME, List, Listed, RecordId, WireError, bytes, data, id, native, personality, thread_locals, tier, tier_name, variant};
use crate::sink::Bytes;
use crate::{Slot, Thread, Tier, Txn};

/// The version of the run wire's bodies. A reader of another refuses the message by name
/// ([`WireError::RunSchema`]). 2: `Up::Fault` carries the code around the pc and the thread's
/// registers (wire/fault.rs). 3: `Up::Fault` carries the faulting thread's callers, its
/// frame-pointer chain (wire/fault.rs `Callers`). 4: `Down::Positioned` publishes a code
/// record with this run's source-position values. 5: `Down::Hooks` toggles observe/span stubs
/// dynamically on a live run and `Down::Promote` carries an optimized record's inlined callee
/// read list for automatic hook-toggle deoptimization. 6: `Down::Bytes` carries a record's bytes
/// inline, in parts, before the message that names it (wire/bytes.rs). 7: `Down::SlotSig`,
/// `Down::PatchSlot`, and `Down::UpdateBlob` add live atomic slot hot-patching and live blob
/// updates (wire/hot_patch.rs). 8 distinguishes the resident Rust ARM64
/// SEH v1 dispatch ABI from an ordinary guest personality.
pub const RUN_SCHEMA: u32 = 8;

/// Terminal frame on the private Windows `v1:t*` test channel only. The
/// launcher writes it after the guest thread, TLS destructors and control
/// thread have finished. A process exit without a return emits no frame.
/// The magic is disjoint from the CBOR map starting every normal Up frame.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum WindowsTestOutcome {
    Returned(i32),
    Panicked,
}

impl WindowsTestOutcome {
    pub fn status(self) -> i32 {
        match self {
            Self::Returned(code) => code,
            Self::Panicked => 101,
        }
    }

    /// Includes the length prefix, like the bytes handed to the served channel.
    pub fn frame(self) -> [u8; 13] {
        let mut bytes = *b"\0\0\0\x09BZT1\0\0\0\0\0";
        bytes[8] = u8::from(matches!(self, Self::Panicked));
        bytes[9..].copy_from_slice(&self.status().to_be_bytes());
        bytes
    }

    /// Match exactly one complete frame, including its length prefix.
    pub fn decode(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != 13 || !bytes.starts_with(b"\0\0\0\x09BZT1") {
            return None;
        }
        let status = i32::from_be_bytes([bytes[9], bytes[10], bytes[11], bytes[12]]);
        match bytes[8] {
            0 => Some(Self::Returned(status)),
            1 if status == 101 => Some(Self::Panicked),
            _ => None,
        }
    }
}

#[test]
fn windows_test_outcome_requires_a_complete_distinct_frame() {
    use WindowsTestOutcome::{Panicked, Returned};
    for outcome in [Returned(0), Returned(-1), Returned(101), Panicked] {
        let frame = outcome.frame();
        assert_eq!(WindowsTestOutcome::decode(&frame), Some(outcome));
        assert_eq!(WindowsTestOutcome::decode(&frame[..12]), None);
        assert_eq!(super::split(&frame), Ok(Some((&frame[4..], frame.len()))));
    }
    let mut bad = Panicked.frame();
    bad[12] = 0;
    assert_eq!(WindowsTestOutcome::decode(&bad), None);
    bad[8] = 2;
    assert_eq!(WindowsTestOutcome::decode(&bad), None);
}

/// Prefix the harness's `BLAZE_LAUNCH_UNWOUND_FILE` path or `fd:N` with this to request
/// one completion per test. The guest must use the single-argument `blaze_test_entry!`
/// wrapper to signal a normal return. Unprefixed targets receive only the unwind marker.
/// This channel is independent of the control socket and its [`RUN_SCHEMA`].
pub const COMPLETION_PREFIX: &str = "completion-v1:";

/// Byte budget for one panic message, excluding the marker and transport headers.
pub const PANIC_PAYLOAD_MAX: usize = 4096;
const COMPLETION_MAGIC: &[u8; 3] = b"BT\x01";
const MARKER_HEADER: usize = COMPLETION_MAGIC.len() + 1 + 2;
/// Maximum socket frame including the four-byte big-endian length.
pub const COMPLETION_FRAME_MAX: usize = 4 + MARKER_HEADER + PANIC_PAYLOAD_MAX;
const _: () = assert!(COMPLETION_FRAME_MAX <= blaze_own::blaze_int::Cast::<u16, usize>::widen(u16::MAX));

/// A panic's UTF-8 message, possibly shortened at a character boundary. A missing
/// substring in a truncated message cannot disprove an expected panic message.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PanicPayload<'a> {
    message: &'a str,
    truncated: bool,
}

impl<'a> PanicPayload<'a> {
    pub fn new(message: &'a str) -> Self {
        // The empty prefix always fits. At most three trailing UTF-8 bytes need dropping.
        let prefix = (0..=message.len().min(PANIC_PAYLOAD_MAX))
            .rev()
            .find_map(|end| message.get(..end))
            .unwrap_or("");
        Self { message: prefix, truncated: prefix.len() < message.len() }
    }

    /// Extract text in the runtime that owns the panic. Never reinterpret a foreign
    /// exception or substitute diagnostic output for a non-string panic.
    pub fn from_any(value: &'a (dyn core::any::Any + Send)) -> Option<Self> {
        Self::text(value).map(Self::new)
    }

    /// Borrow the original text so the receiving launcher can apply the byte limit
    /// once and distinguish a complete message from a truncated one.
    pub fn text(value: &'a (dyn core::any::Any + Send)) -> Option<&'a str> {
        if let Some(text) = value.downcast_ref::<&str>() {
            return Some(*text);
        }
        value.downcast_ref::<alloc::string::String>().map(|text| text.as_str())
    }

    pub fn message(self) -> &'a str {
        self.message
    }

    pub fn truncated(self) -> bool {
        self.truncated
    }
}

/// Use `blaze_test_entry!(|| test())` as the entire body of the guest's unit entry.
/// Put all test work and drops inside the closure. On return the wrapper reports
/// success before the runtime runs C exit handlers with its JIT thread still alive.
/// Use only with a [`COMPLETION_PREFIX`] launcher that binds both callbacks.
/// The guest owns its panic runtime. Catching here preserves string payloads without
/// decoding a foreign exception in the host or reporting panics caught by the test.
/// The launcher commits a panic marker only after the original unwind escapes the entry.
/// The two-argument form only reports panics to the supplied synchronous reporter.
#[macro_export]
macro_rules! blaze_test_entry {
    ($entry:expr) => {{
        let () = $crate::blaze_test_entry!($entry, |text: &str| {
            // SAFETY: the completion launcher must bind a non-unwinding C callback
            // that borrows the UTF-8 bytes only for the duration of this call.
            unsafe extern "C" {
                fn __blaze_test_panic_v1(ptr: *const u8, len: usize);
            }
            // SAFETY: even an empty &str has a non-null data pointer. The borrow
            // keeps all text.len() bytes live and immutable during the synchronous copy.
            unsafe { __blaze_test_panic_v1(text.as_ptr(), text.len()) }
        });
        // SAFETY: the completion launcher must bind a non-unwinding C callback
        // taking no arguments and returning void.
        unsafe extern "C" {
            fn __blaze_test_return_v1();
        }
        // SAFETY: the completion launcher binds this no-argument callback for
        // the lifetime of the entry. Only the returning path can reach it.
        unsafe { __blaze_test_return_v1() }
    }};
    ($entry:expr, $report:expr) => {{
        match ::std::panic::catch_unwind($entry) {
            ::core::result::Result::Ok(value) => value,
            ::core::result::Result::Err(payload) => {
                if let ::core::option::Option::Some(text) = $crate::wire::run::PanicPayload::text(payload.as_ref()) {
                    ($report)(text);
                }
                ::std::panic::resume_unwind(payload)
            }
        }
    }};
}

/// Only a returned entry can produce `NormalReturn`. In completion mode an exit
/// status of zero without a marker is never evidence that the test returned.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TestCompletion<'a> {
    NormalReturn,
    /// No text is available for a legacy unwind or non-string payload.
    Panicked(Option<PanicPayload<'a>>),
}

impl<'a> TestCompletion<'a> {
    /// Encode one socket frame. A file carries only the marker (`frame[4..]`).
    /// The marker has its own u16 BE text length so a partial file cannot decode
    /// as a shorter panic. Tags 0, 1 and 2 mean return, full text and cut text.
    pub fn encode(self, out: &mut [u8; COMPLETION_FRAME_MAX]) -> &[u8] {
        let (tag, bytes): (u8, &[u8]) = match self {
            Self::Panicked(None) => {
                let Some(frame) = out.get_mut(..5) else { return &[] };
                frame.copy_from_slice(&[0, 0, 0, 1, b'1']);
                return frame;
            }
            Self::NormalReturn => (0, &[]),
            Self::Panicked(Some(payload)) => (if payload.truncated { 2 } else { 1 }, payload.message.as_bytes()),
        };
        // Both lengths fit in two bytes by the fixed budget and the private payload fields.
        let len = MARKER_HEADER + bytes.len();
        let Some(frame) = out.get_mut(..4 + len) else {
            return &[];
        };
        let [body_lo, body_hi, ..] = len.to_le_bytes();
        let [text_lo, text_hi, ..] = bytes.len().to_le_bytes();
        let [m0, m1, m2] = *COMPLETION_MAGIC;
        let header = [0, 0, body_hi, body_lo, m0, m1, m2, tag, text_hi, text_lo];
        let Some(dst) = frame.get_mut(..header.len()) else { return &[] };
        dst.copy_from_slice(&header);
        let Some(payload) = frame.get_mut(header.len()..) else { return &[] };
        payload.copy_from_slice(bytes);
        frame
    }

    /// Require exactly one complete frame. Callers should bound the receive buffer
    /// by [`COMPLETION_FRAME_MAX`] before reading the body.
    pub fn decode_frame(frame: &'a [u8]) -> Result<Self, WireError> {
        let (marker, used) = super::split(frame)?.ok_or(WireError::Short { at: frame.len() })?;
        if used != frame.len() {
            return Err(WireError::Left { at: used });
        }
        Self::decode_marker(marker)
    }

    /// Read an entire marker file, or the body of a socket frame.
    pub fn decode_marker(marker: &'a [u8]) -> Result<Self, WireError> {
        if marker == b"1" {
            return Ok(Self::Panicked(None));
        }
        let [_, _, _, tag, hi, lo, bytes @ ..] = marker else {
            return Err(WireError::Short { at: marker.len() });
        };
        if !marker.starts_with(COMPLETION_MAGIC) {
            return Err(WireError::Type { at: 0, want: "a v1 test completion marker" });
        }
        let len = usize::from(u16::from_be_bytes([*hi, *lo]));
        if len > PANIC_PAYLOAD_MAX {
            return Err(WireError::Range { at: 4, what: "panic message exceeds its byte budget" });
        }
        if bytes.len() < len {
            return Err(WireError::Short { at: marker.len() });
        }
        if bytes.len() > len {
            return Err(WireError::Left { at: MARKER_HEADER + len });
        }
        let truncated = match *tag {
            0 if len == 0 => return Ok(Self::NormalReturn),
            1 => false,
            // A UTF-8 scalar occupies at most four bytes.
            2 if len >= PANIC_PAYLOAD_MAX - 3 => true,
            _ => return Err(WireError::Variant { at: 3 }),
        };
        let message = core::str::from_utf8(bytes)
            .map_err(|why| WireError::Utf8 { at: MARKER_HEADER + why.valid_up_to() })?;
        Ok(Self::Panicked(Some(PanicPayload { message, truncated })))
    }
}

pub use super::bytes::{BYTES_HELD_MOST, BYTES_PART_MOST, BYTES_RECORD_MOST};
pub use super::hot_patch::{
    FnSigHash, HOT_PATCH_SCHEMA, HotPatchRefuse, HotPatchUp, MAX_HOT_BLOB_BYTES, MAX_PATCH_BINDS,
    PatchBind, SlotSig, is_hot_patch_frame,
};

/// What observe stub (or plain execution) [`Down::Hooks`] selects for a slot.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum HookKind {
    /// Remove any observe stub and jump straight to the slot's effective body.
    Plain,
    /// Per-function call counter stub.
    Count,
    /// Per-thread entry-mark bitmap stub.
    Mark,
    /// Entry-only runtime hook stub.
    Hook,
    /// Entry+exit shadow-stack span hook stub (records duration and parent-child span tree).
    Span,
    /// Rust global-allocator slot hook (`__rust_alloc*` / `__rdl_*`).
    Alloc(crate::telemetry::AllocHookKind),
}

impl HookKind {
    fn name(self) -> &'static str {
        use crate::telemetry::AllocHookKind;
        match self {
            HookKind::Plain => "plain",
            HookKind::Count => "count",
            HookKind::Mark => "mark",
            HookKind::Hook => "hook",
            HookKind::Span => "span",
            HookKind::Alloc(AllocHookKind::Alloc) => "rust_alloc",
            HookKind::Alloc(AllocHookKind::Dealloc) => "rust_dealloc",
            HookKind::Alloc(AllocHookKind::Realloc) => "rust_realloc",
            HookKind::Alloc(AllocHookKind::AllocZeroed) => "rust_alloc_zeroed",
        }
    }

    fn read(from: &mut Reader<'_>) -> Result<HookKind, WireError> {
        use crate::telemetry::AllocHookKind;
        let at = from.at();
        match from.text()? {
            "plain" => Ok(HookKind::Plain),
            "count" => Ok(HookKind::Count),
            "mark" => Ok(HookKind::Mark),
            "hook" => Ok(HookKind::Hook),
            "span" => Ok(HookKind::Span),
            "rust_alloc" => Ok(HookKind::Alloc(AllocHookKind::Alloc)),
            "rust_dealloc" => Ok(HookKind::Alloc(AllocHookKind::Dealloc)),
            "rust_realloc" => Ok(HookKind::Alloc(AllocHookKind::Realloc)),
            "rust_alloc_zeroed" => Ok(HookKind::Alloc(AllocHookKind::AllocZeroed)),
            _ => Err(WireError::Variant { at }),
        }
    }
}

/// A function instance as a code record names it: the bytes of blaze-code's `record::Symbol`
/// (the item's stable id and its type arguments by content). This crate depends on no other,
/// so the wire carries the 32 bytes under its own name.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Symbol(pub [u8; 32]);

/// What a need asks for: a slot the program numbered from the parent's [`Down::Declare`], or a
/// symbol the program has no slot for yet (a row of the run record, an offer's target).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Needed {
    Slot(Slot),
    Symbol(Symbol),
}

/// One pair the parent tells the program: `symbol`'s function runs through `slot`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Declared {
    pub symbol: Symbol,
    pub slot: Slot,
}

/// Why a need has no code: blaze-run's `Why`, plus the symbol the parent cannot resolve.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Failure<'a> {
    /// The symbol names no function of the program's manifest.
    Unresolved,
    /// The type checker or codegen refused the body: its findings are this record.
    Refused { findings: [u8; 32] },
    /// The compile panicked (rule 20: this function alone fails).
    Panicked,
    /// A question the new layer cannot answer yet.
    NotBuilt { what: &'a str },
    /// The compile ran past its bound, in nanoseconds of the parent's clock.
    Overran { bound: u64 },
}

/// What the program says to its parent.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Up {
    /// A stub fired: `thread` called what `need` names, which has no code here, and waits.
    /// Answered by a [`Down::Publish`] or [`Down::Positioned`] of the slot (after the
    /// [`Down::Declare`] that numbers it, for a symbol) or a [`Down::Failed`] naming the same need.
    Need { need: Needed, thread: Thread },
    /// The program dies on a fault or a trap, struck where `fault` says (wire/fault.rs): sent
    /// by the crash handler with id 0, once, just before the process ends by the signal. Nothing
    /// answers it; the parent keeps it to name the place by path and the trap by its reason.
    Fault { fault: super::fault::Fault },
}

/// What the parent says to the program.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Down<'a> {
    /// These symbols run through these slots: each slot's words are made to name its stub
    /// before any record naming the symbol is placed. Sent before the record that names them.
    Declare { pairs: List<'a, Declared> },
    /// Place the code record `record` (the store's, read in place) as `slot`'s body at `tier`
    /// (`Zero` is the fast tier), then wake the threads waiting on it.
    Publish { slot: Slot, tier: Tier, record: RecordId },
    /// Place the same record with one little-endian u32 per sealed source-position row.
    /// The values describe this checkout and travel with this publication only.
    Positioned { slot: Slot, tier: Tier, record: RecordId, values: &'a [u8] },
    /// `need` has no code, for `why`: each thread waiting on it fails its call (rule 20).
    Failed { need: Needed, why: Failure<'a> },
    /// `slot` is the program's `#[lang = "eh_personality"]` fn. Sent once, after the `Declare`
    /// naming the program's `eh_personality` fn and before any `Publish`: every placed record's
    /// unwind entry names that slot's entry thunk (wire/personality.rs).
    Personality { slot: Slot },
    /// The pinned guest Rust ARM64 SEH v1 runtime. The immutable address
    /// of this declared slot identifies the guest. The resident dispatcher
    /// must never call its thunk during exception search.
    RustArm64SehV1 { slot: Slot },
    /// The program's native library record `library` (NATIVE.md 3.1) and, in its word order, the
    /// Rust functions its C code calls: pair i's slot's entry thunk fills the library's word i.
    /// Sent once, first, before any `Declare` of the entry; each pair declares its slot as a
    /// `Declare` pair does (wire/native.rs).
    ///
    /// THE ONE RULE of when it is sent: exactly when the program's image holds C, C++ or
    /// assembly of its crates (an object or archive member, from a build script's outputs or a
    /// `#[link(kind = "static")]`). Then the parent names the record in the child's start
    /// (`BLAZE_LAUNCH_NATIVE`, its 64 hex digits) and writes this as its first frame; the child
    /// hands the entry over only once it has loaded it (blaze-launch-rt run_mode.rs `run`). A
    /// program with no native input gets neither: its image (which still exists, linking the
    /// system library, as the record its start list is rooted beside) is not opened, so its
    /// start costs nothing new. A `Native` the start did not name is refused by name.
    Native { library: RecordId, words: List<'a, Declared> },
    /// Place these statics together, each by symbol and datum record. An on-demand answer sends
    /// its new function slots in `Declare`, then its statics in `Data`, then the code naming
    /// them in `Publish` or `Positioned` (wire/data.rs).
    Data { data: List<'a, super::data::Datum> },
    /// The run's thread-local descriptor is `descriptor` (the `Space::Static` target of every
    /// record touching a thread-local) and its pthread key's destructor is the fn `ender`. Sent
    /// once, before the first `Publish` of a record naming the descriptor: the child makes the
    /// descriptor and the key (wire/thread_locals.rs).
    ThreadLocals { descriptor: Symbol, ender: Symbol },
    /// Toggle a live observe stub on or off for `slot`. Putting a stub on a callee also
    /// retreats any optimized caller that inlined it back to its fast body until `Plain`.
    Hooks { slot: Slot, kind: HookKind },
    /// Place an optimized record for `slot` with its inlined callee read list (`inlined`,
    /// wire slot numbers) and optional source-position `values`. If any slot in `inlined` is
    /// currently observed, the optimized body is kept ready but `slot` stays on its fast body
    /// until every inlined callee returns to plain.
    Promote { slot: Slot, record: RecordId, inlined: List<'a, Slot>, values: &'a [u8] },
    /// Bytes `at..at + part.len()` of record `record`, `total` bytes long (wire/bytes.rs): a
    /// record's parts come consecutively, in order, before the first message naming the record
    /// (`Data`, `Publish`, `Positioned`, `Promote`, `PatchSlot`), once a run. The program assembles them
    /// under a bound and checks the whole against `record` before it places a byte.
    Bytes { record: RecordId, at: u64, total: u64, part: &'a [u8] },
    /// Registers the initial [`FnSigHash`] for one or more declared slots so live [`Down::PatchSlot`]
    /// transactions can verify ABI compatibility before modifying any slot word.
    SlotSig { pairs: List<'a, SlotSig> },
    /// Live transactional atomic slot-table hot-patch: validates every bind's [`FnSigHash`]
    /// against the running slot first, installs fresh code pages (`Step::Copy -> Flush -> Register`),
    /// swaps slot words atomically (through a commit gate when `together && binds.len() > 1`),
    /// retreats any opt caller that inlined an edited callee, and replies with
    /// [`HotPatchUp::HotPatchAck`] or [`HotPatchUp::HotPatchRefused`].
    PatchSlot { txn: Txn, binds: List<'a, PatchBind>, together: bool },
    /// Atomically publishes a live comptime table or GPU shader blob under `asset_id` into the
    /// child's lock-free epoch-stamped blob slab, replying with [`HotPatchUp::BlobUpdated`].
    UpdateBlob { asset_id: u64, bytes: &'a [u8] },
}

impl Listed<'_> for Declared {
    fn write<O: Bytes>(&self, to: &mut Writer<'_, O>) {
        // The keys in the order of their encodings: by length, then by bytes.
        to.map(2);
        to.text("slot");
        to.uint(u64::from(self.slot.0));
        to.text("symbol");
        to.bytes(&self.symbol.0);
    }

    fn read(from: &mut Reader<'_>) -> Result<Declared, WireError> {
        from.map(2, "a declared pair, a map of 2")?;
        from.key("slot")?;
        let slot = Slot(from.uint32("a slot past the 32 bits a table has")?);
        from.key("symbol")?;
        let symbol = Symbol(id(from, "a symbol is 32 bytes")?);
        Ok(Declared { symbol, slot })
    }
}

impl Needed {
    fn write<O: Bytes>(&self, to: &mut Writer<'_, O>) {
        to.map(1);
        match *self {
            Needed::Slot(slot) => {
                to.text("Slot");
                to.uint(u64::from(slot.0));
            }
            Needed::Symbol(symbol) => {
                to.text("Symbol");
                to.bytes(&symbol.0);
            }
        }
    }

    fn read(from: &mut Reader<'_>) -> Result<Needed, WireError> {
        from.map(1, "a need, a map of one variant")?;
        let at = from.at();
        match from.text()? {
            "Slot" => Ok(Needed::Slot(Slot(from.uint32("a slot past the 32 bits a table has")?))),
            "Symbol" => Ok(Needed::Symbol(Symbol(id(from, "a symbol is 32 bytes")?))),
            _ => Err(WireError::Variant { at }),
        }
    }
}

impl<'a> Failure<'a> {
    fn write<O: Bytes>(&self, to: &mut Writer<'_, O>) {
        match *self {
            Failure::Unresolved => variant(to, "Unresolved", 0),
            Failure::Refused { findings } => {
                variant(to, "Refused", 1);
                to.text("findings");
                to.bytes(&findings);
            }
            Failure::Panicked => variant(to, "Panicked", 0),
            Failure::NotBuilt { what } => {
                variant(to, "NotBuilt", 1);
                to.text("what");
                to.text(what);
            }
            Failure::Overran { bound } => {
                variant(to, "Overran", 1);
                to.text("bound");
                to.uint(bound);
            }
        }
    }

    fn read(from: &mut Reader<'a>) -> Result<Failure<'a>, WireError> {
        from.map(1, "a failure, a map of one variant")?;
        let at = from.at();
        let failure = match from.text()? {
            "Unresolved" => {
                from.map(0, "Unresolved, a map of 0")?;
                Failure::Unresolved
            }
            "Refused" => {
                from.map(1, "Refused, a map of 1")?;
                from.key("findings")?;
                Failure::Refused { findings: id(from, "a findings record's key is 32 bytes")? }
            }
            "Panicked" => {
                from.map(0, "Panicked, a map of 0")?;
                Failure::Panicked
            }
            "NotBuilt" => {
                from.map(1, "NotBuilt, a map of 1")?;
                from.key("what")?;
                Failure::NotBuilt { what: from.text()? }
            }
            "Overran" => {
                from.map(1, "Overran, a map of 1")?;
                from.key("bound")?;
                Failure::Overran { bound: from.uint()? }
            }
            _ => return Err(WireError::Variant { at }),
        };
        Ok(failure)
    }
}

impl Up {
    /// Writes the message as one frame onto the end of `out`. A message too long for a frame
    /// leaves `out` as it was.
    pub fn encode<O: Bytes>(&self, id: u64, out: &mut O) -> Result<(), WireError> {
        if let Up::Fault { fault } = self {
            fault.check_for_write()?;
        }
        run_frame(id, out, |to| match self {
            Up::Need { need, thread } => {
                variant(to, "Need", 2);
                to.text("need");
                need.write(to);
                to.text("thread");
                to.uint(thread.0);
            }
            Up::Fault { fault } => super::fault::write(to, fault),
        })
    }

    /// Reads one frame's item (from [`super::split`]): its id and the message.
    pub fn decode(item: &[u8]) -> Result<(u64, Up), WireError> {
        let (id, mut from) = run_envelope(item)?;
        from.map(1, "a body, a map of one variant")?;
        let named = from.at();
        let up = match from.text()? {
            "Need" => {
                from.map(2, "Need, a map of 2")?;
                from.key("need")?;
                let need = Needed::read(&mut from)?;
                from.key("thread")?;
                let thread = Thread(from.uint()?);
                Up::Need { need, thread }
            }
            super::fault::NAME => Up::Fault { fault: super::fault::read(&mut from)? },
            _ => return Err(WireError::Variant { at: named }),
        };
        from.end()?;
        Ok((id, up))
    }
}

impl<'a> Down<'a> {
    /// Writes the message as one frame onto the end of `out`. A message too long for a frame
    /// leaves `out` as it was.
    pub fn encode<O: Bytes>(&self, id: u64, out: &mut O) -> Result<(), WireError> {
        run_frame(id, out, |to| match *self {
            Down::Declare { pairs } => {
                variant(to, "Declare", 1);
                to.text("pairs");
                pairs.write(to);
            }
            Down::Publish { slot, tier, record } => {
                variant(to, "Publish", 3);
                publication_fields(to, slot, tier, record);
            }
            Down::Positioned { slot, tier, record, values } => {
                variant(to, "Positioned", 4);
                publication_fields(to, slot, tier, record);
                to.text("values");
                to.bytes(values);
            }
            Down::Personality { slot } => personality::write(to, personality::NAME, slot),
            Down::RustArm64SehV1 { slot } => personality::write(to, personality::RUST_ARM64_SEH_V1, slot),
            Down::Native { library, words } => native::write(to, library, words),
            Down::Data { data } => data::write(to, data),
            Down::ThreadLocals { descriptor, ender } => thread_locals::write(to, descriptor, ender),
            Down::Hooks { slot, kind } => {
                variant(to, "Hooks", 2);
                to.text("kind");
                to.text(kind.name());
                to.text("slot");
                to.uint(u64::from(slot.0));
            }
            Down::Promote { slot, record, inlined, values } => {
                variant(to, "Promote", 4);
                to.text("slot");
                to.uint(u64::from(slot.0));
                to.text("record");
                to.bytes(&record.0);
                to.text("values");
                to.bytes(values);
                to.text("inlined");
                inlined.write(to);
            }
            Down::Bytes { record, at, total, part } => bytes::write(to, record, at, total, part),
            Down::SlotSig { pairs } => {
                variant(to, "SlotSig", 1);
                to.text("pairs");
                pairs.write(to);
            }
            Down::PatchSlot { txn, binds, together } => {
                // Canonical key order: "txn" (3) < "binds" (5) < "together" (8).
                variant(to, "PatchSlot", 3);
                to.text("txn");
                to.uint(txn.0);
                to.text("binds");
                binds.write(to);
                to.text("together");
                to.bool(together);
            }
            Down::UpdateBlob { asset_id, bytes } => {
                // Canonical key order: "bytes" (5) < "asset_id" (8).
                variant(to, "UpdateBlob", 2);
                to.text("bytes");
                to.bytes(bytes);
                to.text("asset_id");
                to.uint(asset_id);
            }
            Down::Failed { need, why } => {
                variant(to, "Failed", 2);
                to.text("why");
                why.write(to);
                to.text("need");
                need.write(to);
            }
        })
    }

    /// Reads one frame's item (from [`super::split`]): its id and the message, borrowing from
    /// `item`.
    pub fn decode(item: &'a [u8]) -> Result<(u64, Down<'a>), WireError> {
        // Not `id`: the Publish arm calls the function of that name.
        let (message, mut from) = run_envelope(item)?;
        from.map(1, "a body, a map of one variant")?;
        let named = from.at();
        let down = match from.text()? {
            "Declare" => {
                from.map(1, "Declare, a map of 1")?;
                from.key("pairs")?;
                Down::Declare { pairs: List::read(&mut from)? }
            }
            name @ ("Publish" | "Positioned") => {
                if name == "Publish" {
                    from.map(3, "Publish, a map of 3")?;
                } else {
                    from.map(4, "Positioned, a map of 4")?;
                }
                from.key("slot")?;
                let slot = Slot(from.uint32("a slot past the 32 bits a table has")?);
                from.key("tier")?;
                let tier = tier(&mut from)?;
                from.key("record")?;
                let record = RecordId(id(&mut from, "a record id is 32 bytes")?);
                if name == "Publish" {
                    Down::Publish { slot, tier, record }
                } else {
                    Down::Positioned { slot, tier, record, values: position_values(&mut from)? }
                }
            }
            personality::NAME => Down::Personality { slot: personality::read(&mut from)? },
            personality::RUST_ARM64_SEH_V1 => Down::RustArm64SehV1 { slot: personality::read(&mut from)? },
            native::NAME => {
                let (library, words) = native::read(&mut from)?;
                Down::Native { library, words }
            }
            data::NAME => Down::Data { data: data::read(&mut from)? },
            thread_locals::NAME => {
                let (descriptor, ender) = thread_locals::read(&mut from)?;
                Down::ThreadLocals { descriptor, ender }
            }
            "Hooks" => {
                from.map(2, "Hooks, a map of 2")?;
                from.key("kind")?;
                let kind = HookKind::read(&mut from)?;
                from.key("slot")?;
                let slot = Slot(from.uint32("a slot past the 32 bits a table has")?);
                Down::Hooks { slot, kind }
            }
            "Promote" => {
                from.map(4, "Promote, a map of 4")?;
                from.key("slot")?;
                let slot = Slot(from.uint32("a slot past the 32 bits a table has")?);
                from.key("record")?;
                let record = RecordId(id(&mut from, "a record id is 32 bytes")?);
                let values = position_values(&mut from)?;
                from.key("inlined")?;
                let inlined = List::read(&mut from)?;
                Down::Promote { slot, record, inlined, values }
            }
            bytes::NAME => {
                let (record, at, total, part) = bytes::read(&mut from)?;
                Down::Bytes { record, at, total, part }
            }
            "SlotSig" => {
                from.map(1, "SlotSig, a map of 1")?;
                from.key("pairs")?;
                Down::SlotSig { pairs: List::read(&mut from)? }
            }
            "PatchSlot" => {
                from.map(3, "PatchSlot, a map of 3")?;
                from.key("txn")?;
                let txn = Txn(from.uint()?);
                from.key("binds")?;
                let binds = List::read(&mut from)?;
                from.key("together")?;
                let together = from.bool()?;
                Down::PatchSlot { txn, binds, together }
            }
            "UpdateBlob" => {
                from.map(2, "UpdateBlob, a map of 2")?;
                from.key("bytes")?;
                let opened = from.at();
                let bytes = from.bytes()?;
                if bytes.len() > MAX_HOT_BLOB_BYTES {
                    return Err(WireError::Range {
                        at: opened,
                        what: "UpdateBlob payload exceeds MAX_HOT_BLOB_BYTES (8 MiB)",
                    });
                }
                from.key("asset_id")?;
                let asset_id = from.uint()?;
                Down::UpdateBlob { asset_id, bytes }
            }
            "Failed" => {
                from.map(2, "Failed, a map of 2")?;
                from.key("why")?;
                let why = Failure::read(&mut from)?;
                from.key("need")?;
                let need = Needed::read(&mut from)?;
                Down::Failed { need, why }
            }
            _ => return Err(WireError::Variant { at: named }),
        };
        from.end()?;
        Ok((message, down))
    }
}

/// Placement checks the row count against the record. The wire can already reject partial words.
pub(super) fn position_values<'a>(from: &mut Reader<'a>) -> Result<&'a [u8], WireError> {
    from.key("values")?;
    let at = from.at();
    let values = from.bytes()?;
    if values.len() % 4 != 0 {
        return Err(WireError::Range { at, what: "source positions must be whole u32 values" });
    }
    Ok(values)
}

fn publication_fields<O: Bytes>(to: &mut Writer<'_, O>, slot: Slot, tier: Tier, record: RecordId) {
    to.text("slot");
    to.uint(u64::from(slot.0));
    to.text("tier");
    to.text(tier_name(tier));
    to.text("record");
    to.bytes(&record.0);
}

/// One frame onto the end of `out`: the length, then `{id, run, body}` with `body` writing the
/// body (the keys in the order of their encodings).
fn run_frame<O: Bytes>(
    id: u64,
    out: &mut O,
    body: impl FnOnce(&mut Writer<'_, O>),
) -> Result<(), WireError> {
    let start = out.as_mut_slice().len();
    out.extend_from_slice(&[0; 4]);
    let mut to = Writer::new(out);
    to.map(3);
    to.text("id");
    to.uint(id);
    to.text("run");
    to.uint(u64::from(RUN_SCHEMA));
    to.text("body");
    body(&mut to);
    super::finish_frame(out, start, LONGEST_FRAME)
}

/// Reads a run message's envelope up to its body: the id, and the reader at the body. The
/// schema comes before the body, so a message of another schema is refused as that, not as a
/// malformed body; the caller reads the body and then [`Reader::end`].
fn run_envelope(item: &[u8]) -> Result<(u64, Reader<'_>), WireError> {
    let mut from = Reader::frame(item)?;
    from.map(3, "a run message, a map of 3")?;
    from.key("id")?;
    let id = from.uint()?;
    from.key("run")?;
    let said = from.uint()?;
    if said != u64::from(RUN_SCHEMA) {
        return Err(WireError::RunSchema { said });
    }
    from.key("body")?;
    Ok((id, from))
}
