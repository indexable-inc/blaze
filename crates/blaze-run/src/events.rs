//! A run's event stream as blaze-format records in columns (bottom.md section 13): the parent
//! gathers the [`RunEvent`]s its machines say and writes them, every flush, as aligned [`Batch`]
//! buffers appended to the run's stream (`<name>.events`, each buffer at a multiple of
//! `blaze_format::ALIGN`, so a viewer opens each where it lies, mapped, with no copy).
//!
//! One row an event, one column a field: `kinds`, `at` (0 where an event has no time),
//! `values` (bytes for `Memory`, the status for `Ended`, else 0) and `keys` (the function, the
//! program or the test; zeros for none), plus `checkouts`, one a `Began` row in row order. Plain
//! columns are checked by their bounds alone, so opening a batch costs O(1) in its rows, and a
//! viewer that wants only failures reads `kinds` and the `keys` it picks. Keys and numbers only:
//! nothing of the machine but what the entry names.

use core::fmt;
use core::mem::offset_of;

use blaze_format::{FormatError, Record, Slice, WriteBuffer, Writer, WriterIn, WriterOpts, open, record};
use blaze_own::{Alloc, AllocFailure};
use blaze_own::blaze_int::{idx, Cast};

use crate::guarded::GuardedVec;
use crate::registry::RunEvent;
use crate::{CheckoutKey, InstanceKey, Nanos, TestId};

record! {
    /// One flush of a run's events, by columns of equal length (but `checkouts`).
    #[derive(Clone, Copy, Debug)]
    pub struct Batch: 1 {
        pub kinds: Slice<u8>,
        pub at: Slice<u64>,
        pub values: Slice<u64>,
        pub keys: Slice<[u8; 32]>,
        /// The checkout of each `Began` row, in row order.
        pub checkouts: Slice<[u8; 32]>,
    }
}

/// Why bytes are not a batch of events.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Bad {
    Format(FormatError),
    /// A column of another length than `kinds`.
    Column { column: &'static str, len: usize, rows: usize },
    /// A `checkouts` column of another length than the `Began` rows.
    Checkouts { len: usize, began: usize },
    Kind { row: usize, kind: u8 },
}

impl fmt::Display for Bad {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Bad::Format(error) => write!(f, "an event batch: {error}"),
            Bad::Column { column, len, rows } => {
                write!(f, "an event batch's column {column} has {len} rows, not {rows}")
            }
            Bad::Checkouts { len, began } => {
                write!(f, "an event batch has {len} checkouts for {began} runs begun")
            }
            Bad::Kind { row, kind } => write!(f, "an event batch's row {row} is of unknown kind {kind}"),
        }
    }
}

impl core::error::Error for Bad {}

const BEGAN: u8 = 0;
const COMPILING: u8 = 1;
const PUBLISHED: u8 = 2;
const TIERED: u8 = 3;
const FAILED: u8 = 4;
const PASSED: u8 = 5;
const TEST_FAILED: u8 = 6;
const MEMORY: u8 = 7;
const ENDED: u8 = 8;

/// One event's row: kind, time, value, key.
fn row(event: &RunEvent) -> (u8, u64, u64, [u8; 32]) {
    match *event {
        RunEvent::Began { at, program, .. } => (BEGAN, at.0, 0, program.0),
        RunEvent::Compiling { function } => (COMPILING, 0, 0, function.0),
        RunEvent::Published { function } => (PUBLISHED, 0, 0, function.0),
        RunEvent::Tiered { function } => (TIERED, 0, 0, function.0),
        RunEvent::Failed { function } => (FAILED, 0, 0, function.0),
        RunEvent::TestPassed { test } => (PASSED, 0, 0, test.0),
        RunEvent::TestFailed { test } => (TEST_FAILED, 0, 0, test.0),
        RunEvent::Memory { at, bytes } => (MEMORY, at.0, bytes, [0; 32]),
        RunEvent::Ended { at, status } => (ENDED, at.0, u64::from(u32::from_le_bytes(status.to_le_bytes())), [0; 32]),
    }
}

// Let the format writer build the final guarded output directly.
struct BatchAlloc<'a>(Alloc<'a>);
struct BatchBytes<'a>(GuardedVec<'a, u8>);

impl<'a> WriterIn for BatchAlloc<'a> {
    type Buffer = BatchBytes<'a>;

    fn buffer(self, capacity: usize) -> Self::Buffer {
        BatchBytes(GuardedVec::with_capacity_in(capacity, self.0))
    }
}

impl<'a> WriteBuffer for BatchBytes<'a> {
    type In = BatchAlloc<'a>;

    fn len(&self) -> usize {
        self.0.len()
    }

    fn clear(&mut self) {
        self.0.clear();
    }

    fn reserve(&mut self, additional: usize) {
        self.0.reserve(additional);
    }

    fn extend_from_slice(&mut self, bytes: &[u8]) {
        self.0.extend_from_slice(bytes);
    }

    fn resize(&mut self, len: usize, fill: u8) {
        self.0.resize(len, fill);
    }

    fn as_mut_slice(&mut self) -> &mut [u8] {
        self.0.as_mut_slice()
    }
}

/// Pushes one column, each value through `pick`: where it starts and how long it is.
fn column<T: Record>(
    writer: &mut Writer<BatchAlloc<'_>>,
    events: &[RunEvent],
    pick: impl Fn(&RunEvent) -> Option<T>,
) -> (u64, usize) {
    let start = writer.next::<T>();
    let mut len = 0;
    for value in events.iter().filter_map(pick) {
        writer.push(&value);
        len += 1;
    }
    (start, len)
}

/// Keep a single batch whenever its longest relative offset fits i32. Larger
/// flushes use consecutive aligned batches in the same stream.
pub fn write<'a>(events: &[RunEvent]) -> GuardedVec<'a, u8> using alloc: Alloc<'a> {
    // Per row: one kind, two u64s, a key and at most one checkout. Only
    // the kinds column needs padding (to the next u64).
    const MAX_ROWS: usize = (idx(i32::MAX.unsigned_abs()) - 7) / 81;
    if events.len() > MAX_ROWS {
        let began = events.iter().filter(|event| matches!(event, RunEvent::Began { .. })).count();
        let padded = events.len().saturating_add(7) & !7usize;
        let distance = padded.saturating_add(events.len().saturating_mul(48)).saturating_add(began.saturating_mul(32));
        if distance > (1usize << 31) {
            let mut stream = GuardedVec::new_in(alloc);
            for chunk in events.chunks(MAX_ROWS) {
                let batch = write_batch(chunk, alloc);
                stream.extend_from_slice(batch.as_slice());
            }
            return stream;
        }
    }
    write_batch(events, alloc)
}

fn write_batch<'a>(events: &[RunEvent], alloc: Alloc<'a>) -> GuardedVec<'a, u8> {
    let mut writer = Writer::new(WriterOpts { schema: Batch::SCHEMA, alloc: BatchAlloc(alloc), capacity: None });
    let kinds = column(&mut writer, events, |event| Some(row(event).0));
    let at = column(&mut writer, events, |event| Some(row(event).1));
    let values = column(&mut writer, events, |event| Some(row(event).2));
    let keys = column(&mut writer, events, |event| Some(row(event).3));
    let checkouts = column(&mut writer, events, |event| match event {
        RunEvent::Began { checkout, .. } => Some(checkout.0),
        RunEvent::Compiling { .. } | RunEvent::Published { .. } | RunEvent::Tiered { .. }
        | RunEvent::Failed { .. } | RunEvent::TestPassed { .. } | RunEvent::TestFailed { .. }
        | RunEvent::Memory { .. } | RunEvent::Ended { .. } => None,
    });
    let root = writer.next::<Batch>();
    let field = |offset: usize| root + Cast::<usize, u64>::widen(offset);
    let batch = Batch {
        kinds: Slice::between(field(offset_of!(Batch, kinds)), kinds.0, kinds.1),
        at: Slice::between(field(offset_of!(Batch, at)), at.0, at.1),
        values: Slice::between(field(offset_of!(Batch, values)), values.0, values.1),
        keys: Slice::between(field(offset_of!(Batch, keys)), keys.0, keys.1),
        checkouts: Slice::between(field(offset_of!(Batch, checkouts)), checkouts.0, checkouts.1),
    };
    let written = writer.push(&batch);
    writer.finish(written).0
}

/// Read one flush, including consecutive batches for oversized flushes.
pub fn read(buffer: &[u8], out: &mut GuardedVec<'_, RunEvent>) -> Result<(), Bad> {
    if buffer.len() <= idx(i32::MAX.unsigned_abs()) {
        return read_batch(buffer, out);
    }
    let mut rest = buffer;
    while !rest.is_empty() {
        let at = offset_of!(blaze_format::Header, len);
        let invalid = Bad::Format(FormatError::Header("invalid event batch length"));
        let Some(word) = rest.get(at..at + 8) else { return Err(invalid) };
        let mut bytes = [0; 8];
        bytes.copy_from_slice(word);
        let Ok(len) = usize::try_from(u64::from_le_bytes(bytes)) else { return Err(invalid) };
        if len < blaze_format::HEADER_LEN || len > rest.len() {
            return Err(invalid);
        }
        let (batch, tail) = rest.split_at(len);
        read_batch(batch, out)?;
        rest = tail;
    }
    Ok(())
}

fn read_batch(buffer: &[u8], out: &mut GuardedVec<'_, RunEvent>) -> Result<(), Bad> {
    let batch = open::<Batch>(buffer).map_err(Bad::Format)?;
    let kinds = batch.kinds.follow(buffer).map_err(Bad::Format)?;
    let at = batch.at.follow(buffer).map_err(Bad::Format)?;
    let values = batch.values.follow(buffer).map_err(Bad::Format)?;
    let keys = batch.keys.follow(buffer).map_err(Bad::Format)?;
    let checkouts = batch.checkouts.follow(buffer).map_err(Bad::Format)?;
    let rows = kinds.len();
    for (column, len) in [("at", at.len()), ("values", values.len()), ("keys", keys.len())] {
        if len != rows {
            return Err(Bad::Column { column, len, rows });
        }
    }
    let began = kinds.iter().filter(|kind| **kind == BEGAN).count();
    if checkouts.len() != began {
        return Err(Bad::Checkouts { len: checkouts.len(), began });
    }
    out.try_reserve(rows).map_err(|cause| Bad::Format(FormatError::Invalid {
        at: 0,
        what: match cause {
            AllocFailure::CapacityOverflow { .. } => "decoded event capacity overflow",
            AllocFailure::Refused { .. } => "allocator refused storage for decoded events",
        },
    }))?;
    let mut next_checkout = checkouts.iter();
    let columns = kinds.iter().zip(at).zip(values).zip(keys);
    for (row, (((&kind, &timestamp), value_ref), &key)) in columns.enumerate() {
        let (time, value) = (Nanos(timestamp), *value_ref);
        out.push(match kind {
            BEGAN => {
                let Some(checkout) = next_checkout.next() else {
                    return Err(Bad::Checkouts { len: checkouts.len(), began });
                };
                RunEvent::Began { at: time, program: InstanceKey(key), checkout: CheckoutKey(*checkout) }
            }
            COMPILING => RunEvent::Compiling { function: InstanceKey(key) },
            PUBLISHED => RunEvent::Published { function: InstanceKey(key) },
            TIERED => RunEvent::Tiered { function: InstanceKey(key) },
            FAILED => RunEvent::Failed { function: InstanceKey(key) },
            PASSED => RunEvent::TestPassed { test: TestId(key) },
            TEST_FAILED => RunEvent::TestFailed { test: TestId(key) },
            MEMORY => RunEvent::Memory { at: time, bytes: value },
            ENDED => {
                let bits = u32::try_from(value).map_err(|_| Bad::Format(FormatError::Bound {
                    at: Cast::<usize, u64>::widen(core::ptr::from_ref(value_ref).addr() - buffer.as_ptr().addr()),
                    what: "event exit status",
                    found: value,
                    bound: u64::from(u32::MAX),
                }))?;
                RunEvent::Ended { at: time, status: i32::from_le_bytes(bits.to_le_bytes()) }
            }
            kind => return Err(Bad::Kind { row, kind }),
        });
    }
    Ok(())
}
