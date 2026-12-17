//! [`Brief`]: the projection of a `Used` a span row keeps (20 numbers, 160 bytes, against a
//! `Used`'s 1.5 KB), each a monotone counter so a stretch is the difference of two.

use blaze_meter::{Cells, Count, Meter, Reading, System, Tally, Waited};

/// One number of a [`Brief`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Field {
    Instructions,
    Cycles,
    UserNs,
    SystemNs,
    Faults,
    Allocs,
    HeapBytes,
    Frees,
    FreedBytes,
    ArenaBytes,
    Mapped,
    StoreGets,
    StoreRead,
    StorePuts,
    StorePutBytes,
    Hashed,
    Calls,
    CallNs,
    Waits,
    WaitNs,
}

/// How many [`Field`]s.
pub const FIELDS: usize = 20;

impl Field {
    /// Every field, in the printed and encoded order.
    pub const ALL: [Field; FIELDS] = [
        Field::Instructions,
        Field::Cycles,
        Field::UserNs,
        Field::SystemNs,
        Field::Faults,
        Field::Allocs,
        Field::HeapBytes,
        Field::Frees,
        Field::FreedBytes,
        Field::ArenaBytes,
        Field::Mapped,
        Field::StoreGets,
        Field::StoreRead,
        Field::StorePuts,
        Field::StorePutBytes,
        Field::Hashed,
        Field::Calls,
        Field::CallNs,
        Field::Waits,
        Field::WaitNs,
    ];

    pub(super) const fn index(self) -> usize {
        self as usize
    }

    pub const fn name(self) -> &'static str {
        match self {
            Field::Instructions => "instr",
            Field::Cycles => "cycles",
            Field::UserNs => "user",
            Field::SystemNs => "sys",
            Field::Faults => "faults",
            Field::Allocs => "allocs",
            Field::HeapBytes => "heap",
            Field::Frees => "frees",
            Field::FreedBytes => "freed",
            Field::ArenaBytes => "frames",
            Field::Mapped => "mapped",
            Field::StoreGets => "store gets",
            Field::StoreRead => "store read",
            Field::StorePuts => "puts",
            Field::StorePutBytes => "put",
            Field::Hashed => "hashed",
            Field::Calls => "calls",
            Field::CallNs => "in calls",
            Field::Waits => "waits",
            Field::WaitNs => "waited",
        }
    }

    /// Whether the field is a time in ns, a size in bytes, or a count (how it is printed).
    pub const fn unit(self) -> Unit {
        match self {
            Field::UserNs | Field::SystemNs | Field::CallNs | Field::WaitNs => Unit::Ns,
            Field::HeapBytes | Field::FreedBytes | Field::ArenaBytes | Field::Mapped | Field::StoreRead | Field::StorePutBytes | Field::Hashed => {
                Unit::Bytes
            }
            Field::Instructions | Field::Cycles | Field::Faults | Field::Allocs | Field::Frees
            | Field::StoreGets | Field::StorePuts | Field::Calls | Field::Waits => Unit::Count,
        }
    }
}

/// How a field is printed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Unit {
    Count,
    Bytes,
    Ns,
}

/// The numbers a span keeps, by [`Field`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Brief {
    pub v: [u64; FIELDS],
}

fn got(reading: Reading) -> u64 {
    match reading.got() {
        Some(n) => n,
        None => 0,
    }
}

impl Brief {
    pub const ZERO: Brief = Brief { v: [0; FIELDS] };

    pub const fn get(&self, field: Field) -> u64 {
        self.v[field.index()]
    }

    /// The projection of `cells` and `waited`, and of `system` where given (a reading the
    /// system does not give is 0).
    pub fn of(cells: &Cells, waited: &Waited, system: Option<&System>) -> Brief {
        let mut v = [0u64; FIELDS];
        if let Some(system) = system {
            v[Field::Instructions.index()] = got(system.instructions);
            v[Field::Cycles.index()] = got(system.cycles);
            v[Field::UserNs.index()] = got(system.user_ns);
            v[Field::SystemNs.index()] = got(system.system_ns);
            v[Field::Faults.index()] = got(system.faults());
        }
        let count = |c: Count| cells.counts[c as usize];
        v[Field::Allocs.index()] = cells.sizes.iter().fold(0u64, |sum, n| sum.saturating_add(*n));
        v[Field::HeapBytes.index()] = count(Count::HeapBytes);
        v[Field::Frees.index()] = count(Count::HeapFrees);
        v[Field::FreedBytes.index()] = count(Count::HeapFreedBytes);
        v[Field::ArenaBytes.index()] = cells.frame_bytes.iter().fold(0u64, |sum, n| sum.saturating_add(*n));
        v[Field::Mapped.index()] = count(Count::Mapped);
        v[Field::StoreGets.index()] = count(Count::StoreGets);
        v[Field::StoreRead.index()] = count(Count::StoreRead);
        v[Field::StorePuts.index()] = count(Count::StorePuts);
        v[Field::StorePutBytes.index()] = count(Count::StorePutBytes);
        v[Field::Hashed.index()] = count(Count::Hashed);
        v[Field::Calls.index()] = cells.calls.iter().copied().fold(0u64, u64::saturating_add);
        v[Field::CallNs.index()] = cells.call_ns.iter().copied().fold(0u64, u64::saturating_add);
        let (waits, wait_ns) = waited.total();
        v[Field::Waits.index()] = waits;
        v[Field::WaitNs.index()] = wait_ns;
        Brief { v }
    }

    /// The worker's `tally` alone: what a simulation feeds, where the thread's own cells
    /// count the harness's allocations too.
    pub fn of_tally(tally: &Tally) -> Brief {
        Brief::of(tally.cells(), tally.waits(), None)
    }

    /// `Spans`' snapshot: the thread's cells and the worker's `tally`, no system call.
    pub fn now(tally: &Tally) -> Brief {
        Brief::of(&blaze_meter::cells().plus(tally.cells()), tally.waits(), None)
    }

    /// `Detail`'s snapshot: [`Meter::now_with`], the system read too.
    pub fn now_detailed(tally: &Tally) -> Brief {
        let meter = Meter::now_with(tally);
        Brief::of(&meter.cells, &meter.waited, Some(&meter.system))
    }

    /// What was added from `before` to `self`. Uses saturating subtraction so a transient
    /// non-monotonic OS counter reading or mismatched drop order never wraps to `~u64::MAX`.
    pub fn since(&self, before: &Brief) -> Brief {
        let mut v = [0u64; FIELDS];
        for (at, out) in v.iter_mut().enumerate() {
            *out = self.v[at].saturating_sub(before.v[at]);
        }
        Brief { v }
    }

    pub fn plus(&mut self, other: &Brief) {
        for (mine, theirs) in self.v.iter_mut().zip(other.v.iter()) {
            *mine = mine.saturating_add(*theirs);
        }
    }

    pub fn most(&mut self, other: &Brief) {
        for (mine, theirs) in self.v.iter_mut().zip(other.v.iter()) {
            if *theirs > *mine {
                *mine = *theirs;
            }
        }
    }
}
