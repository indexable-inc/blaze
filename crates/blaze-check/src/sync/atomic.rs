//! `std::sync::atomic`'s types. In a model each operation is a schedule point and a load reads
//! any store the model permits (`rt/memory.rs`); outside one each is `std`'s. A shim holds
//! `std`'s atomic (the value outside a model, and the newest store inside one), the value it
//! was made with (every execution starts from it), and its object id. Memory zeroed by an
//! allocator is a valid shim holding 0, as it is a valid `std` atomic.

use core::{
    cell::Cell,
    fmt,
    panic::Location,
    sync::atomic::{self as imp, AtomicU64 as Id, Ordering::Relaxed},
};

pub use core::sync::atomic::{Ordering, compiler_fence};

use crate::rt::{self, At, FENCE, Kind, Op, Runtime, memory::Value};

trait Word: Copy {
    fn encode(self) -> Value;
    fn decode(value: Value) -> Result<Self, String>;

    fn outcome(out: Result<Value, Value>) -> Result<Result<Self, Self>, String> {
        match out {
            Ok(old) => Ok(Ok(Self::decode(old)?)),
            Err(old) => Ok(Err(Self::decode(old)?)),
        }
    }
}

impl<T> Word for *mut T {
    fn encode(self) -> Value {
        Value::Pointer(self.cast())
    }

    fn decode(value: Value) -> Result<Self, String> {
        match value {
            Value::Pointer(ptr) => Ok(ptr.cast()),
            Value::Bits(_) => Err("numeric history for pointer atomic".into()),
        }
    }
}

/// A `std` atomic and its representation in the model.
trait Plain {
    type Word: Word;
    fn get(&self) -> Self::Word;
    fn put(&self, value: Self::Word);
}

/// Where a shim's state is, for the operations every type shares.
struct Loc<'a, P: Plain> {
    id: &'a Id,
    real: &'a P,
    init: P::Word,
}

impl<P: Plain> Loc<'_, P> {
    fn object(&self, rt: &mut Runtime) -> u32 {
        // Each execution starts it from the value it was made with: a `static` touched by an
        // earlier execution, or outside any model (another test in the process), brings none of
        // that in, so a model's outcomes never depend on what ran before it.
        rt.atomic(self.id, self.init.encode())
    }

    fn run<R>(
        &self,
        at: At,
        what: &'static str,
        kind: Kind,
        act: impl FnOnce(&mut Runtime, u32, Value) -> Result<R, String>,
    ) -> Option<R> {
        let obj = Cell::new(0);
        rt::op(
            at,
            what,
            |rt| {
                obj.set(self.object(rt));
                Ok(Op { obj: obj.get(), kind })
            },
            |rt| act(rt, obj.get(), self.real.get().encode()),
        )
    }

    fn load(&self, at: At, order: Ordering) -> Option<P::Word> {
        let kind = if order == Ordering::SeqCst { Kind::Also(FENCE) } else { Kind::Load };
        self.run(at, "load", kind, |rt, obj, real| {
            if !matches!(order, Relaxed | Ordering::Acquire | Ordering::SeqCst) {
                return Err(format!("invalid load ordering: {order:?}"));
            }
            rt.load(obj, order, at, real).and_then(P::Word::decode)
        })
    }

    fn store(&self, at: At, value: P::Word, order: Ordering) -> Option<()> {
        let kind = if order == Ordering::SeqCst { Kind::Also(FENCE) } else { Kind::Store };
        self.run(at, "store", kind, |rt, obj, real| {
            if !matches!(order, Relaxed | Ordering::Release | Ordering::SeqCst) {
                return Err(format!("invalid store ordering: {order:?}"));
            }
            rt.store(obj, value.encode(), order, at, real)?;
            self.real.put(value);
            Ok(())
        })
    }

    /// A read-modify-write: `f` gives the new value from the old, or `None` to fail (a
    /// compare-exchange's load with `failure`).
    fn rmw(
        &self,
        at: At,
        what: &'static str,
        success: Ordering,
        failure: Ordering,
        f: impl FnOnce(P::Word) -> Option<P::Word>,
    ) -> Option<Result<P::Word, P::Word>> {
        let kind = if success == Ordering::SeqCst || failure == Ordering::SeqCst {
            Kind::Also(FENCE)
        } else {
            Kind::Rmw
        };
        self.run(at, what, kind, |rt, obj, real| {
            let new = Cell::new(None);
            let out = rt.rmw(obj, success, failure, at, real, |old| {
                // On a mismatched history, do not publish. The failure returns
                // this same word for outcome() to diagnose.
                let Ok(old) = P::Word::decode(old) else { return None };
                new.set(f(old));
                new.get().map(Word::encode)
            })?;
            if let Some(new) = new.get() {
                self.real.put(new);
            }
            P::Word::outcome(out)
        })
    }

    fn swap(&self, at: At, value: P::Word, order: Ordering) -> Option<P::Word> {
        self.rmw(at, "swap", order, Ordering::Relaxed, |_| Some(value)).map(unwrap_either)
    }

    fn compare_exchange(
        &self,
        at: At,
        current: P::Word,
        new: P::Word,
        success: Ordering,
        failure: Ordering,
        weak: bool,
    ) -> Option<Result<P::Word, P::Word>> {
        let what = if weak { "compare_exchange_weak" } else { "compare_exchange" };
        let kind = if success == Ordering::SeqCst || failure == Ordering::SeqCst {
            Kind::Also(FENCE)
        } else {
            Kind::Rmw
        };
        self.run(at, what, kind, |rt, obj, real| {
            if !matches!(failure, Relaxed | Ordering::Acquire | Ordering::SeqCst) {
                return Err(format!("invalid failure ordering: {failure:?}"));
            }
            let out = rt.cas(obj, success, failure, at, real, current.encode(), new.encode(), weak)?;
            if out.is_ok() {
                self.real.put(new);
            }
            P::Word::outcome(out)
        })
    }

    fn fetch(
        &self,
        at: At,
        what: &'static str,
        order: Ordering,
        f: impl FnOnce(P::Word) -> P::Word,
    ) -> Option<P::Word> {
        self.rmw(at, what, order, Ordering::Relaxed, |old| Some(f(old))).map(unwrap_either)
    }

    /// `get_mut`: a non-atomic write every other access must be ordered with; puts the newest
    /// value in `real` for the caller to hand out.
    fn plain_write(&self, at: At) {
        let value = rt::with(|rt| {
            let obj = self.object(rt);
            rt.plain_write(obj, at, self.real.get().encode()).and_then(P::Word::decode)
        });
        match value {
            Some(Ok(value)) => self.real.put(value),
            Some(Err(found)) => rt::stop(found),
            None => {}
        }
    }

    /// `into_inner`: a non-atomic read of the newest value.
    fn plain_read(&self, at: At) -> Option<P::Word> {
        let value = rt::with(|rt| {
            let obj = self.object(rt);
            rt.plain_read(obj, at, self.real.get().encode()).and_then(P::Word::decode)
        })?;
        match value {
            Ok(value) => Some(value),
            Err(found) => rt::stop(found),
        }
    }
}

fn unwrap_either<W>(out: Result<W, W>) -> W {
    match out {
        Ok(it) | Err(it) => it,
    }
}

/// `std::sync::atomic::fence`. An SC fence is a schedule point (ordered with every SC access);
/// the others act on the thread's own clocks alone, so where they run among other threads'
/// operations changes nothing and they are not.
#[track_caller]
pub fn fence(order: Ordering) {
    if order == Ordering::Relaxed {
        rt::stop("there is no such thing as a relaxed fence".into());
    }
    let at = Location::caller();
    let done = if order == Ordering::SeqCst {
        rt::op(
            at,
            "fence",
            |_| Ok(Op { obj: FENCE, kind: Kind::Rmw }),
            |rt| {
                rt.fence(order);
                Ok(())
            },
        )
    } else {
        rt::with(|rt| {
            rt.note(at, "fence");
            rt.fence(order);
        })
    };
    if done.is_none() {
        imp::fence(order);
    }
}

// Keep the native atomic at its original width. Only the history representation
// widens (with sign extension for signed words).
mod integer {
    use core::ops::{BitAnd, BitOr, BitXor, Not};

    use super::{Id, Loc, Location, Ordering, Plain, Relaxed, Value, Word, fmt, imp};

    type Cas<T> = fn(&<T as Native>::Real, T, T, Ordering, Ordering) -> Result<T, T>;

    pub trait Native:
        Copy + fmt::Debug + Ord + BitAnd<Output = Self> + BitOr<Output = Self>
        + BitXor<Output = Self> + Not<Output = Self>
    {
        type Real;
        fn bits(self) -> u64;
        fn from_bits(bits: u64) -> Result<Self, String>;
        const ADD: fn(Self, Self) -> Self;
        const SUB: fn(Self, Self) -> Self;
        const LOAD: fn(&Self::Real, Ordering) -> Self;
        const STORE: fn(&Self::Real, Self, Ordering);
        const SWAP: fn(&Self::Real, Self, Ordering) -> Self;
        const FETCH_ADD: fn(&Self::Real, Self, Ordering) -> Self;
        const FETCH_SUB: fn(&Self::Real, Self, Ordering) -> Self;
        const FETCH_AND: fn(&Self::Real, Self, Ordering) -> Self;
        const FETCH_NAND: fn(&Self::Real, Self, Ordering) -> Self;
        const FETCH_OR: fn(&Self::Real, Self, Ordering) -> Self;
        const FETCH_XOR: fn(&Self::Real, Self, Ordering) -> Self;
        const FETCH_MAX: fn(&Self::Real, Self, Ordering) -> Self;
        const FETCH_MIN: fn(&Self::Real, Self, Ordering) -> Self;
        const COMPARE_EXCHANGE: Cas<Self>;
        const COMPARE_EXCHANGE_WEAK: Cas<Self>;
        const GET_MUT: fn(&mut Self::Real) -> &mut Self;
        const INTO_INNER: fn(Self::Real) -> Self;
    }

    impl<T: Native> Word for T {
        fn encode(self) -> Value {
            Value::Bits(self.bits())
        }

        fn decode(value: Value) -> Result<Self, String> {
            let Value::Bits(bits) = value else {
                return Err("pointer history for numeric atomic".into());
            };
            Self::from_bits(bits)
        }
    }

    pub struct Atomic<T: Native> {
        real: T::Real,
        init: T,
        id: Id,
    }

    impl<T: Native> Plain for Atomic<T> {
        type Word = T;

        fn get(&self) -> T {
            (T::LOAD)(&self.real, Relaxed)
        }

        fn put(&self, value: T) {
            (T::STORE)(&self.real, value, Relaxed);
        }
    }

    impl<T: Native> Atomic<T> {
        fn loc(&self) -> Loc<'_, Self> {
            Loc { id: &self.id, real: self, init: self.init }
        }

        #[track_caller]
        pub fn load(&self, order: Ordering) -> T {
            match self.loc().load(Location::caller(), order) {
                Some(value) => value,
                None => (T::LOAD)(&self.real, order),
            }
        }

        #[track_caller]
        pub fn store(&self, value: T, order: Ordering) {
            if self.loc().store(Location::caller(), value, order).is_none() {
                (T::STORE)(&self.real, value, order);
            }
        }

        #[track_caller]
        pub fn swap(&self, value: T, order: Ordering) -> T {
            match self.loc().swap(Location::caller(), value, order) {
                Some(old) => old,
                None => (T::SWAP)(&self.real, value, order),
            }
        }

        #[track_caller]
        pub fn compare_exchange(
            &self,
            current: T,
            new: T,
            success: Ordering,
            failure: Ordering,
        ) -> Result<T, T> {
            let at = Location::caller();
            match self.loc().compare_exchange(
                at, current, new, success, failure, false,
            ) {
                Some(out) => out,
                None => (T::COMPARE_EXCHANGE)(&self.real, current, new, success, failure),
            }
        }

        /// Like [`Self::compare_exchange`], but may also fail on a matching value.
        #[track_caller]
        pub fn compare_exchange_weak(
            &self,
            current: T,
            new: T,
            success: Ordering,
            failure: Ordering,
        ) -> Result<T, T> {
            let at = Location::caller();
            match self.loc().compare_exchange(
                at, current, new, success, failure, true,
            ) {
                Some(out) => out,
                None => (T::COMPARE_EXCHANGE_WEAK)(&self.real, current, new, success, failure),
            }
        }

        #[track_caller]
        pub fn fetch_add(&self, value: T, order: Ordering) -> T {
            let f = |old: T| (T::ADD)(old, value);
            match self.loc().fetch(Location::caller(), "fetch_add", order, f) {
                Some(old) => old,
                None => (T::FETCH_ADD)(&self.real, value, order),
            }
        }

        #[track_caller]
        pub fn fetch_sub(&self, value: T, order: Ordering) -> T {
            let f = |old: T| (T::SUB)(old, value);
            match self.loc().fetch(Location::caller(), "fetch_sub", order, f) {
                Some(old) => old,
                None => (T::FETCH_SUB)(&self.real, value, order),
            }
        }

        #[track_caller]
        pub fn fetch_and(&self, value: T, order: Ordering) -> T {
            let f = |old: T| old & value;
            match self.loc().fetch(Location::caller(), "fetch_and", order, f) {
                Some(old) => old,
                None => (T::FETCH_AND)(&self.real, value, order),
            }
        }

        #[track_caller]
        pub fn fetch_nand(&self, value: T, order: Ordering) -> T {
            let f = |old: T| !(old & value);
            match self.loc().fetch(Location::caller(), "fetch_nand", order, f) {
                Some(old) => old,
                None => (T::FETCH_NAND)(&self.real, value, order),
            }
        }

        #[track_caller]
        pub fn fetch_or(&self, value: T, order: Ordering) -> T {
            let f = |old: T| old | value;
            match self.loc().fetch(Location::caller(), "fetch_or", order, f) {
                Some(old) => old,
                None => (T::FETCH_OR)(&self.real, value, order),
            }
        }

        #[track_caller]
        pub fn fetch_xor(&self, value: T, order: Ordering) -> T {
            let f = |old: T| old ^ value;
            match self.loc().fetch(Location::caller(), "fetch_xor", order, f) {
                Some(old) => old,
                None => (T::FETCH_XOR)(&self.real, value, order),
            }
        }

        #[track_caller]
        pub fn fetch_max(&self, value: T, order: Ordering) -> T {
            let f = |old: T| old.max(value);
            match self.loc().fetch(Location::caller(), "fetch_max", order, f) {
                Some(old) => old,
                None => (T::FETCH_MAX)(&self.real, value, order),
            }
        }

        #[track_caller]
        pub fn fetch_min(&self, value: T, order: Ordering) -> T {
            let f = |old: T| old.min(value);
            match self.loc().fetch(Location::caller(), "fetch_min", order, f) {
                Some(old) => old,
                None => (T::FETCH_MIN)(&self.real, value, order),
            }
        }

        /// `std`'s loop: a load, then compare-exchanges until one succeeds or `f` gives up.
        #[track_caller]
        pub fn fetch_update<F>(
            &self,
            set_order: Ordering,
            fetch_order: Ordering,
            mut f: F,
        ) -> Result<T, T>
        where
            F: FnMut(T) -> Option<T>,
        {
            let mut prev = self.load(fetch_order);
            while let Some(next) = f(prev) {
                match self.compare_exchange_weak(prev, next, set_order, fetch_order) {
                    Ok(it) => return Ok(it),
                    Err(next_prev) => prev = next_prev,
                }
            }
            Err(prev)
        }

        #[track_caller]
        pub fn get_mut(&mut self) -> &mut T {
            self.loc().plain_write(Location::caller());
            (T::GET_MUT)(&mut self.real)
        }

        #[track_caller]
        pub fn into_inner(self) -> T {
            let value = self.loc().plain_read(Location::caller());
            match value {
                Some(value) => value,
                None => (T::INTO_INNER)(self.real),
            }
        }
    }

    impl<T: Native> fmt::Debug for Atomic<T> {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            fmt::Debug::fmt(&self.load(Relaxed), f)
        }
    }

    impl Native for u8 {
        type Real = imp::AtomicU8;

        fn bits(self) -> u64 {
            u64::from(self)
        }

        fn from_bits(bits: u64) -> Result<Self, String> {
            let wide = bits;
            u8::try_from(wide).map_err(|error| format!("atomic history {wide} outside u8: {error}"))
        }

        const ADD: fn(Self, Self) -> Self = u8::wrapping_add;
        const SUB: fn(Self, Self) -> Self = u8::wrapping_sub;
        const LOAD: fn(&Self::Real, Ordering) -> Self = imp::AtomicU8::load;
        const STORE: fn(&Self::Real, Self, Ordering) = imp::AtomicU8::store;
        const SWAP: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicU8::swap;
        const FETCH_ADD: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicU8::fetch_add;
        const FETCH_SUB: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicU8::fetch_sub;
        const FETCH_AND: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicU8::fetch_and;
        const FETCH_NAND: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicU8::fetch_nand;
        const FETCH_OR: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicU8::fetch_or;
        const FETCH_XOR: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicU8::fetch_xor;
        const FETCH_MAX: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicU8::fetch_max;
        const FETCH_MIN: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicU8::fetch_min;
        const COMPARE_EXCHANGE: Cas<Self> = imp::AtomicU8::compare_exchange;
        const COMPARE_EXCHANGE_WEAK: Cas<Self> = imp::AtomicU8::compare_exchange_weak;
        const GET_MUT: fn(&mut Self::Real) -> &mut Self = imp::AtomicU8::get_mut;
        const INTO_INNER: fn(Self::Real) -> Self = imp::AtomicU8::into_inner;
    }

    impl Atomic<u8> {
        pub const fn new(value: u8) -> Self {
            Self { real: imp::AtomicU8::new(value), init: value, id: Id::new(0) }
        }
    }

    impl Default for Atomic<u8> {
        fn default() -> Self {
            Self::new(0)
        }
    }

    impl From<u8> for Atomic<u8> {
        fn from(value: u8) -> Self {
            Self::new(value)
        }
    }

    impl Native for u16 {
        type Real = imp::AtomicU16;

        fn bits(self) -> u64 {
            u64::from(self)
        }

        fn from_bits(bits: u64) -> Result<Self, String> {
            let wide = bits;
            u16::try_from(wide).map_err(|error| format!("atomic history {wide} outside u16: {error}"))
        }

        const ADD: fn(Self, Self) -> Self = u16::wrapping_add;
        const SUB: fn(Self, Self) -> Self = u16::wrapping_sub;
        const LOAD: fn(&Self::Real, Ordering) -> Self = imp::AtomicU16::load;
        const STORE: fn(&Self::Real, Self, Ordering) = imp::AtomicU16::store;
        const SWAP: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicU16::swap;
        const FETCH_ADD: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicU16::fetch_add;
        const FETCH_SUB: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicU16::fetch_sub;
        const FETCH_AND: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicU16::fetch_and;
        const FETCH_NAND: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicU16::fetch_nand;
        const FETCH_OR: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicU16::fetch_or;
        const FETCH_XOR: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicU16::fetch_xor;
        const FETCH_MAX: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicU16::fetch_max;
        const FETCH_MIN: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicU16::fetch_min;
        const COMPARE_EXCHANGE: Cas<Self> = imp::AtomicU16::compare_exchange;
        const COMPARE_EXCHANGE_WEAK: Cas<Self> = imp::AtomicU16::compare_exchange_weak;
        const GET_MUT: fn(&mut Self::Real) -> &mut Self = imp::AtomicU16::get_mut;
        const INTO_INNER: fn(Self::Real) -> Self = imp::AtomicU16::into_inner;
    }

    impl Atomic<u16> {
        pub const fn new(value: u16) -> Self {
            Self { real: imp::AtomicU16::new(value), init: value, id: Id::new(0) }
        }
    }

    impl Default for Atomic<u16> {
        fn default() -> Self {
            Self::new(0)
        }
    }

    impl From<u16> for Atomic<u16> {
        fn from(value: u16) -> Self {
            Self::new(value)
        }
    }

    impl Native for u32 {
        type Real = imp::AtomicU32;

        fn bits(self) -> u64 {
            u64::from(self)
        }

        fn from_bits(bits: u64) -> Result<Self, String> {
            let wide = bits;
            u32::try_from(wide).map_err(|error| format!("atomic history {wide} outside u32: {error}"))
        }

        const ADD: fn(Self, Self) -> Self = u32::wrapping_add;
        const SUB: fn(Self, Self) -> Self = u32::wrapping_sub;
        const LOAD: fn(&Self::Real, Ordering) -> Self = imp::AtomicU32::load;
        const STORE: fn(&Self::Real, Self, Ordering) = imp::AtomicU32::store;
        const SWAP: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicU32::swap;
        const FETCH_ADD: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicU32::fetch_add;
        const FETCH_SUB: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicU32::fetch_sub;
        const FETCH_AND: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicU32::fetch_and;
        const FETCH_NAND: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicU32::fetch_nand;
        const FETCH_OR: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicU32::fetch_or;
        const FETCH_XOR: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicU32::fetch_xor;
        const FETCH_MAX: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicU32::fetch_max;
        const FETCH_MIN: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicU32::fetch_min;
        const COMPARE_EXCHANGE: Cas<Self> = imp::AtomicU32::compare_exchange;
        const COMPARE_EXCHANGE_WEAK: Cas<Self> = imp::AtomicU32::compare_exchange_weak;
        const GET_MUT: fn(&mut Self::Real) -> &mut Self = imp::AtomicU32::get_mut;
        const INTO_INNER: fn(Self::Real) -> Self = imp::AtomicU32::into_inner;
    }

    impl Atomic<u32> {
        pub const fn new(value: u32) -> Self {
            Self { real: imp::AtomicU32::new(value), init: value, id: Id::new(0) }
        }
    }

    impl Default for Atomic<u32> {
        fn default() -> Self {
            Self::new(0)
        }
    }

    impl From<u32> for Atomic<u32> {
        fn from(value: u32) -> Self {
            Self::new(value)
        }
    }

    impl Native for u64 {
        type Real = imp::AtomicU64;

        fn bits(self) -> u64 {
            self
        }

        fn from_bits(bits: u64) -> Result<Self, String> {
            Ok(bits)
        }

        const ADD: fn(Self, Self) -> Self = u64::wrapping_add;
        const SUB: fn(Self, Self) -> Self = u64::wrapping_sub;
        const LOAD: fn(&Self::Real, Ordering) -> Self = imp::AtomicU64::load;
        const STORE: fn(&Self::Real, Self, Ordering) = imp::AtomicU64::store;
        const SWAP: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicU64::swap;
        const FETCH_ADD: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicU64::fetch_add;
        const FETCH_SUB: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicU64::fetch_sub;
        const FETCH_AND: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicU64::fetch_and;
        const FETCH_NAND: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicU64::fetch_nand;
        const FETCH_OR: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicU64::fetch_or;
        const FETCH_XOR: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicU64::fetch_xor;
        const FETCH_MAX: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicU64::fetch_max;
        const FETCH_MIN: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicU64::fetch_min;
        const COMPARE_EXCHANGE: Cas<Self> = imp::AtomicU64::compare_exchange;
        const COMPARE_EXCHANGE_WEAK: Cas<Self> = imp::AtomicU64::compare_exchange_weak;
        const GET_MUT: fn(&mut Self::Real) -> &mut Self = imp::AtomicU64::get_mut;
        const INTO_INNER: fn(Self::Real) -> Self = imp::AtomicU64::into_inner;
    }

    impl Atomic<u64> {
        pub const fn new(value: u64) -> Self {
            Self { real: imp::AtomicU64::new(value), init: value, id: Id::new(0) }
        }
    }

    impl Default for Atomic<u64> {
        fn default() -> Self {
            Self::new(0)
        }
    }

    impl From<u64> for Atomic<u64> {
        fn from(value: u64) -> Self {
            Self::new(value)
        }
    }

    impl Native for usize {
        type Real = imp::AtomicUsize;

        fn bits(self) -> u64 {
            let wide = u64::try_from(self)
                .unwrap_or_else(|_| crate::fail("atomic word exceeds history width"));
            u64::from_ne_bytes(wide.to_ne_bytes())
        }

        fn from_bits(bits: u64) -> Result<Self, String> {
            let wide = bits;
            usize::try_from(wide).map_err(|error| format!("atomic history {wide} outside usize: {error}"))
        }

        const ADD: fn(Self, Self) -> Self = usize::wrapping_add;
        const SUB: fn(Self, Self) -> Self = usize::wrapping_sub;
        const LOAD: fn(&Self::Real, Ordering) -> Self = imp::AtomicUsize::load;
        const STORE: fn(&Self::Real, Self, Ordering) = imp::AtomicUsize::store;
        const SWAP: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicUsize::swap;
        const FETCH_ADD: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicUsize::fetch_add;
        const FETCH_SUB: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicUsize::fetch_sub;
        const FETCH_AND: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicUsize::fetch_and;
        const FETCH_NAND: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicUsize::fetch_nand;
        const FETCH_OR: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicUsize::fetch_or;
        const FETCH_XOR: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicUsize::fetch_xor;
        const FETCH_MAX: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicUsize::fetch_max;
        const FETCH_MIN: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicUsize::fetch_min;
        const COMPARE_EXCHANGE: Cas<Self> = imp::AtomicUsize::compare_exchange;
        const COMPARE_EXCHANGE_WEAK: Cas<Self> = imp::AtomicUsize::compare_exchange_weak;
        const GET_MUT: fn(&mut Self::Real) -> &mut Self = imp::AtomicUsize::get_mut;
        const INTO_INNER: fn(Self::Real) -> Self = imp::AtomicUsize::into_inner;
    }

    impl Atomic<usize> {
        pub const fn new(value: usize) -> Self {
            Self { real: imp::AtomicUsize::new(value), init: value, id: Id::new(0) }
        }
    }

    impl Default for Atomic<usize> {
        fn default() -> Self {
            Self::new(0)
        }
    }

    impl From<usize> for Atomic<usize> {
        fn from(value: usize) -> Self {
            Self::new(value)
        }
    }

    impl Native for i8 {
        type Real = imp::AtomicI8;

        fn bits(self) -> u64 {
            u64::from_ne_bytes(i64::from(self).to_ne_bytes())
        }

        fn from_bits(bits: u64) -> Result<Self, String> {
            let wide = i64::from_ne_bytes(bits.to_ne_bytes());
            i8::try_from(wide).map_err(|error| format!("atomic history {wide} outside i8: {error}"))
        }

        const ADD: fn(Self, Self) -> Self = i8::wrapping_add;
        const SUB: fn(Self, Self) -> Self = i8::wrapping_sub;
        const LOAD: fn(&Self::Real, Ordering) -> Self = imp::AtomicI8::load;
        const STORE: fn(&Self::Real, Self, Ordering) = imp::AtomicI8::store;
        const SWAP: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicI8::swap;
        const FETCH_ADD: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicI8::fetch_add;
        const FETCH_SUB: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicI8::fetch_sub;
        const FETCH_AND: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicI8::fetch_and;
        const FETCH_NAND: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicI8::fetch_nand;
        const FETCH_OR: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicI8::fetch_or;
        const FETCH_XOR: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicI8::fetch_xor;
        const FETCH_MAX: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicI8::fetch_max;
        const FETCH_MIN: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicI8::fetch_min;
        const COMPARE_EXCHANGE: Cas<Self> = imp::AtomicI8::compare_exchange;
        const COMPARE_EXCHANGE_WEAK: Cas<Self> = imp::AtomicI8::compare_exchange_weak;
        const GET_MUT: fn(&mut Self::Real) -> &mut Self = imp::AtomicI8::get_mut;
        const INTO_INNER: fn(Self::Real) -> Self = imp::AtomicI8::into_inner;
    }

    impl Atomic<i8> {
        pub const fn new(value: i8) -> Self {
            Self { real: imp::AtomicI8::new(value), init: value, id: Id::new(0) }
        }
    }

    impl Default for Atomic<i8> {
        fn default() -> Self {
            Self::new(0)
        }
    }

    impl From<i8> for Atomic<i8> {
        fn from(value: i8) -> Self {
            Self::new(value)
        }
    }

    impl Native for i16 {
        type Real = imp::AtomicI16;

        fn bits(self) -> u64 {
            let wide = i64::from(self);
            u64::from_ne_bytes(wide.to_ne_bytes())
        }

        fn from_bits(bits: u64) -> Result<Self, String> {
            let wide = i64::from_ne_bytes(bits.to_ne_bytes());
            i16::try_from(wide).map_err(|error| format!("atomic history {wide} outside i16: {error}"))
        }

        const ADD: fn(Self, Self) -> Self = i16::wrapping_add;
        const SUB: fn(Self, Self) -> Self = i16::wrapping_sub;
        const LOAD: fn(&Self::Real, Ordering) -> Self = imp::AtomicI16::load;
        const STORE: fn(&Self::Real, Self, Ordering) = imp::AtomicI16::store;
        const SWAP: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicI16::swap;
        const FETCH_ADD: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicI16::fetch_add;
        const FETCH_SUB: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicI16::fetch_sub;
        const FETCH_AND: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicI16::fetch_and;
        const FETCH_NAND: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicI16::fetch_nand;
        const FETCH_OR: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicI16::fetch_or;
        const FETCH_XOR: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicI16::fetch_xor;
        const FETCH_MAX: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicI16::fetch_max;
        const FETCH_MIN: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicI16::fetch_min;
        const COMPARE_EXCHANGE: Cas<Self> = imp::AtomicI16::compare_exchange;
        const COMPARE_EXCHANGE_WEAK: Cas<Self> = imp::AtomicI16::compare_exchange_weak;
        const GET_MUT: fn(&mut Self::Real) -> &mut Self = imp::AtomicI16::get_mut;
        const INTO_INNER: fn(Self::Real) -> Self = imp::AtomicI16::into_inner;
    }

    impl Atomic<i16> {
        pub const fn new(value: i16) -> Self {
            Self { real: imp::AtomicI16::new(value), init: value, id: Id::new(0) }
        }
    }

    impl Default for Atomic<i16> {
        fn default() -> Self {
            Self::new(0)
        }
    }

    impl From<i16> for Atomic<i16> {
        fn from(value: i16) -> Self {
            Self::new(value)
        }
    }

    impl Native for i32 {
        type Real = imp::AtomicI32;

        fn bits(self) -> u64 {
            let wide = i64::from(self);
            u64::from_ne_bytes(wide.to_ne_bytes())
        }

        fn from_bits(bits: u64) -> Result<Self, String> {
            let wide = i64::from_ne_bytes(bits.to_ne_bytes());
            i32::try_from(wide).map_err(|error| format!("atomic history {wide} outside i32: {error}"))
        }

        const ADD: fn(Self, Self) -> Self = i32::wrapping_add;
        const SUB: fn(Self, Self) -> Self = i32::wrapping_sub;
        const LOAD: fn(&Self::Real, Ordering) -> Self = imp::AtomicI32::load;
        const STORE: fn(&Self::Real, Self, Ordering) = imp::AtomicI32::store;
        const SWAP: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicI32::swap;
        const FETCH_ADD: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicI32::fetch_add;
        const FETCH_SUB: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicI32::fetch_sub;
        const FETCH_AND: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicI32::fetch_and;
        const FETCH_NAND: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicI32::fetch_nand;
        const FETCH_OR: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicI32::fetch_or;
        const FETCH_XOR: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicI32::fetch_xor;
        const FETCH_MAX: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicI32::fetch_max;
        const FETCH_MIN: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicI32::fetch_min;
        const COMPARE_EXCHANGE: Cas<Self> = imp::AtomicI32::compare_exchange;
        const COMPARE_EXCHANGE_WEAK: Cas<Self> = imp::AtomicI32::compare_exchange_weak;
        const GET_MUT: fn(&mut Self::Real) -> &mut Self = imp::AtomicI32::get_mut;
        const INTO_INNER: fn(Self::Real) -> Self = imp::AtomicI32::into_inner;
    }

    impl Atomic<i32> {
        pub const fn new(value: i32) -> Self {
            Self { real: imp::AtomicI32::new(value), init: value, id: Id::new(0) }
        }
    }

    impl Default for Atomic<i32> {
        fn default() -> Self {
            Self::new(0)
        }
    }

    impl From<i32> for Atomic<i32> {
        fn from(value: i32) -> Self {
            Self::new(value)
        }
    }

    impl Native for i64 {
        type Real = imp::AtomicI64;

        fn bits(self) -> u64 {
            u64::from_ne_bytes(self.to_ne_bytes())
        }

        fn from_bits(bits: u64) -> Result<Self, String> {
            Ok(i64::from_ne_bytes(bits.to_ne_bytes()))
        }

        const ADD: fn(Self, Self) -> Self = i64::wrapping_add;
        const SUB: fn(Self, Self) -> Self = i64::wrapping_sub;
        const LOAD: fn(&Self::Real, Ordering) -> Self = imp::AtomicI64::load;
        const STORE: fn(&Self::Real, Self, Ordering) = imp::AtomicI64::store;
        const SWAP: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicI64::swap;
        const FETCH_ADD: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicI64::fetch_add;
        const FETCH_SUB: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicI64::fetch_sub;
        const FETCH_AND: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicI64::fetch_and;
        const FETCH_NAND: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicI64::fetch_nand;
        const FETCH_OR: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicI64::fetch_or;
        const FETCH_XOR: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicI64::fetch_xor;
        const FETCH_MAX: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicI64::fetch_max;
        const FETCH_MIN: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicI64::fetch_min;
        const COMPARE_EXCHANGE: Cas<Self> = imp::AtomicI64::compare_exchange;
        const COMPARE_EXCHANGE_WEAK: Cas<Self> = imp::AtomicI64::compare_exchange_weak;
        const GET_MUT: fn(&mut Self::Real) -> &mut Self = imp::AtomicI64::get_mut;
        const INTO_INNER: fn(Self::Real) -> Self = imp::AtomicI64::into_inner;
    }

    impl Atomic<i64> {
        pub const fn new(value: i64) -> Self {
            Self { real: imp::AtomicI64::new(value), init: value, id: Id::new(0) }
        }
    }

    impl Default for Atomic<i64> {
        fn default() -> Self {
            Self::new(0)
        }
    }

    impl From<i64> for Atomic<i64> {
        fn from(value: i64) -> Self {
            Self::new(value)
        }
    }

    impl Native for isize {
        type Real = imp::AtomicIsize;

        fn bits(self) -> u64 {
            let wide = i64::try_from(self)
                .unwrap_or_else(|_| crate::fail("atomic word exceeds history width"));
            u64::from_ne_bytes(wide.to_ne_bytes())
        }

        fn from_bits(bits: u64) -> Result<Self, String> {
            let wide = i64::from_ne_bytes(bits.to_ne_bytes());
            isize::try_from(wide).map_err(|error| format!("atomic history {wide} outside isize: {error}"))
        }

        const ADD: fn(Self, Self) -> Self = isize::wrapping_add;
        const SUB: fn(Self, Self) -> Self = isize::wrapping_sub;
        const LOAD: fn(&Self::Real, Ordering) -> Self = imp::AtomicIsize::load;
        const STORE: fn(&Self::Real, Self, Ordering) = imp::AtomicIsize::store;
        const SWAP: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicIsize::swap;
        const FETCH_ADD: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicIsize::fetch_add;
        const FETCH_SUB: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicIsize::fetch_sub;
        const FETCH_AND: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicIsize::fetch_and;
        const FETCH_NAND: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicIsize::fetch_nand;
        const FETCH_OR: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicIsize::fetch_or;
        const FETCH_XOR: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicIsize::fetch_xor;
        const FETCH_MAX: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicIsize::fetch_max;
        const FETCH_MIN: fn(&Self::Real, Self, Ordering) -> Self = imp::AtomicIsize::fetch_min;
        const COMPARE_EXCHANGE: Cas<Self> = imp::AtomicIsize::compare_exchange;
        const COMPARE_EXCHANGE_WEAK: Cas<Self> = imp::AtomicIsize::compare_exchange_weak;
        const GET_MUT: fn(&mut Self::Real) -> &mut Self = imp::AtomicIsize::get_mut;
        const INTO_INNER: fn(Self::Real) -> Self = imp::AtomicIsize::into_inner;
    }

    impl Atomic<isize> {
        pub const fn new(value: isize) -> Self {
            Self { real: imp::AtomicIsize::new(value), init: value, id: Id::new(0) }
        }
    }

    impl Default for Atomic<isize> {
        fn default() -> Self {
            Self::new(0)
        }
    }

    impl From<isize> for Atomic<isize> {
        fn from(value: isize) -> Self {
            Self::new(value)
        }
    }
}

/// `std::sync::atomic::AtomicU8`.
pub type AtomicU8 = integer::Atomic<u8>;
/// `std::sync::atomic::AtomicU16`.
pub type AtomicU16 = integer::Atomic<u16>;
/// `std::sync::atomic::AtomicU32`.
pub type AtomicU32 = integer::Atomic<u32>;
/// `std::sync::atomic::AtomicU64`.
pub type AtomicU64 = integer::Atomic<u64>;
/// `std::sync::atomic::AtomicUsize`.
pub type AtomicUsize = integer::Atomic<usize>;
/// `std::sync::atomic::AtomicI8`.
pub type AtomicI8 = integer::Atomic<i8>;
/// `std::sync::atomic::AtomicI16`.
pub type AtomicI16 = integer::Atomic<i16>;
/// `std::sync::atomic::AtomicI32`.
pub type AtomicI32 = integer::Atomic<i32>;
/// `std::sync::atomic::AtomicI64`.
pub type AtomicI64 = integer::Atomic<i64>;
/// `std::sync::atomic::AtomicIsize`.
pub type AtomicIsize = integer::Atomic<isize>;

impl Plain for imp::AtomicBool {
    type Word = u64;

    #[inline]
    fn get(&self) -> u64 {
        u64::from(self.load(Relaxed))
    }

    #[inline]
    fn put(&self, value: u64) {
        self.store(value != 0, Relaxed);
    }
}

/// `std::sync::atomic::AtomicBool`.
pub struct AtomicBool {
    real: imp::AtomicBool,
    init: bool,
    id: Id,
}

impl AtomicBool {
    pub const fn new(value: bool) -> AtomicBool {
        AtomicBool { real: imp::AtomicBool::new(value), init: value, id: Id::new(0) }
    }

    fn loc(&self) -> Loc<'_, imp::AtomicBool> {
        Loc { id: &self.id, real: &self.real, init: u64::from(self.init) }
    }

    #[track_caller]
    pub fn load(&self, order: Ordering) -> bool {
        match self.loc().load(Location::caller(), order) {
            Some(value) => value != 0,
            None => self.real.load(order),
        }
    }

    #[track_caller]
    pub fn store(&self, value: bool, order: Ordering) {
        if self.loc().store(Location::caller(), u64::from(value), order).is_none() {
            self.real.store(value, order);
        }
    }

    #[track_caller]
    pub fn swap(&self, value: bool, order: Ordering) -> bool {
        match self.loc().swap(Location::caller(), u64::from(value), order) {
            Some(old) => old != 0,
            None => self.real.swap(value, order),
        }
    }

    #[track_caller]
    pub fn compare_exchange(
        &self,
        current: bool,
        new: bool,
        success: Ordering,
        failure: Ordering,
    ) -> Result<bool, bool> {
        let at = Location::caller();
        let (current64, new64) = (u64::from(current), u64::from(new));
        match self.loc().compare_exchange(at, current64, new64, success, failure, false) {
            Some(out) => out.map(|it| it != 0).map_err(|it| it != 0),
            None => self.real.compare_exchange(current, new, success, failure),
        }
    }

    /// Like [`Self::compare_exchange`], but may also fail on a matching value.
    #[track_caller]
    pub fn compare_exchange_weak(
        &self,
        current: bool,
        new: bool,
        success: Ordering,
        failure: Ordering,
    ) -> Result<bool, bool> {
        let at = Location::caller();
        let (current64, new64) = (u64::from(current), u64::from(new));
        match self.loc().compare_exchange(at, current64, new64, success, failure, true) {
            Some(out) => out.map(|it| it != 0).map_err(|it| it != 0),
            None => self.real.compare_exchange_weak(current, new, success, failure),
        }
    }

    #[track_caller]
    pub fn fetch_and(&self, value: bool, order: Ordering) -> bool {
        let f = |old: u64| old & u64::from(value);
        match self.loc().fetch(Location::caller(), "fetch_and", order, f) {
            Some(old) => old != 0,
            None => self.real.fetch_and(value, order),
        }
    }

    #[track_caller]
    pub fn fetch_nand(&self, value: bool, order: Ordering) -> bool {
        let f = |old: u64| u64::from(!(old != 0 && value));
        match self.loc().fetch(Location::caller(), "fetch_nand", order, f) {
            Some(old) => old != 0,
            None => self.real.fetch_nand(value, order),
        }
    }

    #[track_caller]
    pub fn fetch_or(&self, value: bool, order: Ordering) -> bool {
        let f = |old: u64| old | u64::from(value);
        match self.loc().fetch(Location::caller(), "fetch_or", order, f) {
            Some(old) => old != 0,
            None => self.real.fetch_or(value, order),
        }
    }

    #[track_caller]
    pub fn fetch_xor(&self, value: bool, order: Ordering) -> bool {
        let f = |old: u64| old ^ u64::from(value);
        match self.loc().fetch(Location::caller(), "fetch_xor", order, f) {
            Some(old) => old != 0,
            None => self.real.fetch_xor(value, order),
        }
    }

    #[track_caller]
    pub fn fetch_not(&self, order: Ordering) -> bool {
        self.fetch_xor(true, order)
    }

    #[track_caller]
    pub fn fetch_update<F>(
        &self,
        set_order: Ordering,
        fetch_order: Ordering,
        mut f: F,
    ) -> Result<bool, bool>
    where
        F: FnMut(bool) -> Option<bool>,
    {
        let mut prev = self.load(fetch_order);
        while let Some(next) = f(prev) {
            match self.compare_exchange_weak(prev, next, set_order, fetch_order) {
                Ok(it) => return Ok(it),
                Err(next_prev) => prev = next_prev,
            }
        }
        Err(prev)
    }

    #[track_caller]
    pub fn get_mut(&mut self) -> &mut bool {
        self.loc().plain_write(Location::caller());
        self.real.get_mut()
    }

    #[track_caller]
    pub fn into_inner(self) -> bool {
        let value = self.loc().plain_read(Location::caller());
        match value {
            Some(value) => value != 0,
            None => self.real.into_inner(),
        }
    }
}

impl Default for AtomicBool {
    fn default() -> AtomicBool {
        AtomicBool::new(false)
    }
}

impl From<bool> for AtomicBool {
    fn from(value: bool) -> AtomicBool {
        AtomicBool::new(value)
    }
}

impl fmt::Debug for AtomicBool {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&self.load(Relaxed), f)
    }
}

impl<T> Plain for imp::AtomicPtr<T> {
    type Word = *mut T;

    #[inline]
    fn get(&self) -> *mut T {
        self.load(Relaxed)
    }

    #[inline]
    fn put(&self, value: *mut T) {
        self.store(value, Relaxed);
    }
}

/// `std::sync::atomic::AtomicPtr`. The model keeps pointers intact, including
/// when a load selects an older store at the same address.
pub struct AtomicPtr<T> {
    real: imp::AtomicPtr<T>,
    /// The pointer it was made with (in an atomic: a raw pointer is neither `Send` nor `Sync`).
    init: imp::AtomicPtr<T>,
    id: Id,
}

impl<T> AtomicPtr<T> {
    pub const fn new(ptr: *mut T) -> AtomicPtr<T> {
        AtomicPtr { real: imp::AtomicPtr::new(ptr), init: imp::AtomicPtr::new(ptr), id: Id::new(0) }
    }

    fn loc(&self) -> Loc<'_, imp::AtomicPtr<T>> {
        Loc { id: &self.id, real: &self.real, init: self.init.load(Relaxed) }
    }

    #[track_caller]
    pub fn load(&self, order: Ordering) -> *mut T {
        match self.loc().load(Location::caller(), order) {
            Some(value) => value,
            None => self.real.load(order),
        }
    }

    #[track_caller]
    pub fn store(&self, ptr: *mut T, order: Ordering) {
        if self.loc().store(Location::caller(), ptr, order).is_none() {
            self.real.store(ptr, order);
        }
    }

    #[track_caller]
    pub fn swap(&self, ptr: *mut T, order: Ordering) -> *mut T {
        match self.loc().swap(Location::caller(), ptr, order) {
            Some(old) => old,
            None => self.real.swap(ptr, order),
        }
    }

    #[track_caller]
    pub fn compare_exchange(
        &self,
        current: *mut T,
        new: *mut T,
        success: Ordering,
        failure: Ordering,
    ) -> Result<*mut T, *mut T> {
        let at = Location::caller();
        match self.loc().compare_exchange(at, current, new, success, failure, false) {
            Some(out) => out,
            None => self.real.compare_exchange(current, new, success, failure),
        }
    }

    /// Like [`Self::compare_exchange`], but may also fail on a matching value.
    #[track_caller]
    pub fn compare_exchange_weak(
        &self,
        current: *mut T,
        new: *mut T,
        success: Ordering,
        failure: Ordering,
    ) -> Result<*mut T, *mut T> {
        let at = Location::caller();
        match self.loc().compare_exchange(at, current, new, success, failure, true) {
            Some(out) => out,
            None => self.real.compare_exchange_weak(current, new, success, failure),
        }
    }

    #[track_caller]
    pub fn fetch_update<F>(
        &self,
        set_order: Ordering,
        fetch_order: Ordering,
        mut f: F,
    ) -> Result<*mut T, *mut T>
    where
        F: FnMut(*mut T) -> Option<*mut T>,
    {
        let mut prev = self.load(fetch_order);
        while let Some(next) = f(prev) {
            match self.compare_exchange_weak(prev, next, set_order, fetch_order) {
                Ok(it) => return Ok(it),
                Err(next_prev) => prev = next_prev,
            }
        }
        Err(prev)
    }

    #[track_caller]
    pub fn get_mut(&mut self) -> &mut *mut T {
        self.loc().plain_write(Location::caller());
        self.real.get_mut()
    }

    #[track_caller]
    pub fn into_inner(self) -> *mut T {
        let value = self.loc().plain_read(Location::caller());
        match value {
            Some(value) => value,
            None => self.real.into_inner(),
        }
    }
}

impl<T> Default for AtomicPtr<T> {
    fn default() -> AtomicPtr<T> {
        AtomicPtr::new(core::ptr::null_mut())
    }
}

impl<T> From<*mut T> for AtomicPtr<T> {
    fn from(ptr: *mut T) -> AtomicPtr<T> {
        AtomicPtr::new(ptr)
    }
}

impl<T> fmt::Debug for AtomicPtr<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let ptr = self.load(Relaxed);
        if rt::in_model() {
            // Keep the modeled load, but leave host addresses out of replay reports.
            f.write_str(if ptr.is_null() { "null" } else { "non-null" })
        } else {
            fmt::Debug::fmt(&ptr, f)
        }
    }
}
