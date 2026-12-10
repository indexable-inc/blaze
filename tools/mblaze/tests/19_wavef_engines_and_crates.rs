use core::sync::atomic::{AtomicU64, Ordering};

/* 1. Wired const_eval.c: const fn scalar, enum method, struct const init, const array len */
#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    Fast,
    Safe,
    Strict,
}

impl Mode {
    pub const fn weight(self) -> usize {
        match self {
            Mode::Fast => 2,
            Mode::Safe => 4,
            Mode::Strict => 8,
        }
    }
}

const fn double_plus_one(x: usize) -> usize {
    x * 2 + 1
}

struct BuildCfg {
    slots: usize,
    mode: Option<Mode>,
}

const DEFAULT_SLOTS: usize = double_plus_one(Mode::Safe.weight());
const DEFAULT_CFG: BuildCfg = BuildCfg {
    slots: Mode::Strict.weight(),
    mode: Some(Mode::Strict),
};

/* 2. Wired trait_solver.c: Deref auto-deref method resolution + associated type */
trait Deref {
    type Target;
    fn deref(&self) -> &Self::Target;
}

struct Engine {
    base: i64,
}

impl Engine {
    fn compute(&self, delta: i64) -> i64 {
        self.base * 3 + delta
    }
}

struct Guard {
    inner: Engine,
}

impl Deref for Guard {
    type Target = Engine;
    fn deref(&self) -> &Engine {
        &self.inner
    }
}

fn main() {
    /* Verify const_eval array sizing & const struct init */
    let mut buf: [u8; DEFAULT_SLOTS] = [0u8; DEFAULT_SLOTS];
    buf[0] = 7;
    buf[DEFAULT_SLOTS - 1] = 35;
    let cfg_ok = DEFAULT_CFG.slots == 8
        && match DEFAULT_CFG.mode {
            Some(Mode::Strict) => true,
            _ => false,
        };
    let arr_sum = (buf[0] as usize) + (buf[DEFAULT_SLOTS - 1] as usize);

    /* Verify trait_solver auto-deref method dispatch */
    let g = Guard { inner: Engine { base: 14 } };
    let val = g.compute(5);

    /* Verify wired mblaze_atomics.h & mblaze_intrinsics.h */
    let counter = AtomicU64::new(100);
    let prev = counter.fetch_add(23, Ordering::SeqCst);
    let cas_ok = counter.compare_exchange(123, 200, Ordering::SeqCst, Ordering::SeqCst).is_ok();
    let final_v = counter.load(Ordering::SeqCst);
    let be = u32::from_be_bytes([0x12, 0x34, 0x56, 0x78]);
    let be_bytes = be.to_be_bytes();
    let bits_ok = be == 0x12345678u32
        && be_bytes[0] == 0x12u8
        && be_bytes[3] == 0x78u8
        && (0x8000_0000u32).leading_zeros() == 0
        && (0x0000_0010u32).trailing_zeros() == 4
        && (0x00FFu32).count_ones() == 8;

    println!("const_eval={} {} {}", DEFAULT_SLOTS, arr_sum, cfg_ok);
    println!("deref={}", val);
    println!("atomics={} {} {} {}", prev, cas_ok, final_v, bits_ok);
}
