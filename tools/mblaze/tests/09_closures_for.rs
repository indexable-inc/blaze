fn apply_twice<F>(f: F, x: i64) -> i64 {
    f(f(x))
}

fn sum_slice_ref(xs: &[i64]) -> i64 {
    let mut acc: i64 = 0;
    for x in xs {
        acc += *x;
    }
    acc
}

fn sum_slice_val(xs: &[i64]) -> i64 {
    let mut acc: i64 = 0;
    for &x in xs {
        acc += x;
    }
    acc
}

struct TakeFirst;

impl<T> FnOnce<((T, u8),)> for TakeFirst {
    type Output = T;

    extern "rust-call" fn call_once(self, args: ((T, u8),)) -> T {
        args.0.0
    }
}

fn nested_return() -> bool {
    let make = |n: u32| Some(n);
    let wrap = |n: u32| { return make(n); };
    wrap(4u32).is_some()
}

fn main() {
    assert!(nested_return());
    let fresh = || Vec::new();
    let mut values = fresh();
    values.push(420u32);
    assert!(values.len() == 1);
    let mut cached: Option<Vec<u32>> = None;
    let other = cached.get_or_insert_with(|| Vec::new());
    other.push(421u32);
    assert!(other.len() == 1);
    let first = TakeFirst;
    assert!(first((42u32, 0u8)) == 42u32);
    let scale: i64 = 3;
    let bias: i64 = 2;
    let sq = |x: i64| x * x;
    let get_bias = || bias;
    let affine = |x| x * scale + bias;

    let r_sq: i64 = sq(5);
    let r_af: i64 = apply_twice(affine, 2);

    let mut r_excl: i64 = 0;
    for i in 1..5 {
        r_excl += i;
    }

    let mut r_incl: i64 = 0;
    for i in 1..=5 {
        if i == 3 {
            continue;
        }
        r_incl += i;
    }

    let arr: [i64; 4] = [10, 20, 30, 40];
    let mut r_arr: i64 = 0;
    for v in arr {
        r_arr += v;
    }

    let mut alloc: MbBumpAlloc = MbBumpAlloc::new();
    let buf: &mut [i64] = alloc.alloc_i64(3);
    buf[0] = 4;
    buf[1] = 5;
    buf[2] = 6;
    let r_sr: i64 = sum_slice_ref(buf);
    let r_sv: i64 = sum_slice_val(buf);
    alloc.free();

    println!("cl = ({}, {}, {}), rng = ({}, {}), seq = ({}, {}, {})",
             r_sq, get_bias(), r_af, r_excl, r_incl, r_arr, r_sr, r_sv);
}
