// Rung-1b test 14: Blaze `with cap = expr { ... }` + bare `using cap: Ty`,
// Rust 2024 let-chains (`if cond && let Some(x) = opt`), `\u{...}` unicode escapes,
// inclusive/exclusive range patterns, string patterns, `..base` struct update syntax,
// block-local items, path-const array repeat counts, `size_of::<T>()`, `div_ceil`, `&raw const`.

mod cfg {
    pub const BUF_LEN: usize = 6usize;

    pub fn bounds() -> core::ops::Range<u32> {
        let interval = 3u32..8u32;
        interval
    }
}

// Neither range syntax nor core paths bind to the crate's own structs.
struct Range<T> {
    value: T,
}
struct RangeFrom {
    value: usize,
}

struct Options {
    width: i64,
    enabled: bool,
    retries: i64,
}

impl Options {
    fn defaults() -> Self {
        Options {
            width: 80i64,
            enabled: false,
            retries: 3i64,
        }
    }
}

fn alloc_sum(n: usize) -> u64 using alloc: &mut MbBumpAlloc {
    let s = alloc.alloc_u64(n);
    let mut i = 0;
    let mut sum = 0u64;
    while i < s.len() {
        s[i] = ((i + 1usize) as u64) * 2u64;
        sum += s[i];
        i += 1usize;
    }
    sum
}

fn classify_char(c: u8) -> i64 {
    match c {
        '\u{20}'..='\u{2f}' => 1i64,
        '0'..='9' => 2i64,
        'a'..='z' => 3i64,
        _ => 0i64,
    }
}

fn classify_num(n: i64) -> i64 {
    match n {
        -10..=-1 => -1i64,
        0..=9 => 1i64,
        10..20 => 2i64,
        _ => 3i64,
    }
}

fn keyword_score(s: &str) -> i64 {
    match s {
        "alpha" | "beta" => 10i64,
        "gamma" => 20i64,
        _ => 0i64,
    }
}

fn main() {
    let local: Range<u32> = Range { value: 2u32 };
    let bounded = cfg::bounds();
    let open = 4usize..;
    let local_open = RangeFrom { value: 7usize };
    assert_eq!(local.value + bounded.end, 10u32);
    assert_eq!(open.start + local_open.value, 11usize);

    // Block-local const, struct, and helper fn
    const STEP: u64 = 5u64;
    struct LocalPair {
        lo: u64,
        hi: u64,
    }
    fn pair_sum(p: LocalPair) -> u64 {
        p.lo + p.hi
    }

    // Real Blaze `with alloc = ... { ... }` + bare `using alloc: &mut MbBumpAlloc`
    let cap_sum = with alloc = MbBumpAlloc::new() {
        let total = alloc_sum(4usize);
        alloc.free();
        total
    };

    // Rust 2024 let-chain: `if cond && let Some(v) = opt`
    let opt = Option::Some(14i64);
    let mut chain_val = 0i64;
    if STEP == 5u64 && let Option::Some(v) = opt && v > 10i64 {
        chain_val = v + 6i64;
    }

    // Struct update syntax `..base`
    let o = Options {
        enabled: true,
        ..Options::defaults()
    };

    // Path-qualified const array repeat count `[7u8; cfg::BUF_LEN]`
    let buf: [u8; 6] = [7u8; cfg::BUF_LEN];
    let mut buf_sum = 0u64;
    let mut k = 0;
    while k < buf.len() {
        buf_sum += buf[k] as u64;
        k += 1usize;
    }

    // Unicode range patterns + integer range patterns + string literal patterns
    let csum = classify_char(b' ') + classify_char(b'5') + classify_char(b'm');
    let nsum = classify_num(-3i64) + classify_num(5i64) + classify_num(15i64) + classify_num(20i64);
    let ssum = keyword_score("beta") + keyword_score("gamma") + keyword_score("other");

    // Rust 2024 prelude `size_of::<u64>()`, `div_ceil`, `&raw const`
    let sz = size_of::<u64>();
    let dc = 17u32.div_ceil(5u32);
    let lp = LocalPair { lo: STEP, hi: sz as u64 };
    let raw_p = &raw const lp;
    let lsum = pair_sum(lp);
    let raw_ok = if !raw_p.is_null() { 1i64 } else { 0i64 };

    println!("with_cap={} chain={} upd={}/{}", cap_sum, chain_val, o.width, o.retries);
    println!("arr={} ranges={}/{} str={}", buf_sum, csum, nsum, ssum);
    println!("local={} div_ceil={} raw={}", lsum, dc, raw_ok);
}
