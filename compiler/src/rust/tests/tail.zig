//! `become` gives the frame of the function to the one that it calls, so calls that go ten million deep take one
//! frame. Without the jump, each would take a frame of its own, and the stack would overflow long before.
const std = @import("std");
const programs = @import("programs.zig");

// The lang items of `programs` panic nowhere, so the steps wrap.
const prefix = "#![feature(explicit_tail_calls, rust_preserve_none_cc)]\n" ++ programs.items ++
    "#[rustc_intrinsic] const fn wrapping_add<T>(a: T, b: T) -> T; #[rustc_intrinsic] const fn wrapping_sub<T>(a: T, b: T) -> T;\n";

fn run(source: []const u8, expected: i32) !void {
    return programs.expectProgram(prefix, source, expected);
}

test "rust.code become calls a function ten million deep in one frame" {
    try run(
        \\fn count(n: u64, k: u64) -> u64 { if n == 0 { return k; } become count(wrapping_sub(n, 1), wrapping_add(k, 1)) }
        \\fn f() -> i32 { if count(10_000_007, 0) == 10_000_007 { 7 } else { 0 } }
    , 7);
    // Two functions that call each other.
    try run(
        \\fn even(n: u64) -> bool { if n == 0 { return true; } become odd(wrapping_sub(n, 1)) }
        \\fn odd(n: u64) -> bool { if n == 0 { return false; } become even(wrapping_sub(n, 1)) }
        \\fn f() -> i32 { if even(10_000_000) && odd(10_000_001) && !even(9_999_999) { 7 } else { 0 } }
    , 7);
}

test "rust.code become calls through a function pointer in one frame" {
    try run(
        \\static NEXT: fn(u64, u64) -> u64 = down;
        \\fn down(n: u64, k: u64) -> u64 { if n == 0 { return k; } let g = NEXT; become g(wrapping_sub(n, 1), wrapping_add(k, 1)) }
        \\fn f() -> i32 { if down(10_000_007, 0) == 10_000_007 { 7 } else { 0 } }
    , 7);
    // Handlers in the convention that an interpreter's dispatch takes, each choosing the next.
    try run(
        \\type H = extern "rust-preserve-none" fn(u64, u64) -> u64;
        \\static EVEN: H = even;
        \\static ODD: H = odd;
        \\fn next(n: u64) -> H { if n & 1 == 0 { EVEN } else { ODD } }
        \\extern "rust-preserve-none" fn even(n: u64, k: u64) -> u64 { if n == 0 { return k; } let h = next(n); become h(wrapping_sub(n, 1), wrapping_add(k, 1)) }
        \\extern "rust-preserve-none" fn odd(n: u64, k: u64) -> u64 { if n == 0 { return wrapping_add(k, 1000); } let h = next(n); become h(wrapping_sub(n, 1), wrapping_add(k, 1)) }
        \\fn f() -> i32 { if even(10_000_007, 0) == 10_001_007 { 7 } else { 0 } }
    , 7);
}

test "rust.code become passes what the caller's locals hold before they are gone" {
    // The arguments are read before the frame goes, each into its own register. Four, as Win64 passes only four
    // in registers.
    try run(
        \\fn last(a: u64, b: u64, c: u64, d: u64) -> u64 { if a == 4 && b == 3 && c == 2 && d == 1 { 7 } else { 0 } }
        \\fn first(a: u64, b: u64, c: u64, d: u64) -> u64 { let x = (d, c, b, a); become last(x.0, x.1, x.2, x.3) }
        \\fn f() -> i32 { first(1, 2, 3, 4) as i32 }
    , 7);
}

test "rust.code become undoes a frame of several pages, a million times" {
    // The two words lie far apart in 24 KiB, at places that the numbers choose, so the frame stays. Far fewer calls
    // would overflow the stack if one frame were left.
    const items =
        "#[lang = \"copy\"] trait Copy {} #[lang = \"drop\"] trait Drop { fn drop(&mut self); } #[lang = \"drop_glue\"] fn drop_glue<T>(_: &mut T) {}\n" ++
        "#[rustc_intrinsic] const unsafe fn offset<P, D>(p: P, by: D) -> P; union Room { none: (), words: [u64; 3072] }\n";
    const room =
        \\let mut r = Room { none: () }; let p = &raw mut r as *mut u64;
        \\let next = unsafe { *offset(p, (n & 1023) as usize) = k; *offset(p, wrapping_add((k & 1023) as usize, 2048)) = n; wrapping_add(*offset(p, (n & 1023) as usize), 1) };
        \\
    ;
    try run(
        items ++
            "fn alone(n: u64, k: u64) -> u64 { if n == 0 { return k; }\n" ++
            room ++
            "become alone(wrapping_sub(n, 1), next) }\n" ++
            "fn f() -> i32 { if alone(1_000_000, 0) == 1_000_000 { 7 } else { 0 } }",
        7,
    );
    try run(
        items ++
            "fn ping(n: u64, k: u64) -> u64 { if n == 0 { return k; }\n" ++
            room ++
            "become pong(wrapping_sub(n, 1), next) }\n" ++
            "fn pong(n: u64, k: u64) -> u64 { if n == 0 { return wrapping_add(k, 5); }\n" ++
            room ++
            "become ping(wrapping_sub(n, 1), next) }\n" ++
            "fn f() -> i32 { if ping(1_000_001, 0) == 1_000_006 { 7 } else { 0 } }",
        7,
    );
}

test "rust.code a caller loses what the callee of become may change" {
    // `enter` writes hardly a register itself, but whoever it jumps to may write each that a call may change.
    try run(
        \\static mut NEXT: fn(u64, u64) -> u64 = noisy;
        \\#[inline(never)] fn noisy(x: u64, n: u64) -> u64 {
        \\    let (mut b, mut c, mut d, mut e, mut f, mut g, mut h, mut i) = (x ^ 1, x ^ 2, x ^ 3, x ^ 4, x ^ 5, x ^ 6, x ^ 7, x ^ 8);
        \\    let (mut j, mut k, mut l, mut m) = (x ^ 9, x ^ 10, x ^ 11, x ^ 12);
        \\    let mut t = n;
        \\    while t != 0 {
        \\        b = wrapping_add(b, c) ^ t; c = wrapping_add(c, d) ^ b; d = wrapping_add(d, e) ^ c; e = wrapping_add(e, f) ^ d;
        \\        f = wrapping_add(f, g) ^ e; g = wrapping_add(g, h) ^ f; h = wrapping_add(h, i) ^ g; i = wrapping_add(i, j) ^ h;
        \\        j = wrapping_add(j, k) ^ i; k = wrapping_add(k, l) ^ j; l = wrapping_add(l, m) ^ k; m = wrapping_add(m, b) ^ l;
        \\        t = wrapping_sub(t, 1);
        \\    }
        \\    b ^ c ^ d ^ e ^ f ^ g ^ h ^ i ^ j ^ k ^ l ^ m
        \\}
        \\#[inline(never)] fn enter(x: u64, n: u64) -> u64 { let g = unsafe { NEXT }; become g(x, n) }
        \\#[inline(never)] fn holds(a: u64, b: u64, c: u64, d: u64) -> u64 {
        \\    let (p, q, r, s) = (wrapping_add(a, b), wrapping_add(b, c), wrapping_add(c, d), wrapping_add(d, a));
        \\    let got = enter(a, b);
        \\    if got == 1 { return 1; }
        \\    if p == 303 && q == 505 && r == 707 && s == 505 && a == 101 && b == 202 && c == 303 && d == 404 { 7 } else { 0 }
        \\}
        \\fn f() -> i32 { holds(101, 202, 303, 404) as i32 }
    , 7);
}
