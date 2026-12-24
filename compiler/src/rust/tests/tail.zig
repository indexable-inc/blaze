//! `become` gives the frame of the function to the one that it calls, so calls that go ten million deep take one
//! frame. Without the jump, each would take a frame of its own, and the stack would overflow long before.
const std = @import("std");
const builtin = @import("builtin");
const programs = @import("programs.zig");

// The lang items of `programs` panic nowhere, so the steps wrap.
const prefix = "#![feature(explicit_tail_calls, rust_preserve_none_cc)]\n" ++ programs.items ++
    "#[rustc_intrinsic] const fn wrapping_add<T>(a: T, b: T) -> T; #[rustc_intrinsic] const fn wrapping_sub<T>(a: T, b: T) -> T;\n";

fn run(source: []const u8, expected: i32) !void {
    // The programs run on this machine, and aarch64 refuses `become` until it jumps.
    if (builtin.cpu.arch != .x86_64) return error.SkipZigTest;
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
