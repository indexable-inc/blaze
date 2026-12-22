//! Writing a thread-local must keep every argument, also the one in rdi. `dev zig-fast` runs this.
const std = @import("std");
threadlocal var last: u64 = 0;
noinline fn sum(a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64) u64 {
    last = a;
    return a + 2 * b + 3 * c + 4 * d + 5 * e + 6 * f + 7 * g + last;
}
pub fn main() void {
    var one: u64 = 1;
    _ = &one;
    if (sum(one, one, one, one, one, one, one) != 29) std.process.exit(1);
}
