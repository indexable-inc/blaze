const std = @import("std");
const all = ~@as(u64, 0);

pub fn prefixXor(bits: u64) u64 {
    if (comptime @import("builtin").cpu.has(.aarch64, .aes)) {
        const Pair = @Vector(2, u64);
        const product = asm (
            \\ pmull %[out].1q, %[a].1d, %[b].1d
            : [out] "=x" (-> Pair),
            : [a] "x" (Pair{ bits, 0 }),
              [b] "x" (Pair{ all, 0 }),
        );
        return product[0];
    }
    var p = bits;
    inline for (.{ 1, 2, 4, 8, 16, 32 }) |shift| p ^= p << shift;
    return p;
}

// Carry means that byte zero follows an odd number of backslashes.
// Adding each start propagates to the first zero after its run.
pub fn escaped(sl: u64, carry: *bool) u64 {
    const even = 0x5555555555555555;
    const starts = sl & ~(sl << 1);
    const incoming: u64 = @intFromBool(carry.*);
    const ev = starts & even & ~incoming;
    const odd = starts ^ ev;
    const sum = @addWithOverflow(sl, odd);
    carry.* = sum[1] != 0;
    return ((((sl +% ev) ^ sl) & ~@as(u64, even)) | ((sum[0] ^ sl) & even) | incoming);
}
