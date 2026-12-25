//! Which version of a function of glibc a program means. The loader gives a program that names none the oldest one, and
//! that can be another function: the first `realpath` of x86-64 refuses to allocate, the first `memcpy` is `memmove`.
//! From Zig's `lib/libc/glibc/abilists`: the functions with two or more versions, without those whose second version
//! only says that they moved to another library. A name that is not here has one version, or versions that are the
//! same.

const std = @import("std");
const S = []const u8;
const testing = std.testing;

pub const Version = struct {
    file: S,
    name: S,

    /// Of the system V ABI, which the loader compares before the name.
    pub fn hash(v: Version) u32 {
        var h: u32 = 0;
        for (v.name) |byte| {
            h = (h << 4) +% byte;
            const high = h & 0xf000_0000;
            h = (h ^ (high >> 24)) & ~high;
        }
        return h;
    }
};

const c = "libc.so.6";
const m = "libm.so.6";
const threads = "libpthread.so.0";
const Row = struct { version: Version, names: S, old_arm: bool = true };
/// `old_arm`: arm64 began with 2.17, so it never had what came before that.
pub const rows = [_]Row{
    .{ .version = .{ .file = c, .name = "GLIBC_2.3" }, .names = "realpath", .old_arm = false },
    .{
        .version = .{ .file = threads, .name = "GLIBC_2.3.2" },
        .names = "pthread_cond_broadcast pthread_cond_destroy pthread_cond_init pthread_cond_signal pthread_cond_timedwait pthread_cond_wait",
        .old_arm = false,
    },
    .{ .version = .{ .file = c, .name = "GLIBC_2.3.3" }, .names = "nftw nftw64", .old_arm = false },
    .{
        .version = .{ .file = c, .name = "GLIBC_2.3.4" },
        .names = "regexec sched_getaffinity sched_setaffinity",
        .old_arm = false,
    },
    .{
        .version = .{ .file = threads, .name = "GLIBC_2.3.4" },
        .names = "pthread_attr_getaffinity_np pthread_attr_setaffinity_np pthread_getaffinity_np pthread_setaffinity_np",
        .old_arm = false,
    },
    .{ .version = .{ .file = c, .name = "GLIBC_2.14" }, .names = "memcpy", .old_arm = false },
    .{ .version = .{ .file = c, .name = "GLIBC_2.15" }, .names = "posix_spawn posix_spawnp", .old_arm = false },
    .{ .version = .{ .file = c, .name = "GLIBC_2.22" }, .names = "fmemopen" },
    .{ .version = .{ .file = m, .name = "GLIBC_2.23" }, .names = "lgamma lgammaf lgammal" },
    .{ .version = .{ .file = c, .name = "GLIBC_2.24" }, .names = "quick_exit" },
    .{ .version = .{ .file = c, .name = "GLIBC_2.27" }, .names = "glob glob64" },
    .{ .version = .{ .file = m, .name = "GLIBC_2.27" }, .names = "exp2f expf log2f logf powf" },
    .{ .version = .{ .file = m, .name = "GLIBC_2.29" }, .names = "exp exp2 log log2 pow" },
    // Before, these were in librt, which no program names.
    .{
        .version = .{ .file = c, .name = "GLIBC_2.34" },
        .names = "timer_create timer_delete timer_getoverrun timer_gettime timer_settime",
        .old_arm = false,
    },
};

/// The row of a function, if its oldest version is not the one that a header means.
pub fn row(arm: bool, symbol: S) ?usize {
    for (rows, 0..) |r, i| {
        if (arm and !r.old_arm) continue;
        var it = std.mem.tokenizeScalar(u8, r.names, ' ');
        while (it.next()) |name| if (std.mem.eql(u8, name, symbol)) return i;
    }
    return null;
}

test "glibc: a version's hash is what the loader compares" {
    // From `readelf -V` of any program on x86-64.
    try testing.expectEqual(0x09691a75, (Version{ .file = c, .name = "GLIBC_2.2.5" }).hash());
    try testing.expectEqual(0x06969194, (Version{ .file = c, .name = "GLIBC_2.14" }).hash());
    try testing.expectEqual(0x069691b4, (Version{ .file = c, .name = "GLIBC_2.34" }).hash());
    try testing.expect(row(true, "realpath") == null and
        row(false, "realpath") != null and
        row(true, "pow") != null and
        row(false, "exit") == null);
}
