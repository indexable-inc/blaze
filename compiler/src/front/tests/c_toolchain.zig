const std = @import("std");
const testing = std.testing;

pub fn objectCache() !void {
    const cc = @import("../cc_cache.zig");
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try tmp.dir.writeFile(io, .{ .sub_path = "value.h", .data = "#define VALUE 41\n" });
    try tmp.dir.writeFile(io, .{ .sub_path = "api.h", .data = "#include \"value.h\"\n" });
    try tmp.dir.writeFile(io, .{ .sub_path = "answer.c", .data = "#include \"api.h\"\nint answer(void) { return VALUE; }\n" });
    const source = try tmp.dir.realPathFileAlloc(io, "answer.c", a);
    const store = try std.fs.path.join(a, &.{ std.fs.path.dirname(source).?, ".blaze", "store" });
    var session: cc.Session = .{};
    const args: cc.Request = .{ .session = &session, .source = source, .store = store, .compiler_id = "zig-0.17.1" };
    const t0 = std.Io.Clock.Timestamp.now(io, .boot);
    const first = try cc.compileObject(a, io, args);
    const t1 = std.Io.Clock.Timestamp.now(io, .boot);
    const same = try cc.compileObject(a, io, args);
    const t2 = std.Io.Clock.Timestamp.now(io, .boot);
    const cold_ns = t0.durationTo(t1).raw.nanoseconds;
    const warm_ns = t1.durationTo(t2).raw.nanoseconds;
    std.debug.print("\n[cc] cold {d}us cached {d}us\n", .{ @divTrunc(cold_ns, 1000), @divTrunc(warm_ns, 1000) });
    try testing.expect(!first.hit and same.hit);
    try testing.expect(warm_ns < std.time.ns_per_ms and warm_ns < cold_ns);
    try testing.expectEqualStrings(first.path, same.path);
    var reopened = args;
    reopened.session = null;
    try testing.expect((try cc.compileObject(a, io, reopened)).hit);
    const before = try tmp.dir.readFileAlloc(io, same.path, a, .limited(1024 * 1024));
    try testing.expect(before.len > 0);
    try tmp.dir.writeFile(io, .{ .sub_path = "value.h", .data = "#define VALUE 42\n" });
    const changed = try cc.compileObject(a, io, args);
    try testing.expect(!changed.hit);
    try testing.expect(!std.meta.eql(first.key, changed.key));
    const after = try tmp.dir.readFileAlloc(io, changed.path, a, .limited(1024 * 1024));
    try testing.expect(!std.mem.eql(u8, before, after));
    after[after.len / 2] ^= 1;
    try tmp.dir.writeFile(io, .{ .sub_path = changed.path, .data = after });
    try testing.expectError(error.CorruptObject, cc.compileObject(a, io, args));
}

pub fn cppFlags() !void {
    const cc = @import("../cc_cache.zig");
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try tmp.dir.writeFile(io, .{ .sub_path = "sum.cpp", .data = "constexpr int sum = A + B; static_assert(sum == 42, \"wrong flags\"); int answer(){return sum;}\n" });
    const source = try tmp.dir.realPathFileAlloc(io, "sum.cpp", a);
    var request: cc.Request = .{ .source = source, .store = std.fs.path.dirname(source).?, .compiler_id = "zig-0.17.1", .flags = &.{ "-DB=2", "-DA=40" } };
    const first = try cc.compileObject(a, io, request);
    request.flags = &.{ "-DA=40", "-DB=2" };
    const same = try cc.compileObject(a, io, request);
    try testing.expect(!first.hit and same.hit);
    try testing.expectEqual(first.key, same.key);
}

const sysroot = @import("../c_sysroot.zig");
const cc_targets = [_][]const u8{ "aarch64-macos", "x86_64-linux-gnu", "x86_64-windows-gnu" };

pub fn sysrootAbi() !void {
    const cc = @import("../cc_cache.zig");
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const checks =
        \\#include <stdint.h>
        \\#include <stddef.h>
        \\#include <stdbool.h>
        \\#include <limits.h>
        \\#include <errno.h>
        \\#include <sys/types.h>
        \\_Static_assert(sizeof(void*) == 8 && _Alignof(void*) == 8, "pointer");
        \\_Static_assert(sizeof(size_t) == 8 && sizeof(ssize_t) == 8, "sizes");
        \\_Static_assert(sizeof(int64_t) == 8 && sizeof(bool) == 1, "types");
        \\_Static_assert(EINVAL == 22 && CHAR_BIT == 8, "constants");
        \\_Static_assert(sizeof(long) == WIDTH && _Alignof(long) == WIDTH, "long");
        \\int answer(void) { return true; }
    ;
    inline for (cc_targets, .{ "__APPLE__ && __aarch64__", "__linux__ && __x86_64__", "_WIN32 && __x86_64__" }, .{ 8, 8, 4 }) |target, macros, width| {
        const abi = sysroot.abi(target) orelse return error.NoAbi;
        try testing.expectEqual(width, abi.long_size);
        try testing.expectEqual(width, abi.long_align);
        try testing.expectEqual(8, abi.ptr_size);
        try testing.expectEqual(8, abi.ptr_align);
        try sysroot.materializeSysroot(io, target, tmp.dir);
        for ([_][]const u8{ "stdint.h", "stddef.h", "stdbool.h", "limits.h", "errno.h", "sys/types.h" }) |header| {
            const bytes = try tmp.dir.readFileAlloc(io, header, a, .limited(65536));
            try testing.expect(bytes.len != 0);
        }
        const prefix = "#define WIDTH " ++ std.fmt.comptimePrint("{d}", .{width}) ++ "\n#if !(" ++ macros ++ ")\n#error target\n#endif\n";
        try tmp.dir.writeFile(io, .{ .sub_path = "abi.c", .data = prefix ++ checks });
        const source = try tmp.dir.realPathFileAlloc(io, "abi.c", a);
        const req: cc.Request = .{ .source = source, .store = std.fs.path.dirname(source).?, .flags = &.{"-nostdinc"}, .target = target, .compiler_id = "zig-0.17.1" };
        const first_result = try cc.compile(a, io, req);
        try testing.expect(first_result == .object);
        const first = first_result.object;
        const second_result = try cc.compile(a, io, req);
        try testing.expect(second_result == .object);
        const second = second_result.object;
        try testing.expect(!first.hit and second.hit);
        try testing.expectEqual(first.key, second.key);
    }
}

const mix_c = "#include <stdint.h>\nuint32_t mix(uint32_t x, uint32_t y) { return (x ^ y) + 7; }";
const table_c = "#include <stdint.h>\nstatic const uint32_t tab[] = {3,7,11}; uint32_t total(void) { uint32_t s=0; for(uint32_t i=0;i<3;++i) s+=tab[i]; return s; }";
const sum_c = "#include <stdint.h>\nuint32_t sum(uint32_t n) { uint32_t s = 0; while (n > 0) { s = s + n; n = n - 1; } if (s > 10) return s; return 0; }";

pub fn shimValidation() !void {
    const a = testing.allocator;
    for (cc_targets) |target| {
        for ([_][]const u8{
            mix_c,                                                                                                      sum_c,
            "#include <stddef.h>\nsize_t width(void) { return sizeof(long); }",                                         "#include <stdint.h>\nuint32_t read_at(const uint32_t *p, uint32_t i) { return p[i]; }",
            "#include <stdint.h>\nstatic const uint32_t tab[] = {1,2}; uint32_t lookup(uint32_t i) { return tab[i]; }",
        }) |src| {
            var m = try sysroot.tryCompileCShimToSsa(a, src, target) orelse return error.UnexpectedFallback;
            defer m.deinit(a);
            try testing.expectEqual(1, m.functions.items.len);
            try @import("../../ir/opt.zig").validateModule(a, &m);
        }
    }
    for ([_][]const u8{
        "#define N 3\nint f(void){ return N; }",
        "struct Bits { unsigned x:1; };",
        "int f(void){ asm(\"nop\"); return 1; }",
        "int f(int n, ...){ return n; }",
        "int f(int x){ return x + ; }",
        "int f(int x){ return x; } #error trailing",
    }) |src| try testing.expect(try sysroot.tryCompileCShimToSsa(a, src, cc_targets[0]) == null);
}

pub fn shimExecution() !void {
    const builtin = @import("builtin");
    if (builtin.os.tag != .macos or builtin.cpu.arch != .aarch64) return error.SkipZigTest;
    const cc = @import("../cc_cache.zig");
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_][]const u8{ mix_c, sum_c, table_c }, 0..) |src, i| {
        try tmp.dir.writeFile(io, .{ .sub_path = "shim.c", .data = src });
        const source = try tmp.dir.realPathFileAlloc(io, "shim.c", a);
        const req: cc.Request = .{ .source = source, .store = source, .target = cc_targets[0], .compiler_id = "unused" };
        const start = std.Io.Clock.Timestamp.now(io, .boot);
        const result = try cc.compile(a, io, req);
        try testing.expect(result == .ssa);
        var m = result.ssa;
        const ns = start.durationTo(.now(io, .boot)).raw.nanoseconds;
        std.debug.print("\n[cc] C shim including file read {d}us\n", .{@divTrunc(ns, 1000)});
        var code = try @import("../../codegen/aarch64.zig").compileModule(a, &m, .native);
        defer code.deinit(a);
        var jit = try @import("../../codegen/jit.zig").JitArena.load(a, &code);
        defer jit.deinit();
        if (i == 0) {
            const mix = try jit.getFn(*const fn (u32, u32) callconv(.c) u32, 0);
            try testing.expectEqual(12, mix(3, 6));
            try testing.expectEqual(6, mix(0xffffffff, 0));
        } else if (i == 2) {
            const total = try jit.getFn(*const fn () callconv(.c) u32, 0);
            try testing.expectEqual(21, total());
        } else {
            const sum = try jit.getFn(*const fn (u32) callconv(.c) u32, 0);
            try testing.expectEqual(0, sum(0));
            try testing.expectEqual(0, sum(4));
            try testing.expectEqual(15, sum(5));
            try testing.expectEqual(5050, sum(100));
        }
    }
}
