//! Replay with BLAZE_SEED and BLAZE_EDIT_FUEL, as in reuse.zig.
const std = @import("std");
const t = std.testing;
const mono = @import("../mono/mod.zig");
const native = @import("../../codegen/native.zig");
const executable = @import("../../codegen/executable.zig");
const A = std.mem.Allocator;
const S = []const u8;

const Edit = enum { body, signature, generic, folded, inlined, extra, undo };
const State = struct {
    body: i32 = 3,
    wide: bool = false,
    generic: i32 = 7,
    step: i32 = 2,
    twice: bool = false,
    extra: bool = false,

    fn edit(s: *State, kind: Edit, random: std.Random) void {
        const n = random.intRangeAtMost(i32, 1, 30);
        switch (kind) {
            .body => s.body += n,
            .signature => s.wide = !s.wide,
            .generic => s.generic += n,
            .folded => s.step += n,
            .inlined => s.twice = !s.twice,
            .extra => s.extra = !s.extra,
            .undo => unreachable,
        }
    }

    fn source(s: State, a: A) !S {
        const body = try std.fmt.allocPrint(a,
            \\#[lang="copy"] trait Copy {{}} #[lang="drop"] trait Drop {{ fn drop(&mut self); }}
            \\const K: i32 = {d};
            \\fn body(x: {s}) -> i32 {{ x as i32 + {d} }}
            \\fn generic<T>(_: T) -> i32 {{ K + {d} }}
            \\fn other() -> i32 {{ generic(3u8) }}
            \\#[inline(always)] fn change(x: i32) -> i32 {{ {s} }}
            \\{s}
            \\#[unsafe(no_mangle)] pub extern "C" fn main() -> i32 {{
            \\    change(body(5)) + generic(2u16) + other() {s}
            \\}}
        , .{
            s.step,
            if (s.wide) "u64" else "u32",
            s.body,
            s.generic,
            if (s.twice) "x + x" else "x",
            if (s.extra) "fn extra() -> i32 { 11 }" else "",
            if (s.extra) "+ extra()" else "",
        });
        return std.mem.concat(a, u8, &.{ @import("programs.zig").items, body });
    }

    fn answer(s: State) i32 {
        const value = 5 + s.body;
        return value + (if (s.twice) value else 0) + 2 * (s.step + s.generic) + @as(i32, if (s.extra) 11 else 0);
    }
};

fn build(
    a: A,
    source: S,
    files: ?*native.TestFiles,
    fault: bool,
    hits: *usize,
) !struct { executable.Image, u32, mono.footprint.Test } {
    const target = executable.Target.host orelse return error.SkipZigTest;
    var product: mono.Product = .{ .target = target.convention() };
    const test_case = try @import("../compile.zig").child(a, source, &product);
    const image = try native.build(a, t.io, if (files == null) null else "memory", target, &product.module, hits, .{
        .name = "edit",
        .files = files,
        .omit_instructions = fault,
    });
    return .{ image, product.entry, test_case };
}

fn sequence(fault: bool) !void {
    const trial = try @import("reuse.zig").EditRun.init();
    std.debug.print("native BLAZE_SEED={d} BLAZE_EDIT_FUEL={d}\n", .{ trial.seed, trial.count });
    var files: native.TestFiles = .{ .a = t.allocator };
    defer files.deinit();
    var prng = std.Random.DefaultPrng.init(trial.seed);
    var state: State = .{};
    var before = state;
    var hits: usize = 0;
    var answers: std.AutoHashMapUnmanaged(mono.footprint.Key, i32) = .empty;
    defer answers.deinit(t.allocator);
    for (0..trial.count + 1) |i| {
        if (i != 0) {
            const kind = std.enums.values(Edit)[(i - 1) % std.enums.values(Edit).len];
            const last = state;
            if (kind == .undo) state = before else state.edit(kind, prng.random());
            before = last;
        }
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const source = try state.source(a);
        errdefer if (!fault) std.debug.print("seed {d}, edit {d}\n{s}\n", .{ trial.seed, i, source });
        var reused: usize = 0;
        const cold, const entry, const fresh = try build(a, source, null, false, &reused);
        const hot, const at, const kept = try build(a, source, &files, fault, &reused);
        hits += reused;
        const want = try cold.link(a, entry, "edit");
        const got = try hot.link(a, at, "edit");
        if (!std.mem.eql(u8, want, got)) return error.DifferentProgram;
        var code = switch (hot) {
            inline .aarch64_macos,
            .aarch64_linux,
            .x86_64_linux,
            .x86_64_windows,
            => |*compiled| try @import("../../codegen/jit.zig").JitArena.load(
                a,
                compiled,
            ),
            .wasm32 => unreachable,
        };
        defer code.deinit();
        const run = try code.getFn(*const fn () callconv(.c) i32, at);
        const value = run();
        try t.expectEqual(state.answer(), value);
        try t.expectEqualDeep(fresh, kept);
        if (kept.fixed and kept.outside == null) {
            const slot = try answers.getOrPut(t.allocator, kept.key);
            if (slot.found_existing) try t.expectEqual(slot.value_ptr.*, value) else slot.value_ptr.* = value;
        }
    }
    try t.expect(hits != 0);
    try t.expect(answers.count() != 0);
}

test "rust.mono native edits give the exact linked program and answer" {
    try sequence(false);
    try t.expectError(error.DifferentProgram, sequence(true));
}
